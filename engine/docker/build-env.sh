#!/usr/bin/env bash
# Build the Docker image of one environment from environments.json.
#
#   docker/build-env.sh lean-4.35.0              # Lean 4.35.0 + Mathlib
#   docker/build-env.sh cslib                    # a library environment
#   PROJECT_BASE=beam-pool:local docker/build-env.sh lean-4.33.0
#                                                # reuse the /project of an existing image
#   docker/build-env.sh --all                    # every environment, in catalog order
#
# Each image is tagged with the catalog's `image` field. A prebuilt Mathlib is about 6.5 GB,
# so check disk space (`docker system df`) before building many. Build logs go to logs/.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs

build_one() {
    local name=$1
    local spec
    spec=$(python3 - "$name" <<'PY'
import json, sys
name = sys.argv[1]
for env in json.load(open("environments.json"))["environments"]:
    if env["name"] == name:
        version = env["lean_toolchain"].split(":v", 1)[1]
        print(version)
        print(env.get("mathlib_rev") or "")
        print(env.get("repo_url") or "")
        print(env.get("revision") or "")
        print(env["imports"].replace("\n", "\\n"))
        print(env["image"])
        print(env.get("subdir") or "")
        print(" ".join(f"{k}={v}" for k, v in (env.get("build_env") or {}).items()))
        print(env.get("umbrella") or "")
        break
else:
    sys.exit(f"unknown environment {name}")
PY
    )
    local version mathlib_rev repo_url repo_rev imports image subdir build_env umbrella
    # The last lines may be empty (no subdir / build env) and command substitution strips
    # trailing newlines, so those reads may hit EOF.
    { read -r version; read -r mathlib_rev; read -r repo_url; read -r repo_rev; read -r imports; read -r image; read -r subdir || true; read -r build_env || true; read -r umbrella || true; } <<< "$spec"
    imports=${imports//\\n/$'\n'}
    local compat
    compat=$(python3 docker/compat-variant.py "$version")
    local arch sdk_file sdk_url sdk_sha
    arch=$(docker version --format '{{.Server.Arch}}')
    sdk_file="lean-${version}-linux.tar.zst"
    case "$arch" in
        arm64) sdk_file="lean-${version}-linux_aarch64.tar.zst" ;;
        amd64) ;;
        *) echo "Unsupported Docker architecture $arch" >&2; return 1 ;;
    esac
    local sdk_record
    sdk_record=$(curl -fsSL --retry 3 "https://api.github.com/repos/leanprover/lean4/releases/tags/v$version" |
        python3 -c 'import json,sys; a, = [a for a in json.load(sys.stdin)["assets"] if a["name"] == sys.argv[1]]; print(a["browser_download_url"], a["digest"].removeprefix("sha256:"))' "$sdk_file")
    read -r sdk_url sdk_sha <<< "$sdk_record"
    echo "building $image (Lean $version, compat $compat)"
    docker build -f docker/Dockerfile.env -t "$image" \
        --build-arg SDK_URL="$sdk_url" --build-arg SDK_SHA="$sdk_sha" \
        --build-arg LEAN_VERSION="$version" --build-arg MATHLIB_REV="$mathlib_rev" \
        --build-arg REPO_URL="$repo_url" --build-arg REPO_REV="$repo_rev" \
        --build-arg IMPORTS="$imports" --build-arg ENV_NAME="$name" \
        --build-arg COMPAT="$compat" --build-arg PROJECT_BASE="${PROJECT_BASE:-project-build}" \
        --build-arg SUBDIR="$subdir" --build-arg BUILD_ENV="$build_env" --build-arg UMBRELLA="$umbrella" \
        . 2>&1 | tee "logs/build-$name.log"
    docker image inspect "$image" --format "built {{.RepoTags}} ({{.Size}} bytes)"
}

if [ "${1:-}" = "--all" ]; then
    for name in $(python3 -c 'import json; print(" ".join(e["name"] for e in json.load(open("environments.json"))["environments"]))'); do
        build_one "$name"
    done
elif [ $# -eq 1 ]; then
    build_one "$1"
else
    sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'
    exit 1
fi

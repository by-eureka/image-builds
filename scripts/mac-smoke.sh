#!/usr/bin/env bash
# Verify automatic platform selection and the actual Docker Desktop proof interface.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -ne 2 || $(uname -s) != Darwin ]]; then
  echo 'Run on macOS with Docker Desktop: scripts/mac-smoke.sh {beam|engine} IMAGE' >&2
  exit 2
fi
if [[ $(sysctl -n hw.optional.arm64 2>/dev/null || true) == 1 ]]; then
  arch=arm64
else
  case "$(uname -m)" in
    arm64) arch=arm64 ;;
    x86_64) arch=amd64 ;;
    *) exit 2 ;;
  esac
fi
docker pull "$2"
actual=$(docker image inspect --format '{{.Os}}/{{.Architecture}}' "$2")
[[ $actual == "linux/$arch" ]] || { echo "Expected linux/$arch, pulled $actual" >&2; exit 1; }
python3 scripts/smoke.py "$1" "$2"

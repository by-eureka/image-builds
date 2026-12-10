"""Check cache recovery with a real Lake workspace and a disposable Git dependency."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
LAKEFILE = """import Lake
open Lake DSL

package mathlib
lean_lib Mathlib
lean_exe cache where
  root := `TestCache

post_update _pkg do
  unless (← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE") == some "1" do
    error "the dependency update ran the artifact downloader"
"""
CACHE = """def main (_args : List String) : IO UInt32 := do
  let marker : System.FilePath := ".fixture-partial-cache"
  if ← marker.pathExists then
    IO.println "Fixture resumed its partial transfer"
    let built ← IO.Process.output { cmd := "lake", args := #["build", "Mathlib"] }
    IO.print built.stdout
    IO.eprint built.stderr
    return built.exitCode
  IO.FS.writeFile marker "the first transfer saved this file"
  IO.eprintln "Fixture interrupted its first transfer"
  return 1
"""


def run(args, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=90)
    if result.returncode:
        raise RuntimeError(f"{args} exited with {result.returncode}\n{result.stdout}")
    return result.stdout


def verify(version, prepare):
    toolchain = f"leanprover/lean4:v{version}"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        dependency = root / "mathlib"
        dependency.mkdir()
        (dependency / "lean-toolchain").write_text(f"{toolchain}\n", encoding="utf-8")
        (dependency / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
        (dependency / "TestCache.lean").write_text(CACHE, encoding="utf-8")
        (dependency / "Mathlib.lean").write_text(
            "import Init\ntheorem testArtifact : 2 + 2 = 4 := rfl\n", encoding="utf-8")
        run(["git", "init", "-q"], dependency)
        run(["git", "add", "."], dependency)
        run(["git", "-c", "commit.gpgsign=false", "-c", "user.name=Test fixture", "-c", "user.email=fixture@example.test",
             "commit", "-qm", "Cache fixture"], dependency)
        revision = run(["git", "rev-parse", "HEAD"], dependency).strip()

        project = root / "project"
        project.mkdir()
        env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, GIT_CONFIG_COUNT="1", GIT_ALLOW_PROTOCOL="file")
        env["GIT_CONFIG_KEY_0"] = f"url.{dependency.as_uri()}.insteadOf"
        env["GIT_CONFIG_VALUE_0"] = "https://github.com/leanprover-community/mathlib4.git"
        log = run([sys.executable, str(prepare), "--lean-version", version, "--mathlib-rev", revision], project, env)
        if log.count("+ lake exe cache get\n") != 2 or "Fixture resumed its partial transfer" not in log:
            raise AssertionError(log)

        env["LEAN_PATH"] = (project / ".engine-lean-path").read_text(encoding="utf-8").strip()
        (project / "Consumer.lean").write_text(
            "import Mathlib\nexample : 2 + 2 = 4 := testArtifact\n", encoding="utf-8")
        run(["lean", "Consumer.lean"], project, env)
    print("Lean imported the artifact recovered from an interrupted Lake cache transfer.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-version", required=True)
    parser.add_argument("--prepare-script", type=Path, default=ROOT / "engine/docker/prepare-project.py")
    args = parser.parse_args()
    verify(args.lean_version, args.prepare_script.resolve())

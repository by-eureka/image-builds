"""Export a scratch image to inspect the Engine recipe's actual Docker context."""
from pathlib import Path
import shutil
import subprocess
import tempfile

ENGINE = Path(__file__).resolve().parents[2] / "engine"

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        context = Path(directory) / "context"
        output = Path(directory) / "export"
        cache = context / "lean/.lake/build/bin"
        cache.mkdir(parents=True)
        (cache / "engine-worker").write_bytes(b"host binary")
        source = context / "lean/Main.lean"
        shutil.copyfile(ENGINE / "lean/Main.lean", source)
        shutil.copyfile(ENGINE / ".dockerignore", context / ".dockerignore")
        installer = ENGINE / "docker/apt-install.sh"
        (context / "docker").mkdir()
        shutil.copyfile(installer, context / "docker" / installer.name)
        subprocess.run(["docker", "buildx", "build", "--network=none", "-f", "-",
                        "--output", f"type=local,dest={output}", str(context)],
                       input="FROM scratch\nCOPY . /\n", text=True, check=True)
        assert (output / "lean/Main.lean").read_bytes() == source.read_bytes(), "worker source missing"
        assert (output / "docker" / installer.name).read_bytes() == installer.read_bytes(), "package installer missing"
        assert not (output / "lean/.lake").exists(), "local Lake artifacts reached the build context"

"""Check the Engine image's package retry without fetching packages on the host."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

INSTALLER = Path(__file__).resolve().parents[1] / "engine/docker/apt-install.sh"
UPDATE = ["apt-get", "-o", "APT::Update::Error-Mode=any", "update"]
INSTALL = ["apt-get", "-o", "Acquire::Retries=3", "install", "-y", "--no-install-recommends", "curl", "git"]


class EnginePackageInstall(unittest.TestCase):
    def install(self, updates, install=0):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        calls = root / "calls"
        calls.write_text("[]")
        for name in ("apt-get", "sleep"):
            stub = root / name
            stub.write_text('''#!/usr/bin/env python3
import json, os, sys
from pathlib import Path

name = Path(sys.argv[0]).name
path = Path(os.environ["TEST_APT_CALLS"])
calls = json.loads(path.read_text())
updates = sum("update" in call for call in calls)
path.write_text(json.dumps([*calls, [name, *sys.argv[1:]]]))
if name == "apt-get":
    status = json.loads(os.environ["TEST_APT_UPDATE"]) if "update" in sys.argv else None
    raise SystemExit(status[updates] if status is not None else int(os.environ["TEST_APT_INSTALL"]))
''')
            stub.chmod(0o700)
        env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "TEST_APT_CALLS": str(calls),
               "TEST_APT_UPDATE": json.dumps(updates), "TEST_APT_INSTALL": str(install)}
        run = subprocess.run(["sh", INSTALLER, "curl", "git"], env=env, capture_output=True, text=True, timeout=10)
        return run, json.loads(calls.read_text())

    def test_transient_index_failure_reloads_metadata_before_installing(self):
        run, calls = self.install([100, 100, 0])
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(calls, [UPDATE, ["sleep", "10"], UPDATE, ["sleep", "20"], UPDATE, INSTALL])

    def test_incomplete_indexes_stop_the_build_without_installing(self):
        run, calls = self.install([100, 100, 42])
        self.assertEqual(run.returncode, 42, run.stderr)
        self.assertEqual(calls, [UPDATE, ["sleep", "10"], UPDATE, ["sleep", "20"], UPDATE])

    def test_install_failure_propagates_with_no_index_retry(self):
        run, calls = self.install([0], install=21)
        self.assertEqual(run.returncode, 21, run.stderr)
        self.assertEqual(calls, [UPDATE, INSTALL])

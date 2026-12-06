from contextlib import redirect_stdout
import io
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / "engine/docker/compat-variant.py"


class EngineCompilerCompatibility(unittest.TestCase):
    def variant(self, version):
        stdout = io.StringIO()
        with patch.object(sys, "argv", [str(SCRIPT), version]), redirect_stdout(stdout):
            runpy.run_path(str(SCRIPT), run_name="__main__")
        return stdout.getvalue().strip()

    def test_json_and_position_api_boundaries(self):
        for version, family in [("4.21.0", "pre-raw"), ("4.22.0", "pre-raw"), ("4.23.0", "pre-raw-treemap"),
                                ("4.24.0", "pre-raw-treemap"), ("4.25.1", "current"), ("4.36.0-rc1", "current")]:
            with self.subTest(version=version):
                self.assertEqual(self.variant(version), family)
                self.assertTrue((SCRIPT.parents[1] / "lean/compat" / family / "Compat.lean").is_file())

    def test_unparseable_compiler_version_fails_the_build(self):
        with self.assertRaisesRegex(SystemExit, "bad version"):
            self.variant("no-version")

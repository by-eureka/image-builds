"""Check what the environment image hands to the Lean worker, with offline Lake responses."""
from contextlib import chdir, redirect_stdout
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / "engine/docker/prepare-project.py"
VERSION = "4.33.0"
TOOLCHAIN = "leanprover/lean4:v" + VERSION
PRIMARY_CACHE = ["lake", "exe", "cache", "get"]
FALLBACK_CACHE = ["lake", "cache", "get"]


class PrepareProject(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(chdir(self.root))
        self.commands = []
        self.probes = []
        self.cache_failures = []
        self.cache_delays = []
        self.probe_errors = []

    def execute(self, command, **options):
        self.commands.append((command, Path.cwd(), options.get("env", {})))
        if self.cache_failures and command == self.cache_failures[0]:
            self.cache_failures.pop(0)
            raise subprocess.CalledProcessError(1, command)
        if command == ["lake", "env", "printenv", "LEAN_PATH"]:
            return subprocess.CompletedProcess(command, 0, "/project/lib:/project/vendor\n", "")
        if command[:3] == ["lake", "env", "lean"] and command[3].endswith("-probe.lean"):
            self.probes.append(Path(command[3]).read_text())
            diagnostic = self.probe_errors.pop(0) if self.probe_errors else ""
            return subprocess.CompletedProcess(command, int(bool(diagnostic)), "", diagnostic)
        return subprocess.CompletedProcess(command, 0, "", "")

    def prepare(self, *args):
        with (patch.object(sys, "argv", [str(SCRIPT), "--lean-version", VERSION, *args]),
              patch.object(subprocess, "run", self.execute), patch.object(time, "sleep", self.cache_delays.append)):
            with chdir(self.root), redirect_stdout(io.StringIO()):
                runpy.run_path(str(SCRIPT), run_name="__main__")

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(content)
        return path

    def test_pinned_mathlib_records_the_worker_environment_and_recovers_from_cache_failure(self):
        self.write(".lake/packages/mathlib/lean-toolchain", TOOLCHAIN)
        cached_binary = self.write(".lake/packages/mathlib/.lake/build/bin/cache-tool", "disposable")
        self.cache_failures = [PRIMARY_CACHE, PRIMARY_CACHE]
        self.prepare("--mathlib-rev", "fixture-rev", "--build-env", "CI=1 OPTION=x=y")
        self.assertEqual((self.root / "lean-toolchain").read_text(), TOOLCHAIN + "\n")
        self.assertIn('rev = "fixture-rev"', (self.root / "lakefile.toml").read_text())
        self.assertEqual((self.root / ".engine-imports").read_text(), "import Mathlib\n")
        self.assertEqual((self.root / ".engine-lean-path").read_text(), "/project/lib:/project/vendor\n")
        self.assertEqual((self.root / ".engine-smoke.lean").read_text(), "import Mathlib\n#eval 1 + 1\n")
        self.assertFalse(cached_binary.exists())
        commands = [cmd for cmd, _, _ in self.commands]
        self.assertEqual(commands[:4], [["lake", "update"], PRIMARY_CACHE, PRIMARY_CACHE, FALLBACK_CACHE])
        self.assertEqual(self.commands[0][2]["MATHLIB_NO_CACHE_ON_UPDATE"], "1")
        self.assertEqual(self.commands[3][2]["OPTION"], "x=y")
        self.assertEqual(self.cache_delays, [2])
        self.assertFalse(any(cmd[:2] == ["lake", "build"] for cmd in commands))

    def test_partial_cache_retries_in_place_without_updating_lake_again(self):
        self.write(".lake/packages/mathlib/lean-toolchain", TOOLCHAIN)
        self.cache_failures = [PRIMARY_CACHE]
        self.prepare("--mathlib-rev", "fixture-rev")
        self.assertEqual([(command, cwd) for command, cwd, _ in self.commands[:3]], [
            (["lake", "update"], self.root),
            (PRIMARY_CACHE, self.root),
            (PRIMARY_CACHE, self.root),
        ])
        self.assertEqual(self.cache_delays, [2])
        self.assertTrue((self.root / ".engine-lean-path").is_file())

    def test_lake_cache_fallback_reuses_partial_downloads(self):
        self.write(".lake/packages/mathlib/lean-toolchain", TOOLCHAIN)
        self.cache_failures = [PRIMARY_CACHE, PRIMARY_CACHE, FALLBACK_CACHE]
        self.prepare("--mathlib-rev", "fixture-rev")
        commands = [command for command, _, _ in self.commands]
        self.assertEqual(commands[:5], [["lake", "update"], PRIMARY_CACHE, PRIMARY_CACHE,
                                       FALLBACK_CACHE, FALLBACK_CACHE])
        self.assertEqual(self.cache_delays, [2, 2])

    def test_persistent_cache_failure_stops_after_one_retry(self):
        self.write(".lake/packages/mathlib/lean-toolchain", TOOLCHAIN)
        commands = [PRIMARY_CACHE, PRIMARY_CACHE, FALLBACK_CACHE, FALLBACK_CACHE]
        self.cache_failures = commands.copy()
        with self.assertRaises(subprocess.CalledProcessError) as failed:
            self.prepare("--mathlib-rev", "fixture-rev")
        self.assertEqual(failed.exception.cmd, commands[-1])
        self.assertEqual([command for command, _, _ in self.commands], [["lake", "update"], *commands])
        self.assertEqual(self.cache_delays, [2, 2])
        self.assertFalse((self.root / ".engine-lean-path").exists())

    def test_repository_build_drops_only_clashing_modules_and_their_dependents(self):
        project = self.root / "lib"
        self.write("lib/lean-toolchain", TOOLCHAIN)
        self.write("lib/lake-manifest.json", '{"packages":[{"name":"mathlib"}]}')
        self.write("lib/Proof/Bad.lean", "import Mathlib\nimport Mathlib\n")
        self.write("lib/Proof/Child.lean", "public import Proof.Bad\n")
        self.write("lib/Proof/Good.lean", "-- independent\n")
        self.write("lib/Proof/Grandchild.lean", "import Proof.Child\nimport Proof.Bad\n")
        self.probe_errors = ["import Proof.Bad failed, environment already contains 'rule' from Mathlib.Other"]
        self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--subdir", "lib", "--umbrella", "Proof",
                     "--imports", "import Mathlib\n\nimport Proof", "--build-env", "LAKE_JOBS=2")
        self.assertEqual((project / "Proof/Bad.lean").read_text(), "import Mathlib\n")
        self.assertEqual((project / "Proof.lean").read_text(), "import Proof.Good\n\nset_option linter.style.longFile 0\n")
        self.assertEqual(json.loads((self.root / ".engine-umbrella-excluded").read_text()), [
            {"module": "Proof.Bad", "declaration": "rule", "conflicts_with": "Mathlib.Other",
             "dependents": ["Proof.Child", "Proof.Grandchild"]}])
        self.assertIn("import Proof.Bad\n", self.probes[0])
        self.assertEqual(self.probes[1:], ["import Mathlib\nimport Proof.Good\n"])
        self.assertEqual((self.root / ".engine-imports").read_text(), "import Mathlib\nimport Proof\n")
        self.assertEqual([cmd for cmd, cwd, _ in self.commands if cmd[:2] == ["lake", "build"] and cwd == project],
                         [["lake", "build", "-j", "2", "Proof"], ["lake", "build", "Proof"]])
        self.assertIn(["git", "fetch", "-q", "--depth=1", "origin", "abcd"], [cmd for cmd, _, _ in self.commands])

    def test_non_mathlib_umbrella_keeps_its_modules_without_mathlib_options(self):
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("Proof/Core.lean", "import Init\n")
        metadata = self.write(".lake/build/lib/lean/Proof/Core.setup.json", "{}")
        compiled = self.write(".lake/build/lib/lean/Proof/Core.olean", "compiled module")
        self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--umbrella", "Proof", "--imports", "import Proof")
        self.assertEqual((self.root / "Proof.lean").read_text(), "import Proof.Core\n")
        self.assertEqual(json.loads((self.root / ".engine-umbrella-excluded").read_text()), [])
        self.assertFalse((self.root / ".engine-umbrella-probe.lean").exists())
        self.assertFalse(metadata.exists())
        self.assertEqual(compiled.read_text(), "compiled module")

    def test_unknown_lean_failure_aborts_before_writing_worker_settings(self):
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("Proof/Core.lean", "import Init\n")
        self.probe_errors = ["bad header"]
        with self.assertRaisesRegex(SystemExit, "other than a name clash"):
            self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--umbrella", "Proof", "--imports", "import Proof")
        self.assertFalse((self.root / ".engine-imports").exists())

    def test_clash_outside_the_umbrella_stops_after_one_probe(self):
        self.write("lean-toolchain", TOOLCHAIN)
        self.write("Proof/Core.lean", "import Init\n")
        self.probe_errors = ["import Other.Lib failed, environment already contains 'rule' from Mathlib.Other"]
        with self.assertRaisesRegex(SystemExit, "Other.Lib"):
            self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--umbrella", "Proof", "--imports", "import Proof")
        self.assertEqual(len(self.probes), 1)
        self.assertFalse((self.root / ".engine-imports").exists())

    def test_a_mathlib_only_header_uses_the_cache_and_removes_packaged_git_history(self):
        self.write("lean-toolchain", TOOLCHAIN)
        self.write(".git/HEAD", "fixture")
        self.write(".lake/packages/mathlib/.git/HEAD", "fixture")
        self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--imports", "import Mathlib")
        commands = [cmd for cmd, _, _ in self.commands]
        self.assertFalse(any(cmd[:2] == ["lake", "build"] for cmd in commands))
        self.assertCountEqual([cmd[2] for cmd in commands if cmd[:2] == ["rm", "-rf"]],
                              [str(self.root / ".git"), str(self.root / ".lake/packages/mathlib/.git")])

    def test_limits_the_number_of_lean_probes_for_a_large_incompatible_library(self):
        self.write("lean-toolchain", TOOLCHAIN)
        for index in range(501):
            self.write(f"Proof/M{index}.lean", "import Init\n")
            self.probe_errors.append(f"import Proof.M{index} failed, environment already contains 'rule' from Other.Lib")
        with self.assertRaisesRegex(SystemExit, "too many name clashes"):
            self.prepare("--repo-url", "fixture", "--repo-rev", "abcd", "--umbrella", "Proof", "--imports", "import Proof")
        self.assertEqual(len(self.probes), 500)
        self.assertFalse((self.root / ".engine-imports").exists())

    def test_a_failed_build_command_preserves_its_exit_code(self):
        command = runpy.run_path(str(SCRIPT))["run"]
        with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as failed:
            command([sys.executable, "-c", "raise SystemExit(42)"])
        self.assertEqual(failed.exception.returncode, 42)

    def test_rejects_missing_sources_subdirectories_and_mismatched_toolchains(self):
        self.write(".lake/packages/mathlib/lean-toolchain", "wrong")
        self.write("lean-toolchain", "wrong")
        for args, error in [
            ([], "either --mathlib-rev or --repo-url"),
            (["--repo-url", "fixture", "--subdir", "absent"], "no absent in the repository"),
            (["--repo-url", "fixture"], "repository toolchain wrong"),
            (["--mathlib-rev", "fixture"], "Mathlib fixture uses wrong"),
        ]:
            with self.subTest(args=args), self.assertRaisesRegex(SystemExit, error):
                self.prepare(*args)
            self.assertFalse((self.root / ".engine-imports").exists())

"""Check which recipes and immutable inputs the image release jobs receive."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts import plan

SCRIPTS = Path(plan.__file__).parent
BEAM = "b" * 40
MATHLIB = "a" * 40


def beam_row(version, mathlib=None):
    return {"toolchain": f"leanprover/lean4:{version}", "beam": BEAM, "mathlib": mathlib,
            "sdks": {"amd64": {"sha": "1" * 64}, "arm64": {"sha": "2" * 64}},
            "ci": "https://example.test/qualified"}


class ReleasePlan(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        for name in ("beam", "engine/docker", "scripts"):
            (self.root / name).mkdir(parents=True)
        for name in ("plan.py", "release.py", "smoke.py"):
            (self.root / "scripts" / name).write_text(name)
        (self.root / "engine/SOURCE_COMMIT").write_text(BEAM + "\n")
        shutil.copyfile(SCRIPTS.parent / "engine/docker/compat-variant.py", self.root / "engine/docker/compat-variant.py")
        change = patch.object(plan, "ROOT", self.root)
        change.start()
        self.addCleanup(change.stop)

    def test_build_id_tracks_recipe_sdk_and_release_gates(self):
        recipe = self.root / "beam/Dockerfile"
        recipe.write_text("FROM scratch")
        args = {"FLAVOR": "core", "BEAM_SHA": BEAM}

        def identify(build_args, sdk):
            return plan.fingerprint("beam", "lean-4.35.0", build_args, sdk)

        original = identify(args, {"amd64": "a"})
        self.assertRegex(original, r"^[0-9a-f]{24}$")
        cache = self.root / "beam/__pycache__"
        cache.mkdir()
        for path in (cache / "ignored", recipe.with_suffix(".pyc"), recipe.with_name("environments.json")):
            path.write_text("unrelated")
        self.assertEqual(identify(dict(reversed(list(args.items()))), {"amd64": "a"}), original)
        self.assertNotEqual(identify(args, {"amd64": "b"}), original)
        self.assertNotEqual(identify({**args, "FLAVOR": "mathlib"}, {"amd64": "a"}), original)
        recipe.write_text("FROM another-base")
        updated = identify(args, {"amd64": "a"})
        self.assertNotEqual(updated, original)
        (self.root / "scripts/smoke.py").write_text("stricter proof check")
        self.assertNotEqual(identify(args, {"amd64": "a"}), updated)

    def test_engine_build_key_ignores_local_lake_outputs_and_tracks_worker_source(self):
        project = self.root / "engine/lean"
        project.mkdir()
        source = project / "Main.lean"
        source.write_text("def version := 1")
        def build_key():
            return plan.fingerprint("engine", "lean-4.35.0", {}, {})
        clean_key = build_key()
        (project / "missing-source").symlink_to("missing.lean")
        self.assertEqual(build_key(), clean_key)
        worker = project / ".lake/build/bin/engine-worker"
        worker.parent.mkdir(parents=True)
        worker.write_bytes(b"local arm64 build")
        self.assertEqual(build_key(), clean_key)
        worker.write_bytes(b"local x64 build")
        self.assertEqual(build_key(), clean_key)
        source.write_text("def version := 2")
        self.assertNotEqual(build_key(), clean_key)

    def test_beam_selection_preserves_qualification_and_chooses_the_latest_stable_mathlib(self):
        rows = [beam_row("v4.9.0", MATHLIB), beam_row("v4.11.0-rc1", MATHLIB),
                beam_row("v4.10.2", MATHLIB), beam_row("nightly-2026-01-01"), beam_row("v4.12.0")]
        with patch.object(plan.upstream, "matrix", return_value=rows):
            all_rows = list(plan.beam_specs("all"))
            canary, = plan.beam_specs("canary")
            nightly, = plan.beam_specs("nightly-2026-01-01")
            self.assertEqual(list(plan.beam_specs("absent")), [])
        self.assertEqual([r["name"] for r in all_rows],
                         ["lean-4.9.0", "lean-4.11.0-rc1", "lean-4.10.2", "nightly-2026-01-01", "lean-4.12.0"])
        self.assertEqual(canary, all_rows[2])
        self.assertEqual(canary["args"], {"TOOLCHAIN": rows[2]["toolchain"], "BEAM_SHA": BEAM,
                                         "FLAVOR": "mathlib", "MATHLIB_SHA": MATHLIB})
        self.assertEqual((canary["source"], canary["sdks"]), (rows[2]["ci"], rows[2]["sdks"]))
        self.assertEqual(nightly["args"], {"TOOLCHAIN": rows[3]["toolchain"], "FLAVOR": "core", "BEAM_SHA": BEAM})

    def test_engine_catalog_yields_pinned_dependencies_and_matching_compat_variants(self):
        environments = [
            {"name": "math", "lean_toolchain": "leanprover/lean4:v4.22.0", "imports": "import Mathlib",
             "mathlib": {"rev": MATHLIB}},
            {"name": "library", "lean_toolchain": "leanprover/lean4:v4.24.0", "imports": "import Lib",
             "repo_url": "https://github.com/example/library.git", "revision": "v1", "subdir": "lean",
             "umbrella": "Lib", "build_env": {"FIRST": "1", "SECOND": "2"}},
            {"name": "older-catalog", "lean_toolchain": "leanprover/lean4:v4.35.0", "imports": "import Mathlib",
             "mathlib_rev": "v4.35.0"},
        ]
        (self.root / "engine/environments.json").write_text(json.dumps({"environments": environments}))
        lookups = []

        def lookup(path):
            lookups.append(path)
            if path in ("repos/example/library/commits/v1", "repos/leanprover-community/mathlib4/commits/v4.35.0"):
                return {"sha": MATHLIB}
            version = path.rsplit("/", 1)[1]
            self.assertIn(version, {"v4.22.0", "v4.24.0", "v4.35.0"})
            self.assertEqual(path, f"repos/leanprover/lean4/releases/tags/{version}")
            assets = []
            for suffix, digit in (("linux.tar.zst", "1"), ("linux_aarch64.tar.zst", "2")):
                assets.append({"name": version + "-" + suffix, "browser_download_url": "https://example.test/" + suffix,
                               "digest": "sha256:" + digit * 64})
            return {"tag_name": version, "assets": assets}

        with patch.object(plan.upstream, "api", side_effect=lookup):
            canary, = plan.engine_specs("canary")
            self.assertEqual(lookups, ["repos/leanprover/lean4/releases/tags/v4.22.0"])
            math, library, older = plan.engine_specs("all")
        self.assertEqual(canary, math)
        self.assertEqual(math["args"]["MATHLIB_REV"], MATHLIB)
        self.assertEqual([row["args"]["COMPAT"] for row in (math, library, older)],
                         ["pre-raw", "pre-raw-treemap", "current"])
        self.assertEqual(library["args"], {"ENV_NAME": "library", "LEAN_VERSION": "4.24.0", "IMPORTS": "import Lib",
                         "COMPAT": "pre-raw-treemap", "REPO_URL": environments[1]["repo_url"], "REPO_REV": MATHLIB,
                         "SUBDIR": "lean", "UMBRELLA": "Lib", "BUILD_ENV": "FIRST=1 SECOND=2"})
        self.assertEqual(older["args"]["MATHLIB_REV"], MATHLIB)
        self.assertEqual(library["source"], BEAM)
        self.assertEqual(library["sdks"]["arm64"]["sha"], "2" * 64)
        self.assertEqual(library["sdks"]["amd64"]["sha"], "1" * 64)

    def test_ref_and_image_alias_have_to_be_publishable(self):
        with patch.object(plan.upstream, "api", return_value={"sha": "incomplete"}) as lookup:
            self.assertEqual(plan.pinned("org/repo", MATHLIB), MATHLIB)
            lookup.assert_not_called()
            with self.assertRaisesRegex(ValueError, "full Git commit"):
                plan.pinned("org/repo", "main")
        with self.assertRaisesRegex(ValueError, "Invalid image alias"):
            plan.spec("beam", "invalid/name", {}, {}, "source")

    def test_cli_emits_an_actions_matrix_and_fails_for_an_unqualified_name(self):
        def invoke(family, selection):
            output = StringIO()
            with patch.object(sys, "argv", ["plan.py", family, selection]), redirect_stdout(output):
                with patch.object(sys, "path", sys.path.copy()):
                    runpy.run_path(str(SCRIPTS / "plan.py"), run_name="__main__")
            return json.loads(output.getvalue())

        row = beam_row("nightly-2026-01-01")
        with patch.object(plan.upstream, "matrix", return_value=[row]):
            entry, = invoke("beam", "nightly-2026-01-01")["include"]
            self.assertEqual(entry["spec"]["name"], "nightly-2026-01-01")
            self.assertEqual(entry["spec"]["family"], "beam")
            with self.assertRaisesRegex(SystemExit, "No qualified build for beam/absent"):
                invoke("beam", "absent")

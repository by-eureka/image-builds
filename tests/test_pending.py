import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import pending
from release import release_tag


def spec(name, family="beam", flavor="mathlib"):
    return {"family": family, "name": name, "repo": f"test/{family}", "build": "abcdef",
            "args": {"FLAVOR": flavor}}


def manifest_for(*arches):
    return {"manifests": [{"platform": {"os": "linux", "architecture": arch},
                           "digest": f"sha256:{arch}"} for arch in arches]}


class PendingReleases(unittest.TestCase):
    def plan(self, rows, registry, *, scheduled=False):
        def lookup(ref, missing_ok=False):
            self.assertTrue(missing_ok)
            return registry.get(ref, (None, None))

        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "matrix.json"
            path.write_text(json.dumps({"include": [{"spec": row} for row in rows]}))
            with patch("release.manifest", side_effect=lookup), patch.dict(os.environ, {"SCHEDULED": str(scheduled).lower()}), \
                    patch.object(sys, "argv", ["pending.py", str(path)]):
                runpy.run_path(str(ROOT / "scripts/pending.py"), run_name="__main__")
            return [item["spec"] for item in json.loads(path.read_text())["include"]]

    def test_missing_release_and_stale_alias_are_pending_but_matching_pair_is_skipped(self):
        new, stale, live = [spec(name) for name in ("lean-4.8.0", "lean-4.9.0", "lean-4.10.0")]
        pair = manifest_for("amd64", "arm64")
        registry = {release_tag(stale): (pair, "new"), "test/beam:lean-4.9.0": (pair, "old"),
                    release_tag(live): (pair, "current"), "test/beam:lean-4.10.0": (pair, "current")}
        self.assertEqual(self.plan([new, stale, live], registry), [new, stale])

    def test_registry_errors_abort_the_plan(self):
        with patch("pending.manifest", side_effect=RuntimeError("registry unavailable")):
            with self.assertRaisesRegex(RuntimeError, "registry unavailable"):
                pending.needs_release(spec("lean-4.8.0"))

    def test_an_incomplete_immutable_release_is_an_error(self):
        row = spec("lean-4.10.0")
        with self.assertRaisesRegex(RuntimeError, "Unexpected immutable release platforms"):
            self.plan([row], {release_tag(row): (manifest_for("arm64"), "single")})

    def test_scheduled_cutover_uses_the_newest_stable_mathlib_version(self):
        newest = spec("lean-4.10.0")
        engine = spec("library", family="engine")
        nightly = spec("nightly-2026-01-01", flavor="core")
        rc = spec("lean-4.11.0-rc1")
        rows = [spec("lean-4.9.0"), engine, newest, nightly, rc]
        alias = "test/beam:lean-4.10.0"
        for registry in ({}, {alias: (manifest_for("amd64"), "legacy")}):
            with self.subTest(registry=registry):
                self.assertEqual(self.plan(rows, registry, scheduled=True), [newest])
        self.assertEqual(self.plan(rows, {alias: (manifest_for("arm64", "amd64"), "pair")}, scheduled=True), rows)
        self.assertEqual(self.plan([engine, nightly, rc], {}, scheduled=True), [engine, nightly, rc])
        self.assertEqual(self.plan([], {}, scheduled=True), [])

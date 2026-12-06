"""Qualify the generated pull instructions and the Docker Hub update protocol offline."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import overview


def plan(*tags):
    return {"include": [{"spec": {"family": family, "name": tag}} for family, tag in tags]}


def image(*arches):
    return {"manifests": [{"platform": {"os": "linux", "architecture": arch},
                           "digest": "image-" + arch} for arch in arches]}


class PullInstructions(unittest.TestCase):
    def test_catalog_lists_only_visible_beam_platforms_and_uses_the_highest_stable_version(self):
        rows = plan(("engine", "private"), ("beam", "lean-4.9.0"), ("beam", "nightly-2026-01-01"),
                    ("beam", "lean-4.36.0-rc1"), ("beam", "lean-4.35.0"), ("beam", "lean-4.34.0"))
        images = {
            "lean-4.9.0": (image("amd64"), "old-index"), "nightly-2026-01-01": (None, None),
            "lean-4.36.0-rc1": (image("arm64"), "candidate-index"),
            "lean-4.35.0": (image("arm64", "amd64"), "stable-index"), "lean-4.34.0": (image(), "empty"),
        }

        def manifest(ref, missing_ok):
            self.assertTrue(missing_ok)
            repo, tag = ref.split(":")
            self.assertEqual(repo, "debganguly/lean-beam")
            return images[tag]

        with patch.object(overview, "manifest", side_effect=manifest):
            text = overview.render(rows)
        self.assertIn("docker pull debganguly/lean-beam:lean-4.35.0\n", text)
        self.assertIn("| `lean-4.35.0` | linux/amd64, linux/arm64 | `stable-index` |", text)
        self.assertIn("| `lean-4.36.0-rc1` | linux/arm64 | `candidate-index` |", text)
        self.assertNotIn("nightly-2026-01-01", text)
        self.assertNotIn("lean-4.34.0", text)

    def test_only_published_nightly_is_used_when_there_is_no_stable_image(self):
        name = "nightly-2026-02-03"
        with patch.object(overview, "manifest", return_value=(image("arm64"), "nightly-index")):
            self.assertIn("docker pull debganguly/lean-beam:" + name + "\n", overview.render(plan(("beam", name))))

    def test_no_public_release_is_an_error(self):
        with patch.object(overview, "manifest", return_value=(None, None)), self.assertRaisesRegex(ValueError, "No published"):
            overview.render(plan(("beam", "lean-4.35.0")))

    def test_invalid_versions_are_rejected_before_a_registry_query(self):
        with patch.object(overview, "manifest") as registry:
            for name in ["other", "lean-4..35", "lean-4.35.0."]:
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Invalid Beam pull tag"):
                    overview.render(plan(("beam", name)))
            registry.assert_not_called()


class HubPublication(unittest.TestCase):
    def setUp(self):
        self.temp = self.enterContext(TemporaryDirectory())
        self.matrix = Path(self.temp) / "matrix.json"
        self.matrix.write_text(json.dumps(plan(("beam", "lean-4.35.0"))))
        image_info = (image("amd64"), "qualified-index")
        with patch.object(overview, "manifest", return_value=image_info):
            self.expected = overview.render(json.loads(self.matrix.read_text()))
        self.enterContext(patch("release.manifest", return_value=image_info))
        self.enterContext(patch.dict(os.environ, HUB_TOKEN="fixture-login"))
        self.state = {"is_private": False, "full_description": "previous"}
        self.persist = True
        self.calls = []
        self.enterContext(patch("urllib.request.urlopen", side_effect=self.transport))

    def transport(self, request, timeout):
        self.assertEqual(timeout, 30)
        method = request.get_method()
        self.calls.append(method)
        payload = json.loads(request.data) if request.data else None
        if method == "POST":
            self.assertEqual(request.full_url, "https://hub.docker.com/v2/auth/token")
            self.assertEqual(payload, {"identifier": "debganguly", "secret": "fixture-login"})
            return io.BytesIO(b'{"access_token":"fixture-session"}')
        self.assertTrue(request.full_url.endswith("/namespaces/debganguly/repositories/lean-beam"))
        if method == "PATCH":
            self.assertEqual(request.get_header("Authorization"), "Bearer fixture-session")
            self.assertEqual(payload, {"full_description": self.expected})
            if self.persist:
                self.state.update(payload)
            return io.BytesIO(b"")
        self.assertEqual(method, "GET")
        self.assertIsNone(request.get_header("Authorization"))
        return io.BytesIO(json.dumps(self.state).encode())

    def invoke(self, *options):
        stdout = io.StringIO()
        with patch.object(sys, "argv", ["overview", str(self.matrix), *options]), redirect_stdout(stdout):
            runpy.run_path(str(ROOT / "scripts/overview.py"), run_name="__main__")
        return stdout.getvalue()

    def test_preview_renders_without_logging_into_hub(self):
        self.assertEqual(self.invoke().strip(), self.expected.strip())
        self.assertEqual(self.calls, [])

    def test_update_then_repeat_only_writes_the_first_time(self):
        self.invoke("--update")
        self.assertEqual(self.calls, ["GET", "POST", "PATCH", "GET"])
        self.calls.clear()
        self.invoke("--update")
        self.assertEqual(self.calls, ["GET", "GET"])

    def test_private_repository_is_never_published_to(self):
        self.state["is_private"] = True
        with self.assertRaisesRegex(RuntimeError, "Expected public"):
            self.invoke("--update")
        self.assertEqual(self.calls, ["GET"])

    def test_a_lost_update_is_reported(self):
        self.persist = False
        with self.assertRaisesRegex(RuntimeError, "verification failed"):
            self.invoke("--update")
        self.assertEqual(self.calls, ["GET", "POST", "PATCH", "GET"])

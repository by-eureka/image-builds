"""Check Beam's qualification decision using the upstream GitHub response formats."""
import base64
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch
import zipfile

from beam import upstream

BASE = upstream.UPSTREAM
HEAD = "b" * 40
MATHLIB = "a" * 40
NIGHTLY = "leanprover/lean4-nightly:nightly-2026-01-01"
RUNS = BASE + f"/actions/workflows/ci.yml/runs?branch=development&head_sha={HEAD}&event=push&per_page=100"
PAST = BASE + "/actions/workflows/ci.yml/runs?branch=development&event=push&status=success&per_page=20"
JOBS = BASE + "/actions/runs/11/jobs?per_page=100"
NIGHTLIES = BASE + f"/actions/workflows/nightly.yml/runs?branch=development&head_sha={HEAD}&status=success&per_page=100"
ARTIFACTS = BASE + "/actions/runs/12/artifacts"
ZIP = BASE + "/actions/artifacts/13/zip"
MATH = "repos/leanprover-community/mathlib4"


def sdk(version):
    return {"tag_name": version, "assets": [
        {"name": "lean-" + version + suffix, "digest": "sha256:" + digit * 64,
         "browser_download_url": "https://example.test/" + version + suffix}
        for suffix, digit in (("-linux.tar.zst", "1"), ("-linux_aarch64.tar.zst", "2"))]}


class UpstreamQualifications(unittest.TestCase):
    def setUp(self):
        self.routes = {
            BASE: {"default_branch": "development"},
            BASE + "/commits/development": {"sha": HEAD},
            RUNS: {"workflow_runs": [{"head_sha": HEAD, "conclusion": "failure"},
                                     {"head_sha": HEAD, "id": 11, "conclusion": "success"}]},
            JOBS: {"total_count": 0, "jobs": []},
            NIGHTLIES: {"workflow_runs": [{"event": "pull_request", "head_sha": HEAD},
                                         {"event": "schedule", "head_sha": HEAD, "id": 12,
                                          "html_url": "https://example.test/nightly/12"}]},
        }
        self.add_version("v4.35.0")
        self.nightly_report(NIGHTLY)
        stub = patch("subprocess.check_output", side_effect=self.read_github)
        stub.start()
        self.addCleanup(stub.stop)

    def read_github(self, args, **kwargs):
        self.assertEqual(args[:2], ["gh", "api"])
        payload = self.routes[args[2]]
        return payload if isinstance(payload, bytes) else json.dumps(payload).encode()

    def add_version(self, version):
        jobs = self.routes[JOBS]
        jobs["jobs"].append({"name": f"beam-toolchain-compat (ubuntu-latest, leanprover/lean4:{version})",
                             "conclusion": "success", "html_url": "https://example.test/ci/" + version})
        jobs["total_count"] = len(jobs["jobs"])
        self.routes["repos/leanprover/lean4/releases/tags/" + version] = sdk(version)
        self.routes[MATH + "/git/matching-refs/tags/" + version] = [{"ref": "refs/tags/" + version + "-rc1"}]

    def nightly_report(self, toolchain):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w") as archive:
            archive.writestr("selection/toolchain.txt", toolchain + "\n")
        data = stream.getvalue()
        self.routes[ARTIFACTS] = {"artifacts": [
            {"name": "nightly-native-qualification", "expired": True, "id": 10},
            {"name": "nightly-native-qualification", "expired": False, "id": 13,
             "digest": "sha256:" + hashlib.sha256(data).hexdigest()}]}
        self.routes[ZIP] = data
        version = NIGHTLY.split(":")[1]
        self.routes["repos/leanprover/lean4-nightly/releases/tags/" + version] = sdk(version)

    def test_release_matrix_cli_carries_the_matching_stable_and_verified_nightly_inputs(self):
        self.add_version("v4.36.0-rc2")
        version = "v4.35.0"
        self.routes[MATH + "/git/matching-refs/tags/" + version].append({"ref": "refs/tags/" + version})
        self.routes[MATH + "/commits/" + version] = {"sha": MATHLIB}
        self.routes[MATH + "/contents/lean-toolchain?ref=" + MATHLIB] = {
            "content": base64.b64encode(b"leanprover/lean4:v4.35.0\n").decode()}
        jobs = self.routes[JOBS]
        jobs["jobs"].extend([{"name": "beam-toolchain-compat (macos-15, leanprover/lean4:v4.99.0)", "conclusion": "success"},
                             {"name": "beam-toolchain-compat (ubuntu-latest, leanprover/lean4:v4.98.0)", "conclusion": "failure"}])
        jobs["total_count"] = len(jobs["jobs"])
        with redirect_stdout(io.StringIO()) as output:
            runpy.run_path(str(Path(upstream.__file__)), run_name="__main__")
        rows = json.loads(output.getvalue())
        self.assertEqual([r["toolchain"] for r in rows], sorted([NIGHTLY, "leanprover/lean4:v4.35.0", "leanprover/lean4:v4.36.0-rc2"]))
        records = {r["toolchain"]: r for r in rows}
        self.assertEqual(records["leanprover/lean4:v4.35.0"]["mathlib"], MATHLIB)
        self.assertEqual(records["leanprover/lean4:v4.35.0"]["ci"], "https://example.test/ci/v4.35.0")
        self.assertIsNone(records["leanprover/lean4:v4.36.0-rc2"]["mathlib"])
        self.assertEqual(records[NIGHTLY]["ci"], "https://example.test/nightly/12")
        for r in rows:
            self.assertEqual(r["beam"], HEAD)
            self.assertEqual({k: v["sha"] for k, v in r["sdks"].items()}, {"amd64": "1" * 64, "arm64": "2" * 64})

    def test_mathlib_with_the_wrong_compiler_and_an_expired_nightly_are_omitted(self):
        version = "v4.35.0"
        self.routes[MATH + "/git/matching-refs/tags/" + version] = [{"ref": "refs/tags/" + version}]
        self.routes[MATH + "/commits/" + version] = {"sha": MATHLIB}
        self.routes[MATH + "/contents/lean-toolchain?ref=" + MATHLIB] = {
            "content": base64.b64encode(b"leanprover/lean4:v4.34.0").decode()}
        self.routes[ARTIFACTS]["artifacts"][-1]["expired"] = True
        stable, = upstream.matrix()
        self.assertEqual(stable["toolchain"], "leanprover/lean4:v4.35.0")
        self.assertIsNone(stable["mathlib"])
        self.routes[NIGHTLIES]["workflow_runs"][-1]["head_sha"] = "old"
        self.assertEqual(upstream.matrix(), [stable])

    def test_changed_or_unrecognized_nightly_report_stops_qualification(self):
        self.routes[ZIP] += b"changed"
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            upstream.matrix()
        self.nightly_report("leanprover/lean4:v4.36.0")
        with self.assertRaisesRegex(ValueError, "Invalid nightly selection"):
            upstream.matrix()

    def test_incomplete_or_unsuccessful_toolchain_matrix_stops_release(self):
        self.routes[JOBS]["total_count"] += 1
        with self.assertRaisesRegex(RuntimeError, "matrix exceeds one page"):
            upstream.matrix()
        self.routes[JOBS] = {"jobs": [], "total_count": 0}
        with self.assertRaisesRegex(RuntimeError, "No successful Linux"):
            upstream.matrix()
        self.routes[RUNS]["workflow_runs"] = []
        self.routes[PAST] = {"workflow_runs": [{"head_sha": "orphan"}]}
        self.routes[BASE + f"/compare/orphan...{HEAD}"] = {"status": "diverged"}
        with self.assertRaisesRegex(RuntimeError, "Upstream CI has not passed"):
            upstream.matrix()

    def test_one_missing_checksum_prevents_the_compiler_from_being_selected(self):
        release = self.routes["repos/leanprover/lean4/releases/tags/v4.35.0"]
        release["assets"][1]["digest"] = None
        with self.assertRaisesRegex(ValueError, "Missing published checksum"):
            upstream.matrix()

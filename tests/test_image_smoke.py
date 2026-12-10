"""Check the client protocols, verdicts and cleanup used to qualify a native image."""
import io
import json
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import smoke
from beam import smoke as beam


class InputPipe(io.StringIO):
    def close(self):
        self.sent = list(map(json.loads, self.getvalue().splitlines()))
        super().close()


def transcript():
    structured = lambda data: {"structuredContent": data}
    return [{"id": 1, "result": {"protocolVersion": "2025-11-25"}},
            {"method": "notifications/message", "params": {}},
            {"id": 2, "result": structured({"version": "fixture"})},
            {"id": 3, "result": structured({"version": 7})},
            {"id": 4, "result": structured({"goals": ["⊢ True"]})}]


class BeamSmoke(unittest.TestCase):
    def setUp(self):
        self.process = Mock(stdin=InputPipe())
        self.launch = self.enterContext(patch("subprocess.Popen", return_value=self.process))
        self.source = self.enterContext(patch("subprocess.check_output", return_value="import Init\ntheorem «𝛼» : True := by trivial\n"))
        self.remove = self.enterContext(patch("subprocess.run"))
        self.previous = signal.getsignal(signal.SIGALRM)

    def reply(self, rows):
        self.process.stdout = io.StringIO("".join(json.dumps(row) + "\n" for row in rows))

    def tearDown(self):
        self.assertIs(signal.getsignal(signal.SIGALRM), self.previous)
        name = self.launch.call_args.args[0]
        name = name[name.index("--name") + 1]
        self.assertEqual(self.remove.call_args.args[0], ["docker", "rm", "-f", name])
        self.process.wait.assert_called_once_with(timeout=30)

    def test_packaged_client_negotiates_mcp_and_queries_the_synced_utf16_position(self):
        self.reply(transcript())
        with patch.object(sys, "argv", ["smoke.py", "local-image"]):
            runpy.run_path(str(ROOT / "beam/smoke.py"), run_name="__main__")
        argv = self.launch.call_args.args[0]
        self.assertEqual(argv[argv.index("--network") + 1], "none")
        self.assertEqual(argv[-3:], ["--entrypoint", "/opt/lean/bin/lean-beam-mcp", "local-image"])
        init, notify, version, sync, goals = self.process.stdin.sent
        self.assertEqual((init["method"], notify["method"]), ("initialize", "notifications/initialized"))
        self.assertEqual(init["params"]["protocolVersion"], "2025-11-25")
        self.assertEqual([r["params"]["name"] for r in (version, sync, goals)], ["beam_version", "lean_sync", "lean_goals"])
        self.assertTrue(all(r["jsonrpc"] == "2.0" for r in self.process.stdin.sent))
        target = {"workspace": {"root": "/opt/beam-project"}, "path": "Check.lean"}
        self.assertEqual(sync["params"]["arguments"], target)
        prefix = "theorem «𝛼» : True := by "
        self.assertEqual(goals["params"]["arguments"], {**target, "line": 1, "version": 7,
                         "character": len(prefix.encode("utf-16-le")) // 2, "mode": "before"})

    def test_rpc_error_aborts_and_cleans_up(self):
        self.reply([{"id": 1, "error": "initialization refused"}])
        with self.assertRaisesRegex(RuntimeError, "initialization refused"):
            beam.smoke("local-image")

    def test_tool_errors_are_not_successful_replies(self):
        rows = transcript()[:2] + [{"id": 2, "result": {"isError": True, "content": "tool refused"}}]
        self.reply(rows)
        with self.assertRaisesRegex(RuntimeError, "tool refused"):
            beam.smoke("local-image")

    def test_unrelated_notifications_cannot_replace_a_missing_reply(self):
        self.reply(transcript()[:2])
        with self.assertRaisesRegex(RuntimeError, "closed its output"):
            beam.smoke("local-image")

    def test_missing_packaged_declaration_stops_before_goals(self):
        self.reply(transcript())
        self.source.return_value = "import Init\n"
        with self.assertRaisesRegex(ValueError, "Packaged proof is missing"):
            beam.smoke("local-image")

    def test_closed_input_pipe_does_not_hide_the_protocol_error_or_skip_cleanup(self):
        self.reply([{"id": 1, "error": "initialization refused"}])
        self.process.stdin.close = Mock(side_effect=BrokenPipeError)
        with self.assertRaisesRegex(RuntimeError, "initialization refused"):
            beam.smoke("local-image")

    def test_empty_proof_goal_is_a_failed_smoke_check(self):
        rows = transcript()
        rows[-1]["result"]["structuredContent"]["goals"] = []
        self.reply(rows)
        with self.assertRaisesRegex(RuntimeError, "no proof goal"):
            beam.smoke("local-image")

    def test_expired_probe_removes_its_container_and_restores_the_signal_handler(self):
        self.reply([])
        def expired(seconds):
            if seconds:
                signal.raise_signal(signal.SIGALRM)
        with patch("signal.alarm", side_effect=expired), self.assertRaisesRegex(TimeoutError, "local-image"):
            beam.smoke("local-image")


class MountedProof(unittest.TestCase):
    def exercise(self, invalid_result, *, valid_code=0):
        sources = []
        def evaluate(args, **kwargs):
            self.assertEqual(args[args.index("--network") + 1], "none")
            self.assertEqual(args[args.index("--pull") + 1], "never")
            mount = args[args.index("--mount") + 1]
            self.assertTrue(mount.endswith(",target=/opt/beam-project/Mounted.lean,readonly"))
            source = Path(mount.split("source=", 1)[1].split(",", 1)[0]).read_text()
            sources.append(source)
            self.assertEqual(args[-4:], ["lake", "env", "lean", "Mounted.lean"])
            return subprocess.CompletedProcess(args, valid_code, "", "") if len(sources) == 1 else invalid_result
        with patch.object(smoke, "beam_smoke") as mcp, patch("subprocess.run", side_effect=evaluate):
            smoke.verify("fixture", "beam")
        mcp.assert_called_once_with("fixture")
        self.assertEqual(sources, ["example : 1 + 1 = 2 := by decide\n", "example : 1 + 1 = 3 := by decide\n"])

    def test_local_proof_and_reported_lean_rejection_both_pass(self):
        self.exercise(subprocess.CompletedProcess([], 1, "Mounted.lean:1:27: error: tactic failed", ""))

    def test_infrastructure_or_unsound_verdicts_fail_qualification(self):
        for code, stderr in [(125, "error: failed to mount volume"), (1, ""), (0, "")]:
            with self.subTest(code=code), self.assertRaisesRegex(RuntimeError, "Mounted proof"):
                self.exercise(subprocess.CompletedProcess([], code, "", stderr))
        with self.assertRaisesRegex(RuntimeError, "Mounted proof"):
            self.exercise(None, valid_code=1)


class EngineSmoke(unittest.TestCase):
    def exercise(self, name, *, rejected_case=None):
        failed = ["eureka_smoke_add"]
        expected = {"valid": (True, []), "invalid": (False, failed), "incomplete": (True, failed),
                    "explicit": (True, []), "verified": (True, []), "placeholder": (False, failed), "changed": (False, failed)}
        if name == "aeneas":
            for mode in ["cached", "explicit"]:
                expected.update({
                    f"{mode}-library-check": (True, []),
                    f"{mode}-library-proof": (True, []),
                    f"{mode}-library-placeholder": (False, ["eureka_byte_wrap"]),
                })

        def worker(command, **kwargs):
            if "--entrypoint" in command:
                self.assertEqual(command[-4:], ["--entrypoint", "cat", "fixture", "/project/.engine-imports"])
                return "import Init\n"
            self.assertEqual(command[command.index("--network") + 1], "none")
            self.assertEqual(command[command.index("--pull") + 1], "never")
            invalid, deadline, *cases, erase, cached_mutual, explicit_mutual, lift = map(
                json.loads, kwargs["input"].splitlines())
            self.assertEqual(invalid, {"id": "fractional", "tool": "check",
                                       "args": {**cases[0]["args"], "verbosity": 1.5}})
            self.assertEqual(deadline, {"id": "strict-timeout", "tool": "check", "args": {
                "content": "import Init.System.IO\n#eval IO.sleep 2000\n",
                "ignore_imports": False, "timeout_seconds": 0.25,
            }})
            self.assertEqual([r["id"] for r in cases], list(expected))
            self.assertEqual([r["tool"] for r in cases[:7]], ["check"] * 4 + ["verify_proof"] * 3)
            self.assertTrue(all(r["args"]["content"].startswith("import Init\n") for r in cases[:7] if r["id"] != "explicit"))
            self.assertIn("= 3", cases[1]["args"]["content"])
            payloads = {r["id"]: r["args"] for r in cases}
            self.assertIs(payloads["explicit"]["ignore_imports"], False)
            self.assertTrue(payloads["explicit"]["content"].startswith("import Lean.Environment\n"))
            self.assertIn("(e : Lean.Environment)", payloads["explicit"]["content"])
            self.assertEqual(payloads["incomplete"]["content"], payloads["verified"]["formal_statement"])
            self.assertEqual(payloads["placeholder"]["content"], payloads["placeholder"]["formal_statement"])
            self.assertNotEqual(payloads["changed"]["formal_statement"], payloads["changed"]["content"])
            if name == "aeneas":
                published = (ROOT / "engine/docs/examples/aeneas.lean").read_text().rstrip("\n")
                self.assertEqual([r["tool"] for r in cases[7:]], ["check", "verify_proof", "verify_proof"] * 2)
                for mode, ignore_imports in [("cached", True), ("explicit", False)]:
                    check = payloads[f"{mode}-library-check"]
                    verified = payloads[f"{mode}-library-proof"]
                    placeholder = payloads[f"{mode}-library-placeholder"]
                    self.assertEqual(check, {"content": published, "ignore_imports": ignore_imports})
                    self.assertEqual(verified, {**check, "formal_statement": published.partition(":= by")[0] + ":= by sorry"})
                    self.assertEqual(placeholder, {**verified, "content": verified["formal_statement"]})
            self.assertEqual((erase["id"], erase["tool"]), ("erase", "have2sorry"))
            self.assertEqual((lift["id"], lift["tool"]), ("lift", "have2lemma"))
            self.assertTrue(lift["args"]["reconstruct_callsite"])
            self.assertIn("have h : (have P := True; P) := trivial", erase["args"]["content"])
            self.assertIn("have localCount := (2 : Nat)", lift["args"]["content"])
            self.assertEqual(cached_mutual, {"id": "cached-mutual", "tool": "have2sorry",
                                             "args": {**explicit_mutual["args"], "ignore_imports": True}})
            self.assertEqual((explicit_mutual["id"], explicit_mutual["tool"]), ("explicit-mutual", "have2sorry"))
            self.assertIs(explicit_mutual["args"]["ignore_imports"], False)
            self.assertEqual(explicit_mutual["args"]["delab_options"], {"pp.notation": False})
            mutual_source = explicit_mutual["args"]["content"]
            self.assertIn("mutual\n  theorem eureka_smoke_nat", mutual_source)
            self.assertIn("    have value := n\n", mutual_source)
            self.assertIn("    have value := b\n", mutual_source)
            erased_mutual = mutual_source.replace("have value := n", "have value : Nat := sorry").replace(
                "have value := b", "have value : Bool := sorry") + "\n"
            mutual_replies = [{"id": key, "result": {"content": erased_mutual,
                               "lean_messages": {"errors": []}, "tool_messages": {"errors": []}}}
                              for key in ("cached-mutual", "explicit-mutual")]
            self.assertEqual(kwargs["timeout"], 480)
            return "\n".join(json.dumps(r) for r in [{"event": "ready", "environment": name or "core"},
                        {"id": "fractional", "result": {"user_error": "invalid args: verbosity: Nat expected"}},
                        {"id": "strict-timeout", "result": {
                            "error": "lean worker timeout after 0.25s", "error_type": "LeanTimeout",
                        }},
                        *[{"id": key, "result": {"okay": not okay if key == rejected_case else okay, "failed_declarations": failures,
                                                 "content": payloads[key]["content"] + "\n"}}
                          for key, (okay, failures) in expected.items()],
                        {"id": "erase", "result": {"content": erase["args"]["content"].replace(":= trivial", ":= sorry") + "\n",
                                                  "lean_messages": {"errors": []}, "tool_messages": {"errors": []}}},
                        *mutual_replies,
                        {"id": "lift", "result": {"content": lift["args"]["content"] + "\n", "lemma_names": [],
                                                 "lean_messages": {"errors": []}, "tool_messages": {"errors": [],
                                                     "warnings": ["kept a data-valued goal in place: Nat"]}}}])
        with patch("subprocess.check_output", side_effect=worker), patch.object(sys, "argv", ["smoke", "engine", "fixture"]):
            if name is None:
                runpy.run_path(str(ROOT / "scripts/smoke.py"), run_name="__main__")
            else:
                smoke.verify("fixture", "engine", name)

    def test_installed_cli_checks_proof_outcomes_with_the_bundled_imports(self):
        self.exercise(None)

    def test_specialist_qualification_replays_the_pinned_proof_in_both_import_modes(self):
        self.exercise("aeneas")

    def test_specialist_qualification_fails_if_the_explicit_imports_accept_a_placeholder(self):
        with self.assertRaisesRegex(ValueError, "explicit-library-placeholder"):
            self.exercise("aeneas", rejected_case="explicit-library-placeholder")

    def test_specialist_examples_match_the_non_mathlib_catalog(self):
        catalog = json.loads((ROOT / "engine/environments.json").read_text())
        specialists = {row["name"]: row["imports"] for row in catalog["environments"] if row["repo_url"]}
        self.assertEqual(smoke.SPECIALIST_ENVIRONMENTS, specialists.keys())
        for name, imports in specialists.items():
            with self.subTest(name=name):
                cases = smoke.specialist_cases(name)
                self.assertEqual(len(cases), 6)
                self.assertTrue(cases[0][2]["content"].startswith(imports + "\n"))

    def test_specialist_example_must_have_a_named_tactic_proof(self):
        for source in ["theorem x : True := trivial", "example : True := by trivial"]:
            with self.subTest(source=source), patch.object(Path, "read_text", return_value=source):
                with self.assertRaisesRegex(ValueError, "expected a named theorem with a tactic proof"):
                    smoke.specialist_cases("aeneas")

    def test_large_environment_uses_its_own_timeout_and_expected_name(self):
        with patch("subprocess.check_output", return_value="import Foo"), patch.object(smoke, "verify_engine") as provider:
            smoke.verify("fixture", "engine", "tauceti")
        args, kwargs = provider.call_args
        self.assertEqual(args[1:], ("import Foo", "tauceti"))
        self.assertEqual(kwargs["timeout"], 1200)

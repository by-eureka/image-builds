import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from smoke import verify_engine


class WorkerProtocol(unittest.TestCase):
    def test_release_gate_rejects_incomplete_or_incorrect_verdicts(self):
        ready = {"event": "ready", "environment": "core"}
        failed = ["eureka_smoke_add"]
        def reply(key, okay, declarations):
            return {"id": key, "result": {"okay": okay, "failed_declarations": declarations}}

        explicit = reply("explicit", True, [])
        explicit["result"]["content"] = "import Lean.Environment\ntheorem eureka_smoke_env (e : Lean.Environment) : e = e := rfl\n"
        replies = [reply("valid", True, []), reply("invalid", False, failed), reply("incomplete", True, failed), explicit,
                   reply("verified", True, []), reply("placeholder", False, failed), reply("changed", False, failed)]
        source = "import Init\ntheorem eureka_smoke_add : 1 + 1 = 2 := by decide\n"
        replies[0]["result"]["content"] = source
        different = reply("valid", True, [])
        different["result"]["content"] = source.replace("import Init", "import Lean")
        rejected = {"id": "fractional", "result": {"user_error": "invalid args: verbosity: Nat expected"}}
        expired = {"id": "strict-timeout", "result": {
            "error": "lean worker timeout after 0.25s", "error_type": "LeanTimeout",
        }}
        erased_mutual = ("import Init\nmutual\n"
                         "  theorem eureka_smoke_nat (n : Nat) : n = n := by\n"
                         "    have value : Nat := sorry\n    rfl\n"
                         "  theorem eureka_smoke_bool (b : Bool) : b = b := by\n"
                         "    have value : Bool := sorry\n    rfl\nend\n")
        transforms = [
            {"id": "erase", "result": {"content": "import Init\ntheorem eureka_smoke_local_type : True := by\n"
                                                  "  have h : (have P := True; P) := sorry\n  exact h\n",
                                      "lean_messages": {"errors": []}, "tool_messages": {"errors": []}}},
            *({"id": key, "result": {"content": erased_mutual, "lean_messages": {"errors": []},
                                     "tool_messages": {"errors": []}}}
              for key in ("cached-mutual", "explicit-mutual")),
            {"id": "lift", "result": {"content": "import Init\ntheorem eureka_smoke_local_value : True := by\n"
                                                 "  have localCount := (2 : Nat)\n  trivial\n",
                                     "lemma_names": [], "lean_messages": {"errors": []},
                                     "tool_messages": {"errors": [], "warnings": ["kept a data-valued goal"]}}},
        ]
        for expected_error, messages in [
            ("argument validation", [ready, reply("fractional", True, []), *replies]),
            ("argument validation", [ready, dict(rejected, id="other"), *replies]),
            ("different source or import header", [ready, rejected, different, *replies[1:]]),
            ("different source or import header", [ready, rejected, reply("valid", True, []), *replies[1:]]),
            ("different source or import header", [ready, rejected, *replies[:3], reply("explicit", True, []), *replies[4:]]),
            ("greeting", [dict(ready, environment="other"), rejected, *replies]),
            ("Expected 13 Engine responses, received 12", [ready, rejected, *replies[:-1]]),
            ("result for changed", [ready, rejected, *replies[:-1], reply("changed", True, failed)]),
            ("result for valid", [ready, rejected, replies[1], replies[0], *replies[2:]]),
            ("result for invalid", [ready, rejected, replies[0], {"id": "invalid", "result": {"okay": False}}, *replies[2:]]),
            ("result for incomplete", [ready, rejected, *replies[:2], reply("incomplete", True, []), *replies[3:]]),
            ("result for changed", [ready, rejected, *replies[:-1], reply("changed", False, ["other"])]),
        ]:
            with self.subTest(reason=expected_error):
                output = "\n".join(map(json.dumps, [*messages[:2], expired, *messages[2:], *transforms]))
                with patch("smoke.subprocess.check_output", return_value=output), self.assertRaisesRegex(ValueError, expected_error):
                    verify_engine(["test-worker"], "import Init", "core", 30)

        for bad_reply in (reply("strict-timeout", True, []), dict(expired, id="other")):
            with self.subTest(bad_reply=bad_reply):
                output = "\n".join(map(json.dumps, [ready, rejected, bad_reply, *replies, *transforms]))
                with patch("smoke.subprocess.check_output", return_value=output):
                    with self.assertRaisesRegex(ValueError, "strict-import timeout"):
                        verify_engine(["test-worker"], "import Init", "core", 30)

        wrong_mutual = {"content": erased_mutual.replace("have value : Bool", "have value : Nat")}
        for key, replacement, expected_error in [
            ("erase", {"content": source}, "transformation for erase"),
            ("erase", {"lean_messages": {"errors": ["type mismatch"]}}, "transformation for erase"),
            ("cached-mutual", wrong_mutual, "transformation for cached-mutual"),
            ("explicit-mutual", wrong_mutual, "transformation for explicit-mutual"),
            ("lift", {"lemma_names": ["eureka_smoke_local_value.localCount"]}, "transformation for lift"),
            ("lift", {"tool_messages": {"errors": ["failed"]}}, "transformation for lift"),
            ("lift", {"tool_messages": {"errors": [], "warnings": []}}, "skipped data-valued"),
        ]:
            with self.subTest(key=key, replacement=replacement):
                responses = [{**row, "result": {**row["result"], **replacement}} if row["id"] == key else row
                             for row in transforms]
                output = "\n".join(map(json.dumps, [ready, rejected, expired, *replies, *responses]))
                with patch("smoke.subprocess.check_output", return_value=output), self.assertRaisesRegex(ValueError, expected_error):
                    verify_engine(["test-worker"], "import Init", "core", 30)

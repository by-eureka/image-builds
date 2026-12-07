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

        replies = [reply("valid", True, []), reply("invalid", False, failed), reply("incomplete", True, failed),
                   reply("verified", True, []), reply("placeholder", False, failed), reply("changed", False, failed)]
        source = "import Init\ntheorem eureka_smoke_add : 1 + 1 = 2 := by decide\n"
        replies[0]["result"]["content"] = source
        different = reply("valid", True, [])
        different["result"]["content"] = source.replace("import Init", "import Lean")
        rejected = {"id": "fractional", "result": {"user_error": "invalid args: verbosity: Nat expected"}}
        for expected_error, messages in [
            ("argument validation", [ready, reply("fractional", True, []), *replies]),
            ("argument validation", [ready, dict(rejected, id="other"), *replies]),
            ("different source or import header", [ready, rejected, different, *replies[1:]]),
            ("different source or import header", [ready, rejected, reply("valid", True, []), *replies[1:]]),
            ("greeting", [dict(ready, environment="other"), rejected, *replies]),
            ("Expected 7", [ready, rejected, *replies[:-1]]),
            ("result for changed", [ready, rejected, *replies[:-1], reply("changed", True, failed)]),
            ("result for valid", [ready, rejected, replies[1], replies[0], *replies[2:]]),
            ("result for invalid", [ready, rejected, replies[0], {"id": "invalid", "result": {"okay": False}}, *replies[2:]]),
            ("result for incomplete", [ready, rejected, *replies[:2], reply("incomplete", True, []), *replies[3:]]),
            ("result for changed", [ready, rejected, *replies[:-1], reply("changed", False, ["other"])]),
        ]:
            with self.subTest(reason=expected_error):
                output = "\n".join(map(json.dumps, messages))
                with patch("smoke.subprocess.check_output", return_value=output), self.assertRaisesRegex(ValueError, expected_error):
                    verify_engine(["test-worker"], "import Init", "core", 30)

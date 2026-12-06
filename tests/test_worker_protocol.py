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
        replies = [{"id": key, "result": {"okay": expected}} for key, expected in
                   (("valid", True), ("invalid", False), ("verified", True), ("placeholder", False), ("changed", False))]
        for expected_error, messages in [
            ("greeting", [dict(ready, environment="other"), *replies]),
            ("Expected 5", [ready, *replies[:-1]]),
            ("result for changed", [ready, *replies[:-1], {"id": "changed", "result": {"okay": True}}]),
            ("result for valid", [ready, replies[1], replies[0], *replies[2:]]),
        ]:
            with self.subTest(reason=expected_error):
                output = "\n".join(map(json.dumps, messages))
                with patch("smoke.subprocess.check_output", return_value=output), self.assertRaisesRegex(ValueError, expected_error):
                    verify_engine(["test-worker"], "import Init", "core", 30)

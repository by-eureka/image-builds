import subprocess
import unittest
from unittest.mock import patch

from beam import upstream


class UpstreamReads(unittest.TestCase):
    def error(self, code):
        return subprocess.CalledProcessError(1, ['gh', 'api'], stderr=f'gh: error (HTTP {code})\n'.encode())

    def test_transient_errors_retry_the_same_read_and_preserve_binary_artifacts(self):
        payload = b'PK\x00\xff'
        with patch('subprocess.check_output', side_effect=[self.error(502), self.error(503), payload]) as read:
            with patch('time.sleep') as sleep:
                self.assertEqual(upstream.gh('test/artifact.zip'), payload)
        self.assertEqual([call.args[0] for call in read.call_args_list], [['gh', 'api', 'test/artifact.zip']] * 3)
        self.assertEqual([call.args for call in sleep.call_args_list], [(1,), (2,)])

    def test_permanent_errors_and_exhausted_retries_fail_the_build(self):
        for code, count in [(404, 1), (403, 1), (504, 3)]:
            with self.subTest(code=code), patch('subprocess.check_output', side_effect=self.error(code)) as read:
                with patch('time.sleep'), self.assertRaises(subprocess.CalledProcessError):
                    upstream.gh('test/release')
                self.assertEqual(read.call_count, count)

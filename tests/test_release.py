import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts'))
from plan import upstream
from release import platforms


class ReleaseTests(unittest.TestCase):
    def test_separate_sdk_checksums(self):
        assets = [{'name':'lean-'+os+'.tar.zst','digest':'sha256:'+key*64,'browser_download_url':os}
                  for os,key in [('linux','0'),('linux_aarch64','1'),('darwin_aarch64','2')]]
        found = upstream.sdk_assets({'assets':assets,'tag_name':'v4'})
        self.assertEqual(found['arm64'], {'url':'linux_aarch64','sha':'1'*64})
        self.assertEqual(found['amd64']['url'],'linux')
        with self.assertRaises(ValueError):
            upstream.sdk_assets({'assets':assets[:1],'tag_name':'v4'})

    def test_pending_head_uses_a_qualified_ancestor(self):
        old, qualified = {'head_sha':'old'}, {'head_sha':'qualified'}
        responses = [{'workflow_runs':[]}, {'workflow_runs':[old,qualified]},
                     {'status':'diverged'}, {'status':'ahead'}]
        with patch.object(upstream,'api',side_effect=responses):
            self.assertEqual(upstream.successful_run('ci.yml','main','head'), qualified)

    def test_manifest_verification(self):
        layer = {'platform':{'os':'linux','architecture':'arm64'},'digest':'a'}
        statement = {'platform':{'os':'unknown','architecture':'unknown'},'annotations':{'vnd.docker.reference.type':'attestation-manifest'}}
        self.assertEqual(platforms({'manifests':[statement,layer]}),{'arm64':'a'})
        with self.assertRaises(ValueError):
            platforms({'manifests':[layer,layer]})
        with self.assertRaises(ValueError):
            platforms({'manifests':[{'platform':{'os':'darwin','architecture':'arm64'}}]})

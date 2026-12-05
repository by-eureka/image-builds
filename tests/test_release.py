import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts'))
from plan import upstream
from release import platforms, promote_verified


NATIVE = {'amd64': 'sha256:' + 'a' * 64, 'arm64': 'sha256:' + 'b' * 64}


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

    def test_promotion_requires_both_architectures(self):
        row = {'repo':'example/beam', 'name':'lean-4.35.0', 'build':'recipe'}
        amd64 = {'manifests':[{'platform':{'os':'linux','architecture':'amd64'},'digest':'amd'}]}
        with patch('release.manifest',side_effect=[(amd64,NATIVE['amd64']),RuntimeError('missing arm64')]), patch('release.command') as write:
            with self.assertRaisesRegex(RuntimeError,'missing arm64'):
                promote_verified(row, NATIVE)
            write.assert_not_called()

    def test_existing_release_is_immutable(self):
        row = {'repo':'example/beam', 'name':'lean-4.35.0', 'build':'recipe'}
        def entry(arch, digest):
            return {'platform':{'os':'linux','architecture':arch}, 'digest':digest}
        amd, arm = entry('amd64','amd'), entry('arm64','arm')
        manifests = [({'manifests':[amd]},NATIVE['amd64']), ({'manifests':[arm]},NATIVE['arm64']),
                     ({'manifests':[amd,entry('arm64','unexpected')]},'old')]
        with patch('release.manifest',side_effect=manifests), patch('release.command') as write:
            with self.assertRaisesRegex(RuntimeError,'Immutable release'):
                promote_verified(row, NATIVE)
            write.assert_not_called()

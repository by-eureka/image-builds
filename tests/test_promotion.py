"""Exercise native retries and multi-platform promotion without writing to a registry."""
from contextlib import ExitStack
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import release


ROW = {'family': 'beam', 'repo': 'example/beam', 'name': 'lean', 'build': 'recipe', 'source': 'revision'}
TAG = release.release_tag(ROW)
ALIAS = 'example/beam:lean'
SBOM = 'https://spdx.dev/Document'
PROVENANCE = 'https://slsa.dev/provenance/v1'


QUALIFIED = {arch: 'sha256:' + (char * 64) for arch, char in [('amd64', 'a'), ('arm64', 'b')]}


def image(arch):
    return {'platform': {'os': 'linux', 'architecture': arch}, 'digest': 'native-' + arch}


def attestation(subject):
    return {
        'platform': {'os': 'unknown', 'architecture': 'unknown'},
        'digest': 'evidence',
        'annotations': {'vnd.docker.reference.type': 'attestation-manifest',
                        'vnd.docker.reference.digest': subject},
    }


class NativeRetry(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.index = {'manifests': [image('arm64'), attestation('native-arm64')]}
        self.evidence = {'layers': [{'annotations': {'in-toto.io/predicate-type': kind}}
                                    for kind in (SBOM, PROVENANCE)]}
        self.qualified = TAG + '-arm64'
        self.pinned = ROW['repo'] + '@index-arm64'
        self.entries = {self.qualified: (self.index, 'index-arm64'), self.pinned: (self.index, 'index-arm64'),
                        ROW['repo'] + '@evidence': (self.evidence, 'evidence')}
        stack.enter_context(patch.dict(os.environ, BUILDER_NAME='temporary-builder', GITHUB_OUTPUT=''))
        stack.enter_context(patch('release.platform.machine', return_value='aarch64'))
        stack.enter_context(patch('release.check_visibility'))
        stack.enter_context(patch('release.manifest', side_effect=lambda ref, missing_ok=False: self.entries[ref]))
        self.commands = stack.enter_context(patch('release.command'))
        self.inspect = stack.enter_context(patch('release.subprocess.check_output', return_value='linux/arm64\n'))
        self.prove = stack.enter_context(patch('release.verify'))

    def test_retry_rechecks_the_exact_saved_image_without_rebuilding_or_retagging(self):
        release.build(ROW, 'arm64', publish=True)
        self.prove.assert_called_once_with(self.pinned, 'beam', 'lean')
        self.assertEqual(self.commands.call_args_list[-1].args, ('docker', 'pull', '--platform', 'linux/arm64', self.pinned))
        self.assertFalse(any('build' in c.args or 'create' in c.args for c in self.commands.call_args_list))

    def test_retry_rejects_missing_evidence_or_evidence_for_a_different_native_image(self):
        for descriptors in ([image('arm64')], [image('arm64'), attestation('different-image')]):
            with self.subTest(descriptors=descriptors):
                self.index['manifests'] = descriptors
                with self.assertRaisesRegex(RuntimeError, 'Missing SBOM or provenance'):
                    release.build(ROW, 'arm64', publish=True)
                self.prove.assert_not_called()
                self.commands.assert_not_called()

    def test_successful_native_retry_passes_its_digest_to_the_matrix(self):
        with tempfile.TemporaryDirectory() as root:
            output = Path(root) / 'output'
            with patch.dict(os.environ, GITHUB_OUTPUT=str(output)):
                release.build(ROW, 'arm64', publish=True)
                self.assertEqual(output.read_text(), 'arm64_digest=index-arm64\n')
                self.prove.side_effect = RuntimeError('rejected')
                with self.assertRaisesRegex(RuntimeError, 'rejected'):
                    release.build(ROW, 'arm64', publish=True)
                self.assertEqual(output.read_text(), 'arm64_digest=index-arm64\n')

    def test_retry_propagates_a_failed_proof_and_does_not_change_a_tag(self):
        self.prove.side_effect = RuntimeError('proof rejected')
        with self.assertRaisesRegex(RuntimeError, 'proof rejected'):
            release.build(ROW, 'arm64', publish=True)
        self.assertFalse(any('create' in c.args for c in self.commands.call_args_list))


    def test_registry_and_local_platform_must_match_the_selected_digest(self):
        self.entries[self.pinned] = (self.index, 'different-index')
        with self.assertRaisesRegex(RuntimeError, 'Wrong digest or platform'):
            release.build(ROW, 'arm64', publish=True)
        self.entries[self.pinned] = (self.index, 'index-arm64')
        self.inspect.return_value = 'linux/amd64'
        with self.assertRaisesRegex(RuntimeError, 'Expected native arm64'):
            release.build(ROW, 'arm64', publish=True)
        self.prove.assert_not_called()

    def test_retry_detects_a_native_tag_that_moved_during_the_proof(self):
        def change_tag(*args):
            self.entries[self.qualified] = (self.index, 'another-index')
        self.prove.side_effect = change_tag
        with self.assertRaisesRegex(RuntimeError, 'Staged digest changed'):
            release.build(ROW, 'arm64', publish=True)
        self.assertFalse(any('create' in c.args for c in self.commands.call_args_list))

    def test_runner_architecture_is_checked_before_registry_work(self):
        with self.assertRaisesRegex(RuntimeError, 'Requires a native amd64'):
            release.build(ROW, 'amd64', publish=True)
        self.commands.assert_not_called()
        self.prove.assert_not_called()


class Promotion(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        root = stack.enter_context(tempfile.TemporaryDirectory())
        self.summary = Path(root) / 'summary'
        stack.enter_context(patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(self.summary)))
        self.entries = {ROW['repo'] + '@' + QUALIFIED[arch]: ({'manifests': [image(arch)]}, QUALIFIED[arch])
                        for arch in release.ARCHES}
        self.pair = ({'manifests': [image('amd64'), image('arm64')]}, 'index-pair')
        self.writes = []

        def manifest(ref, missing_ok=False):
            return self.entries.get(ref, (None, None)) if missing_ok else self.entries[ref]

        def create(*args):
            command, tag, sources = args[:5], args[5], list(args[6:])
            self.assertEqual(command, ('docker', 'buildx', 'imagetools', 'create', '-t'))
            self.writes.append((tag, sources))
            self.entries[tag] = self.pair

        stack.enter_context(patch('release.manifest', side_effect=manifest))
        stack.enter_context(patch('release.command', side_effect=create))

    def test_platform_mismatch_stops_before_creating_the_release_index(self):
        self.entries[ROW['repo'] + '@' + QUALIFIED['amd64']] = ({'manifests': [image('arm64')]}, QUALIFIED['amd64'])
        with self.assertRaisesRegex(ValueError, 'Missing proof-tested amd64'):
            release.promote_verified(ROW, QUALIFIED)
        self.assertEqual(self.writes, [])
        self.assertFalse(self.summary.exists())

    def test_absent_or_invalid_job_outputs_stop_before_any_write(self):
        for bad in ({}, dict(QUALIFIED, arm64=''), dict(QUALIFIED, amd64=TAG)):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'qualified .* digest'):
                release.promote_verified(ROW, bad)
            self.assertEqual(self.writes, [])
            self.assertFalse(self.summary.exists())

    def test_existing_release_cannot_drop_evidence_from_a_qualified_index(self):
        native_index, _ = self.entries[ROW['repo'] + '@' + QUALIFIED['arm64']]
        native_index['manifests'].append(attestation('native-arm64'))
        self.entries[TAG] = self.pair
        with self.assertRaisesRegex(RuntimeError, 'Immutable release'):
            release.promote_verified(ROW, QUALIFIED)
        self.assertEqual(self.writes, [])
        self.assertFalse(self.summary.exists())

    def test_promote_exact_digests_and_retry_without_writes(self):
        release.promote_verified(ROW, QUALIFIED)
        expected_writes = [(TAG, [ROW['repo'] + '@' + QUALIFIED[arch] for arch in release.ARCHES]),
                           (ALIAS, ['example/beam@index-pair'])]
        self.assertEqual(self.writes, expected_writes)
        self.assertIn('example/beam@index-pair', self.summary.read_text())
        release.promote_verified(ROW, QUALIFIED)
        self.assertEqual(self.writes, expected_writes)

    def test_restart_after_the_immutable_index_only_advances_the_alias(self):
        self.entries[TAG] = self.pair
        self.entries[ALIAS] = ({}, 'previous-release')
        release.promote_verified(ROW, QUALIFIED)
        self.assertEqual(self.writes, [(ALIAS, ['example/beam@index-pair'])])

    def test_failed_alias_readback_does_not_record_a_successful_release(self):
        self.entries[TAG] = self.pair
        self.entries[ALIAS] = ({}, 'previous-release')
        with patch('release.command'):
            with self.assertRaisesRegex(RuntimeError, 'Pull tag digest verification failed'):
                release.promote_verified(ROW, QUALIFIED)
        self.assertFalse(self.summary.exists())


class RegistryIO(unittest.TestCase):
    def test_manifest_hashes_exact_wire_bytes_and_only_absence_is_optional(self):
        raw = b'{ "manifests": [] }\n'
        success = subprocess.CompletedProcess([], 0, raw, b'')
        with patch('release.subprocess.run', return_value=success) as inspect:
            index, digest = release.manifest(ALIAS)
        self.assertEqual(index, {'manifests': []})
        self.assertEqual(digest, 'sha256:' + hashlib.sha256(raw).hexdigest())
        self.assertEqual(inspect.call_args.args[0][-2:], ['--raw', ALIAS])
        for message in ('not found', 'manifest unknown', 'permission denied'):
            result = subprocess.CompletedProcess([], 1, b'', message.encode())
            with self.subTest(message=message), patch('release.subprocess.run', return_value=result):
                with self.assertRaisesRegex(RuntimeError, message):
                    release.manifest(ALIAS)
                if message == 'permission denied':
                    with self.assertRaisesRegex(RuntimeError, message):
                        release.manifest(ALIAS, missing_ok=True)
                else:
                    self.assertEqual(release.manifest(ALIAS, missing_ok=True), (None, None))

    def test_publisher_checks_expected_docker_hub_repository_and_visibility(self):
        with patch.dict(os.environ, HUB_TOKEN='unit-test'):
            for family, visibility in [('beam', False), ('engine', True)]:
                row = {'family': family, 'repo': release.REPOSITORIES[family]}
                for actual in [visibility, not visibility]:
                    responses = [io.BytesIO(b'{"access_token":"fixture"}'),
                                 io.BytesIO(json.dumps({'is_private': actual}).encode())]
                    with self.subTest(family=family, actual=actual), patch('urllib.request.urlopen', side_effect=responses) as read:
                        if actual == visibility:
                            release.check_visibility(row)
                        else:
                            with self.assertRaisesRegex(RuntimeError, 'Unexpected Docker Hub visibility'):
                                release.check_visibility(row)
                    token, repository = [call.args[0] for call in read.call_args_list]
                    self.assertEqual(token.full_url, 'https://hub.docker.com/v2/auth/token')
                    self.assertEqual(repository.full_url, 'https://hub.docker.com/v2/namespaces/' + row['repo'].replace('/', '/repositories/'))
                    self.assertEqual(repository.get_header('Authorization'), 'Bearer fixture')


class ReleaseCommands(unittest.TestCase):
    def test_promote_cli_checks_destination_before_using_any_publishing_credential(self):
        script = str(Path(release.__file__))
        with patch.dict(os.environ, SPEC=json.dumps(ROW)), patch.object(sys, 'argv', [script, 'promote']), patch('urllib.request.urlopen') as network:
            with self.assertRaisesRegex(ValueError, 'Unexpected destination'):
                runpy.run_path(script, run_name='__main__')
            network.assert_not_called()

    def test_promote_cli_requires_a_matching_platform_after_visibility_passes(self):
        row = dict(ROW, repo=release.REPOSITORIES['beam'])
        script = str(Path(release.__file__))
        hub = [io.BytesIO(b'{"access_token":"fixture"}'), io.BytesIO(b'{"is_private":false}')]
        index = json.dumps({'manifests': [image('arm64')]}).encode()
        with patch.dict(os.environ, SPEC=json.dumps(row), HUB_TOKEN='unit-test', AMD64_DIGEST='sha256:' + hashlib.sha256(index).hexdigest()), patch.object(sys, 'argv', [script, 'promote']), \
             patch('urllib.request.urlopen', side_effect=hub), patch('subprocess.run', return_value=subprocess.CompletedProcess([], 0, index, b'')) as docker:
            with self.assertRaisesRegex(ValueError, 'Missing proof-tested amd64'):
                runpy.run_path(script, run_name='__main__')
        self.assertEqual(docker.call_count, 1)
        self.assertEqual(docker.call_args.args[0], ['docker', 'buildx', 'imagetools', 'inspect', '--raw', row['repo'] + '@sha256:' + hashlib.sha256(index).hexdigest()])

    def test_verify_cli_builds_and_proves_the_local_engine_on_its_native_platform(self):
        row = dict(ROW, family='engine', args={'TOOLCHAIN': 'test'}, sdks={'arm64': {'url': 'sdk-url', 'sha': 'sdk-sha'}})
        ref = 'local/engine:proof-test'
        script = str(Path(release.__file__))
        with patch.dict(os.environ, SPEC=json.dumps(row)), patch.object(sys, 'argv', [script, 'test', 'arm64']), \
             patch('platform.machine', return_value='aarch64'), patch('subprocess.run') as docker, \
             patch('subprocess.check_output', return_value='linux/arm64'), patch('smoke.verify') as proof:
            runpy.run_path(script, run_name='__main__')
        args = docker.call_args.args[0]
        self.assertEqual(args[:7], ('docker', 'buildx', 'build', '--platform', 'linux/arm64', '-f', 'engine/docker/Dockerfile.env'))
        self.assertEqual(args[-1], 'engine')
        self.assertIn(ref, args)
        self.assertIn('--load', args)
        self.assertNotIn('--output', args)
        self.assertTrue({'SDK_URL=sdk-url', 'SDK_SHA=sdk-sha', 'TOOLCHAIN=test'}.issubset(args))
        proof.assert_called_once_with(ref, 'engine', 'lean')

    def test_fresh_publication_marks_only_the_digest_that_passed_the_native_proof(self):
        digest = 'index-arm64'
        ref = ROW['repo'] + '@' + digest
        qualified = TAG + '-arm64'
        index = {'manifests': [image('arm64'), attestation('native-arm64')]}
        evidence = {'layers': [{'annotations': {'in-toto.io/predicate-type': kind}} for kind in (SBOM, PROVENANCE)]}
        entries = {qualified: (None, None), ref: (index, digest), 'example/beam@evidence': (evidence, 'evidence')}
        row = dict(ROW, args={}, sdks={'arm64': {'url': 'sdk-url', 'sha': 'sdk-sha'}})
        order = []

        def docker(*args):
            if args[1:3] == ('buildx', 'build'):
                self.assertEqual(args[args.index('-f') + 1], 'beam/Dockerfile')
                self.assertIn('--sbom=true', args)
                self.assertIn('--provenance=mode=min', args)
                self.assertIn('push-by-digest=true', args[args.index('--output') + 1])
                Path(args[args.index('--metadata-file') + 1]).write_text(json.dumps({'containerimage.digest': digest}))
                order.append('build')
            elif args[1:3] == ('buildx', 'rm'):
                order.append('remove builder')
            elif args[1] == 'pull':
                self.assertEqual(args[-1], ref)
                order.append('pull')
            else:
                self.assertEqual(args[1:], ('buildx', 'imagetools', 'create', '-t', qualified, ref))
                entries[qualified] = entries[ref]
                order.append('tag')

        def prove(reference, family, name):
            self.assertEqual((reference, family, name), (ref, 'beam', 'lean'))
            order.append('proof')

        with patch.dict(os.environ, BUILDER_NAME='temporary-builder', GITHUB_OUTPUT=''), patch('release.platform.machine', return_value='aarch64'), \
             patch('release.check_visibility'), patch('release.manifest', side_effect=lambda ref, missing_ok=False: entries[ref]), \
             patch('release.command', side_effect=docker), patch('release.subprocess.check_output', return_value='linux/arm64'), \
             patch('release.verify', side_effect=prove):
            release.build(row, 'arm64', publish=True)
        self.assertEqual(order, ['build', 'remove builder', 'pull', 'proof', 'tag'])

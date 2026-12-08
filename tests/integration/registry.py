"""Exercise image promotion and rollback in a disposable loopback OCI registry."""
from contextlib import contextmanager, ExitStack
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from urllib.error import URLError
from urllib.parse import urlencode, urljoin
from urllib.request import Request, urlopen
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import pending
import release


REGISTRY = 'registry@sha256:6c5666b861f3505b116bb9aa9b25175e71210414bd010d92035ff64018f9457e'
CONFIG = 'application/vnd.oci.image.config.v1+json'
IMAGE = 'application/vnd.oci.image.manifest.v1+json'
INDEX = 'application/vnd.oci.image.index.v1+json'


@contextmanager
def local_registry():
    network = 'eureka-registry-' + uuid.uuid4().hex
    with ExitStack() as cleanup:
        subprocess.run(['docker', 'network', 'create', network], check=True, stdout=subprocess.DEVNULL)
        cleanup.callback(subprocess.run, ['docker', 'network', 'rm', network], check=True, stdout=subprocess.DEVNULL)
        container = subprocess.check_output(['docker', 'run', '--rm', '-d', '--network', network, '-p', '127.0.0.1::5000',
                                             '-e', 'REGISTRY_HTTP_RELATIVEURLS=true', REGISTRY], text=True).strip()
        cleanup.callback(subprocess.run, ['docker', 'rm', '-fv', container], check=True, stdout=subprocess.DEVNULL)
        address = subprocess.check_output(['docker', 'port', container, '5000/tcp'], text=True).strip()
        host, port = address.split(':')
        if host != '127.0.0.1' or not port.isdecimal():
            raise RuntimeError(f'Expected a loopback registry, got {address}')
        deadline = time.monotonic() + 20
        while True:
            try:
                with urlopen(f'http://{address}/v2/', timeout=2):
                    break
            except (URLError, ConnectionResetError, TimeoutError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)
        yield address


def descriptor(media_type, data):
    return {'mediaType': media_type, 'size': len(data), 'digest': 'sha256:' + hashlib.sha256(data).hexdigest()}


def put_manifest(api, tag, media_type, document):
    data = json.dumps(document).encode()
    desc = descriptor(media_type, data)
    request = Request(f'{api}/manifests/{tag}', data=data, method='PUT', headers={'Content-Type': media_type})
    with urlopen(request, timeout=10) as response:
        assert response.headers['Docker-Content-Digest'] == desc['digest']
    return desc


def put_blob(api, media_type, content):
    data = json.dumps(content).encode()
    desc = descriptor(media_type, data)
    with urlopen(Request(api + '/blobs/uploads/', data=b'', method='POST'), timeout=10) as reply:
        location = urljoin(api, reply.headers['Location'])
    upload = location + ('&' if '?' in location else '?') + urlencode({'digest': desc['digest']})
    with urlopen(Request(upload, data=data, method='PUT', headers={'Content-Type': 'application/octet-stream'}), timeout=10):
        return desc


def stage_image(api, tag, arch, version):
    # These zero-layer OCI images exercise the real transport without emulation.
    cfg = put_blob(api, CONFIG, {'architecture': arch, 'os': 'linux', 'rootfs': {'type': 'layers', 'diff_ids': []},
                                 'config': {'Labels': {'fixture.version': version}}})
    document = {'schemaVersion': 2, 'mediaType': IMAGE, 'config': cfg, 'layers': []}
    img = put_manifest(api, tag + '-image', IMAGE, document)
    layers = []
    for predicate in ('https://spdx.dev/Document', 'https://slsa.dev/provenance/v1'):
        statement = {'_type': 'https://in-toto.io/Statement/v0.1', 'predicateType': predicate, 'predicate': {},
                     'subject': [{'name': tag, 'digest': {'sha256': img['digest'].split(':')[1]}}]}
        layer = put_blob(api, 'application/vnd.in-toto+json', statement)
        layers.append(dict(layer, annotations={'in-toto.io/predicate-type': predicate}))
    doc = put_manifest(api, tag + '-evidence', IMAGE, dict(document, layers=layers))
    manifests = [dict(img, platform={'os': 'linux', 'architecture': arch}),
                 dict(doc, platform={'os': 'unknown', 'architecture': 'unknown'}, annotations={
                     'vnd.docker.reference.type': 'attestation-manifest',
                     'vnd.docker.reference.digest': img['digest']})]
    index = put_manifest(api, tag, INDEX, {'schemaVersion': 2, 'mediaType': INDEX, 'manifests': manifests})
    return index['digest'], img['digest']


def qualify(address, version):
    row = {'repo': address + '/fixture/beam', 'name': 'lean', 'build': version, 'source': version}
    api = 'http://' + address + '/v2/fixture/beam'
    saved, children = {}, {}
    for arch in release.ARCHES:
        tag = release.release_tag(row).split(':')[-1] + '-' + arch
        saved[arch], children[arch] = stage_image(api, tag, arch, version)
    return row, saved, children


def main():
    with local_registry() as address, tempfile.TemporaryDirectory() as folder:
        summary = Path(folder) / 'summary'
        os.environ['GITHUB_STEP_SUMMARY'] = str(summary)
        previous, previous_saved, previous_children = qualify(address, 'previous')
        alias = previous['repo'] + ':lean'
        release.promote_verified(previous, previous_saved)
        index, previous_digest = release.manifest(alias)
        assert release.platforms(index) == previous_children

        candidate, saved, children = qualify(address, 'candidate')
        assert pending.needs_release(candidate)
        # Another run can replace a staging tag between native qualification and promotion.
        api = 'http://' + address + '/v2/fixture/beam'
        stage_image(api, 'lean-build-candidate-arm64', 'arm64', 'replacement')
        release.promote_verified(candidate, saved)
        index, digest = release.manifest(alias)
        assert release.platforms(index) == children, 'The alias includes an image that did not pass this run'
        for native_digest in children.values():
            release.check_evidence(candidate['repo'], index, native_digest)
        assert not pending.needs_release(candidate)
        assert digest != previous_digest
        release.promote_verified(candidate, saved)
        assert release.manifest(alias)[1] == digest
        # Restore the exact previous release by digest, as in the operator rollback procedure.
        release.command('docker', 'buildx', 'imagetools', 'create', '-t', alias, candidate['repo'] + '@' + previous_digest)
        assert release.manifest(alias)[1] == previous_digest
        assert pending.needs_release(candidate)
        assert release.manifest(release.release_tag(candidate))[1] == digest
        # This also recreates the interruption point between creating the immutable index and updating the alias.
        release.promote_verified(candidate, saved)
        assert release.manifest(alias)[1] == digest
        assert not pending.needs_release(candidate)
        assert digest in summary.read_text() and previous_digest in summary.read_text()
        print('Passed promotion, retry and rollback in a disposable registry')


if __name__ == '__main__':
    main()

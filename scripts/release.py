"""Build and verify a native image, or promote a pair of proof-tested digests."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
from operator import itemgetter
import subprocess
import sys
import tempfile
import urllib.request

from plan import REPOSITORIES
from smoke import verify

ARCHES = ['amd64','arm64']


def command(*args):
    subprocess.run(args, check=True)


def manifest(reference, missing_ok=False):
    result = subprocess.run(['docker','buildx','imagetools','inspect','--raw',reference], capture_output=True)
    if result.returncode:
        msg = result.stderr.decode()
        if missing_ok and ('not found' in msg.lower() or 'manifest unknown' in msg.lower()):
            return None, None
        raise RuntimeError(msg)
    return json.loads(result.stdout), 'sha256:' + hashlib.sha256(result.stdout).hexdigest()


def platforms(index):
    result = {}
    for item in index.get('manifests', []):
        target = item.get('platform', {})
        if target == {'architecture':'unknown','os':'unknown'} and item.get('annotations',{}).get('vnd.docker.reference.type') == 'attestation-manifest':
            continue
        arch = target.get('architecture')
        if target.get('os') != 'linux' or arch not in ARCHES or arch in result:
            raise ValueError(f'Unexpected manifest platform: {target}')
        result[arch] = item['digest']
    return result


def check_evidence(repository, index, subject):
    predicates = set()
    for descriptor in index.get('manifests', []):
        meta = descriptor.get('annotations', {})
        if meta.get('vnd.docker.reference.type') != 'attestation-manifest' or meta.get('vnd.docker.reference.digest') != subject:
            continue
        statement, _ = manifest(repository + '@' + descriptor['digest'])
        for layer in statement.get('layers', []):
            predicates.add(layer.get('annotations', {}).get('in-toto.io/predicate-type', ''))
    if 'https://spdx.dev/Document' not in predicates or not any(t.startswith('https://slsa.dev/provenance/') for t in predicates):
        raise RuntimeError(f'Missing SBOM or provenance for {subject}')


def check_visibility(row):
    repo = row['repo']
    if repo != REPOSITORIES[row['family']]:
        raise ValueError(f'Unexpected destination {repo}')
    payload = json.dumps({'identifier':'debganguly','secret':os.environ['HUB_TOKEN']}).encode()
    base = 'https://hub.docker.com/v2'
    req = urllib.request.Request(base+'/auth/token', data=payload, headers={'Content-Type':'application/json'})
    with urllib.request.urlopen(req, timeout=30) as response:
        bearer = json.load(response)['access_token']
    req = urllib.request.Request(base+'/namespaces/debganguly/repositories/'+repo.split('/')[1],
                                 headers={'Authorization':'Bearer '+bearer})
    with urllib.request.urlopen(req, timeout=30) as response:
        private = json.load(response)['is_private']
    if private is not (row['family'] == 'engine'):
        raise RuntimeError(f'Unexpected Docker Hub visibility for {repo}')


def release_tag(row):
    return f"{row['repo']}:{row['name']}-build-{row['build']}"


def build_image(row, arch, publish):
    family = row['family']
    ref = f'local/{family}:proof-test'
    args = dict(row['args'], SDK_URL=row['sdks'][arch]['url'], SDK_SHA=row['sdks'][arch]['sha'])
    build_args = [part for key, val in args.items() for part in ['--build-arg', key+'='+val]]
    cmd = ['docker','buildx','build','--platform','linux/'+arch,
           '-f','beam/Dockerfile' if family == 'beam' else 'engine/docker/Dockerfile.env']
    with tempfile.TemporaryDirectory() as temp:
        metadata = Path(temp)/'build.json'
        if publish:
            output = f"type=image,name={row['repo']},push-by-digest=true,name-canonical=true,push=true"
            cmd.extend(['--output',output,'--metadata-file',str(metadata),'--provenance=mode=min',
                        '--sbom=true','--cache-to','type=inline',
                        '--cache-from',f"type=registry,ref={row['repo']}:{row['name']}"])
        else:
            cmd.extend(['--tag',ref,'--load','--provenance=false'])
        command(*cmd,*build_args,family)
        if publish:
            return json.loads(metadata.read_text())['containerimage.digest']


def build(row, arch, publish):
    if {'aarch64':'arm64','x86_64':'amd64'}.get(platform.machine()) != arch:
        raise RuntimeError(f'Requires a native {arch} runner')
    family = row['family']
    verified = release_tag(row)+'-'+arch
    digest = None
    if publish:
        check_visibility(row)
        _, digest = manifest(verified, missing_ok=True)
    reused = digest is not None
    if not reused:
        digest = build_image(row, arch, publish)
    ref = f'local/{family}:proof-test'
    if publish:
        ref = row['repo']+'@'+digest
        index, actual_digest = manifest(ref)
        native = platforms(index)
        if actual_digest != digest or set(native) != {arch}:
            raise RuntimeError('Wrong digest or platform in staged image')
        check_evidence(row['repo'], index, native[arch])
        # Release jobs run on a disposable native runner. Drop this job's BuildKit
        # container/cache before pulling the image into the runner's Docker daemon.
        command('docker','buildx','rm',os.environ['BUILDER_NAME'])
        command('docker','pull','--platform','linux/'+arch,ref)
    got = subprocess.check_output(['docker','inspect','--type','image','--format','{{.Os}}/{{.Architecture}}',ref], text=True).strip()
    if got != 'linux/'+arch:
        raise RuntimeError(f'Expected native {arch}, got {got}')
    verify(ref, family, row['name'])
    if publish:
        if not reused:
            command('docker','buildx','imagetools','create','-t',verified,ref)
        if manifest(verified)[1] != digest:
            raise RuntimeError('Staged digest changed after verification')
        if output := os.environ.get('GITHUB_OUTPUT'):
            with open(output, 'a') as stream:
                stream.write(f'{arch}_digest={digest}\n')


def promote_verified(row, qualified):
    tag = release_tag(row)
    sources = []
    expected = []
    for arch in ARCHES:
        digest = qualified.get(arch, '')
        if not re.fullmatch(r'sha256:[0-9a-f]{64}', digest):
            raise ValueError(f'Missing or invalid qualified {arch} digest')
        ref = row['repo']+'@'+digest
        index, actual = manifest(ref)
        if actual != digest or set(platforms(index)) != {arch}:
            raise ValueError(f'Missing proof-tested {arch} image')
        expected.extend(index['manifests'])
        sources.append(ref)
    index, digest = manifest(tag, True)
    if index is None:
        command('docker','buildx','imagetools','create','-t',tag,*sources)
        index, digest = manifest(tag)
    by_digest = itemgetter('digest')
    if sorted(index.get('manifests', []), key=by_digest) != sorted(expected, key=by_digest):
        raise RuntimeError('Immutable release differs from proven native images')
    alias = f"{row['repo']}:{row['name']}"
    if manifest(alias,True)[1] != digest:
        command('docker','buildx','imagetools','create','-t',alias,row['repo']+'@'+digest)
    if manifest(alias)[1] != digest:
        raise RuntimeError('Pull tag digest verification failed')
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as summary:
        summary.write(f"Published `{alias}` • `{row['repo']}@{digest}` • {row['source']}\n")


if __name__ == '__main__':
    row = json.loads(os.environ['SPEC'])
    if sys.argv[1] == 'promote':
        check_visibility(row)
        promote_verified(row, {arch: os.environ.get(arch.upper()+'_DIGEST', '') for arch in ARCHES})
    else:
        build(row, sys.argv[2], sys.argv[1] == 'publish')

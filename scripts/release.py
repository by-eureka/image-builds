"""Build and verify a native image, or promote a pair of proof-tested digests."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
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


def build(row, arch, publish):
    if {'aarch64':'arm64','x86_64':'amd64'}.get(platform.machine()) != arch:
        raise RuntimeError(f'Requires a native {arch} runner')
    dest = release_tag(row)
    verified = dest+'-'+arch
    family = row['family']
    ref = f'local/{family}:proof-test'
    if publish:
        check_visibility(row)
        old, digest = manifest(verified, True)
        if old is not None:
            if set(platforms(old)) != {arch}:
                raise ValueError(f'Unexpected existing platform in {verified}')
            print('Reusing native proof-tested release',verified,digest)
            return
        ref = f"{row['repo']}:candidate-{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}-{row['build']}-{arch}"
    args = dict(row['args'], SDK_URL=row['sdks'][arch]['url'], SDK_SHA=row['sdks'][arch]['sha'])
    build_args = [part for key, val in args.items() for part in ['--build-arg', key+'='+val]]
    cmd = ['docker','buildx','build','--platform','linux/'+arch,'-t',ref,
           '-f','beam/Dockerfile' if family == 'beam' else 'engine/docker/Dockerfile.env']
    if publish:
        cmd.extend(['--push','--provenance=mode=min','--sbom=true','--cache-to','type=inline',
                    '--cache-from',f"type=registry,ref={row['repo']}:{row['name']}"])
    else:
        cmd.extend(['--load','--provenance=false'])
    command(*cmd,*build_args,family)
    if publish:
        index, digest = manifest(ref)
        if set(platforms(index)) != {arch}:
            raise RuntimeError('Wrong platform in staged image')
        ref = row['repo']+'@'+digest
        # Release jobs run on a disposable native runner. Drop this job's BuildKit
        # container/cache before pulling the image into the runner's Docker daemon.
        command('docker','buildx','rm',os.environ['BUILDER_NAME'])
        command('docker','pull','--platform','linux/'+arch,ref)
    got = subprocess.check_output(['docker','inspect','--type','image','--format','{{.Os}}/{{.Architecture}}',ref], text=True).strip()
    if got != 'linux/'+arch:
        raise RuntimeError(f'Expected native {arch}, got {got}')
    verify(ref, family, row['name'])
    if publish:
        command('docker','buildx','imagetools','create','-t',verified,ref)
        if manifest(verified)[1] != digest:
            raise RuntimeError('Staged digest changed after verification')


def promote(row):
    check_visibility(row)
    tag = release_tag(row)
    sources = []
    expected = {}
    for arch in ARCHES:
        index, digest = manifest(tag+'-'+arch)
        native = platforms(index)
        if set(native) != {arch}:
            raise ValueError(f'Missing proof-tested {arch} image')
        expected.update(native)
        sources.append(row['repo']+'@'+digest)
    index, digest = manifest(tag, True)
    if index is None:
        command('docker','buildx','imagetools','create','-t',tag,*sources)
        index, digest = manifest(tag)
    if platforms(index) != expected:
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
        promote(row)
    else:
        build(row, sys.argv[2], sys.argv[1] == 'publish')

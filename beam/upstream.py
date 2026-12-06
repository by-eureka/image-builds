"""Resolve the upstream default branch's successful Linux Beam builds and matching SDK assets."""
import base64
import io
import hashlib
import json
import re
import subprocess
import sys
import time
import zipfile

UPSTREAM = 'repos/leanprover/lean-beam'


def gh(path):
    delays = iter((1, 2))
    while True:
        try:
            return subprocess.check_output(['gh', 'api', path], stderr=subprocess.PIPE)
        except subprocess.CalledProcessError as error:
            sys.stderr.buffer.write(error.stderr)
            delay = next(delays, None)
            if delay is None or not re.search(rb'\bHTTP (?:502|503|504)\b', error.stderr):
                raise
            time.sleep(delay)


def api(path):
    return json.loads(gh(path))


def successful_run(workflow, branch, commit):
    runs = api(f'{UPSTREAM}/actions/workflows/{workflow}/runs?branch={branch}&head_sha={commit}&event=push&per_page=100')
    current = next((r for r in runs['workflow_runs'] if r['head_sha'] == commit and r['conclusion'] == 'success'), None)
    if current:
        return current
    # A newer unqualified head should leave users on the last successful build
    # still reachable from the default branch, including after a force push.
    past = api(f'{UPSTREAM}/actions/workflows/{workflow}/runs?branch={branch}&event=push&status=success&per_page=20')
    for run in past['workflow_runs']:
        status = api(f'{UPSTREAM}/compare/{run["head_sha"]}...{commit}')['status']
        if status in ('ahead', 'identical'):
            return run
    return None


def sdk_assets(release):
    result = {}
    for arch, suffix in [('amd64', '-linux.tar.zst'), ('arm64', '-linux_aarch64.tar.zst')]:
        archives = [a for a in release['assets'] if a['name'].endswith(suffix)]
        if len(archives) != 1:
            raise ValueError(f'Expected one Linux {arch} SDK for {release["tag_name"]}')
        archive = archives[0]
        digest = archive.get('digest') or ''
        if not re.fullmatch(r'sha256:[a-f0-9]{64}', digest):
            raise ValueError(f'Missing published checksum for {archive["name"]}')
        result[arch] = {'url': archive['browser_download_url'], 'sha': digest[7:]}
    return result


def record(toolchain, beam, evidence):
    repo, version = toolchain.split(':')
    return dict(toolchain=toolchain, beam=beam, ci=evidence, mathlib=None,
                sdks=sdk_assets(api(f'repos/{repo}/releases/tags/{version}')))


def matrix():
    branch = api(UPSTREAM)['default_branch']
    commit = api(f'{UPSTREAM}/commits/{branch}')['sha']
    run = successful_run('ci.yml', branch, commit)
    if not run:
        raise RuntimeError(f'Upstream CI has not passed for {branch}@{commit}')
    commit = run['head_sha']
    jobs = api(f'{UPSTREAM}/actions/runs/{run["id"]}/jobs?per_page=100')
    if jobs['total_count'] > len(jobs['jobs']):
        raise RuntimeError('Upstream job matrix exceeds one page')
    output = []
    for job in jobs['jobs']:
        m = re.fullmatch(r'beam-toolchain-compat \(ubuntu-latest, (leanprover/lean4:v[0-9.]+(?:-rc[0-9]+)?)\)', job['name'])
        if not m or job['conclusion'] != 'success':
            continue
        row = record(m[1], commit, job['html_url'])
        version = m[1].split(':')[1]
        # A newly qualified Lean release can precede the corresponding Mathlib tag.
        tags = api('repos/leanprover-community/mathlib4/git/matching-refs/tags/' + version)
        if any(t['ref'] == f'refs/tags/{version}' for t in tags):
            gitref = api('repos/leanprover-community/mathlib4/commits/' + version)['sha']
            contents = api(f'repos/leanprover-community/mathlib4/contents/lean-toolchain?ref={gitref}')
            if base64.b64decode(contents['content']).decode().strip() == m[1]:
                row['mathlib'] = gitref
        output.append(row)
    if not output:
        raise RuntimeError('No successful Linux toolchain compatibility jobs')
    nightlies = api(f'{UPSTREAM}/actions/workflows/nightly.yml/runs?branch={branch}&head_sha={commit}&status=success&per_page=100')
    nightly = next((r for r in nightlies['workflow_runs'] if r['event'] in ('schedule','push','workflow_dispatch') and r['head_sha'] == commit), None)
    if nightly:
        artifacts = api(f'{UPSTREAM}/actions/runs/{nightly["id"]}/artifacts')
        a = next((a for a in artifacts['artifacts'] if a['name'] == 'nightly-native-qualification' and not a['expired']), None)
        if a:
            artifact = gh(f'{UPSTREAM}/actions/artifacts/{a["id"]}/zip')
            if 'sha256:' + hashlib.sha256(artifact).hexdigest() != a.get('digest'):
                raise ValueError('Upstream nightly artifact digest mismatch')
            with zipfile.ZipFile(io.BytesIO(artifact)) as z:
                toolchain = z.read('selection/toolchain.txt').decode().strip()
            if not re.fullmatch(r'leanprover/lean4-nightly:nightly-\d{4}-\d{2}-\d{2}', toolchain):
                raise ValueError('Invalid nightly selection report')
            output.append(record(toolchain, commit, nightly['html_url']))
    return sorted(output, key=lambda x:x['toolchain'])


if __name__ == '__main__':
    print(json.dumps(matrix(), indent=2))

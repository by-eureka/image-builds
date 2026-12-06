"""Generate the public Beam pull catalog from manifests that are actually visible."""
import argparse
import json
import os
from pathlib import Path
import re
import urllib.request

from plan import REPOSITORIES
from release import manifest, platforms


def render(planned):
    repo = REPOSITORIES['beam']
    releases = []
    for item in planned['include']:
        spec = item['spec']
        if spec['family'] != 'beam':
            continue
        alias = spec['name']
        if not re.fullmatch(r'(?:lean-[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?|nightly-\d{4}-\d{2}-\d{2})', alias):
            raise ValueError('Invalid Beam pull tag')
        index, digest = manifest(repo+':'+alias, missing_ok=True)
        if index is None:
            continue
        native = platforms(index)
        if native:
            releases.append((alias, ', '.join('linux/'+a for a in sorted(native)), digest))
    if not releases:
        raise ValueError('No published public Beam releases')
    stable = [r for r in releases if re.fullmatch('lean-[0-9.]+', r[0])]
    example = max(stable, key=lambda r: tuple(map(int,r[0][5:].split('.'))))[0] if stable else releases[0][0]
    rows = '\n'.join(f'| `{name}` | {arches} | `{digest}` |' for name, arches, digest in releases)
    return f"""# Lean Beam

Prebuilt Beam CLI, MCP server and Lean compiler from [leanprover/lean-beam](https://github.com/leanprover/lean-beam). Choose the tag matching your project's Lean toolchain. Each table entry shows the Linux architectures in the published index. Docker Desktop automatically selects AMD64 on Intel Macs and ARM64 on Apple Silicon where listed.

## Run a proof file

From a directory containing `MyProof.lean`:

```sh
docker pull {repo}:{example}
docker run --rm --network none --mount "type=bind,src=$PWD/MyProof.lean,dst=/opt/beam-project/MyProof.lean,readonly" {repo}:{example} lake env lean MyProof.lean
```

The prepared project is in `/opt/beam-project`. Release builds bundle Mathlib when a matching Mathlib revision exists. Dated nightlies contain the core SDK. For MCP use the same mount with `docker run --rm -i`, command `lean-beam-mcp`, and workspace `/opt/beam-project`.

## Qualified toolchains with published images

| Pull tag | Verified manifest platforms | Immutable index digest |
| --- | --- | --- |
{rows}

To pin a deployment use `docker pull {repo}@sha256:…` with the full digest from the table. Version tags advance as upstream qualifies new builds.
"""


def hub(url, method='GET', payload=None, token=None):
    headers = {'Content-Type':'application/json'}
    if token:
        headers['Authorization'] = 'Bearer '+token
    req = urllib.request.Request(url, method=method, data=json.dumps(payload).encode() if payload else None, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as response:
        data = response.read()
    return json.loads(data) if data else {}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--update', action='store_true')
    opts = parser.parse_args()
    body = render(json.loads(opts.matrix.read_text()))
    if not opts.update:
        print(body)
    else:
        base = 'https://hub.docker.com/v2'
        url = base+'/namespaces/debganguly/repositories/lean-beam'
        before = hub(url)
        if before['is_private']:
            raise RuntimeError('Expected public Lean Beam')
        if (before.get('full_description') or '').strip() != body.strip():
            token = hub(base+'/auth/token','POST',{'identifier':'debganguly','secret':os.environ['HUB_TOKEN']})['access_token']
            hub(url,'PATCH',{'full_description':body},token)
        if hub(url)['full_description'].strip() != body.strip():
            raise RuntimeError('Docker Hub overview verification failed')

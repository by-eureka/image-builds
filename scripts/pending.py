"""Avoid allocating build runners for released, unchanged platform pairs."""
import json
import os
from pathlib import Path
import sys

from release import ARCHES, manifest, platforms, release_tag


def needs_release(row):
    release, digest = manifest(release_tag(row), missing_ok=True)
    if release is None:
        return True
    if set(platforms(release)) != set(ARCHES):
        raise RuntimeError(f"Unexpected immutable release platforms for {row['name']}")
    return manifest(f"{row['repo']}:{row['name']}", missing_ok=True)[1] != digest


if __name__ == '__main__':
    path = Path(sys.argv[1])
    plan = json.loads(path.read_text())
    items = plan['include']
    if os.environ.get('SCHEDULED') == 'true':
        stable = [s['spec'] for s in items if s['spec']['family'] == 'beam' and
                  s['spec']['args']['FLAVOR'] == 'mathlib' and '-rc' not in s['spec']['name']]
        # Bring up a single public version first. Once both architectures are live,
        # the next scheduled pass can roll the rest of the catalog forward.
        if stable:
            pilot = max(stable, key=lambda s: tuple(map(int,s['name'][5:].split('.'))))
            live, _ = manifest(f"{pilot['repo']}:{pilot['name']}", missing_ok=True)
            if not live or set(platforms(live)) != set(ARCHES):
                items = [{'spec':pilot}]
    pending = [item for item in items if needs_release(item['spec'])]
    print(f"{len(pending)} of {len(plan['include'])} versions require work")
    path.write_text(json.dumps({'include':pending}, separators=(',',':')))

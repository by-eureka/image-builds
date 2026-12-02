"""Avoid allocating build runners for released, unchanged platform pairs."""
import json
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
    pending = [item for item in plan['include'] if needs_release(item['spec'])]
    print(f"{len(pending)} of {len(plan['include'])} versions require work")
    path.write_text(json.dumps({'include':pending}, separators=(',',':')))

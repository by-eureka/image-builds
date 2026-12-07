"""Derive release inputs and deterministic build tags for each environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from beam import upstream

REPOSITORIES = {'beam': 'debganguly/lean-beam', 'engine': 'debganguly/eureka-engine'}


def fingerprint(family, name, args, sdks):
    digest = hashlib.sha256(json.dumps([family, name, args, sdks], sort_keys=True).encode())
    inputs = []
    for directory, children, files in os.walk(ROOT / family):
        parent = Path(directory)
        children[:] = [child for child in children
                       if child != '__pycache__' and parent / child != ROOT / 'engine/lean/.lake']
        inputs.extend(parent / name for name in files if not name.endswith('.pyc') and name != 'environments.json')
    for path in sorted(inputs):
        if path.is_file():
            digest.update(str(path.relative_to(ROOT)).encode() + b'\0' + path.read_bytes())
    # Include the release gates so an upgraded proof test also runs on cached versions.
    for filename in ['plan.py', 'release.py', 'smoke.py']:
        digest.update((ROOT/'scripts'/filename).read_bytes())
    return digest.hexdigest()[:24]


def spec(family, name, args, sdks, evidence):
    if not re.fullmatch(r'[a-z0-9][a-z0-9.-]{0,65}', name):
        raise ValueError(f'Invalid image alias {name}')
    return {'family': family, 'name': name, 'repo': REPOSITORIES[family], 'args': args,
            'sdks': sdks, 'build': fingerprint(family, name, args, sdks), 'source': evidence}


def beam_specs(selection):
    candidates = upstream.matrix()
    if selection == 'canary':
        stable = [r for r in candidates if r['mathlib'] and re.fullmatch(r'v[0-9.]+',r['toolchain'].split(':')[1])]
        candidates = [max(stable, key=lambda r: tuple(map(int,r['toolchain'].split(':v')[1].split('.'))))]
        selection = 'all'
    for row in candidates:
        version = row['toolchain'].split(':')[1]
        name = 'lean-' + version[1:] if version.startswith('v') else version
        if selection not in ('all', name):
            continue
        args = {'TOOLCHAIN':row['toolchain'], 'BEAM_SHA':row['beam'],
                'FLAVOR':'mathlib' if row['mathlib'] else 'core'}
        if row['mathlib']:
            args['MATHLIB_SHA'] = row['mathlib']
        yield spec('beam', name, args, row['sdks'], row['ci'])


def pinned(repository, ref):
    if not re.fullmatch('[a-f0-9]{40}', ref):
        ref = upstream.api(f'repos/{repository}/commits/{ref}')['sha']
    if not re.fullmatch('[a-f0-9]{40}', ref):
        raise ValueError('Expected a full Git commit')
    return ref


def engine_specs(selection):
    catalog = json.loads((ROOT/'engine/environments.json').read_text())
    if selection == 'canary':
        selection = catalog['environments'][0]['name']
    for env in catalog['environments']:
        name = env['name']
        if selection not in ('all', name):
            continue
        repo, tag = env['lean_toolchain'].split(':')
        version = tag.removeprefix('v')
        sdks = upstream.sdk_assets(upstream.api(f'repos/{repo}/releases/tags/{tag}'))
        compat = subprocess.check_output([sys.executable, str(ROOT/'engine/docker/compat-variant.py'), version], text=True).strip()
        args = {'LEAN_VERSION':version, 'ENV_NAME':name, 'COMPAT':compat, 'IMPORTS':env['imports']}
        if env.get('repo_url'):
            args.update(REPO_URL=env['repo_url'], REPO_REV=pinned(env['repo_url'].removeprefix('https://github.com/').removesuffix('.git'), env['revision']))
        else:
            args['MATHLIB_REV'] = pinned('leanprover-community/mathlib4', env.get('mathlib',{}).get('rev') or env['mathlib_rev'])
        for field in ['subdir', 'umbrella']:
            if env.get(field):
                args[field.upper()] = env[field]
        if env.get('build_env'):
            args['BUILD_ENV'] = ' '.join(f'{k}={v}' for k,v in env['build_env'].items())
        yield spec('engine', name, args, sdks, (ROOT/'engine/SOURCE_COMMIT').read_text().strip())


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('family', choices=['beam','engine','all'])
    parser.add_argument('selection', default='all', nargs='?')
    opts = parser.parse_args()
    rows = []
    for family, discover in [('beam', beam_specs), ('engine', engine_specs)]:
        if opts.family in (family,'all'):
            rows.extend(discover(opts.selection))
    if not rows:
        sys.exit(f'No qualified build for {opts.family}/{opts.selection}')
    print(json.dumps({'include':[{'spec':row} for row in rows]}, separators=(',',':')))

"""Run proofs offline using the same container interfaces as a client."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from beam.smoke import smoke as beam_smoke


def verify(image, family, name=None):
    flags = ['docker','run','--rm','-i','--pull','never','--network','none','--cap-drop','ALL','--security-opt','no-new-privileges']
    if family == 'beam':
        beam_smoke(image)
        with TemporaryDirectory() as folder:
            proof = Path(folder)/'Mounted.lean'
            for statement, accepted in [('1 + 1 = 2', True), ('1 + 1 = 3', False)]:
                proof.write_text(f'example : {statement} := by decide\n')
                args = [*flags,'--mount',f'type=bind,source={proof},target=/opt/beam-project/Mounted.lean,readonly',
                        image,'lake','env','lean','Mounted.lean']
                result = subprocess.run(args, capture_output=True, text=True, timeout=120)
                if (result.returncode == 0) != accepted or (not accepted and 'error:' not in result.stdout + result.stderr):
                    raise RuntimeError(f'Mounted proof returned {result.returncode}: {result.stdout} {result.stderr}')
    else:
        source = subprocess.check_output([*flags,'--entrypoint','cat',image,'/project/.engine-imports'], text=True).strip()
        data = ''.join(json.dumps({'id':i,'tool':'check','args':{'content':source+'\nexample : '+prop+' := by decide'}})+'\n'
                       for i, prop in [('valid','1 + 1 = 2'),('invalid','1 + 1 = 3')])
        timeout = 1200 if name == 'tauceti' else 480
        lines = subprocess.check_output([*flags,image], input=data, text=True, timeout=timeout).splitlines()
        ready, good, bad = map(json.loads, lines)
        if ready.get('event') != 'ready' or (name and ready.get('environment') != name):
            raise ValueError(f'Unexpected Engine greeting: {ready}')
        for response, key, valid in [(good,'valid',True),(bad,'invalid',False)]:
            if response.get('id') != key or response.get('result',{}).get('okay') is not valid:
                raise ValueError(f'Unexpected Engine proof result: {response}')
    print('Offline proof checks passed for', image, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['beam', 'engine'])
    parser.add_argument('image')
    parsed = parser.parse_args()
    verify(parsed.image, parsed.family)

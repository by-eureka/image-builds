"""Run proofs offline using the same container interfaces as a client."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from beam.smoke import smoke as beam_smoke


def verify_engine(command, imports, name, timeout):
    proof_name = 'eureka_smoke_add'
    declaration = f'{imports}\ntheorem {proof_name} : '
    statement = declaration + '1 + 1 = 2 := sorry'
    complete = declaration + '1 + 1 = 2 := by decide'
    cases = [
        ('valid', 'check', {'content': complete}, True, []),
        ('invalid', 'check', {'content': declaration + '1 + 1 = 3 := by decide'}, False, [proof_name]),
        ('incomplete', 'check', {'content': statement}, True, [proof_name]),
        ('explicit', 'check', {'ignore_imports': False, 'content': 'import Lean.Environment\n'
                                'theorem eureka_smoke_env (e : Lean.Environment) : e = e := rfl'}, True, []),
        ('verified', 'verify_proof', {'formal_statement': statement, 'content': complete}, True, []),
        ('placeholder', 'verify_proof', {'formal_statement': statement, 'content': statement}, False, [proof_name]),
        ('changed', 'verify_proof', {'formal_statement': statement,
                                    'content': declaration + 'True := trivial'}, False, [proof_name]),
    ]
    typed = (f'{imports}\ntheorem eureka_smoke_local_type : True := by\n'
             '  have h : (have P := True; P) := trivial\n  exact h')
    data = (f'{imports}\ntheorem eureka_smoke_local_value : True := by\n'
            '  have localCount := (2 : Nat)\n  trivial')
    bad_input = {'id': 'fractional', 'tool': 'check', 'args': {'content': complete, 'verbosity': 1.5}}
    requests = [bad_input, *({'id': key, 'tool': tool, 'args': args} for key, tool, args, _, _ in cases)]
    requests.extend([
        {'id': 'erase', 'tool': 'have2sorry', 'args': {'content': typed}},
        {'id': 'lift', 'tool': 'have2lemma', 'args': {'content': data, 'reconstruct_callsite': True}},
    ])
    transcript = ''.join(json.dumps(request) + '\n' for request in requests)
    output = subprocess.check_output(command, input=transcript, text=True, timeout=timeout)
    ready, *responses = map(json.loads, output.splitlines())
    if ready.get('event') != 'ready' or (name and ready.get('environment') != name):
        raise ValueError(f'Unexpected Engine greeting: {ready}')
    if len(responses) != len(requests):
        raise ValueError(f'Expected {len(requests)} Engine responses, received {len(responses)}')
    invalid, *proofs, erased, lifted = responses
    if invalid != {'id': 'fractional', 'result': {'user_error': 'invalid args: verbosity: Nat expected'}}:
        raise ValueError(f'Unexpected Engine argument validation: {invalid}')
    for (key, _, args, okay, failed), response in zip(cases, proofs):
        result = response.get('result', {})
        if response.get('id') != key or result.get('okay') is not okay or result.get('failed_declarations') != failed:
            raise ValueError(f'Unexpected Engine proof result for {key}: {response}')
        if key in ('valid', 'explicit') and result.get('content') != args['content'] + '\n':
            raise ValueError('Engine checked a different source or import header than the bundled proof')

    for response, key, expected in [
        (erased, 'erase', {'content': typed.replace(':= trivial', ':= sorry') + '\n'}),
        (lifted, 'lift', {'content': data + '\n', 'lemma_names': []}),
    ]:
        result = response.get('result', {})
        if (response.get('id') != key or any(result.get(field) != value for field, value in expected.items())
                or result.get('lean_messages', {}).get('errors') != []
                or result.get('tool_messages', {}).get('errors') != []):
            raise ValueError(f'Unexpected Engine transformation for {key}: {response}')
    warnings = lifted['result']['tool_messages'].get('warnings', [])
    if not any('data-valued goal' in warning for warning in warnings):
        raise ValueError('Engine did not report the skipped data-valued goal')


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
                if accepted:
                    passed = result.returncode == 0
                else:
                    diagnostic = re.search(r'(?:^|/)Mounted\.lean:\d+:\d+: error:', result.stdout + result.stderr, re.MULTILINE)
                    passed = result.returncode == 1 and diagnostic is not None
                if not passed:
                    raise RuntimeError(f'Mounted proof returned {result.returncode}: {result.stdout} {result.stderr}')
    else:
        source = subprocess.check_output([*flags,'--entrypoint','cat',image,'/project/.engine-imports'], text=True).strip()
        verify_engine([*flags, image], source, name, timeout=1200 if name == 'tauceti' else 480)
    print('Offline proof checks passed for', image, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['beam', 'engine'])
    parser.add_argument('image')
    parsed = parser.parse_args()
    verify(parsed.image, parsed.family)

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


ENGINE_EXAMPLES = Path(__file__).resolve().parents[1] / 'engine/docs/examples'
SPECIALIST_ENVIRONMENTS = {'aeneas', 'cslib', 'physlib', 'primegapslib', 'tauceti'}


def specialist_cases(name):
    source = (ENGINE_EXAMPLES / f'{name}.lean').read_text(encoding='utf-8').rstrip('\n')
    declaration, separator, _ = source.partition(':= by')
    theorem = re.search(r'^theorem (\w+)', declaration, re.MULTILINE)
    if not separator or theorem is None:
        raise ValueError(f'{name}: expected a named theorem with a tactic proof')
    placeholder = declaration + ':= by sorry'
    cases = []
    for mode, ignore_imports in [('cached', True), ('explicit', False)]:
        complete = {'content': source, 'ignore_imports': ignore_imports}
        cases.extend([
            (f'{mode}-library-check', 'check', complete, True, []),
            (f'{mode}-library-proof', 'verify_proof', {**complete, 'formal_statement': placeholder}, True, []),
            (f'{mode}-library-placeholder', 'verify_proof',
             {**complete, 'formal_statement': placeholder, 'content': placeholder}, False, [theorem[1]]),
        ])
    return cases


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
    if name in SPECIALIST_ENVIRONMENTS:
        cases.extend(specialist_cases(name))
    typed = (f'{imports}\ntheorem eureka_smoke_local_type : True := by\n'
             '  have h : (have P := True; P) := trivial\n  exact h')
    mutual = (f'{imports}\nmutual\n'
              '  theorem eureka_smoke_nat (n : Nat) : n = n := by\n'
              '    have value := n\n    rfl\n'
              '  theorem eureka_smoke_bool (b : Bool) : b = b := by\n'
              '    have value := b\n    rfl\nend')
    erased_mutual = mutual.replace('have value := n', 'have value : Nat := sorry').replace(
        'have value := b', 'have value : Bool := sorry') + '\n'
    mutual_args = {'content': mutual, 'delab_options': {'pp.notation': False}}
    data = (f'{imports}\ntheorem eureka_smoke_local_value : True := by\n'
            '  have localCount := (2 : Nat)\n  trivial')
    bad_input = {'id': 'fractional', 'tool': 'check', 'args': {'content': complete, 'verbosity': 1.5}}
    deadline = {'id': 'strict-timeout', 'tool': 'check', 'args': {
        'content': 'import Init.System.IO\n#eval IO.sleep 2000\n',
        'ignore_imports': False, 'timeout_seconds': 0.25,
    }}
    requests = [bad_input, deadline, *({'id': key, 'tool': tool, 'args': args} for key, tool, args, _, _ in cases)]
    requests.extend([
        {'id': 'erase', 'tool': 'have2sorry', 'args': {'content': typed}},
        {'id': 'cached-mutual', 'tool': 'have2sorry', 'args': {**mutual_args, 'ignore_imports': True}},
        {'id': 'explicit-mutual', 'tool': 'have2sorry', 'args': {**mutual_args, 'ignore_imports': False}},
        {'id': 'lift', 'tool': 'have2lemma', 'args': {'content': data, 'reconstruct_callsite': True}},
    ])
    transcript = ''.join(json.dumps(request) + '\n' for request in requests)
    output = subprocess.check_output(command, input=transcript, text=True, timeout=timeout)
    ready, *responses = map(json.loads, output.splitlines())
    if ready.get('event') != 'ready' or (name and ready.get('environment') != name):
        raise ValueError(f'Unexpected Engine greeting: {ready}')
    if len(responses) != len(requests):
        raise ValueError(f'Expected {len(requests)} Engine responses, received {len(responses)}')
    invalid, expired, *proofs, erased, cached_mutual, explicit_mutual, lifted = responses
    if invalid != {'id': 'fractional', 'result': {'user_error': 'invalid args: verbosity: Nat expected'}}:
        raise ValueError(f'Unexpected Engine argument validation: {invalid}')
    if expired != {'id': 'strict-timeout', 'result': {
        'error': 'lean worker timeout after 0.25s', 'error_type': 'LeanTimeout',
    }}:
        raise ValueError(f'Unexpected Engine strict-import timeout: {expired}')
    for (key, _, args, okay, failed), response in zip(cases, proofs):
        result = response.get('result', {})
        if response.get('id') != key or result.get('okay') is not okay or result.get('failed_declarations') != failed:
            raise ValueError(f'Unexpected Engine proof result for {key}: {response}')
        checks_source = key in ('valid', 'explicit') or key.endswith('-library-check')
        if checks_source and result.get('content') != args['content'] + '\n':
            raise ValueError('Engine checked a different source or import header than the bundled proof')

    for response, key, expected in [
        (erased, 'erase', {'content': typed.replace(':= trivial', ':= sorry') + '\n'}),
        (cached_mutual, 'cached-mutual', {'content': erased_mutual}),
        (explicit_mutual, 'explicit-mutual', {'content': erased_mutual}),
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

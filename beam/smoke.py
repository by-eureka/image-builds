"""Exercise a packaged Lean Beam MCP worker with networking disabled."""
from contextlib import suppress
import json
import signal
import subprocess
import sys
import uuid


def smoke(image):
    name = 'lean-beam-smoke-' + uuid.uuid4().hex[:12]
    args = ['docker', 'run', '--rm', '-i', '--name', name, '--pull', 'never',
            '--network', 'none', '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges',
            '--entrypoint', '/opt/lean/bin/lean-beam-mcp', image]
    process = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    def timeout(*_):
        raise TimeoutError(f'Timed out checking {image}')
    def send(message):
        process.stdin.write(json.dumps({'jsonrpc':'2.0', **message})+'\n')
        process.stdin.flush()
    def request(seq, method, params):
        send({'id':seq, 'method':method, 'params':params})
        for line in process.stdout:
            reply = json.loads(line)
            if reply.get('id') == seq:
                if 'error' in reply:
                    raise RuntimeError(reply['error'])
                return reply['result']
        raise RuntimeError('Beam closed its output')
    def tool(seq, name, args):
        result = request(seq, 'tools/call', {'name':name, 'arguments':args})
        if result.get('isError'):
            raise RuntimeError(result.get('content'))
        return result['structuredContent']
    previous = signal.signal(signal.SIGALRM, timeout)
    try:
        signal.alarm(480)
        request(1,'initialize',{'protocolVersion':'2025-11-25','capabilities':{},
                    'clientInfo':{'name':'beam-image-test','version':'1'}})
        send({'method':'notifications/initialized'})
        tool(2,'beam_version',{})
        target={'workspace':{'root':'/opt/beam-project'},'path':'Check.lean'}
        result = tool(3,'lean_sync',target)
        version = result['version']
        source = subprocess.check_output(['docker','exec',name,'cat','/opt/beam-project/Check.lean'],text=True)
        line = next((i for i,s in enumerate(source.splitlines()) if ' := by ' in s),None)
        if line is None:
            raise ValueError('Packaged proof is missing')
        prefix, marker, _ = source.splitlines()[line].partition(' := by ')
        character = len((prefix + marker).encode('utf-16-le')) // 2
        goals=tool(4,'lean_goals',{**target,'version':version,'line':line,'character':character,'mode':'before'})
        if not goals.get('goals'):
            raise RuntimeError(f'Beam returned no proof goal: {goals}')
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM,previous)
        with suppress(BrokenPipeError):
            process.stdin.close()
        subprocess.run(['docker','rm','-f',name],capture_output=True)
        process.wait(timeout=30)
        process.stdout.close()
    print('Offline Beam version, proof sync and goals passed:',image)


if __name__ == '__main__':
    smoke(sys.argv[1])

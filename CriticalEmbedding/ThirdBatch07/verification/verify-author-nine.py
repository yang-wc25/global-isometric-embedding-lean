from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import subprocess
import time

root = Path('/workspace/scratch/d347d43f4c1d/repo')
out = root.parent / 'build-logs' / 'author-nine'
out.mkdir(exist_ok=True)
lake = '/workspace/scratch/6c2fc578a50e/toolchain/lean-4.35.0-linux/bin/lake'
env = dict(os.environ)
env['PATH'] = str(Path(lake).parent) + ':/usr/local/bin:/usr/bin:/bin'
env['LEAN_NUM_THREADS'] = '1'
files = ['TerminalMixedGram', 'MixedGramJets', 'MixedGramTensor', 'PhysicalMixedGram', 'TransportedResidualGram', 'All', 'Checks']
commands = [('explicit', [lake, 'build', 'CriticalEmbedding.ThirdBatch07.All', 'CriticalEmbedding.ThirdBatch07.Checks', '--fail-fast']), ('default', [lake, 'build'])]
commands += [(name, [lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
    'CriticalEmbedding/ThirdBatch07/' + name + '.lean']) for name in ['TransportedResidualGram', 'All', 'Checks']]
report = {'state': 'WAITING_FOR_LOCK', 'commands': [], 'files': {}}
for name in files:
    data = (root / 'CriticalEmbedding/ThirdBatch07' / (name + '.lean')).read_bytes()
    report['files'][name] = {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}
def save():
    (out / 'receipt.json').write_text(json.dumps(report, indent=2) + '\n')
save()
with open('/workspace/shared/critical-lean-build.lock', 'rb') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    report['state'] = 'RUNNING'
    report['lock'] = {'device': os.fstat(lock.fileno()).st_dev, 'inode': os.fstat(lock.fileno()).st_ino}
    save()
    for name, command in commands:
        start = time.monotonic()
        utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
        with (out / (name + '.log')).open('w') as log:
            run = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
        report['commands'].append({'name': name, 'command': command, 'start_utc': utc,
            'elapsed_seconds': round(time.monotonic() - start, 3), 'exit_code': run.returncode,
            'log': name + '.log'})
        save()
        print(json.dumps(report['commands'][-1]), flush=True)
        if run.returncode:
            report['state'] = 'FAILED'
            save()
            print((out / (name + '.log')).read_text()[-18000:], flush=True)
            raise SystemExit(run.returncode)
    for name, record in report['files'].items():
        data = (root / 'CriticalEmbedding/ThirdBatch07' / (name + '.lean')).read_bytes()
        assert hashlib.sha256(data).hexdigest() == record['sha256'], name + ' changed during validation'
    report['state'] = 'PASSED'
    save()
    print(json.dumps({'state': report['state'], 'files': report['files']}), flush=True)

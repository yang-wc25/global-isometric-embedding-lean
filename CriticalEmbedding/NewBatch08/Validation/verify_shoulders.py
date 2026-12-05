#!/usr/bin/env python3
"""Run the final W5 strict entry and combined Lake gate under one common lock.

Each command has its own unmodified log and actual exit-code receipt. There
is no nested lock and no retry loop, scheduler, network step or wakeup. A
nonzero strict command stops this finite batch before the Lake command.
"""
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
OWNED = ROOT / 'CriticalEmbedding/NewBatch08'
LOGS = OWNED / 'Validation/attempts'
inventory_path = OWNED / 'Validation/shoulder-source-inventory.json'
inventory = json.loads(inventory_path.read_text())
frozen = {row['path']: row['sha256'] for row in inventory['modules']}
check_source = 'CriticalEmbedding/NewBatch08/GuardedSqrtChecks.lean'
assert len(frozen) == 9 and check_source in frozen
assert not inventory['forbidden_source_tokens']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes():
    return {str(p.relative_to(ROOT)): sha(p) for p in sorted(OWNED.rglob('*.lean'))}


def assert_frozen():
    for path, expected in frozen.items():
        assert sha(ROOT / path) == expected, f'Frozen W5 source changed: {path}'


assert_frozen()
prior = []
for path in LOGS.glob('*.json'):
    try:
        prior.append(json.loads(path.read_text()))
    except json.JSONDecodeError:
        # Another independent leaf can be writing a pending receipt. It
        # cannot count as a successful producer until its JSON is complete.
        continue
for source, expected in frozen.items():
    if source == check_source:
        continue
    assert any(isinstance(a, dict) and a.get('exit_code') == 0
               and isinstance(a.get('command'), list) and a['command'][-1:] == [source]
               and '-DwarningAsError=true' in a['command']
               and a.get('source_sha256_before', {}).get(source) == expected
               and a.get('source_sha256_after', {}).get(source) == expected
               for a in prior), f'Missing actual producer strict success: {source}'

binary_dir = Path(os.environ.get('B08_LEAN_BIN',
    '/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin'))
env = os.environ.copy()
env['PATH'] = str(binary_dir) + ':' + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
env['GIT_TERMINAL_PROMPT'] = '0'
env['LEAN_PATH'] = ':'.join([str(ROOT / '.lake/build/lib/lean')] +
    [str(p / '.lake/build/lib/lean') for p in sorted((ROOT / '.lake/packages').iterdir())])
out = '.lake/build/lib/lean/CriticalEmbedding/NewBatch08/GuardedSqrtChecks.olean'
(ROOT / out).parent.mkdir(parents=True, exist_ok=True)
commands = [
    ('GuardedSqrtChecks', [str(binary_dir / 'lean'), '-j1', '-DwarningAsError=true',
                          '-o', out, check_source]),
    ('lake-build', ['lake', 'build', 'CriticalEmbedding.NewBatch08.GuardedSqrtChecks',
                    'CriticalEmbedding.NewBatch08.Checks', 'CriticalEmbedding'])]
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
lock_path = Path('/workspace/shared/critical-lean-build.lock')
batch = {'batch_id': stamp, 'queued_utc': stamp, 'lock_path': str(lock_path),
         'lock_acquisitions': 1, 'nested_locks': 0, 'commands': commands,
         'script_sha256': sha(Path(__file__)), 'inventory_sha256': sha(inventory_path),
         'frozen_source_sha256': frozen, 'results': []}
batch_path = LOGS / (stamp + '-shoulder-final-batch.json')
batch_path.write_text(json.dumps(batch, indent=2) + '\n')
with lock_path.open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    assert_frozen()
    batch['started_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    batch_path.write_text(json.dumps(batch, indent=2) + '\n')
    for index, (tag, command) in enumerate(commands):
        assert_frozen()
        log = LOGS / (stamp + f'-batch{index}-' + tag + '.log')
        receipt = log.with_suffix('.json')
        data = {'utc': stamp, 'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
                'cwd': str(ROOT), 'command': command, 'LEAN_PATH': env['LEAN_PATH'],
                'lock_path': str(lock_path), 'shared_lock_batch_id': stamp,
                'source_sha256_before': hashes(), 'runner_sha256': batch['script_sha256']}
        receipt.write_text(json.dumps(data, indent=2) + '\n')
        start = time.monotonic()
        with log.open('w') as stream:
            stream.write('COMMAND: ' + ' '.join(command) + '\nCWD: ' + str(ROOT) + '\n\n')
            stream.flush()
            result = subprocess.run(command, cwd=ROOT, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT)
            stream.write('\nPROCESS_EXIT=' + str(result.returncode) + '\n')
        data.update(exit_code=result.returncode, seconds=round(time.monotonic() - start, 3),
                    source_sha256_after=hashes(), log_sha256=sha(log))
        receipt.write_text(json.dumps(data, indent=2) + '\n')
        batch['results'].append({'receipt': str(receipt.relative_to(ROOT)),
                                 'exit_code': result.returncode})
        batch_path.write_text(json.dumps(batch, indent=2) + '\n')
        print(json.dumps({'command': command, 'exit_code': result.returncode,
                          'log': str(log)}), flush=True)
        if result.returncode:
            print(log.read_text(), flush=True)
            raise SystemExit(result.returncode)
    assert_frozen()
    batch['completed_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    batch['exit_code'] = 0
    batch_path.write_text(json.dumps(batch, indent=2) + '\n')

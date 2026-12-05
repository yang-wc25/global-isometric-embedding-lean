from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import re
import subprocess
import time

BASE = Path('/workspace/scratch/e5761c82051c/readback4')
ROOT = BASE / 'repo'
BIN = Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin')
LOCK = Path('/workspace/shared/critical-lean-build.lock')
manifest = json.loads((BASE / 'snapshot-manifest.json').read_text())
plan = json.loads((BASE / 'verification-plan.json').read_text())
logs = BASE / 'verification'
logs.mkdir(exist_ok=True)
env = os.environ.copy()
env['PATH'] = str(BIN) + ':' + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
env['GIT_TERMINAL_PROMPT'] = '0'
env['LEAN_PATH'] = ':'.join([str(ROOT / '.lake/build/lib/lean')] + [
    str(p / '.lake/build/lib/lean') for p in sorted((ROOT / '.lake/packages').iterdir())])
new_checks = [('covector', 'CovectorCutoffChecks', 7),
              ('grid', 'NativeGridCountingChecks', 4),
              ('forcing', 'ForcingSupportedCutoffChecks', 2),
              ('kernel', 'ObservationKernelCutoffChecks', 1),
              ('hermitian', 'HermitianKernelCutoffChecks', 1)]
explicit_targets = ['CriticalEmbedding.NewBatch08.' + name for _, name, _ in new_checks] + [
    'CriticalEmbedding.NewBatch08.MultiplierChecks',
    'CriticalEmbedding.NewBatch08.MultiplierFamilyChecks',
    'CriticalEmbedding.NewBatch08.GuardedSqrtChecks',
    'CriticalEmbedding.NewBatch08.Checks', 'CriticalEmbedding']
commands = [('version', [str(BIN / 'lean'), '--version']),
            ('explicit-lake', ['lake', 'build'] + explicit_targets),
            ('default-lake', ['lake', 'build'])] + [
    (tag + '-strict', [str(BIN / 'lean'), '-j1', '-DwarningAsError=true',
                      'CriticalEmbedding/NewBatch08/' + name + '.lean'])
    for tag, name, _ in new_checks] + [
    ('public-entry-strict', [str(BIN / 'lean'), '-j1', '-DwarningAsError=true',
                             'CriticalEmbedding.lean'])]



def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def assert_snapshot():
    for row in manifest:
        raw = (ROOT / row['path']).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == row['sha256'], row['path']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + bytes([0]) + raw).hexdigest() == row['git_sha']


def package_heads():
    rows = []
    for package in json.loads((ROOT / 'lake-manifest.json').read_text())['packages']:
        path = ROOT / '.lake/packages' / package['name']
        head = subprocess.run(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                              capture_output=True, text=True, check=True).stdout.strip()
        assert head == package['rev'], package['name']
        rows.append({'name': package['name'], 'pin': package['rev'], 'head': head})
    return rows


def query_check(log, source, count):
    actual = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    no_axioms = re.findall(r"'([^']+)' does not depend on any axioms", log)
    expected = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)', source, re.M)
    expected = [s if s.startswith('CriticalEmbedding.') else 'CriticalEmbedding.NewBatch08.' + s for s in expected]
    names = [name for name, _ in actual] + no_axioms
    assert len(names) == len(set(names)) == len(expected) == count
    assert set(names) == set(expected)
    axioms = sorted({a.strip() for _, line in actual for a in line.split(',') if a.strip()})
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    return {'exact_names': sorted(names), 'count': count, 'axiom_union': axioms}


record = {'commit': plan['commit'], 'queued_utc': now(), 'cwd': str(ROOT),
          'lock_path': str(LOCK), 'lock_acquisitions': 1, 'nested_locks': 0,
          'script_sha256': sha(Path(__file__)), 'snapshot_files': len(manifest),
          'commands': commands, 'results': []}
receipt = BASE / 'verification.json'


def save():
    receipt.write_text(json.dumps(record, indent=2) + chr(10))


assert_snapshot()
save()
with LOCK.open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    record['started_utc'] = now()
    assert_snapshot()
    record['package_heads_before'] = package_heads()
    record['lean_binary_sha256'] = sha(BIN / 'lean')
    assert record['lean_binary_sha256'] == 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
    save()
    for tag, command in commands:
        assert_snapshot()
        log = logs / (tag + '.log')
        command_receipt = logs / (tag + '.json')
        one = {'tag': tag, 'command': command, 'started_utc': now(), 'cwd': str(ROOT),
               'snapshot_hashes_before_match': True, 'LEAN_PATH': env['LEAN_PATH']}
        command_receipt.write_text(json.dumps(one, indent=2) + chr(10))
        start = time.monotonic()
        with log.open('wb') as stream:
            stream.write(('COMMAND: ' + ' '.join(command) + chr(10)).encode())
            stream.flush()
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
            stream.write((chr(10) + 'PROCESS_EXIT=' + str(result.returncode) + chr(10)).encode())
        one.update(exit_code=result.returncode, seconds=round(time.monotonic() - start, 3),
                   completed_utc=now(), log_sha256=sha(log))
        assert_snapshot()
        one['snapshot_hashes_after_match'] = True
        command_receipt.write_text(json.dumps(one, indent=2) + chr(10))
        record['results'].append(one)
        save()
        print(json.dumps({'tag': tag, 'exit_code': result.returncode, 'seconds': one['seconds'],
                          'log': str(log)}), flush=True)
        if result.returncode:
            record['exit_code'] = result.returncode
            save()
            print(log.read_text(), flush=True)
            raise SystemExit(result.returncode)
    record['new_scope_axioms'] = {}
    names = []
    for tag, name, count in new_checks:
        value = query_check((logs / (tag + '-strict.log')).read_text(),
            (ROOT / ('CriticalEmbedding/NewBatch08/' + name + '.lean')).read_text(), count)
        record['new_scope_axioms'][tag] = value
        names += value['exact_names']
    assert len(names) == len(set(names)) == 15
    record['package_heads_after'] = package_heads()
    assert record['package_heads_after'] == record['package_heads_before']
    record['snapshot_hashes_all_still_match'] = True
    record['completed_utc'] = now()
    record['exit_code'] = 0
    save()
print(json.dumps({'complete': True, 'commit': plan['commit'], 'commands': len(commands),
                  'declarations': [7, 4, 2, 1, 1], 'snapshot_files': len(manifest)}), flush=True)

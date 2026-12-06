"""Read the four original C07 queues and their frozen inputs; never run Lean or a queue."""

from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import runpy
import sys

ROOT = Path('/workspace/scratch/d347d43f4c1d')
LOGS = ROOT / 'build-logs'
REPO = ROOT / 'repo'
LOCK = Path('/workspace/shared/critical-lean-build.lock')
LABELS = ('q1-attempt03', 'r4-consumer-r5-attempt01',
          'q2-consumer-q3-attempt01', 'r6-consumer-r11-attempt01')
RUNNERS = {'run-producer-consumer.py': '98630a74c346410fbc10bd4f3835b6cca4f5e362',
           'run-independent-consumer.py': '3a6d6064db38cfe0b7a0c1623f887ecccbc1e1a4',
           'run-consumer-successor.py': 'ea7407066b1ab0c626865e97c3260215374c8167',
           'run-q2-q3-successor.py': '69305a67a233b84bf7cdac0fda57651f9aa81196',
           'run-r6-r11-successor.py': '215252a7dbed3f3f55c0029efff4159176ac4e96'}


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(data):
    return {'bytes': len(data),
            'git': hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest()}


def main():
    out = LOGS / 'same-environment-recovery-02'
    out.mkdir(exist_ok=False)
    rec = {'kind': 'Actual original-queue recovery inspection; no native execution',
           'state': 'PREPARING', 'started': now(), 'original_final_states': 'UNKNOWN',
           'boot_id': Path('/proc/sys/kernel/random/boot_id').read_text().strip(),
           'namespaces': {n: os.readlink('/proc/self/ns/' + n) for n in ('pid', 'mnt', 'net')},
           'mountinfo': Path('/proc/self/mountinfo').read_text(),
           'old_tool_sessions': {str(n): 'Unknown process id' for n in (71955, 54457, 99364, 29720)},
           'runners': {}, 'attempts': [], 'native_commands': []}
    try:
        for name, expected in RUNNERS.items():
            identity = digest((LOGS / name).read_bytes())
            rec['runners'][name] = identity
            if identity['git'] != expected:
                raise ValueError('Frozen runner changed: ' + name)
        paired = runpy.run_path(str(LOGS / 'run-producer-consumer.py'))
        successors = [None] + [runpy.run_path(str(LOGS / name)) for name in
                              ('run-consumer-successor.py', 'run-q2-q3-successor.py',
                               'run-r6-r11-successor.py')]
        with LOCK.open('r') as lock:
            held, named = os.fstat(lock.fileno()), LOCK.stat()
            rec['lock'] = {'path': str(LOCK), 'descriptor': [held.st_dev, held.st_ino],
                           'named': [named.st_dev, named.st_ino],
                           'operation': 'LOCK_EX | LOCK_NB; read-only descriptor', 'acquired': False}
            if (held.st_dev, held.st_ino, named.st_dev, named.st_ino) != (65040, 934756, 65040, 934756):
                raise ValueError('Original lock identity changed')
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                rec['lock'].update(acquired=True, acquired_at=now())
            except BlockingIOError as error:
                rec['lock']['busy_errno'] = error.errno
            for label, helper in zip(LABELS, successors):
                source = LOGS / label
                receipt_bytes = (source / 'receipt.json').read_bytes()
                receipt = json.loads(receipt_bytes)
                observed = paired['snapshot'](receipt['consumer']) if helper is None else helper['union_inputs']()
                item = {'label': label, 'receipt': digest(receipt_bytes),
                        'state': receipt.get('state'), 'commands': receipt.get('commands'),
                        'queued': receipt.get('queued'), 'ended': receipt.get('ended'),
                        'before': observed, 'inputs_equal': observed == receipt['before'],
                        'current_runners_equal': all(rec['runners'].get(k) == v for k, v in receipt['runners'].items()),
                        'copies': [], 'prior_verified': None}
                for path in sorted(source.rglob('*')):
                    if path.is_file():
                        data = path.read_bytes()
                        relative = path.relative_to(source)
                        destination = out / label / relative
                        destination.parent.mkdir(parents=True, exist_ok=True)
                        destination.write_bytes(data)
                        item['copies'].append({'path': str(relative), **digest(data)})
                if helper is not None:
                    prior = helper['verified_prior'](observed)
                    item['prior_verified'] = {name: digest(data) for name, data in prior.items()}
                    item['prior_equal'] = item['prior_verified'] == receipt['prior']
                item['receipt_stayed_equal'] = (source / 'receipt.json').read_bytes() == receipt_bytes
                rec['attempts'].append(item)
                if not all((item['inputs_equal'], item['current_runners_equal'],
                            item['receipt_stayed_equal'], item.get('prior_equal', True))):
                    raise ValueError('Original evidence or inputs changed: ' + label)
            if rec['lock']['acquired']:
                fcntl.flock(lock, fcntl.LOCK_UN)
                rec['lock']['released_at'] = now()
        rec['state'] = 'INSPECTED_NO_NATIVE'
    except (OSError, RuntimeError, ValueError, KeyError, TypeError) as error:
        rec.update(state='FAILED_INSPECTION', diagnostic=str(error))
    finally:
        rec['completed'] = now()
        data = (json.dumps(rec, indent=2) + '\n').encode()
        (out / 'inspection.json').write_bytes(data)
        print(json.dumps({'path': str(out / 'inspection.json'), **digest(data),
                          'state': rec['state'], 'diagnostic': rec.get('diagnostic'),
                          'lock': rec.get('lock'), 'attempts': [
                              {k: item.get(k) for k in ('label', 'state', 'commands', 'inputs_equal',
                                                       'current_runners_equal', 'prior_equal', 'receipt_stayed_equal')}
                              for item in rec['attempts']], 'native_commands': []}, indent=2))
    return 0 if rec['state'] == 'INSPECTED_NO_NATIVE' else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Foreground parent verification with a bounded decision interval under the compile lock.

This helper never accesses GitHub. The coordinator supplies an already
synchronized parent in a local atomic control file. After each actual build,
the helper allows at most 60 seconds for an explicit release, abort, or another
parent build. At most four builds run in this invocation. Nothing is scheduled
and no agent or future wake is created.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def atomic_json(path, value):
    temporary = path.with_name(path.name + '.next')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    os.replace(temporary, path)


def hashes(root, modules):
    result = {}
    pending = list(modules)
    while pending:
        module = pending.pop()
        if not module.startswith('CriticalEmbedding'):
            continue
        key = module.replace('.', '/') + '.lean'
        if key in result:
            continue
        data = (root / key).read_bytes()
        result[key] = hashlib.sha256(data).hexdigest()
        pending += re.findall(r'^(?:public )?import (\S+)', data.decode(), re.M)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('prefix')
    parser.add_argument('modules', nargs='+')
    parser.add_argument('--lean-bin', required=True)
    parser.add_argument('--control-file', required=True)
    parser.add_argument('--state-file', required=True)
    args = parser.parse_args()
    if not re.fullmatch('[A-Za-z0-9_-]+', args.prefix):
        raise ValueError('The receipt prefix must be a fresh simple name')
    own = Path(__file__).resolve().parent
    root = own.parents[1]
    control = Path(args.control_file)
    state = Path(args.state_file)
    env = os.environ.copy()
    env['PATH'] = args.lean_bin + os.pathsep + env['PATH']
    env['LEAN_NUM_THREADS'] = '1'
    command = ['lake', 'build', *args.modules]
    loaded_script_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    received_signal = 0

    def interrupt(signum, _frame):
        nonlocal received_signal
        received_signal = signum
        raise KeyboardInterrupt

    signal.signal(signal.SIGINT, interrupt)
    signal.signal(signal.SIGTERM, interrupt)
    queued = now()
    atomic_json(state, {'phase': 'queued', 'queue_entered_utc': queued})
    with open('/workspace/shared/critical-lean-build.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        acquired = now()
        instruction = json.loads(control.read_text())
        for attempt in range(1, 5):
            parent = instruction.get('parent_sha', '')
            sequence = instruction.get('sequence')
            if instruction.get('action') != 'build' or type(sequence) is not int or not re.fullmatch('[0-9a-f]{40}', parent):
                atomic_json(state, {'phase': 'invalid_control', 'end_utc': now()})
                return 125
            label = args.prefix + '-r' + str(attempt)
            logfile = own / 'logs' / (label + '.log')
            receiptfile = own / 'logs' / (label + '.json')
            if logfile.exists() or receiptfile.exists():
                atomic_json(state, {'phase': 'existing_receipt', 'label': label, 'end_utc': now()})
                return 125
            atomic_json(state, {'phase': 'building', 'sequence': sequence,
                               'parent_sha': parent, 'label': label, 'start_utc': now()})
            print('BUILD_START ' + label + ' ' + parent, flush=True)
            script_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
            if script_hash != loaded_script_hash:
                atomic_json(state, {'phase': 'runner_changed_before_build', 'end_utc': now()})
                return 126
            receipt = {'cwd': str(root), 'argv': command, 'queue_entered_utc': queued,
                'lock_acquired_utc': acquired, 'start_utc': now(), 'lean_bin': args.lean_bin,
                'selected_parent_sha': parent, 'control_sequence': sequence,
                'decision_interval_seconds': 60, 'maximum_builds_in_invocation': 4,
                'runner_source_sha256_before': script_hash,
                'source_sha256_before': hashes(root, args.modules)}
            begin = time.monotonic()
            with logfile.open('x') as log:
                process = None
                cleanup_needed = False
                cleanup_complete = True
                try:
                    process = subprocess.Popen(command, cwd=root, env=env, stdout=log,
                        stderr=subprocess.STDOUT, start_new_session=True)
                    code = process.wait(timeout=180)
                except subprocess.TimeoutExpired:
                    code = 124
                    cleanup_needed = True
                except KeyboardInterrupt:
                    code = 128 + (received_signal or signal.SIGINT)
                    cleanup_needed = True
                finally:
                    if cleanup_needed and process is not None:
                        signal.signal(signal.SIGINT, signal.SIG_IGN)
                        signal.signal(signal.SIGTERM, signal.SIG_IGN)
                        try:
                            os.killpg(process.pid, signal.SIGTERM)
                        except ProcessLookupError:
                            pass
                        try:
                            process.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            pass
                        # A reaped Lake leader does not by itself prove its workers have exited.
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        try:
                            process.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            cleanup_complete = False
                        signal.signal(signal.SIGINT, interrupt)
                        signal.signal(signal.SIGTERM, interrupt)
            receipt.update(exit_code=code, end_utc=now(), command_seconds=time.monotonic() - begin,
                process_returncode=process.returncode if process is not None else None,
                process_group_cleanup_complete=cleanup_complete,
                source_sha256_after=hashes(root, args.modules),
                runner_source_sha256_after=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                log_sha256=hashlib.sha256(logfile.read_bytes()).hexdigest())
            receipt['sources_unchanged'] = receipt['source_sha256_before'] == receipt['source_sha256_after']
            receipt['runner_unchanged'] = receipt['runner_source_sha256_before'] == receipt['runner_source_sha256_after']
            atomic_json(receiptfile, receipt)
            if code != 0 or not cleanup_complete or not receipt['sources_unchanged'] or not receipt['runner_unchanged']:
                atomic_json(state, {'phase': 'failed', 'label': label, 'parent_sha': parent,
                                   'exit_code': code, 'end_utc': now()})
                return code if code != 0 else 126
            atomic_json(state, {'phase': 'awaiting_decision', 'sequence': sequence,
                'parent_sha': parent, 'label': label, 'exit_code': code, 'end_utc': now()})
            print('BUILD_DONE ' + label + ' ' + parent, flush=True)
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                following = json.loads(control.read_text())
                if following.get('sequence') != sequence:
                    if (type(following.get('sequence')) is not int or following['sequence'] <= sequence
                            or following.get('action') not in ['build', 'release', 'abort']
                            or following.get('ack_label') != label
                            or following.get('ack_parent_sha') != parent):
                        atomic_json(state, {'phase': 'invalid_decision', 'label': label, 'end_utc': now()})
                        return 125
                    if following['action'] in ['release', 'abort']:
                        phase = 'released' if following['action'] == 'release' else 'aborted'
                        atomic_json(state, {'phase': phase, 'label': label,
                                           'parent_sha': parent, 'end_utc': now()})
                        return 0 if phase == 'released' else 1
                    instruction = following
                    break
                time.sleep(0.2)
            else:
                atomic_json(state, {'phase': 'decision_timeout', 'label': label,
                                   'parent_sha': parent, 'end_utc': now()})
                return 124
        atomic_json(state, {'phase': 'maximum_builds_reached', 'end_utc': now()})
        return 125


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Acquire the compile slot, then accept a freshly synchronized parent SHA.

This is a single foreground verification command. It neither schedules work nor
updates a remote ref. A bounded stdin handshake keeps the chosen parent fresh
without holding a stale main revision throughout the compile queue.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import sys

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def hashes(root, modules):
    found = {}
    pending = list(modules)
    while pending:
        mod = pending.pop()
        if not mod.startswith('CriticalEmbedding'):
            continue
        path = root / (mod.replace('.', '/') + '.lean')
        key = str(path.relative_to(root))
        if key in found:
            continue
        data = path.read_bytes()
        found[key] = hashlib.sha256(data).hexdigest()
        pending.extend(re.findall(r'^(?:public )?import (\S+)', data.decode(), re.M))
    return found

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('label')
    parser.add_argument('modules', nargs='+')
    parser.add_argument('--lean-bin', required=True)
    parser.add_argument('--prepared-parent-file',
                        help='Read a fully synchronized parent checkpoint after acquiring the slot')
    args = parser.parse_args()
    own = Path(__file__).resolve().parent
    root = own.parents[1]
    logs = own / 'logs'
    logs.mkdir(exist_ok=True)
    env = os.environ.copy()
    env['PATH'] = args.lean_bin + os.pathsep + env['PATH']
    env['LEAN_NUM_THREADS'] = '1'
    cmd = ['lake', 'build', *args.modules]
    receipt = {'cwd': str(root), 'argv': cmd, 'start_utc': now(),
               'lean_bin': args.lean_bin}
    with open('/workspace/shared/critical-lean-build.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt['lock_acquired_utc'] = now()
        if args.prepared_parent_file:
            instruction = json.loads(Path(args.prepared_parent_file).read_text())
            receipt['prepared_parent_file'] = args.prepared_parent_file
            print('BUILD_START ' + instruction.get('parent_sha', ''), flush=True)
        else:
            print('LOCK_READY', flush=True)
            if not select.select([sys.stdin], [], [], 60)[0]:
                print('HANDSHAKE_TIMEOUT', flush=True)
                return 124
            instruction = json.loads(sys.stdin.readline())
        parent = instruction.get('parent_sha', '')
        if instruction.get('action') != 'build' or not re.fullmatch('[0-9a-f]{40}', parent):
            print('ABORTED_BEFORE_BUILD', flush=True)
            return 125
        receipt['selected_parent_sha'] = parent
        receipt['source_sha256_before'] = hashes(root, args.modules)
        receipt['command_start_utc'] = now()
        logfile = logs / (args.label + '.log')
        with logfile.open('w') as log:
            process = subprocess.Popen(cmd, cwd=root, env=env, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=180)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGTERM)
                process.wait(timeout=5)
                code = 124
        receipt['end_utc'] = now()
        receipt['exit_code'] = code
        receipt['source_sha256_after'] = hashes(root, args.modules)
        receipt['sources_unchanged'] = receipt['source_sha256_before'] == receipt['source_sha256_after']
        receipt['log_sha256'] = hashlib.sha256(logfile.read_bytes()).hexdigest()
        (logs / (args.label + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
    print('BUILD_DONE ' + json.dumps(receipt), flush=True)
    return code if receipt['sources_unchanged'] else 126

if __name__ == '__main__':
    sys.exit(main())

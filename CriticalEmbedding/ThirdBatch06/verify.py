#!/usr/bin/env python3
"""Serialize actual native checks and preserve their unedited output."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('label')
parser.add_argument('command', nargs=argparse.REMAINDER)
args = parser.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[1]
record = here / 'verification' / 'attempts'
record.mkdir(parents=True, exist_ok=True)
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
stem = record / (stamp + '-' + args.label)
log_path = Path(str(stem) + '.log')
json_path = Path(str(stem) + '.json')
env = os.environ.copy()
env['PATH'] = '/workspace/shared/lean-4.35.0/bin:' + env['PATH']
command = args.command
if command and command[0] == '--':
    command = command[1:]
sources = sorted(here.glob('*.lean'))
def hashes():
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
before = hashes()
lock_path = Path('/workspace/shared/critical-lean-build.lock')
lock_path.parent.mkdir(parents=True, exist_ok=True)
print('waiting for shared build lock:', args.label, flush=True)
with lock_path.open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    print('running:', ' '.join(command), flush=True)
    start = time.monotonic()
    with log_path.open('wb') as log:
        process = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    fcntl.flock(lock, fcntl.LOCK_UN)
data = {'command': command, 'cwd': str(root), 'exit_code': process.returncode,
        'elapsed_seconds': elapsed, 'source_sha256_before': before,
        'source_sha256_after': hashes(), 'raw_log': str(log_path.relative_to(root)),
        'lock': str(lock_path)}
json_path.write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps(data, ensure_ascii=False), flush=True)
print(log_path.read_text(), flush=True)
raise SystemExit(process.returncode)

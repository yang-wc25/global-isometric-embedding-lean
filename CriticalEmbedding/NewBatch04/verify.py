#!/usr/bin/env python3
"""Serial, logged verification of the isolated B04 sources; never changes dependencies."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('label')
    parser.add_argument('module', nargs='?')
    parser.add_argument('--build', action='store_true')
    parser.add_argument('--also', action='append', default=[],
                        help='Additional module target, allowed only with --build')
    parser.add_argument('--direct', action='store_true',
                        help='Invoke the same Lean kernel directly with the pinned package paths')
    parser.add_argument('--strict', action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument('--timeout', type=float, default=75,
                        help='Per-command timeout after acquiring the shared compile lock')
    parser.add_argument('--lean-bin', default=os.environ.get('B04_LEAN_BIN', ''))
    args = parser.parse_args()
    if args.also and not args.build:
        parser.error('--also requires --build')
    own = Path(__file__).resolve().parent
    root = own.parents[1]
    logs = own / 'logs'
    logs.mkdir(exist_ok=True)
    env = os.environ.copy()
    if args.lean_bin:
        env['PATH'] = args.lean_bin + os.pathsep + env['PATH']
    env['LEAN_NUM_THREADS'] = '1'
    source = None
    if args.build:
        cmd = ['lake', 'build'] + ([args.module] if args.module else []) + args.also
    else:
        if not args.module:
            parser.error('module is required except for the default build')
        source = root / (args.module.replace('.', '/') + '.lean')
        output = root / '.lake/build/lib/lean' / (args.module.replace('.', '/') + '.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = (['lean'] if args.direct else ['lake', 'env', 'lean']) + ['-j', '1']
        if args.strict:
            cmd += ['-DwarningAsError=true']
        cmd += ['-o', str(output.relative_to(root)), str(source.relative_to(root))]
    if args.direct:
        leanpaths = [root / '.lake/build/lib/lean'] + sorted(
            p / '.lake/build/lib/lean' for p in (root / '.lake/packages').iterdir())
        env['LEAN_PATH'] = os.pathsep.join(str(p) for p in leanpaths)
    receipt = {'cwd': str(root), 'argv': cmd, 'start_utc': utc(),
               'lean_bin': args.lean_bin, 'source_sha256_before': sha(source) if source else None}
    if args.direct:
        receipt['LEAN_PATH'] = env['LEAN_PATH']
    lockpath = Path('/workspace/shared/critical-lean-build.lock')
    lockpath.parent.mkdir(parents=True, exist_ok=True)
    with lockpath.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt['lock_acquired_utc'] = utc()
        receipt['queued_source_sha256'] = receipt['source_sha256_before']
        receipt['source_sha256_before'] = sha(source) if source else None
        logpath = logs / (args.label + '.log')
        with logpath.open('w') as log:
            process = subprocess.Popen(cmd, cwd=root, env=env, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            try:
                exit_code = process.wait(timeout=args.timeout)
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as exc:
                receipt['interrupted'] = type(exc).__name__
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                exit_code = 124 if isinstance(exc, subprocess.TimeoutExpired) else 130
        receipt.update(end_utc=utc(), exit_code=exit_code,
                       source_sha256_after=sha(source) if source else None,
                       log_sha256=sha(logpath))
        (logs / (args.label + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, ensure_ascii=False))
    tail = logpath.read_text()[-9000:]
    if tail:
        print(tail)
    return exit_code

if __name__ == '__main__':
    sys.exit(main())

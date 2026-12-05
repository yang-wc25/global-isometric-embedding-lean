#!/usr/bin/env python3
"""Verify the recorded continuation batch against its exact source hashes.

Run from a checkout whose Lake toolchain is available on PATH.  The root
build remains the root build: passing it does not turn the target Prop into
a theorem.  Each selected file is also checked directly by Lean.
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

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--manifest', default='continuation-batch-1.json')
parser.add_argument('--stage', required=True)
args = parser.parse_args()
manifest = json.loads((BASE / args.manifest).read_text())
output = BASE / 'logs' / 'continuation-2026-12-05' / args.stage
output.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
env['GIT_TERMINAL_PROMPT'] = '0'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
results = []

def code_only(text):
    """Remove nested Lean comments and string contents before the source scan."""
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i):
            depth = 1; i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            out.append(' '); i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1; break
                else:
                    i += 1
        else:
            out.append(text[i]); i += 1
    return ''.join(out)

for item in manifest['files']:
    p = ROOT / item['path']
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    if digest != item['sha256']:
        raise SystemExit('Source changed before verification: ' + item['path'])
    if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|constant)\s', code_only(p.read_text()), re.M):
        raise SystemExit('Forbidden placeholder or axiom declaration: ' + item['path'])

def run(name, command, timeout):
    log = output / (name + '.log')
    start = time.monotonic()
    with log.open('w') as out:
        out.write('UTC: ' + datetime.datetime.now(datetime.timezone.utc).isoformat() + '\n')
        out.write('COMMAND: ' + ' '.join(command) + '\n\n')
        out.flush()
        proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=out,
                                stderr=subprocess.STDOUT, start_new_session=True)
        try:
            status = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            status = 124
            os.killpg(proc.pid, signal.SIGTERM)
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=3)
        out.write('\nEXIT_STATUS=' + str(status) + '\n')
        out.write('ELAPSED_SECONDS=' + str(round(time.monotonic() - start, 3)) + '\n')
    text = log.read_text()
    axioms = []
    pattern = r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms"
    for match in re.finditer(pattern, text):
        declaration = match.group(1) or match.group(3)
        raw = match.group(2) or ''
        names = [s.strip() for s in raw.split(',') if s.strip()]
        axioms.append({'declaration': declaration, 'axioms': names})
        if not set(names) <= allowed:
            status = 90
    if 'sorryAx' in text:
        status = 90
    results.append({'name': name, 'command': command, 'status': status,
                    'log': str(log.relative_to(ROOT)), 'axioms': axioms})
    (output / 'results.json').write_text(json.dumps({'stage': args.stage,
        'base_main': manifest['base_main'], 'paper_commit': manifest['paper_commit'],
        'files': manifest['files'], 'results': results}, indent=2) + '\n')
    print(name + ': EXIT_STATUS=' + str(status), flush=True)
    if status:
        print(text[-12000:], flush=True)
        raise SystemExit(status)

lock_name = env.get('SIGNED_PENCILS_BUILD_LOCK',
    '/workspace/shared/critical-lean-build.lock' if Path('/workspace/shared').is_dir()
    else str(ROOT / '.lake/signedpencils-verify.lock'))
with open(lock_name, 'a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    run('lake-build', ['lake', 'build'], 600)
    modules = [x['path'][:-5].replace('/', '.') for x in manifest['files']]
    run('lake-build-selected', ['lake', 'build'] + modules, 900)
    for i, item in enumerate(manifest['files']):
        run(str(i + 1).zfill(2) + '-' + Path(item['path']).stem,
            ['lake', 'env', 'lean', '-j1', item['path']], 120)
    expected = manifest.get('public_declarations', manifest.get('public_theorems', []))
    actual = [x['declaration'] for x in results[-1]['axioms']]
    if len(actual) != len(set(actual)) or set(actual) != set(expected):
        raise SystemExit('The final audit declaration list does not exactly match the manifest')
    unchanged = all(hashlib.sha256((ROOT / item['path']).read_bytes()).hexdigest()
        == item['sha256'] for item in manifest['files'])
    if not unchanged:
        raise SystemExit('A recorded source changed during verification')
    (output / 'audit-completeness.json').write_text(json.dumps({
        'expected': expected, 'actual': actual, 'exact_match': True,
        'axioms': sorted({a for item in results[-1]['axioms'] for a in item['axioms']}),
        'source_hashes_unchanged': unchanged
    }, indent=2) + '\n')
    fcntl.flock(lock, fcntl.LOCK_UN)
print('VERIFICATION_COMPLETE=' + args.stage)

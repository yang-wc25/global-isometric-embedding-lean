#!/usr/bin/env python3
"""Collect actual current-source evidence for explicitly registered B08 scopes.

This does not run Lean. A pending command, a changed imported owned source,
an incomplete query set, or a missing real Lake result prevents a checkpoint.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[3]
OWNED = ROOT / 'CriticalEmbedding/NewBatch08'
VALIDATION = OWNED / 'Validation'
SCOPES = {
    'continuation': (20, ['MultiplierChecks', 'MultiplierFamilyChecks']),
    'covector': (7, ['CovectorCutoffChecks']),
    'grid': (4, ['NativeGridCountingChecks']),
    'forcing': (2, ['ForcingSupportedCutoffChecks']),
    'kernel': (1, ['ObservationKernelCutoffChecks']),
    'hermitian': (1, ['HermitianKernelCutoffChecks']),
    'center': (2, ['ContinuousCenterEnvelopeChecks']),
    'moving': (3, ['ForcingSupportedCutoffJetsChecks']),
    'centerkernel': (1, ['HermitianCenterIntegralChecks']),
    'observer': (1, ['ObserverCenterDerivativeChecks']),
    'annulus': (2, ['ForcingSupportedCutoffAnnulusChecks']),
    'mapped': (3, ['MappedGridCountingChecks']),
}
parser = argparse.ArgumentParser()
parser.add_argument('scopes', nargs='+', choices=SCOPES)
parser.add_argument('--output', required=True)
args = parser.parse_args()
assert len(args.scopes) == len(set(args.scopes)), 'Repeated scope'

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def namespace(name):
    return name if name.startswith('CriticalEmbedding.') else 'CriticalEmbedding.NewBatch08.' + name

rows = []
for scope in args.scopes:
    inventory_path = VALIDATION / (scope + '-source-inventory.json')
    inventory = json.loads(inventory_path.read_text())
    assert inventory['scope'] == scope and not inventory['forbidden_source_tokens']
    assert sum(len(r['public_declarations']) for r in inventory['modules']) == SCOPES[scope][0], scope
    rows.extend(inventory['modules'])
sources = {r['path']: r['sha256'] for r in rows}
assert len(sources) == len(rows), 'Duplicate source in scopes'
for path, digest in sources.items(): assert sha(ROOT / path) == digest, path

owned_hashes = {str(p.relative_to(ROOT)): sha(p) for p in OWNED.rglob('*.lean')}
imports = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(CriticalEmbedding\.NewBatch08\.[\w.]+)', re.M)
def owned_import_closure(path, seen=None):
    seen = set() if seen is None else seen
    if path in seen: return seen
    seen.add(path)
    for module in imports.findall((ROOT / path).read_text()):
        child = module.replace('.', '/') + '.lean'
        assert child in owned_hashes, child
        owned_import_closure(child, seen)
    return seen

attempts = []
for path in sorted((VALIDATION / 'attempts').glob('*.json')):
    try: data = json.loads(path.read_text())
    except json.JSONDecodeError: continue
    if isinstance(data, dict) and isinstance(data.get('command'), list):
        attempts.append((path, data))

def source_matches(data, path):
    return (data.get('source_sha256_before', {}).get(path) == owned_hashes[path]
            and data.get('source_sha256_after', {}).get(path) == owned_hashes[path])

def success_matches(data, paths):
    return data.get('exit_code') == 0 and all(source_matches(data, p) for p in paths)

def checked_receipt(path, data):
    log = path.with_suffix('.log')
    assert log.is_file() and sha(log) == data['log_sha256'], str(path)
    text = log.read_bytes().decode('utf-8')
    assert text.endswith('PROCESS_EXIT=0\n'), str(log)
    return {'receipt': str(path.relative_to(ROOT)), 'receipt_sha256': sha(path),
            'log': str(log.relative_to(ROOT)), 'log_sha256': sha(log),
            'command': data['command'], 'exit_code': data['exit_code'],
            'seconds': data.get('seconds'), 'queued_utc': data.get('utc'),
            'started_utc': data.get('started_utc')}

strict = []
strict_map = {}
for source in sources:
    closure = owned_import_closure(source)
    candidates = [(p, a) for p, a in attempts
                  if a['command'][-1:] == [source]
                  and '-DwarningAsError=true' in a['command']
                  and success_matches(a, closure)]
    assert candidates, 'No actual current-source strict success: ' + source
    value = checked_receipt(*candidates[-1])
    value['current_owned_import_closure_sha256'] = {p: owned_hashes[p] for p in sorted(closure)}
    strict.append(value)
    strict_map[source] = value

public = [(namespace(d['name']), d['kind']) for r in rows for d in r['public_declarations']]
assert len(public) == len({n for n, _ in public})
checks = ['CriticalEmbedding/NewBatch08/' + name + '.lean'
          for scope in args.scopes for name in SCOPES[scope][1]]
query_rows = []
query_names = []
axiom_union = set()
for check in checks:
    source_row = next(r for r in rows if r['path'] == check)
    expected = [namespace(n) for n in source_row['axiom_queries']]
    log = (ROOT / strict_map[check]['log']).read_bytes().decode('utf-8')
    with_axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    without_axioms = re.findall(r"'([^']+)' does not depend on any axioms", log)
    actual = [n for n, _ in with_axioms] + without_axioms
    assert len(actual) == len(set(actual)) == len(expected), check
    assert set(actual) == set(expected), check
    by_name = {n: sorted(a.strip() for a in body.split(',') if a.strip())
               for n, body in with_axioms}
    by_name.update({n: [] for n in without_axioms})
    for name in expected:
        axioms = by_name[name]
        assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
        axiom_union.update(axioms)
        query_rows.append({'declaration': name, 'axioms': axioms, 'check': check})
    query_names.extend(expected)
assert len(query_names) == len(set(query_names)) == len(public), 'Missing or duplicated query'
assert set(query_names) == {n for n, _ in public}, 'Query set differs from public declarations'

targets = {p.removesuffix('.lean').replace('/', '.') for p in checks} | {'CriticalEmbedding'}
lake = [(p, a) for p, a in attempts if a['command'][:2] == ['lake', 'build']
        and targets <= set(a['command'][2:]) and success_matches(a, sources)]
assert lake, 'No actual current-source combined Lake success'
lake_record = checked_receipt(*lake[-1])
text = (ROOT / lake_record['log']).read_bytes().decode('utf-8')
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)', text)
assert jobs, 'Missing real Lake completion line'

result = {
    'scopes': args.scopes, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope_note': 'Registered auxiliary statements only. The exact global Theorem 1 remains open.',
    'main_theorem_proved': False, 'source_sha256': sources,
    'public_theorems': sum(kind in {'theorem', 'lemma'} for _, kind in public),
    'public_definitions': sum(kind in {'def', 'abbrev', 'structure'} for _, kind in public),
    'queried_declarations': query_rows, 'axiom_union': sorted(axiom_union),
    'strict_source_receipts': strict, 'actual_lake_receipt': lake_record,
    'actual_lake_jobs': int(jobs[-1]),
    'actual_scoped_attempts_including_failures': [
        {'receipt': str(p.relative_to(ROOT)), 'exit_code': a.get('exit_code'),
         'log_sha256': a.get('log_sha256')}
        for p, a in attempts if a['command'][-1:] and a['command'][-1] in sources],
    'collector_sha256': sha(Path(__file__))}
Path(args.output).write_text(json.dumps(result, indent=2, ensure_ascii=False) + chr(10))
print(json.dumps({'scopes': args.scopes, 'sources': len(sources), 'public_declarations': len(public),
                  'actual_lake_jobs': int(jobs[-1]), 'axioms': sorted(axiom_union)}))

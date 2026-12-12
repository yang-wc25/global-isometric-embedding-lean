"""Verify one registered attempt under the single external compiler flock."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

scratch = Path(__file__).resolve().parent
repo = scratch.parent / 'repo'
root = repo / 'CriticalEmbedding/NewBatch05'
receipts = root / 'verification'
mathlib = repo / '.lake/packages/mathlib'
model = 'Mathlib/Topology/VectorBundle/Riemannian'
paths = {'source': mathlib / (model + '.lean'),
         'object': mathlib / '.lake/build/lib/lean' / (model + '.olean'),
         'plan': root / 'OPERATOR_NORM_CONTINUITY_PLAN.md', 'pins': repo / 'lake-manifest.json'}
frozen = {'source': '0843d63047ded5737ec11933b101f258748f6efa8a31c4934893d044ff44b2e5',
          'object': '36f46b280575b96c248f5ee3f01e4ee8cbeefb321034f248aad4a942d8132e77',
          'plan': '633df50990817c0e3984100590ba5918e1a934b85ae2d26dd32f20b4d79cd2bb',
          'pins': 'dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329'}
source = root / 'OperatorNormContinuity.lean'
reader = scratch / 'OperatorNormContinuityImport.lean'
obj = repo / '.lake/build/lib/lean' / source.relative_to(repo).with_suffix('.olean')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

stage, grade = sys.argv[1:3]
assert stage == 'reader' and grade.isdigit()
subspace = 'Mathlib/Analysis/InnerProductSpace/Subspace'
paths.update({'subspace_source': mathlib / (subspace + '.lean'),
              'subspace_object': mathlib / '.lake/build/lib/lean' / (subspace + '.olean')})
frozen.update({'subspace_source': 'f8aee306655d3a872a3b7dab813611eb9658ccced082067111a7eb88285fdb8b',
               'subspace_object': '501087a9f5e71f8ae96cf640586594526e002488808032141fd263e98e145030'})
entry = source if stage == 'source' else reader
snapshot = receipts / 'attempt-sources' / ('OperatorNormContinuity' + ('Reader' if stage == 'reader' else '') + '-' + grade + '.lean.snapshot')
stem = receipts / ('operator-norm-continuity-' + stage + '-' + grade)
log = stem.with_suffix('.log')
receipt = stem.with_suffix('.json')
assert not any(p.exists() for p in (snapshot, log, receipt))
inputs = {k: digest(p) for k, p in paths.items()}
assert inputs == frozen
before = {'source': digest(source), 'reader': digest(reader), 'object': digest(obj)}
assert (before['object'] is None) == (stage == 'source')
snapshot.write_bytes(entry.read_bytes())
cmd = ['/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean', '-j1', '-DwarningAsError=true']
cmd += ['-o', str(obj), str(source.relative_to(repo))] if stage == 'source' else [str(reader)]
roots = [repo, *sorted(p for p in (repo / '.lake/packages').iterdir() if p.is_dir())]
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(str(p / '.lake/build/lib/lean') for p in roots))
start = time.monotonic()
with log.open('xb') as handle:
    rc = subprocess.run(cmd, cwd=repo, env=env, stdout=handle, stderr=subprocess.STDOUT).returncode
after = {'source': digest(source), 'reader': digest(reader), 'object': digest(obj)}
result = {'cwd': str(repo), 'command': cmd, 'outer_flock': '/workspace/shared/critical-lean-build.lock',
          'source_sha256': before['source'], 'reader_sha256': before['reader'],
          'snapshot': str(snapshot.relative_to(repo)), 'snapshot_sha256': digest(snapshot),
          'object_before': before['object'], 'object_after': after['object'], 'inputs': inputs,
          'inputs_after': {k: digest(p) for k, p in paths.items()}, 'exit_code': rc,
          'elapsed_seconds': time.monotonic() - start, 'raw_log_sha256': digest(log)}
with receipt.open('x') as handle:
    json.dump(result, handle, indent=2)
    handle.write('\n')
assert before['source'] == after['source'] and before['reader'] == after['reader'] and result['inputs_after'] == inputs
print(stage, grade, rc, result['elapsed_seconds'], result['raw_log_sha256'])
print(log.read_text()[-10000:])
sys.exit(rc)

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
source = root / 'ChecksMaterialOperatorNorm.lean'
reader = scratch / 'ChecksMaterialOperatorNormImport.lean'
output_root = scratch / 'verified-material-operator-norm-c1'
obj = output_root / source.relative_to(repo).with_suffix('.olean')
obj.parent.mkdir(parents=True, exist_ok=True)
paths = {'UT35_source': root / 'OperatorNormContinuity.lean',
         'UT35_object': repo / '.lake/build/lib/lean/CriticalEmbedding/NewBatch05/OperatorNormContinuity.olean',
         'plan': root / 'MATERIAL_OPERATOR_NORM_CONSUMER_PLAN.md', 'pins': repo / 'lake-manifest.json',
         'toolchain': repo / 'lean-toolchain', 'registration': receipts / 'material-operator-norm-consumer-registration-01.json'}
frozen = {'UT35_source': '0acf599f255d1ee7ed7a2a025a0b5703c5e26c747efc2f354986aab5f214d283',
          'UT35_object': '57f0d705754a3857e13629155f381fec2aba675271861503cf9062c5c8bf1ab4',
          'plan': '832f41eaf4228bb78d19d93dc29d7541aaa7f9dd96344b5c6a08acc4ea3f9b52',
          'pins': 'dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329',
          'toolchain': 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
          'registration': 'e407e799e0945a824511fcf20bc06251cd90aff86adbc5ca2085410374212fc4'}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

stage, grade = sys.argv[1:3]
assert stage in ('source', 'reader') and grade.isdigit()
entry = source if stage == 'source' else reader
snapshot = receipts / 'attempt-sources' / ('ChecksMaterialOperatorNormC1' + ('Reader' if stage == 'reader' else '') + '-' + grade + '.lean.snapshot')
stem = receipts / ('material-operator-norm-c1-' + stage + '-' + grade)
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
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([str(output_root), *(str(p / '.lake/build/lib/lean') for p in roots)]))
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

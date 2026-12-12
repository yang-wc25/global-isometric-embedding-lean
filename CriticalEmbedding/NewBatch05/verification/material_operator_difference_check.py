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
reader = scratch / 'ChecksMaterialOperatorNormFullImport.lean'
output_root = repo / '.lake/build/lib/lean'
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

for name, rel, sha in [
    ('UT36_source','CriticalEmbedding/NewBatch05/PullbackHomAtlas.lean','eb735d64762a484c8ab0dd39299f799b98ced09ce724ede4d61c62a76112db40'),
    ('UT36_object','.lake/build/lib/lean/CriticalEmbedding/NewBatch05/PullbackHomAtlas.olean','e46cc66189bd4b8815ff28560ce0df569034ed2ee5d4151f347b0bfcfe5bef99'),
    ('UT11_source','CriticalEmbedding/NewBatch05/PullbackKernelAtlas.lean','1d2bbded657696edc23f8015b4efb417f670d9c6b7a42c1930a2d3d701085321'),
    ('UT11_object','.lake/build/lib/lean/CriticalEmbedding/NewBatch05/PullbackKernelAtlas.olean','8b8cca522e19edc7979659f48c35fad1b635d322ce31e0ac57e0448e97b5c336'),
    ('ContMDiffSection_source','.lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean','38dbc0e533de0143f706920f672a4fa859c6cb05317aeb436fd4cedd5a9051bd'),
    ('ContMDiffSection_object','.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.olean','72f7d1b7df6a5d34123f66b3a5bdc14e411653463069723dc144d5a37dbd756c'),
    ('C2_plan','CriticalEmbedding/NewBatch05/MATERIAL_OPERATOR_DIFFERENCE_PLAN.md','ec95d7cce7bb4c77f738102af3f2c966f0378ed226d50badc25da55bafe644ad'),
    ('C2_registration','CriticalEmbedding/NewBatch05/verification/material-operator-difference-registration-01.json','88f5d4336e5f8afabcf68c6fdfa9fc4dee0045d41d37cceb054ca6e558c08be6'),
    ('C1_historical_source','CriticalEmbedding/NewBatch05/verification/attempt-sources/ChecksMaterialOperatorNormC1-02.lean.snapshot','c381cd296c81b7b69151373fe957cc8061f0359d1de5d2a392d81edcb21c1ebd'),
    ('C1_historical_object','../agent_theorem_proof/verified-material-operator-norm-c1/CriticalEmbedding/NewBatch05/ChecksMaterialOperatorNorm.olean','9f1f7448d4c98543f815048ccab0f26d98f1c3103eef27cc5cc075b8d94b3014')]:
    paths[name] = repo / rel
    frozen[name] = sha

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

stage, grade = sys.argv[1:3]
assert stage in ('source', 'reader') and grade.isdigit()
entry = source if stage == 'source' else reader
snapshot = receipts / 'attempt-sources' / ('ChecksMaterialOperatorNormC2' + ('Reader' if stage == 'reader' else '') + '-' + grade + '.lean.snapshot')
stem = receipts / ('material-operator-difference-' + stage + '-' + grade)
log = stem.with_suffix('.log')
receipt = stem.with_suffix('.json')
assert not any(p.exists() for p in (snapshot, log, receipt))
inputs = {k: digest(p) for k, p in paths.items()}
assert inputs == frozen
before = {'source': digest(source), 'reader': digest(reader), 'object': digest(obj)}
if stage == 'reader':
    good = [json.loads(p.read_text()) for p in receipts.glob('material-operator-difference-source-*.json')]
    assert any(x['exit_code'] == 0 and x['object_after'] == before['object'] and x['source_sha256'] == before['source'] for x in good)
elif grade == '01':
    assert before['object'] == frozen['C1_historical_object']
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
          'lean_path': env['LEAN_PATH'], 'source_sha256': before['source'], 'reader_sha256': before['reader'],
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

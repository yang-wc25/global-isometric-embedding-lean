from pathlib import Path
import datetime, hashlib, json, os, subprocess, time

root = Path('/workspace/scratch/b3e2c98215a8/repo')
v = root / 'CriticalEmbedding/NewBatch05/verification'
tag = 'metric-kernel-extension-dependency-01'
log, receipt = v / (tag + '.log'), v / (tag + '.json')
assert not log.exists() and not receipt.exists()
runtime = Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin')
env = os.environ.copy()
env['PATH'] = str(runtime) + os.pathsep + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
module = 'CriticalEmbedding.Foundations.Phase1.KernelLift'
source = root / 'CriticalEmbedding/Foundations/Phase1/KernelLift.lean'
target = root / '.lake/build/lib/lean/CriticalEmbedding/Foundations/Phase1/KernelLift.olean'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source) == '8f4a67042fd79264d090a6d72d151a13e3705fe2a929383d1cc1cd3579ce9294'
assert not target.exists()
protected = [source]
for n in ['KernelSubbundle', 'BundleMetricProjection', 'ModelTransport', 'BundleHomOperations']:
    protected.extend([root / 'CriticalEmbedding/Foundations/Phase1' / (n + '.lean'),
                      root / '.lake/build/lib/lean/CriticalEmbedding/Foundations/Phase1' / (n + '.olean')])
before = {str(p.relative_to(root)): sha(p) for p in protected}
version = subprocess.run([str(runtime / 'lean'), '--version'], cwd=root, env=env,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
assert version.returncode == 0 and '4.35.0' in version.stdout
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version.stdout
cmd = ['lake', '--no-cache', 'build', '+' + module + ':leanArts']
record = {'module': module, 'command': cmd, 'cwd': str(root),
          'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'lock': '/workspace/shared/critical-lean-build.lock',
          'runtime_version_exit': version.returncode, 'runtime_version_output': version.stdout,
          'source_expected_git_blob': 'd35287772137295745ffe73082429163b1705761',
          'baseline_commit': 'eee0302663d4934380f7cd3889fb1510be69f28b',
          'source_and_protected_objects_before': before,
          'target_existed_before': False}
start = time.monotonic()
with log.open('w') as out:
    result = subprocess.run(cmd, cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
record.update(exit_code=result.returncode, elapsed_seconds=time.monotonic()-start,
              log_sha256=sha(log), source_and_protected_objects_after={str(p.relative_to(root)): sha(p) for p in protected})
record['source_and_protected_objects_unchanged'] = before == record['source_and_protected_objects_after']
artifacts = []
for parent in [root / '.lake/build/lib/lean/CriticalEmbedding/Foundations/Phase1',
               root / '.lake/build/ir/CriticalEmbedding/Foundations/Phase1']:
    artifacts.extend(p for p in parent.glob('KernelLift.*') if p.is_file())
record['produced_artifacts'] = {str(p.relative_to(root)): {'sha256': sha(p), 'bytes': p.stat().st_size}
                                for p in sorted(artifacts)}
record['target_exists_after'] = target.exists()
record['target_sha256'] = sha(target) if target.exists() else None
record['trace_created_by_actual_lake'] = (target.with_suffix('.trace')).exists()
receipt.write_text(json.dumps(record, indent=2) + '\n')
print({k: record[k] for k in ['module', 'exit_code', 'elapsed_seconds', 'log_sha256',
                            'source_and_protected_objects_unchanged', 'target_exists_after',
                            'target_sha256', 'trace_created_by_actual_lake']})
print(log.read_text()[-5000:])
assert result.returncode == 0 and record['source_and_protected_objects_unchanged'] and target.exists()

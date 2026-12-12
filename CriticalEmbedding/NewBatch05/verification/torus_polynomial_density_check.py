from pathlib import Path
import hashlib, json, os, subprocess, sys, time

scratch=Path(__file__).resolve().parent
repo=scratch.parent/'repo'
base=repo/'CriticalEmbedding/NewBatch05'; outdir=base/'verification'
stage,grade=sys.argv[1:3]
assert stage in ('source','reader') and grade.isdigit()
source=base/'TorusPolynomialDensity.lean'; reader=scratch/'TorusPolynomialDensityImport.lean'
object_path=repo/'.lake/build/lib/lean/CriticalEmbedding/NewBatch05/TorusPolynomialDensity.olean'
lean=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
ut31src=base/'FourierAngleBridge.lean'; ut31obj=object_path.with_name('FourierAngleBridge.olean'); plan=base/'TORUS_POLYNOMIAL_DENSITY_PLAN.md'
up={'UT31_source':sha(ut31src),'UT31_object':sha(ut31obj),'plan':sha(plan)}
assert up=={'UT31_source':'41e556c7acdceb415cc01acd64c2069342355ad3b97d81828b8d9a23b6da8fdd','UT31_object':'61915df152f878bca89605d71c7ed4ae00d3fa22456e2adc738f32b1e2a6c3e7','plan':'33b49fc01c8c718a2506ab51ad9da205cb0eeaf321dafd53afe54b6d172b9e56'}
tag='torus-polynomial-density-'+stage+'-'+grade;log=outdir/(tag+'.log');rec=outdir/(tag+'.json');snapshot=outdir/'attempt-sources'/('TorusPolynomialDensity'+('Reader' if stage=='reader' else '')+'-'+grade+'.lean.snapshot')
assert not log.exists() and not rec.exists() and not snapshot.exists();before={'producer_source':sha(source),'reader_source':sha(reader),'producer_object':sha(object_path)};snapshot.write_bytes((source if stage=='source' else reader).read_bytes())
if stage=='source':
  assert not object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true','-o',str(object_path),str(source.relative_to(repo))]
else:
  assert object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true',str(reader)]
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(repo/'.lake/build/lib/lean'),*[str(p/'.lake/build/lib/lean') for p in sorted((repo/'.lake/packages').iterdir()) if p.is_dir()]]));start=time.monotonic()
with log.open('xb') as f:rc=subprocess.run(cmd,cwd=repo,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
result={'cwd':str(repo),'command':cmd,'outer_flock':'/workspace/shared/critical-lean-build.lock','source_sha256':sha(source),'reader_sha256':sha(reader),'snapshot':str(snapshot.relative_to(repo)),'snapshot_sha256':sha(snapshot),'object_before':before['producer_object'],'object_after':sha(object_path),'inputs':up,'inputs_after':{'UT31_source':sha(ut31src),'UT31_object':sha(ut31obj),'plan':sha(plan)},'exit_code':rc,'elapsed_seconds':time.monotonic()-start,'raw_log_sha256':sha(log)}
with rec.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
print(stage,grade,rc,result['elapsed_seconds'],result['raw_log_sha256']);print(log.read_text()[-6500:]);assert before['producer_source']==sha(source) and before['reader_source']==sha(reader);assert up==result['inputs_after'];sys.exit(rc)

from pathlib import Path
import hashlib, json, os, subprocess, sys, time

scratch=Path(__file__).resolve().parent
repo=scratch.parent/'repo'
base=repo/'CriticalEmbedding/NewBatch05'; outdir=base/'verification'
stage,grade=sys.argv[1:3]
assert stage in ('source','reader') and grade.isdigit()
source=base/'CompactMetricFloor.lean'; reader=scratch/'CompactMetricFloorImport.lean'
object_path=repo/'.lake/build/lib/lean/CriticalEmbedding/NewBatch05/CompactMetricFloor.olean'
lean=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
ut28src=base/'PrescribedMetricFloor.lean'; ut28obj=object_path.with_name('PrescribedMetricFloor.olean'); plan=base/'COMPACT_METRIC_FLOOR_PLAN.md'
up={'UT28_source':sha(ut28src),'UT28_object':sha(ut28obj),'plan':sha(plan)}
assert up=={'UT28_source':'4dac8743af7a9c2255874ef74a8586781745cc4293885534129a8aed25e7be79','UT28_object':'716d5743641fd6e449b15c511ed627dceb83981fe5dd1703adce8df5209746d7','plan':'eef359ce349e1abf0271f2396b47f622b44b731ef6221f8ba8b2cecd0c2a67ea'}
tag='compact-metric-floor-'+stage+'-'+grade;log=outdir/(tag+'.log');rec=outdir/(tag+'.json');snapshot=outdir/'attempt-sources'/('CompactMetricFloor'+('Reader' if stage=='reader' else '')+'-'+grade+'.lean.snapshot')
assert not log.exists() and not rec.exists() and not snapshot.exists();before={'producer_source':sha(source),'reader_source':sha(reader),'producer_object':sha(object_path)};snapshot.write_bytes((source if stage=='source' else reader).read_bytes())
if stage=='source':
  assert not object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true','-o',str(object_path),str(source.relative_to(repo))]
else:
  assert object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true',str(reader)]
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(repo/'.lake/build/lib/lean'),*[str(p/'.lake/build/lib/lean') for p in sorted((repo/'.lake/packages').iterdir()) if p.is_dir()]]));start=time.monotonic()
with log.open('xb') as f:rc=subprocess.run(cmd,cwd=repo,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
result={'cwd':str(repo),'command':cmd,'outer_flock':'/workspace/shared/critical-lean-build.lock','source_sha256':sha(source),'reader_sha256':sha(reader),'snapshot':str(snapshot.relative_to(repo)),'snapshot_sha256':sha(snapshot),'object_before':before['producer_object'],'object_after':sha(object_path),'inputs':up,'inputs_after':{'UT28_source':sha(ut28src),'UT28_object':sha(ut28obj),'plan':sha(plan)},'exit_code':rc,'elapsed_seconds':time.monotonic()-start,'raw_log_sha256':sha(log)}
with rec.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
print(stage,grade,rc,result['elapsed_seconds'],result['raw_log_sha256']);print(log.read_text()[-6500:]);assert before['producer_source']==sha(source) and before['reader_source']==sha(reader);assert up==result['inputs_after'];sys.exit(rc)

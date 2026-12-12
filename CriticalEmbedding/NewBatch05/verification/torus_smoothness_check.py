from pathlib import Path
import hashlib, json, os, subprocess, sys, time

scratch=Path(__file__).resolve().parent
repo=scratch.parent/'repo'
base=repo/'CriticalEmbedding/NewBatch05'; outdir=base/'verification'
stage,grade=sys.argv[1:3]
assert stage in ('source','reader') and grade.isdigit()
source=base/'TorusSmoothness.lean'; reader=scratch/'TorusSmoothnessImport.lean'
object_path=repo/'.lake/build/lib/lean/CriticalEmbedding/NewBatch05/TorusSmoothness.olean'
lean=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
ut27src=base/'AngleAtlas.lean'; ut27obj=object_path.with_name('AngleAtlas.olean'); plan=base/'TORUS_SMOOTHNESS_PLAN.md'
up={'UT27_source':sha(ut27src),'UT27_object':sha(ut27obj),'plan':sha(plan)}
assert up=={'UT27_source':'1f5bdc58bf9dd4af3a82f6269358ca52899e678919fda08f28d561135a22db49','UT27_object':'29edb0d6ba486d59b7c9727e211561332410a0c9e8b84263e4f645dbc057f1cd','plan':'7fcb67174b39c79986d81e3d449280c9862ce018ec2dc53d1a720af170e6f29b'}
tag='torus-smoothness-'+stage+'-'+grade;log=outdir/(tag+'.log');rec=outdir/(tag+'.json');snapshot=outdir/'attempt-sources'/('TorusSmoothness'+('Reader' if stage=='reader' else '')+'-'+grade+'.lean.snapshot')
assert not log.exists() and not rec.exists() and not snapshot.exists();before={'producer_source':sha(source),'reader_source':sha(reader),'producer_object':sha(object_path)};snapshot.write_bytes((source if stage=='source' else reader).read_bytes())
if stage=='source':
  assert not object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true','-o',str(object_path),str(source.relative_to(repo))]
else:
  assert object_path.is_file();cmd=[str(lean),'-j1','-DwarningAsError=true',str(reader)]
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(repo/'.lake/build/lib/lean'),*[str(p/'.lake/build/lib/lean') for p in sorted((repo/'.lake/packages').iterdir()) if p.is_dir()]]));start=time.monotonic()
with log.open('xb') as f:rc=subprocess.run(cmd,cwd=repo,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
result={'cwd':str(repo),'command':cmd,'outer_flock':'/workspace/shared/critical-lean-build.lock','source_sha256':sha(source),'reader_sha256':sha(reader),'snapshot':str(snapshot.relative_to(repo)),'snapshot_sha256':sha(snapshot),'object_before':before['producer_object'],'object_after':sha(object_path),'inputs':up,'inputs_after':{'UT27_source':sha(ut27src),'UT27_object':sha(ut27obj),'plan':sha(plan)},'exit_code':rc,'elapsed_seconds':time.monotonic()-start,'raw_log_sha256':sha(log)}
with rec.open('x') as f:json.dump(result,f,indent=2);f.write('\n')
print(stage,grade,rc,result['elapsed_seconds'],result['raw_log_sha256']);print(log.read_text()[-6500:]);assert before['producer_source']==sha(source) and before['reader_source']==sha(reader);assert up==result['inputs_after'];sys.exit(rc)

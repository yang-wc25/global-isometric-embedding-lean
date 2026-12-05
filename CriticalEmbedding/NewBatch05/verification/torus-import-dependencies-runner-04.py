from pathlib import Path
from datetime import datetime, timezone
import fcntl, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time, traceback
root=Path(__file__).resolve().parents[1]; repo=root/'repo'; evidence=repo/'CriticalEmbedding/NewBatch05/verification'
private=root/'agent_reuse_bridge'; inventory=json.loads((private/'torus-imports-before.json').read_text())
toolroot=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin')
lockname='/workspace/shared/critical-lean-build.lock'; runtime='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
env=dict(os.environ); env['LEAN_NUM_THREADS']='1';env['PATH']=str(toolroot)+os.pathsep+env['PATH'];env['LEAN_PATH']=os.pathsep.join(inventory['lean_path_local_order'])
args=sys.argv; attempt=args[1]; first=int(args[2]);last=int(args[3]); tagprefix='torus-import-dependencies-'
tmp=Path('/tmp')/'b05-torus-dependencies';tmp.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()
def emit(path,d):
 with path.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
def run(label,cmd,cwd):
 f=evidence/(label+'.log');start=time.monotonic()
 with f.open('xb') as o:
  ret=subprocess.run(cmd,cwd=cwd,env=env,stdout=o,stderr=subprocess.STDOUT).returncode
 return {'command':list(map(str,cmd)),'cwd':str(cwd),'exit_code':ret,'elapsed_seconds':time.monotonic()-start,'raw_log':str(f),'raw_log_sha256':sha(f)}
sources={'CriticalEmbedding':repo,'globalEmbedding':repo/'.lake/packages/globalEmbedding','mathlib':repo/'.lake/packages/mathlib'}
maincols=('.olean','.ilean','.c','.setup.json')
fullcols=maincols+('.olean.private','.olean.server','.ir','.ir.sig')
def outpath(build,mod,s):
 typ='ir' if s.startswith(('.c','.setup')) else 'lib/lean'
 return (build/typ/mod).with_suffix(s)
def available(path):
 ds=shutil.disk_usage(path)
 return {'path':str(path),'free_bytes':ds.free,'total_bytes':ds.total}
def put_no_clobber(src,dst):
 dst.parent.mkdir(exist_ok=True,parents=True)
 if src.stat().st_dev==dst.parent.stat().st_dev:
  os.link(src,dst)
 else:
  fd,p=tempfile.mkstemp(prefix='.torus-import-',dir=dst.parent)
  os.close(fd);t=Path(p)
  try:
   shutil.copyfile(src,t)
   if sha(src)!=sha(t):raise RuntimeError('staging digest mismatch')
   t.chmod(0o644);os.link(t,dst)
  finally:t.unlink()
def check_source(r):
 source=Path(r['source']); h=sha(source)
 if h!=r['source_sha256']:raise RuntimeError('source changed '+str(source))
 b=source.read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['source_git_blob']
 if r['package']!='CriticalEmbedding':
  got=subprocess.check_output(['git','-C',sources[r['package']],'rev-parse','HEAD'],text=True).strip()
  if got!=r['pin']:raise RuntimeError('package pin changed '+str(got))
  if b!=subprocess.check_output(['git','-C',sources[r['package']],'show',r['pin']+':'+r['package_relative_path']]):raise RuntimeError('git byte mismatch')
def source_build(pkg):
 if pkg=='globalEmbedding':return sources[pkg]/'.lake/build'
 return sources[pkg]/'.lake/build'
templates={'globalEmbedding':'GlobalEmbedding/Paper/AvoidanceCountableLocalNull','CriticalEmbedding':'CriticalEmbedding/Installation/PulsePrimitive','mathlib':'Mathlib/Geometry/Manifold/Instances/Icc'}
def execute(i,r,rec,label):
 pkg=r['package']; m=Path(*r['module'].split('.')); source=Path(r['source']);build=source_build(pkg)
 template=outpath(build,Path(templates[pkg]),'.setup.json'); b=json.loads(template.read_text())
 rec['environment']={'LEAN_PATH':env['LEAN_PATH'],'LEAN_NUM_THREADS':'1','runtime_commit':runtime,'runtime_bin':str(toolroot),'lock':lockname}
 check_source(r);rec['source_before']=sha(source);rec['space_before']=[available(repo),available(tmp)]
 if rec['space_before'][0]['free_bytes']<250*1024**2 or rec['space_before'][1]['free_bytes']<250*1024**2:raise RuntimeError('free space below 250MiB')
 before={}
 for sub in ['ir','lib/lean']:
  for p in (build/sub/m).parent.glob(m.name+'.*'):before[str(p)]=sha(p)
 rec['targets_before']=before
 existing_setup=outpath(build,m,'.setup.json')
 if before and set(before)!={str(existing_setup)}:raise RuntimeError('pre-existing destination artifacts: reconcile with earlier receipt before continuing')
 stage=(private if build.resolve().stat().st_dev==private.stat().st_dev else tmp)/('torus-import-stage-'+attempt)/m
 stage.parent.mkdir(exist_ok=True,parents=True); options={k:b[k] for k in ('plugins','package','options','isModule','dynlibs')}
 options.update(name=r['module'],importArts={},isModule=bool(re.search(r'^module\s*$', source.read_text(), re.M))); sf=stage.with_suffix('.setup.json')
 if r['other_objects']:
  verified=private/'torus-cross-objects-verified.json'
  if not verified.is_file():raise RuntimeError('cross-object validation manifest is required before reuse')
  records=json.loads(verified.read_text()); donor=records[r['module']]
  rec['mode']='verified pinned producer';rec['donor_identity']=donor
  items={s:Path(v['path']) for s,v in donor['files'].items()}
  for s,src in items.items():
   if sha(src)!=donor['files'][s]['sha256']:raise RuntimeError('verified donor changed '+str(src))
  # Compiled artifacts suffice as dependencies. The source producer's trace and setup record genuine paths.
  # Never copy another worktree's own provenance snapshots/extra extensions.
  rec['command']=['copy-exclusive',*[str(p) for p in items.values()]];rec['raw_log']=str(evidence/(label+'.log'))
  with Path(rec['raw_log']).open('x') as f:f.write('Validated pre-existing producer and per-file hashes.\n')
  rec['raw_log_sha256']=sha(Path(rec['raw_log']))
 else:
  rec['mode']='direct pinned Lean with original package options / isolated outputs'
  if before:
   stored=json.loads(existing_setup.read_text())
   assert all(stored[k]==v for k,v in options.items() if k!='importArts'), 'setup header disagrees with pinned source/options'
   assert all(Path(f).is_file() for groups in stored['importArts'].values() for group in groups for f in group), 'existing setup import artifact unavailable'
   shutil.copyfile(existing_setup,sf);assert sha(sf)==sha(existing_setup)
   rec['preserved_existing_setup']={'path':str(existing_setup),'sha256':sha(existing_setup),'import_artifact_modules':len(stored['importArts']),'mode':'Used exact unchanged original Lake setup bytes.'}
  else:emit(sf,options)
  rec['original_options_reference']={'path':str(template),'sha256':sha(template)}
  rec['staged_setup']={'path':str(sf),'sha256':sha(sf),'contents':options}
  cwd=source.parents[len(m.parts)-1]; rel=source.relative_to(cwd)
  cmd=[str(toolroot/'lean'),'-j1',str(rel),'-o',str(stage.with_suffix('.olean')),'-i',str(stage.with_suffix('.ilean')),'-c',str(stage.with_suffix('.c')),'--setup',str(sf)]
  cmdres=run(label,cmd,cwd);rec.update(cmdres)
  if cmdres['exit_code']:raise RuntimeError('compiler exit '+str(cmdres['exit_code']))
  items={s:stage.with_suffix(s) for s in (fullcols if options['isModule'] else maincols)}
  for p in items.values():
   if not p.is_file():raise RuntimeError('expected staged output absent '+str(p))
 check_source(r);rec['source_after']=sha(source);rec['produced']={}
 for s,src in sorted(items.items(),key=lambda t:t[0]=='.olean'):
  dst=outpath(build,m,s)
  if str(dst) in before:
   assert sha(src)==before[str(dst)]==sha(dst)
   continue
  put_no_clobber(src,dst);h=sha(dst)
  assert h==sha(src);rec['produced'][str(dst)]={'source':str(src),'sha256':h,'bytes':dst.stat().st_size}
 rec['space_after']=[available(repo),available(tmp)];rec['exit_code']=0
i=first
while i<=last:
 with open(lockname,'a') as lk:
  queued=now();fcntl.flock(lk,fcntl.LOCK_EX);lock_start=time.monotonic();lock_time=now()
  for slot in range(3):
   i0=i;r=inventory['modules'][i-1];label=tagprefix+f'{i:03d}-'+attempt
   if (evidence/(label+'.json')).exists():raise RuntimeError('receipt exists '+label)
   rec={'module':r['module'],'source':r['source'],'pin':r['pin'],'package':r['package'],'expected_source_sha256':r['source_sha256'],'source_git_blob':r['source_git_blob'],'queued_utc':queued,'locked_utc':lock_time,'block_slot':slot+1}
   try:execute(i,r,rec,label)
   except BaseException as err:
    rec['failure']=str(err);rec['traceback']=traceback.format_exc();rec['exit_code']=rec.get('exit_code') or 1
   rec['finished_utc']=now();emit(evidence/(label+'.json'),rec)
   print(label,r['module'],rec['exit_code'],rec.get('failure',''),flush=True);i+=1
   if rec['exit_code'] or i>last or time.monotonic()-lock_start>=20:break
 if rec['exit_code']:sys.exit(rec['exit_code'])

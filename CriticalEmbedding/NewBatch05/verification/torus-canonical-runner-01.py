from pathlib import Path
from datetime import datetime,timezone
import collections,fcntl,hashlib,json,os,re,shutil,stat,subprocess,sys,time
root=Path(__file__).resolve().parents[1];repo=root/'repo';ev=repo/'CriticalEmbedding/NewBatch05/verification'
inventory=ev/'torus-import-dependencies-final-01.json';d=json.loads(inventory.read_text())
assert hashlib.sha256(inventory.read_bytes()).hexdigest()=='0e85c05d07d193e32907b7763bf75db9184e3d60e68eb09e702810260a9d4824'
pool=[z for z in d['modules'] if z['mode'].startswith('direct')]
mroot=repo/'.lake/packages/mathlib'
for row in d['six_preceding_angle_dependencies_outside_147']:
 mod=row['module'];key=Path(*mod.split('.'))
 pool.append({'module':mod,'package':'mathlib','source_path':str((mroot/key).with_suffix('.lean')),'source_sha256':row['source_sha256'],'olean':str((mroot/'.lake/build/lib/lean'/key).with_suffix('.olean')),'source_pin':'56a005855ea17e0b0958f73ec801ae140b0a1679'})
run_id=sys.argv[1];start=int(sys.argv[2]);stop=int(sys.argv[3]);binroot=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin')
env=os.environ.copy();env.update(LEAN_NUM_THREADS='1',PATH=str(binroot)+os.pathsep+env['PATH'])
lock='/workspace/shared/critical-lean-build.lock'
logical=[repo,*list((repo/'.lake/packages').iterdir())]
builds=sorted({(p/'.lake/build').resolve() for p in logical if (p/'.lake/build').is_dir()})
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()
def tree_state():
 data={}
 for build in builds:
  for top,ds,fs in os.walk(build):
   for fn in fs:
    p=os.path.join(top,fn)
    try:s=os.stat(p,follow_symlinks=False)
    except FileNotFoundError:continue
    data[p]=(s.st_ino,s.st_size,s.st_mtime_ns,s.st_mode)
 return data
def fam(olean):
 name=olean.stem; dirs=[olean.parent,Path(str(olean.parent).replace('/lib/lean/','/ir/'))]
 out={}
 for folder in dirs:
  for p in sorted(folder.glob(name+'.*')):
   if p.is_file():out[str(p)]={'sha256':sha(p),'bytes':p.stat().st_size}
 return out
def store(p,d):
 with p.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
for j in range(start,stop+1):
 row=pool[j-1];n=row['module'];source=Path(row['source_path']);o=Path(row['olean']);trace=o.with_suffix('.trace')
 tag=f'torus-canonical-{j:03d}-{run_id}';receipt=ev/(tag+'.json');raw=ev/(tag+'.log')
 if receipt.exists() or raw.exists():raise SystemExit('existing receipt '+tag)
 record=dict(plan_seq=j,module=n,package=row['package'],source_path=str(source),source_pin=row['source_pin'],source_sha256_pinned=row['source_sha256'],queued_utc=now(),single_lock=lock,LEAN_NUM_THREADS='1',runtime_commit='eb6cafb7290e8bd5f2937522d8d804f58f02bafc',build_roots=list(map(str,builds)))
 with open(lock,'a') as gate:
  fcntl.flock(gate,fcntl.LOCK_EX);locktime=time.monotonic();record['locked_utc']=now()
  try:
   record['cwd']=str(repo);record['source_sha256_before']=sha(source);assert record['source_sha256_before']==row['source_sha256']
   if row['package']!='CriticalEmbedding':
    package=repo/'.lake/packages'/row['package'];pp=source.relative_to(package)
    assert subprocess.check_output(['git','-C',package,'rev-parse','HEAD'],text=True).strip()==row['source_pin']
    assert subprocess.check_output(['git','-C',package,'show',row['source_pin']+':'+str(pp)])==source.read_bytes()
   record['space_before_workspace']=shutil.disk_usage(repo).free;record['space_before_tmp']=shutil.disk_usage('/tmp').free
   if record['space_before_workspace']<175*1024**2:raise RuntimeError('workspace free <175MiB; explicit canonical staging required')
   record['target_before']=fam(o);record['trace_present_before']=trace.is_file()
   cmd=['/usr/bin/timeout','--kill-after=2s','40s',str(binroot/'lake'),'--no-cache','build','+'+n+':leanArts']
   record['command']=cmd;trees=tree_state();record['global_files_before']=len(trees)
   t0=time.monotonic()
   with raw.open('xb') as out:s=subprocess.run(cmd,env=env,cwd=repo,stdout=out,stderr=subprocess.STDOUT).returncode
   record['command_exit_code']=s;record['lake_elapsed_seconds']=time.monotonic()-t0;record['source_sha256_after']=sha(source)
   after=tree_state();record['global_files_after']=len(after);record['target_after']=fam(o);record['raw_log_sha256']=sha(raw)
   target_real={str(Path(k).parent.resolve()/Path(k).name) for k in set(record['target_after'])|set(record['target_before'])}
   ch={}
   for k in sorted(set(trees)|set(after)):
    if trees.get(k)==after.get(k):continue
    p=Path(k);ch[k]={'before_stat':trees.get(k),'after_stat':after.get(k),'sha256_after':sha(p) if p.is_file() else None,'target_module_file':k in target_real}
   record['all_changed_build_files']=ch
   record['changed_outside_requested_module']=[p for p,v in ch.items() if not v['target_module_file']]
   record['real_trace_after']=None
   if trace.exists():
    tr=json.loads(trace.read_text());record['real_trace_after']={'path':str(trace),'sha256':sha(trace),'synthetic':tr.get('synthetic'),'schemaVersion':tr.get('schemaVersion'),'outputs':tr.get('outputs')}
   record['completion_verified']=bool(s==0 and record['source_sha256_after']==row['source_sha256'] and record['real_trace_after'] and record['real_trace_after']['synthetic'] is False and record['real_trace_after']['schemaVersion'])
   record['exit_code']=s or (0 if record['completion_verified'] else 1)
  except Exception as ex:
   record['exit_code']=1;record['runner_failure']=repr(ex)
  record['space_after_workspace']=shutil.disk_usage(repo).free;record['space_after_tmp']=shutil.disk_usage('/tmp').free;record['lock_elapsed_seconds']=time.monotonic()-locktime;record['finished_utc']=now();store(receipt,record)
 print(tag,n,record['exit_code'],record.get('completion_verified'),len(record.get('all_changed_build_files',{})),len(record.get('changed_outside_requested_module',[])),record.get('runner_failure',''),flush=True)
 if record['exit_code'] or record.get('changed_outside_requested_module'):sys.exit(record['exit_code'] or 91)

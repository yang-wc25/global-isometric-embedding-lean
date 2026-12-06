from pathlib import Path
import fcntl, subprocess, os, json, datetime, hashlib, sys, re
root=Path('/workspace/scratch/d347d43f4c1d');repo=root/'repo'
label,module=sys.argv[1:3]
logs=root/'build-logs'/label;logs.mkdir(exist_ok=False)
runtime=Path('/workspace/scratch/6c2fc578a50e/toolchain/lean-4.35.0-linux/bin')
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def filehash(p):
 b=p.read_bytes();return {'bytes':len(b),'git':hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
seen={};todo=[module]
while todo:
 m=todo.pop()
 if m in seen: continue
 p=repo/(m.replace('.','/')+'.lean')
 seen[m]=filehash(p)
 for line in p.read_text().splitlines():
  z=re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)$',line)
  if z:
   todo.extend(q for q in z.group(1).split() if q.startswith('CriticalEmbedding.'))
source=repo/(module.replace('.','/')+'.lean')
(logs/'producer.lean.txt').write_bytes(source.read_bytes())
rec={'state':'WAITING_FOR_LOCK','queued':now(),'module':module,'source_inputs':seen,'config_inputs':{n:filehash(repo/n) for n in ['lakefile.lean','lake-manifest.json','lean-toolchain']},'commands':[]}
def save(): (logs/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
save()
with open('/workspace/shared/critical-lean-build.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 rec['state']='RUNNING';rec['started']=now();rec['lock_identity']={'dev':os.fstat(lock.fileno()).st_dev,'inode':os.fstat(lock.fileno()).st_ino};save()
 env=os.environ.copy();env['PATH']=str(runtime)+':/usr/local/bin:/usr/bin:/bin';env['LEAN_NUM_THREADS']='1'
 commands=[('native.log',[str(runtime/'lake'),'build','+'+module,'--fail-fast']),('producer-strict.log',[str(runtime/'lake'),'env','lean','-j1','-DwarningAsError=true',module.replace('.','/')+'.lean'])]
 for name,argv in commands:
  step={'argv':argv,'started':now(),'log':name};rec['commands'].append(step);save()
  with (logs/name).open('wb') as out: done=subprocess.run(argv,cwd=repo,env=env,stdout=out,stderr=subprocess.STDOUT)
  step['exit_code']=done.returncode;step['ended']=now();save()
  if done.returncode: break
 rec['source_after']=filehash(source);rec['source_unchanged']=rec['source_after']==seen[module];rec['ended']=now()
 rec['state']='PASSED' if done.returncode==0 and rec['source_unchanged'] else 'FAILED'
 save();print(json.dumps(rec));sys.exit(done.returncode or (0 if rec['source_unchanged'] else 2))

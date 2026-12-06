from pathlib import Path
import fcntl, subprocess, os, json, datetime, hashlib, sys
root=Path('/workspace/scratch/d347d43f4c1d')
repo=root/'repo'
logs=root/'build-logs/author-ten'
runtime=Path('/workspace/scratch/6c2fc578a50e/toolchain/lean-4.35.0-linux/bin')
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def inputs():
 out={}
 for n in ['FourModeResidualJets.lean','FourModeIndependentChecks.lean','All.lean','Checks.lean']:
  b=(repo/'CriticalEmbedding/ThirdBatch07'/n).read_bytes()
  out[n]={'git':hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
 return out
rec={'state':'WAITING_FOR_LOCK','queued':now(),'before':inputs(),'commands':[]}
def save(): (logs/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
save()
with open('/workspace/shared/critical-lean-build.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 rec['state']='RUNNING';rec['started']=now();save()
 env=os.environ.copy(); env['PATH']=str(runtime)+':/usr/local/bin:/usr/bin:/bin';env['LEAN_NUM_THREADS']='1'
 commands=[('lake-build.log',[str(runtime/'lake'),'build','+CriticalEmbedding.ThirdBatch07.All','+CriticalEmbedding.ThirdBatch07.Checks']),('Checks-strict.log',[str(runtime/'lake'),'env','lean','-j1','-DwarningAsError=true','CriticalEmbedding/ThirdBatch07/Checks.lean'])]
 for name,argv in commands:
  step={'argv':argv,'started':now(),'log':name};rec['commands'].append(step);save()
  with (logs/name).open('wb') as out: completed=subprocess.run(argv,cwd=repo,env=env,stdout=out,stderr=subprocess.STDOUT)
  step['exit_code']=completed.returncode;step['ended']=now();save()
  if completed.returncode:
   rec['state']='FAILED';rec['after']=inputs();save();print(json.dumps(rec));sys.exit(completed.returncode)
 rec['after']=inputs();rec['state']='PASSED' if rec['before']==rec['after'] else 'INPUT_CHANGED';rec['ended']=now();save()
 print(json.dumps(rec));sys.exit(0 if rec['state']=='PASSED' else 2)

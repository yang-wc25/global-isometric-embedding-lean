#!/usr/bin/env python3
"""Run a finite, serialized native validation batch; never synthesize success."""
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent / sys.argv[1]
RUNTIME = Path('/workspace/shared/critical-lean-runtime-v4.35.0/lean-4.35.0-linux')
LOCK = Path('/workspace/shared/critical-lean-build.lock')
OUT.mkdir(parents=True, exist_ok=False)
utc = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
digest = lambda b: hashlib.sha256(b).hexdigest()
sources = sorted(p for p in ROOT.glob('CriticalEmbedding/**/*.lean') if 'Verification' not in p.relative_to(ROOT).parts) + [ROOT/'CriticalEmbedding.lean', ROOT/'lakefile.lean', ROOT/'lake-manifest.json', ROOT/'lean-toolchain']
fingerprints = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sources}
for p in sources:
    q = OUT/'inputs'/p.relative_to(ROOT)
    q.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(p,q)
manifest = json.loads((ROOT/'lake-manifest.json').read_text())
pins=[]
for package in manifest['packages']:
    folder=ROOT/'.lake/packages'/package['name']
    head=subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()
    if head != package['rev']:
        raise RuntimeError(f"pin mismatch: {package['name']}")
    pins.append({'package':package['name'],'expected':package['rev'],'actual':head})
env=dict(os.environ)
env['PATH']=str(RUNTIME/'bin')+os.pathsep+env.get('PATH','')
env['LEAN_NUM_THREADS']='1'
env['GIT_OPTIONAL_LOCKS']='0'
env['MATHLIB_CACHE_DIR']='/tmp/critical-c02-cache'
lake=str(RUNTIME/'bin/lake')
mode=sys.argv[2] if len(sys.argv)>2 else 'initial'
targets=['CriticalEmbedding/ThirdBatch02/ContractionReserve/Physical.lean','CriticalEmbedding/ThirdBatch02/NormalTube/OffsetChord.lean']
if mode=='initial':
    commands=[[lake,'--version'],[str(RUNTIME/'bin/lean'),'--version'],[lake,'--no-cache','build','CriticalEmbedding.Reference.MetricReserve','CriticalEmbedding.NewBatch10.LocalImmersionCoercivity']]
    for src in targets:
        obj=ROOT/'.lake/build/lib/lean'/Path(src).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        commands.append([lake,'env','lean','-j','1','-DwarningAsError=true','-o',str(obj),src])
elif mode=='strict':
    commands=[]
    for src in targets:
        obj=ROOT/'.lake/build/lib/lean'/Path(src).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        commands.append([lake,'env','lean','-j','1','-DwarningAsError=true','-o',str(obj),src])
elif mode=='release':
    commands=[[lake,'--no-cache','build','CriticalEmbedding.ThirdBatch02.Checks','CriticalEmbedding'],[lake,'--no-cache','build']]
    commands += [[lake,'env','lean','-j','1','-DwarningAsError=true',src] for src in targets]
    commands += [[lake,'env','lean','-j','1','-DwarningAsError=true','CriticalEmbedding/ThirdBatch02/Checks.lean']]
else:
    raise ValueError(mode)
receipt={'mode':mode,'created_at':utc(),'source_sha256_before':fingerprints,'pins':pins,'runtime':str(RUNTIME),'lock':str(LOCK),'commands':[]}
(OUT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('WAITING_FOR_SHARED_LOCK '+str(OUT),flush=True)
fd=os.open(LOCK,os.O_RDWR)
try:
    fcntl.flock(fd,fcntl.LOCK_EX)
    st=os.fstat(fd)
    receipt['lock_acquired_at']=utc(); receipt['lock_device']=st.st_dev; receipt['lock_inode']=st.st_ino
    print('LOCK_ACQUIRED '+receipt['lock_acquired_at'],flush=True)
    for i,cmd in enumerate(commands,1):
        log=OUT/f'{i:02d}.log'; start=time.monotonic()
        entry={'argv':cmd,'cwd':str(ROOT),'start_at':utc(),'log':str(log.relative_to(ROOT))}
        print('COMMAND '+json.dumps(cmd),flush=True)
        with log.open('wb') as f:
            p=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
        entry.update(exit_code=p.returncode,seconds=time.monotonic()-start,end_at=utc(),log_sha256=digest(log.read_bytes()),log_bytes=log.stat().st_size)
        receipt['commands'].append(entry)
        (OUT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print('EXIT '+str(p.returncode)+' '+str(log),flush=True)
        if p.returncode != 0 and mode != 'strict':
            break
finally:
    fcntl.flock(fd,fcntl.LOCK_UN)
    os.close(fd)
receipt['source_sha256_after']={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources}
receipt['source_bytes_unchanged']=receipt['source_sha256_after']==fingerprints
receipt['completed_at']=utc()
receipt['all_commands_ran']=len(receipt['commands'])==len(commands)
receipt['success']=receipt['all_commands_ran'] and receipt['source_bytes_unchanged'] and all(c['exit_code']==0 for c in receipt['commands'])
(OUT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'success':receipt['success'],'executed':len(receipt['commands']),'planned':len(commands),'source_bytes_unchanged':receipt['source_bytes_unchanged']}),flush=True)
sys.exit(0 if receipt['success'] else 1)

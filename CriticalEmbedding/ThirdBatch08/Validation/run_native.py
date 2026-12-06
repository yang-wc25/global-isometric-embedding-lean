import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/dfb200beb0f7')
REPO = ROOT/'repo'
PREFIX = Path('CriticalEmbedding/ThirdBatch08')
VALIDATION = REPO/PREFIX/'Validation'
LOCK = Path('/workspace/shared/critical-lean-build.lock')
TOOLCHAIN = Path('/workspace/shared/critical-lean-runtime-v4.35.0/lean-4.35.0-linux')
READONLY_PACKAGES = Path('/workspace/scratch/6c2fc578a50e/critical-lean/.lake/packages')
OVERLAY = ROOT/'mathlib-overlay'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build_paths():
    roots=[REPO/'.lake/build/lib/lean',OVERLAY/'.lake/build/lib/lean']
    for p in sorted((OVERLAY/'.lake/packages').glob('*')):
        roots.append(p/'.lake/build/lib/lean')
    for p in sorted(READONLY_PACKAGES.glob('*')):
        roots.append(p/'.lake/build/lib/lean')
    extra=Path('/workspace/scratch/b1a940cedd9f/vendor/mathlib')
    if extra.exists():
        roots.append(extra/'.lake/build/lib/lean')
        for p in sorted((extra/'.lake/packages').glob('*')):
            roots.append(p/'.lake/build/lib/lean')
    return [str(p) for p in roots if p.exists() or p==roots[0]]

parser=argparse.ArgumentParser()
parser.add_argument('module')
parser.add_argument('label')
parser.add_argument('--with-checks', action='store_true')
a=parser.parse_args()
assert a.module in ['DiophantineBadSet','IndependentChecks','AxiomChecks']
assert not a.with_checks or a.module == 'DiophantineBadSet'
assert all(c.isalnum() or c in '-_' for c in a.label)
source=REPO/PREFIX/(a.module+'.lean')
attempt=VALIDATION/'attempts'/a.label
attempt.mkdir(parents=True,exist_ok=False)
snap=attempt/'source'
target=snap/PREFIX/(a.module+'.lean')
target.parent.mkdir(parents=True,exist_ok=True)
target.write_bytes(source.read_bytes())
check_source=REPO/PREFIX/'IndependentChecks.lean'
check_target=snap/PREFIX/'IndependentChecks.lean'
if a.with_checks:
    check_target.write_bytes(check_source.read_bytes())
sources={str(p.relative_to(REPO)):sha(p) for p in (REPO/PREFIX).glob('*.lean')}
for p in (REPO/PREFIX).glob('*.lean'):
    (attempt/(p.name+'.txt')).write_bytes(p.read_bytes())
output=REPO/'.lake/build/lib/lean'/PREFIX/(a.module+'.olean')
output.parent.mkdir(parents=True,exist_ok=True)
env=dict(os.environ)
env['PATH']=str(TOOLCHAIN/'bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(build_paths())
command=[str(TOOLCHAIN/'bin/lean'),'-j1','-DwarningAsError=true','-o',str(output),str(PREFIX/(a.module+'.lean'))]
receipt={'command':command,'cwd':str(snap),'lean_path':env['LEAN_PATH'],'source_sha256':sha(target),
         'owned_sources_before':sources,'status':'waiting-for-existing-lock','created':time.time()}
receipt_path=attempt/'receipt.json'
receipt_path.write_text(json.dumps(receipt,indent=2))
with LOCK.open('r+') as lock:
    st=os.fstat(lock.fileno())
    receipt['lock']={'device':st.st_dev,'inode':st.st_ino,'path':str(LOCK)}
    receipt_path.write_text(json.dumps(receipt,indent=2))
    print('Queued once on the existing shared build lock: '+a.label,flush=True)
    fcntl.flock(lock,fcntl.LOCK_EX)
    receipt['started']=time.time()
    receipt['lean_version']=subprocess.check_output([str(TOOLCHAIN/'bin/lean'),'--version'],text=True).strip()
    receipt['status']='running'
    receipt_path.write_text(json.dumps(receipt,indent=2))
    print('Native Lean started: '+a.label,flush=True)
    with (attempt/'lean.log').open('w') as log:
        result=subprocess.run(command,cwd=snap,env=env,stdout=log,stderr=subprocess.STDOUT)
    receipt.update(status='completed',exit_code=result.returncode,ended=time.time(),
                   log_sha256=sha(attempt/'lean.log'),current_source_sha256=sha(source))
    receipt['compiled_source_still_current']=receipt['source_sha256']==receipt['current_source_sha256']
    if output.exists():
        receipt['output_sha256']=sha(output)
    receipt['owned_sources_after']={str(p.relative_to(REPO)):sha(p) for p in (REPO/PREFIX).glob('*.lean')}
    wrapper_exit=result.returncode
    if a.with_checks and result.returncode == 0 and receipt['compiled_source_still_current']:
        check_output=REPO/'.lake/build/lib/lean'/PREFIX/'IndependentChecks.olean'
        check_command=[str(TOOLCHAIN/'bin/lean'),'-j1','-DwarningAsError=true',
                       '-o',str(check_output),str(PREFIX/'IndependentChecks.lean')]
        check_receipt={'command':check_command,'cwd':str(snap),'lean_path':env['LEAN_PATH'],
                       'source_sha256':sha(check_target),'producer_source_sha256':sha(target),
                       'producer_output_sha256':sha(output),'lean_version':receipt['lean_version'],
                       'lock':receipt['lock'],'started':time.time(),'status':'running'}
        check_record=attempt/'independent-checks.receipt.json'
        check_record.write_text(json.dumps(check_receipt,indent=2))
        receipt_path.write_text(json.dumps(receipt,indent=2))
        print('Native producer succeeded; running independent checks under the same lock',flush=True)
        with (attempt/'independent-checks.log').open('w') as log:
            check_result=subprocess.run(check_command,cwd=snap,env=env,stdout=log,stderr=subprocess.STDOUT)
        check_receipt.update(status='completed',exit_code=check_result.returncode,ended=time.time(),
                             log_sha256=sha(attempt/'independent-checks.log'),
                             current_source_sha256=sha(check_source))
        check_receipt['compiled_source_still_current']=check_receipt['source_sha256']==check_receipt['current_source_sha256']
        if check_output.exists():
            check_receipt['output_sha256']=sha(check_output)
        check_record.write_text(json.dumps(check_receipt,indent=2))
        receipt['independent_checks_receipt']=str(check_record)
        receipt['independent_checks_exit_code']=check_result.returncode
        wrapper_exit=check_result.returncode if check_receipt['compiled_source_still_current'] else 76
    receipt['wrapper_exit_code']=wrapper_exit if receipt['compiled_source_still_current'] else 76
    receipt_path.write_text(json.dumps(receipt,indent=2))
print((attempt/'lean.log').read_text(errors='replace'),flush=True)
if (attempt/'independent-checks.log').exists():
    print((attempt/'independent-checks.log').read_text(errors='replace'),flush=True)
print(json.dumps({'label':a.label,'exit_code':result.returncode,'compiled_source_still_current':receipt['compiled_source_still_current'],'seconds':receipt['ended']-receipt['started']}),flush=True)
raise SystemExit(receipt['wrapper_exit_code'])


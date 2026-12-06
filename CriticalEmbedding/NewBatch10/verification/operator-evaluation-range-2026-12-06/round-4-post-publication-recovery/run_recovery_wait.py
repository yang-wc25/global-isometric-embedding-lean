from pathlib import Path
import os,json,re,hashlib,subprocess,datetime,time,fcntl,sys
repo=Path('/workspace/scratch/b4ae3891f810/repo')
out=repo/'CriticalEmbedding/NewBatch10/verification/operator-evaluation-range-2026-12-06/round-4-post-publication-recovery'
base=repo.parent
plan=json.loads((out/'plan.json').read_text())
bin=Path(plan['actual_toolchain'])
env=os.environ.copy()
env['PATH']=str(bin)+os.pathsep+env.get('PATH','')
env['LEAN_NUM_THREADS']='1'
env['TERM']='dumb'
env['NO_COLOR']='1'
def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def hfile(p):
    b=p.read_bytes()
    return {'path':str(p.relative_to(repo)) if p.is_relative_to(repo) else str(p),'bytes':len(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
inputs=[repo/'CriticalEmbedding/NewBatch10/OperatorEvaluationRange.lean',repo/'CriticalEmbedding/NewBatch10/OperatorEvaluationRangeChecks.lean',repo/'lakefile.lean',repo/'lake-manifest.json',repo/'lean-toolchain',out/'Accepted98Axioms.lean',out/'targets.txt',out/'accepted-names.txt',out/'run_recovery_wait.py']
before=[hfile(p) for p in inputs]
expected=['76a1495af799a79d8f241896d48eaa35924681be','3bd858b2b958eeb99d97ff2f070f643ac480c26a','2828c4903efb104bdf07630ebc7ebe733de92d07','a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0','a6aff065db2882c535684f8c5bcd4f16e9a23915']
for x,g in zip(before,expected):
    if x['git_blob_sha1']!=g: raise SystemExit('pinned native input mismatch '+x['path'])
local=json.loads((base/'recovery-2026-12-06/local-input-verification.json').read_text())
if any(c['required_missing'] or c['required_changed'] for c in local['checks']) or not all(x['matches'] for x in local['package_revisions']) or not local['Lean_Core_source']['matches']:
    raise SystemExit('local input preflight failed')
receipt={'schema':'b10-t18-r4-reconstructed-worktree-v1','status':'WAITING_FOR_LOCK','started_host_utc':utc(),'plan':plan,'input_before':before,'input_verification_file':str(base/'recovery-2026-12-06/local-input-verification.json'),'materialization':{'expected_main_files':10987,'present_main_files':10105,'missing_ancillary_files':882,'all_1538_project_Lean_sources_match':True,'GitHub_API':'403 rate-limited; no fresh main check since last snapshot','remote_publication_permitted_without_fresh_guard':False},'steps':[],'R3':'UNKNOWN','prior_lock_probe':'receipt-lock-busy-attempt-01.json','physical_host_continuity':'not established','Theorem1':'OPEN'}
def save(): (out/'receipt-wait.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
save()
fd=os.open('/workspace/shared/critical-lean-build.lock',os.O_RDWR)
print(json.dumps({'waiting_for_shared_lock':True,'at':utc(),'no_native_started':True}),flush=True)
try:
    fcntl.flock(fd,fcntl.LOCK_EX)
except BlockingIOError:
    receipt['status']='LOCK_BUSY';save()
    print(json.dumps({'status':'LOCK_BUSY','no_native_started':True}),flush=True)
    raise SystemExit(75)
receipt['lock_acquired_host_utc']=utc()
receipt['status']='RUNNING'
save()
print(json.dumps({'lock_acquired':True,'at':receipt['lock_acquired_host_utc'],'snapshot':plan['snapshot_commit'],'R3':'UNKNOWN'}),flush=True)
allowed=set(plan['allowed_axioms'])
fqn='CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap'
def parse_axioms(text):
    pat=re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]|'([^']+)'\s+does not depend on any axioms",re.S)
    got=[]
    for m in pat.finditer(text):
        name=m.group(1) or m.group(3)
        ax=[a.strip() for a in (m.group(2) or '').split(',') if a.strip()]
        got.append({'name':name,'axioms':ax})
    return got
def run(label,args,expected_names=None,version=None):
    logfile=out/(label+'.log')
    step={'label':label,'argv':[str(x) for x in args],'cwd':str(repo),'started_host_utc':utc(),'env_overrides':{'PATH_prefix':str(bin),'LEAN_NUM_THREADS':'1','TERM':'dumb','NO_COLOR':'1'},'status':'RUNNING','log':logfile.name}
    receipt['steps'].append(step);save()
    print(json.dumps({'start':label,'at':step['started_host_utc']}),flush=True)
    started=time.monotonic()
    with logfile.open('wb') as log:
        p=subprocess.run([str(x) for x in args],cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
    step['exit_code']=p.returncode
    step['wall_seconds']=round(time.monotonic()-started,6)
    step['completed_host_utc']=utc()
    step['raw_log']=hfile(logfile)
    txt=logfile.read_text(errors='replace')
    step['warning_lines']=len(re.findall(r'(?m)^.*\bwarning:',txt))
    step['error_lines']=len(re.findall(r'(?m)^.*\berror:',txt))
    valid=p.returncode==0
    if version:
        step['actual_version_output']=txt
        valid=valid and version in txt and 'eb6cafb' in txt
    if expected_names is not None:
        got=parse_axioms(txt)
        step['actual_axioms']=got
        found=[x['name'] for x in got]
        step['query_names_exact']=found==expected_names
        step['only_standard_axioms']=all(set(x['axioms'])<=allowed for x in got)
        valid=valid and step['query_names_exact'] and step['only_standard_axioms'] and step['warning_lines']==0 and step['error_lines']==0
    step['status']='PASS' if valid else 'FAIL';save()
    print(json.dumps({'finish':label,'status':step['status'],'exit':p.returncode,'seconds':step['wall_seconds'],'warnings':step['warning_lines'],'axiom_queries':len(step.get('actual_axioms',[]))}),flush=True)
    if not valid: raise RuntimeError('native gate failed: '+label)
try:
    run('lean-version',[bin/'lean','--version'],version='4.35.0')
    run('lake-version',[bin/'lake','--version'],version='4.35.0')
    run('dependencies',[bin/'lake','build','Round2.GaugeProduct','Mathlib.Analysis.Calculus.FDeriv.CompCLM','Mathlib.Analysis.Calculus.FDeriv.Prod','Mathlib.Algebra.Module.Submodule.Range','Mathlib.LinearAlgebra.Span.Basic'])
    module='CriticalEmbedding/NewBatch10'
    for name,label in [('OperatorEvaluationRange','producer-strict'),('OperatorEvaluationRangeChecks','observer-strict')]:
        obj=repo/'.lake/build/lib/lean'/module/(name+'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        run(label,[bin/'lake','env','lean','-j','1','-DwarningAsError=true','-o',str(obj.relative_to(repo)),module+'/'+name+'.lean'],[fqn])
    run('joint-43-targets',[bin/'lake','build',*plan['targets']])
    audit_obj=out/'Accepted98Axioms.olean'
    run('accepted-98-axioms-strict',[bin/'lake','env','lean','-j','1','-DwarningAsError=true','-o',str(audit_obj.relative_to(repo)),str((out/'Accepted98Axioms.lean').relative_to(repo))],plan['accepted_names'])
    receipt['status']='PASS'
    receipt['fresh_accepted_axiom_names']=98
except Exception as e:
    receipt['status']='FAIL'
    receipt['failure']=str(e)
finally:
    receipt['input_after']=[hfile(p) for p in inputs]
    receipt['inputs_unchanged']=receipt['input_before']==receipt['input_after']
    if not receipt['inputs_unchanged']: receipt['status']='FAIL_INPUT_MUTATION'
    receipt['completed_host_utc']=utc()
    fcntl.flock(fd,fcntl.LOCK_UN);os.close(fd)
    receipt['lock_released_host_utc']=utc()
    save()
    print(json.dumps({'final':receipt['status'],'at':receipt['completed_host_utc'],'inputs_unchanged':receipt['inputs_unchanged'],'R3':'UNKNOWN','receipt':str(out/'receipt-wait.json')}),flush=True)
sys.exit(0 if receipt['status']=='PASS' else 1)

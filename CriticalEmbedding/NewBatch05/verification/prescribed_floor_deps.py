from pathlib import Path
import hashlib, json, os, subprocess, sys, time

work = Path(__file__).resolve().parent
repo = work.parent / 'repo'
verify = repo / 'CriticalEmbedding/NewBatch05/verification'
runtime = Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin')
lock = '/workspace/shared/critical-lean-build.lock'
mods = ['KernelSurjectivityPersistence','LocalKernelSurjectivity','QuantitativeKernelSurjectivity','LocalQuantitativeKernel','BundleKernelEstimates','MovingKernelAdjointFloor','BundleKernelConorm']
mods = ['CriticalEmbedding.Stress.' + name for name in mods]
cut = ['CriticalEmbedding.Stress.KernelSurjectivity','Mathlib.Analysis.Normed.Module.FiniteDimension','Mathlib.Analysis.Normed.Operator.BoundedLinearMaps','Mathlib.Analysis.Normed.Operator.Prod','Mathlib.Tactic.Linarith','Mathlib.Topology.VectorBundle.Riemannian','Mathlib.Analysis.InnerProductSpace.Adjoint','Mathlib.Topology.VectorBundle.FiniteDimensional']

def paths(mod):
    root = repo / '.lake/packages/mathlib' if mod.startswith('Mathlib.') else repo
    base = root / '.lake/build'
    rel = Path(*mod.split('.'))
    ans = {s:(base / 'lib/lean' / rel).with_suffix(s) for s in ('.olean','.olean.hash','.ilean','.ilean.hash','.trace')}
    ans.update({s:(base / 'ir' / rel).with_suffix(s) for s in ('.c','.c.hash','.setup.json')})
    return ans

def hashpath(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None

def state(names):
    return {m:{s:hashpath(p) for s,p in paths(m).items()} for m in names}

def save(path,obj):
    with path.open('x') as f: json.dump(obj, f, indent=2);f.write('\n')

def checked_sources():
    tree = {q['path']:q['sha'] for q in json.loads((work.parent/'main-sync-32_tree.json').read_text())['tree']}
    result = {}
    for m in [*mods,cut[0]]:
        rel = m.replace('.','/')+'.lean'; data=(repo/rel).read_bytes(); git=hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest(); assert git==tree[rel]
        result[m]={'sha256':hashlib.sha256(data).hexdigest(),'git_blob':git}
    return result

if sys.argv[1]=='all':
    for item in ['preflight',*mods]:
        cmd = ['flock','-x',lock,sys.executable,str(Path(__file__).resolve()),'step',item]
        rc=subprocess.run(cmd).returncode
        if rc: sys.exit(rc)
    sys.exit(0)

item=sys.argv[2]; preflight=item=='preflight'; tag='prescribed-floor-dep-'+('preflight' if preflight else item.rsplit('.',1)[1].lower())+'-01'; out=verify/(tag+'.log'); receipt=verify/(tag+'.json')
assert not out.exists() and not receipt.exists()
protect=cut if preflight else cut+mods[:mods.index(item)]
before=state(protect);sources=checked_sources(); target_before=None if preflight else state([item])[item]
if not preflight and any(h for h in target_before.values()): raise RuntimeError(f'{item} already has artifacts: {target_before}')
cmd=[str(runtime/'lake'),'--no-cache']+(['--no-build'] if preflight else [])+['build']+['+'+n+':leanArts' for n in (cut if preflight else [item])]
env=os.environ.copy();env['PATH']=str(runtime)+os.pathsep+env['PATH'];env['LEAN_NUM_THREADS']='1';print('start',item,flush=True)
tm=time.monotonic()
with out.open('xb') as log: rc=subprocess.run(cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
elapsed=time.monotonic()-tm; after=state(protect);sources_after=checked_sources();target_after=None if preflight else state([item])[item]
rec={'command':cmd,'cwd':str(repo),'outer_flock':lock,'lean_num_threads':1,'exit_code':rc,'elapsed_seconds':elapsed,'raw_log_sha256':hashpath(out),'project_head':'29da96685ab360ed5a10128910627abda3fbb113','pins':{k:subprocess.check_output(['git','-C',str(repo/'.lake/packages'/k),'rev-parse','HEAD'],text=True).strip() for k in ['globalEmbedding','mathlib']},'sources_before':sources,'sources_after':sources_after,'protected_before':before,'protected_after':after,'protected_unchanged':before==after,'target_before':target_before,'target_after':target_after}
if not preflight and paths(item)['.trace'].is_file():
    t=json.loads(paths(item)['.trace'].read_text());rec['lake_trace']={'synthetic':t.get('synthetic',False),'command_log':t.get('log'),'inputs':t.get('inputs'),'outputs':t.get('outputs'),'depHash':t.get('depHash')}
save(receipt,rec);print('end',item,rc,round(elapsed,3),hashpath(out),flush=True)
if rc: print(out.read_text()[-1800:],flush=True);sys.exit(rc)
assert before==after and sources==sources_after
if not preflight: assert target_after['.olean'] and rec['lake_trace']['synthetic']==False

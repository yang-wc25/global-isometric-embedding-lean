from pathlib import Path
import hashlib,json,subprocess,re,sys,os,time
root=Path(__file__).resolve().parents[1]; priv=root/'agent_reuse_bridge';repo=root/'repo';e=repo/'CriticalEmbedding/NewBatch05/verification'
din=json.load(open(priv/'torus-imports-before.json')); records={};argmap={}; env=os.environ.copy();runtime='/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin';env['PATH']=runtime+os.pathsep+env['PATH'];env['LEAN_NUM_THREADS']='1'
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def write(p,d):
 with p.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
for row in din['modules']:
 if not row['other_objects']:continue
 for witness in row['other_objects']:
  obj=Path(witness);tr=obj.with_suffix('.trace')
  if not tr.exists():continue
  t=json.loads(tr.read_text())
  if t.get('synthetic') is not False or t['outputs']['m'] is not False:continue
  inputs=dict(t['inputs']);paths=[Path(k) for k in inputs if k.endswith('.lean')]
  if len(paths)!=1 or sha(paths[0])!=row['source_sha256']:continue
  source=paths[0];sourcebase=Path(str(source)[:-len(row['package_relative_path'])].rstrip('/'))
  if row['package']=='globalEmbedding':
   if subprocess.check_output(['git','-C',sourcebase,'rev-parse','HEAD'],text=True).strip()!=row['pin']:continue
   if subprocess.check_output(['git','-C',sourcebase,'show',row['pin']+':'+row['package_relative_path']])!=source.read_bytes():continue
  else:
   manifest=json.loads((sourcebase/'lake-manifest.json').read_text())
   other={a['name']:a['rev'] for a in manifest['packages']}
   if any(other[k]!=v for k,v in din['package_pins'].items()):continue
  if not any('Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc'==k for k in inputs):continue
  if 'Module.name: '+row['module'] not in inputs:continue
  obuild=Path(str(obj).split('/lib/lean/')[0]);pmod=Path(*row['module'].split('.'));out=t['outputs']
  files={s:((obuild/('ir' if s.startswith(('.c','.setup')) else 'lib/lean')/pmod).with_suffix(s)) for s in ('.olean','.olean.hash','.ilean','.ilean.hash','.c','.c.hash','.setup.json','.trace')}
  if not all(p.is_file() for p in files.values()):continue
  expect={'.olean':out['o'][0].split('.')[0],'.ilean':out['i'].split('.')[0],'.c':out['c'].split('.')[0]}
  if any(files[s+'.hash'].read_text().strip()!=v for s,v in expect.items()):continue
  rec={'module':row['module'],'source_path':str(source),'source_git_blob':row['source_git_blob'],'source_sha256':sha(source),'source_pin':row['pin'],'runtime':'Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc','original_lake_inputs':inputs,'original_lake_command':t['log'][0]['message'],'files':{s:{'path':str(p),'sha256':sha(p),'bytes':p.stat().st_size} for s,p in files.items()}}
  records[row['module']]=rec
  argmap['text:'+str(source)]=inputs[str(source)]
  for s,v in expect.items():argmap[str(files[s])]=v
  break
 else: raise RuntimeError('no valid witness for '+row['module'])
assert len(records)==34
tag='torus-import-dependencies-donors-'+sys.argv[1]
cmd=[runtime+'/lean','-j1','--run',str(priv/'TorusDonorHashes.lean'),*list(argmap)]
raw=e/(tag+'.log');start=time.monotonic()
with raw.open('xb') as f:
 status=subprocess.run(cmd,cwd=repo,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
receipt={'command':cmd,'cwd':str(repo),'exit_code':status,'elapsed_seconds':time.monotonic()-start,'inputs_count':len(argmap),'raw_log_sha256':sha(raw),'expected':argmap}
if status==0:
 actual={p:h for h,p in (l.split(' ',1) for l in raw.read_text().splitlines())}
 diff={k:[v,actual.get(k.removeprefix('text:'))] for k,v in argmap.items() if actual.get(k.removeprefix('text:'))!=v}
 receipt['mismatches']=diff
 if diff:receipt['exit_code']=1
write(e/(tag+'.json'),receipt);print('diffs',list(receipt.get('mismatches',{}).items())[:3],'status',receipt['exit_code'],flush=True)
if receipt['exit_code']:sys.exit(receipt['exit_code'])
records_path=priv/'torus-cross-objects-verified.json';write(records_path,records)
write(e/(tag+'-validated.json'),records)

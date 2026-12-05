import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

base = Path('/workspace/scratch/bba1b095a077')
repo = base/'repo'
import tempfile
out = Path(tempfile.mkdtemp(prefix='b01-moving-gram-olean-'))
logs = repo/'CriticalEmbedding/NewBatch01/MovingGram/Logs/production'
notes = logs
out.mkdir(exist_ok=True)
logs.mkdir(exist_ok=True)
stage = sys.argv[1]
sub = Path('CriticalEmbedding/NewBatch01/MovingGram')
src = sub/'Family.lean'
obj = src.with_suffix('.olean')
direct = [Path('CriticalEmbedding/NewBatch01')/name for name in ['MovingPencil/Family','NativeGram/Tangent','GramFamily/Smooth']]
prefix = repo/'.lake/build/lib/lean'
sha = lambda data: hashlib.sha256(data).hexdigest()
def item(path):
    data = path.read_bytes()
    return {'path':str(path), 'realpath':str(path.resolve()), 'size':len(data),
            'sha256':sha(data), 'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
for dep in (prefix/'CriticalEmbedding').rglob('*.olean*'):
    if not dep.name.endswith(('.olean','.olean.private','.olean.server')):
        continue
    relative = dep.relative_to(prefix)
    if relative == obj:
        continue
    target = out/relative
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        target.symlink_to(dep.resolve())
(out/sub).mkdir(parents=True,exist_ok=True)
def get_inputs():
    return [{'source':item(repo/name.with_suffix('.lean')),
             'object':item(out/name.with_suffix('.olean'))} for name in direct]
inputs = get_inputs()
assert [d['source']['sha256'] for d in inputs] == [
  'c6fa73a711fdbe87490980fe07f9895a1d7cbe9f557a84d2454ef039e669dedc',
  '48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97',
  '13964b0e97272e418220a8e992198f4b82a4a8ec656adc2db0da530bedc898f7']
assert [d['object']['sha256'] for d in inputs] == [
  '0ad534c50a4e44b11a3a1b4247a814877fccea9b5f04dddbe2b8092b4a8b11d1',
  '2b1580e2a9d8c3df8276374628a3a28a344f2130c40206900fcd650c3041db4c',
  'baf1bead232dcda86c8a6dd78b742f45b010057f409a591011766cfe74d0d911']
parents = ['lake-moving-pencil-01','lake-native-gram-02','lake-gram-family-01']
for entry,name in zip(inputs,parents):
    entry['producer_receipt'] = item(repo/'CriticalEmbedding/NewBatch01/Logs'/name/'receipt.json')
(logs/(stage+'-input-intake.json')).write_text(json.dumps(inputs,indent=2)+'\n')
pkgs = [repo/'.lake/packages'/p['name']/'.lake/build/lib/lean'
        for p in json.loads((repo/'lake-manifest.json').read_text())['packages']]
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,[out,*pkgs])))
lean = '/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean'
audit = notes/'Queries.lean'
name = 'CriticalEmbedding.NewBatch01.tangent_cometric_on_moving_kernel_chart'
audit.write_text('import CriticalEmbedding.NewBatch01.MovingGram.Family\n#check @'+name+'\n#print axioms '+name+'\n')
receipt = []
for cwd, rel in [(repo,src),(notes,Path(audit.name))]:
    f = cwd/rel
    initial = f.read_bytes()
    (logs/(stage+'-'+rel.stem+'.lean.txt')).write_bytes(initial)
    cmd = [lean,'-j1','-DwarningAsError=true']
    if cwd == repo:
        cmd += ['-o',str(out/obj)]
    cmd += [str(rel)]
    start = datetime.datetime.now(datetime.timezone.utc)
    run = subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    end = datetime.datetime.now(datetime.timezone.utc)
    log = logs/(stage+'-'+rel.stem+'.log')
    log.write_bytes(run.stdout)
    row = {'source':item(f), 'source_snapshot_sha256':sha(initial),'command':cmd,
           'start_utc':start.isoformat(),'end_utc':end.isoformat(),'exit':run.returncode,
           'log':item(log),'unchanged':f.read_bytes()==initial,'inputs_unchanged':get_inputs()==[{k:v for k,v in x.items() if k!="producer_receipt"} for x in inputs]}
    if cwd == repo and run.returncode == 0:
        row['object']=item(out/obj)
    receipt.append(row)
    (logs/(stage+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(rel,run.returncode,flush=True)
    if run.returncode:
        sys.exit(run.returncode)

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
out = Path(tempfile.mkdtemp(prefix='b01-schur-scaling-olean-'))
logs = repo/'CriticalEmbedding/NewBatch01/SchurScaling/Logs/production'
notes = logs
out.mkdir(exist_ok=True)
logs.mkdir(exist_ok=True)
stage = sys.argv[1]
sub = Path('CriticalEmbedding/NewBatch01/SchurScaling')
src = sub/'Basic.lean'
obj = src.with_suffix('.olean')
pkg = repo/'.lake/packages/globalEmbedding'
sha = lambda data: hashlib.sha256(data).hexdigest()
def item(path):
    data = path.read_bytes()
    return {'path':str(path), 'realpath':str(path.resolve()), 'size':len(data),
            'sha256':sha(data), 'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
(out/sub).mkdir(parents=True,exist_ok=True)
def get_inputs():
    return [{
        'source':item(pkg/'src/Upgrade/Upgrade/RankQSchur.lean'),
        'object':item(pkg/'.lake/build/lib/lean/Upgrade/RankQSchur.olean'),
        'producer_trace':item(pkg/'.lake/build/lib/lean/Upgrade/RankQSchur.trace'),
        'lake_manifest':item(repo/'lake-manifest.json')}]
inputs=get_inputs()
assert inputs[0]['source']['sha256']=='2966b612b433a02235d9e8840775fd5c4f33d4ef1d917d83cf5bdf1aa062e08a'
assert inputs[0]['object']['sha256']=='8a0a3bd090f63dbc8988cdafc9b8c06cb224ced4510ac706e0ba56b275ad39b5'
(logs/(stage+'-input-intake.json')).write_text(json.dumps(inputs,indent=2)+'\n')
pkgs = [repo/'.lake/packages'/p['name']/'.lake/build/lib/lean'
        for p in json.loads((repo/'lake-manifest.json').read_text())['packages']]
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,[out,*pkgs])))
lean = '/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean'
audit = notes/'Queries.lean'
name = 'CriticalEmbedding.NewBatch01.rankQSchur_smul_and_pivot_iff'
audit.write_text('import CriticalEmbedding.NewBatch01.SchurScaling.Basic\n#check @'+name+'\n#print axioms '+name+'\n')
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
           'log':item(log),'unchanged':f.read_bytes()==initial,'inputs_unchanged':get_inputs()==inputs}
    if cwd == repo and run.returncode == 0:
        row['object']=item(out/obj)
    receipt.append(row)
    (logs/(stage+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(rel,run.returncode,flush=True)
    if run.returncode:
        sys.exit(run.returncode)

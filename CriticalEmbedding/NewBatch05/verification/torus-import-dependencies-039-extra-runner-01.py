from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re
root=Path(__file__).resolve().parents[1];repo=root/'repo';e=repo/'CriticalEmbedding/NewBatch05/verification';r=json.loads((e/'torus-import-dependencies-039-01.json').read_text());assert r['exit_code']==0
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(Path(r['source']))==r['expected_source_sha256']
assert re.search(r'^module\s*$',Path(r['source']).read_text(),re.M)
missing=['.olean.server','.olean.private','.ir','.ir.sig']
target=next(Path(p) for p in r['produced'] if p.endswith('.olean'));stage=Path(r['produced'][str(target)]['source'])
d={'check_utc':datetime.now(timezone.utc).isoformat(),'module':r['module'],'source_sha256':sha(Path(r['source'])),'producer_receipt':str(e/'torus-import-dependencies-039-01.json'),'producer_receipt_sha256':sha(e/'torus-import-dependencies-039-01.json'),'mode':'Complete four missing output facets already emitted by the same original compiler invocation. Existing facets left intact.','installed_before':{},'produced':{}}
for p,sub in r['produced'].items():
 f=Path(p);z=Path(sub['source']);assert os.path.samefile(f,z) and sha(f)==sub['sha256'];d['installed_before'][p]=sha(f)
for s in missing:
 a=stage.with_suffix(s);b=target.with_suffix(s);assert a.is_file() and not b.exists();os.link(a,b);d['produced'][str(b)]={'source':str(a),'sha256':sha(b),'bytes':b.stat().st_size}
t='torus-import-dependencies-039-extra-01';raw=e/(t+'.log')
with raw.open('x') as f:f.write('Validated same source, same staged compiler output and all existing destination bytes. Added four previously absent real module facets.\n')
d.update(exit_code=0,raw_log=str(raw),raw_log_sha256=sha(raw))
with (e/(t+'.json')).open('x') as f:json.dump(d,f,indent=2);f.write('\n')
print('039 supplement 0',flush=True)

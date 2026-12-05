from pathlib import Path
import json,re,hashlib,datetime,sys
root=Path(__file__).resolve().parents[3];own=root/'CriticalEmbedding/Installation';stem=sys.argv[1]
manifest=json.loads((own/'UniformityValidation.json').read_text()); receipt=json.loads((own/'logs'/f'{stem}.json').read_text());raw=(own/'logs'/f'{stem}.log').read_text()
assert receipt.get('all_commands_exit_zero') is True
assert len(receipt['records'])==len(manifest['proof_sources'])+2 and all(r['exit']==0 for r in receipt['records'])
assert receipt['raw_log_sha256']==hashlib.sha256(raw.encode()).hexdigest()
records={r['source']:r for r in receipt['records'] if r['source']}
assert len(records)==len(manifest['proof_sources'])
for p in manifest['proof_sources']:
 data=(root/p['path']).read_bytes();blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(); r=records[p['path']]
 assert blob==p['source_blob']==r['source_blob_before']==r['source_blob_after'],(p['path'],blob)
 assert hashlib.sha256(data).hexdigest()==p['source_sha256']==r['source_sha256'] and r['source_unchanged']
block=None
# Exact newline-delimited framing avoids treating the JSON arrays as a greedy expression.
current=None;chunks=[]
for line in raw.splitlines(keepends=True):
 if line.startswith('COMMAND '):
  current=json.loads(line[len('COMMAND '):]);chunks=[]
 elif line.startswith('COMMAND_END '):
  if current and current[-1]=='CriticalEmbedding/Installation/UniformityChecks.lean':block=''.join(chunks)
  current=None
 elif current:chunks.append(line)
assert block is not None
queries={n:sorted(a.strip() for a in ax.split(',') if a.strip()) for n,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",block,re.S)}
queries.update({n:[] for n in re.findall(r"'([^']+)' does not depend on any axioms",block)})
expected={n for p in manifest['proof_sources'] for n in p['public_theorems']+p['public_data_declarations']}
allowed=set(manifest['allowed_axioms']);unexpected={n:a for n,a in queries.items() if set(a)-allowed}
forbidden=[]
for p in manifest['proof_sources']:
 for ln,line in enumerate((root/p['path']).read_text().splitlines(),1):
  if re.search(r'\b(sorry|admit|sorryAx)\b|^\s*(?:unsafe\s+)?axiom\s',line):forbidden.append({'path':p['path'],'line':ln,'text':line})
assert set(queries)==expected and len(queries)==manifest['axiom_queries'],(len(queries),expected-set(queries),set(queries)-expected)
assert not unexpected and not forbidden,(unexpected,forbidden)
out={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_base':manifest['source_base'],'receipt':f'logs/{stem}.json','raw_log':f'logs/{stem}.log','raw_log_sha256':receipt['raw_log_sha256'],'actual_commands':len(receipt['records']),'strict_sources':len(records),'actual_build_jobs':[int(n) for n in re.findall(r'Build completed successfully \((\d+) jobs\)',raw)],'expected_queries':len(expected),'observed_queries':len(queries),'missing':[],'extra':[],'unexpected_axioms':unexpected,'all_queries_standard_only':True,'all_sources_match_frozen_hashes':True,'forbidden_source_markers':forbidden,'main_theorem_proved':False,'queries':queries}
(own/'logs'/f'{stem}-validation.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='queries'},ensure_ascii=False,indent=2))

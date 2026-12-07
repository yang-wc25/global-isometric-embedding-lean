from pathlib import Path,PurePosixPath
from collections import Counter
import hashlib, io, json, os, re, stat, struct, tarfile, zlib, urllib.parse
ROOT=Path('/workspace/scratch/c07-recovery-20261207')
D=ROOT/'dh1-input-evidence-archive-01'
DIRS={'dh1-input-closure-audit-01':24,'dh1-fixed-project-source-recovery-01':26,'independent-dh1-input-closure-review-01':4,'root-dh1-input-readback-01':7,'dh1-phase1-publication-receipts-01':6,'dh1-phase1-publication-notice-01':2,'cli-config-source-recovery-01':4,'cli-config-independent-handoff-01':3}
def h(b):return {'bytes':len(b),'git':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
def regular(p):
 st=p.lstat();assert stat.S_ISREG(st.st_mode) and not p.is_symlink(),p
 with p.open('rb') as f:
  st2=os.fstat(f.fileno());assert (st.st_dev,st.st_ino,st.st_size)==(st2.st_dev,st2.st_ino,st2.st_size)
  b=f.read();assert len(b)==st.st_size
 return b
def pathok(k):
 p=PurePosixPath(k);assert isinstance(k,str) and not p.is_absolute() and len(p.parts)>0 and all(x not in ('.','..','') for x in p.parts) and k==str(p) and '\\' not in k and '\0' not in k,k
 return str(p)
raw=regular(D/'dh1-input-evidence-01.tar.gz');manifest=regular(D/'PAYLOAD-MANIFEST.json')
assert h(raw)=={'bytes':502810,'git':'6e7f486c3ef8f7a271a1c770addfc9f75f4cef54','sha256':'31c6a0ebcff2dd95902ff98548cf57cfe0e47778b6ea0aee8a7e8aaefdd62b5b'}
assert h(manifest)=={'bytes':36665,'git':'fed9628b481d262d042088f48b6f9b502776a45b','sha256':'fc6767db99500cf0d03bd5e542fe2640f915ca85c785cc1ab5136f6f79038ff5'}
assert raw[:4]==b'\x1f\x8b\x08\x00' and raw[4:8]==b'\0'*4
d=zlib.decompressobj(31);tar=d.decompress(raw)+d.flush()
assert d.eof and not d.unused_data and not d.unconsumed_tail
crc,size=struct.unpack('<II',raw[-8:]);assert crc==zlib.crc32(tar)==0xa0bffd84 and size==len(tar)==2375680
spec=json.loads(manifest);assert spec['directories']==DIRS and spec['originals_modified']==0
listed={}
for r in spec['files']:
 k=pathok(r['archive_path']);assert k not in listed and k.split('/')[0] in DIRS
 assert r['original_path']==str(ROOT/k) and r['preservation']=='exact'
 for p in [ROOT/k,*(ROOT/k).parents]:
  if p==ROOT:break
  assert not p.is_symlink()
 listed[k]=r['original_identity']
assert len(listed)==spec['payload_count']==76 and sum(r['bytes'] for r in listed.values())==spec['payload_bytes']==2277050
on_disk={}
for dr,n in DIRS.items():
 ps={}
 for p in sorted((ROOT/dr).rglob('*')):
  assert not p.is_symlink(),p
  if p.is_file():ps[str(p.relative_to(ROOT))]=regular(p)
  else:assert p.is_dir()
 assert len(ps)==n
 on_disk.update(ps)
assert set(listed)==set(on_disk)
data={}
with tarfile.open(fileobj=io.BytesIO(tar),mode='r:') as t:
 ms=t.getmembers();assert len(ms)==77 and not t.pax_headers
 for m in ms:
  n=pathok(m.name);assert n not in data and m.type==tarfile.REGTYPE and not m.pax_headers
  assert m.mode==0o444 and m.uid==m.gid==m.mtime==0 and m.uname==m.gname==m.linkname=='' and (m.devmajor,m.devminor)==(0,0)
  assert m.offset%512==0 and m.offset_data==m.offset+512 and tar[m.offset+257:m.offset+263]==b'ustar\x00'
  b=t.extractfile(m).read();assert len(b)==m.size
  if n=='PAYLOAD-MANIFEST.json':assert b==manifest
  else:assert b==on_disk[n] and h(b)==listed[n],n
  data[n]=b
 assert list(data)==sorted(data) and set(data)==set(listed)|{'PAYLOAD-MANIFEST.json'}
 end=((ms[-1].offset_data+ms[-1].size+511)//512)*512;assert len(tar)-end>=1024 and not any(tar[end:])
 assert all(x.offset==0 if i==0 else x.offset==((ms[i-1].offset_data+ms[i-1].size+511)//512)*512 for i,x in enumerate(ms))
def ids(r):return {k:r[k] for k in ('bytes','git','sha256')}
counts={}
for n,b in data.items():
 p=PurePosixPath(n)
 if n=='PAYLOAD-MANIFEST.json' or p.name.lower() not in ('manifest.json','audit-output-index.json'):continue
 d=json.loads(b);rows=d.get('files',d)
 if isinstance(rows,list):
  refs=[(str(Path(r['path']).relative_to(ROOT)),r) for r in rows]
 else:refs=[(str(p.parent/k),v) for k,v in rows.items()]
 for k,v in refs:assert h(data[k])==ids(v)==h(on_disk[k]),(n,k)
 counts[n]=len(refs)
assert len(counts)==7
cli=json.loads(data['cli-config-source-recovery-01/actual-fixed-source-reads.json'])
for f in cli['source_fetches']:
 sc=f['result']['structuredContent'];b=sc['content'].encode();a='cli-config-source-recovery-01/'+f['path']+'.source.txt';assert b==data[a] and h(b)['git']==sc['sha']
note='dh1-phase1-publication-notice-01';refs=json.loads(data[note+'/actual-readback.json']);notice=next(k for k in data if k.startswith(note+'/') and not k.endswith('.json'));assert h(data[notice])==ids(refs)
urlpat=re.compile(rb'''(?i)https?://[^\s"'<>\\]+''')
suslabel=re.compile(rb'''(?ix)["']?(?P<k>password|passwd|access[_-]?token|refresh[_-]?token|client[_-]?secret|api[_-]?key|oauth[_-]?token|credential|private[_-]?key|authorization)["']?\s*[:=]\s*["']?[A-Za-z0-9._/+=:-]{16,}''')
pattern_sign=re.compile(rb'''(?i)(?:[?&;]|%3f|%26)(?:sig(?:nature)?|token|code|access_token|sp|x-amz-(?:credential|signature|security-token))=''' )
keypat=re.compile(rb'(?i)(?:Bearer [A-Za-z0-9._~-]{20,}|-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----|github_pat_[a-zA-Z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,})')
hits=[];urls=0
for k,b in data.items():
 b.decode('utf-8')
 for u in urlpat.findall(b):
  urls+=1;uri=urllib.parse.urlsplit(u.decode('utf-8')); 
  if pattern_sign.search(u) or uri.username or uri.password:hits.append([k,'URL access material'])
 for m in suslabel.finditer(b):hits.append([k,m.group('k').decode()])
 if keypat.search(b):hits.append([k,'token/key-shaped block'])
assert not hits,[(n,t) for n,t in hits]
print(json.dumps({'archive':h(raw),'manifest':h(manifest),'single_gzip_frame':True,'crc32':format(crc,'08x'),'uncompressed_tar_bytes':size,'regular_members':len(data),'payload_count':len(listed),'source_bytes':spec['payload_bytes'],'original_counts':DIRS,'internal_maps_and_counts':counts,'all_internal_refs':sum(counts.values()),'additional_published_receipt_refs':{'cli_source_fetches':3,'phase1_notice':1},'terminal_zero_padding':len(tar)-end,'all_members_utf8':len(data),'http_url_occurrences_scanned':urls,'limited_patterns_hits':hits,'no_archive_programs_executed':True},sort_keys=True))

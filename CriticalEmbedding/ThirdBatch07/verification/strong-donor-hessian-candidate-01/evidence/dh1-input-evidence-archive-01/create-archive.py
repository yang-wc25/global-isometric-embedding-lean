from pathlib import Path
import gzip
import hashlib
import io
import json
import stat
import tarfile
import zlib

BASE = Path("/workspace/scratch/c07-recovery-20261207")
OUT = BASE / "dh1-input-evidence-archive-01"
DIRECTORIES = [
    "dh1-input-closure-audit-01",
    "dh1-fixed-project-source-recovery-01",
    "independent-dh1-input-closure-review-01",
    "root-dh1-input-readback-01",
    "dh1-phase1-publication-receipts-01",
    "dh1-phase1-publication-notice-01",
    "cli-config-source-recovery-01",
    "cli-config-independent-handoff-01",
]
def digest(b):
    return {"bytes":len(b),"git":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def save(name, b):
    with (OUT/name).open("xb") as f:f.write(b)
    assert (OUT/name).read_bytes()==b
    return digest(b)
payload = {}
records = []
directory_counts = {}
for name in DIRECTORIES:
    root = BASE/name
    count = 0
    for path in sorted(root.rglob("*")):
        assert not path.is_symlink(), path
        if path.is_dir():continue
        assert stat.S_ISREG(path.stat().st_mode),path
        key = path.relative_to(BASE).as_posix()
        assert not key.startswith("/") and ".." not in Path(key).parts
        data = path.read_bytes()
        payload[key] = data
        records.append({"archive_path":key,"original_path":str(path),"original_identity":digest(data),"preservation":"exact"})
        count += 1
    directory_counts[name] = count
assert len(payload)==76 and len(records)==76, directory_counts
manifest = {
    "scope":"Exact data/source dependency evidence and original phase-one publication receipts. No native execution, artifact freshness or sidecar correction is asserted.",
    "directories":directory_counts,
    "files":records,
    "payload_count":len(payload),
    "payload_bytes":sum(map(len,payload.values())),
    "originals_modified":0,
}
raw = (json.dumps(manifest,ensure_ascii=False,indent=2)+"\n").encode()
save("PAYLOAD-MANIFEST.json",raw)
packed = dict(payload)
packed["PAYLOAD-MANIFEST.json"] = raw

def build():
    buf=io.BytesIO()
    with tarfile.open(fileobj=buf,mode="w",format=tarfile.USTAR_FORMAT) as tf:
        for name,data in sorted(packed.items()):
            info=tarfile.TarInfo(name)
            info.size=len(data)
            info.mode=0o444
            info.uid=info.gid=0
            info.uname=info.gname=""
            info.mtime=0
            tf.addfile(info,io.BytesIO(data))
    return buf.getvalue()

tar=build()
assert tar==build()
gz=gzip.compress(tar,compresslevel=9,mtime=0)
assert gz==gzip.compress(build(),compresslevel=9,mtime=0)
dec=zlib.decompressobj(31)
restored=dec.decompress(gz)+dec.flush()
assert restored==tar and dec.eof and not dec.unused_data and not dec.unconsumed_tail
seen={}
with tarfile.open(fileobj=io.BytesIO(restored),mode="r:") as tf:
    for entry in tf:
        assert entry.isfile() and not entry.pax_headers
        assert entry.mode==0o444 and entry.uid==entry.gid==entry.mtime==0
        assert entry.name not in seen and entry.name in packed
        body=tf.extractfile(entry).read()
        assert body==packed[entry.name]
        seen[entry.name]=digest(body)
assert set(seen)==set(packed)
report={
    "archive":save("dh1-input-evidence-01.tar.gz",gz),
    "manifest":digest(raw),
    "ordinary_members":len(seen),
    "exact_original_payloads":len(payload),
    "original_payload_bytes":sum(map(len,payload.values())),
    "tar_bytes":len(tar),
    "single_gzip_frame":True,
    "gzip_crc32":format(int.from_bytes(gz[-8:-4],"little"),"08x"),
    "gzip_isize":int.from_bytes(gz[-4:],"little"),
    "deterministic_twice":True,
    "directories":directory_counts,
    "new_native":0,
    "package_or_archived_code_executed":0,
    "shared_writes":0,
}
save("creation-result.json",(json.dumps(report,indent=2)+"\n").encode())
print(json.dumps(report))

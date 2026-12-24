"""Export matching CE modules only, for a disposable editor environment."""
from pathlib import Path
import sys, os, subprocess, json, re, hashlib, zipfile, tempfile, shutil
from concurrent.futures import ThreadPoolExecutor
import neon_bundle as nb
import neon_restore as nr
import strict_cones as sc
from gh_lean_worker import blob_sha
requested=json.loads(Path("scripts/editor-requests.json").read_text())
assert 0<len(requested)<550 and all(re.fullmatch(r"CriticalEmbedding(?:\.\w+)+",m) for m in requested)
def keys(rev):
    with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        db=sc.Objects(proc)
        rt=db.root(rev)
        extra=subprocess.check_output(["git","ls-tree","-r",rev,"--","CriticalEmbedding/NewBatch07/Sublevel/Verification"])
        base=[nb.PREFIX,*[rt[n]for n in sc.CONFIG],blob_sha(b"\n".join(x for x in extra.splitlines() if x.endswith(b"/declarations.json")))]
        out={}
        def visit(m):
            if m not in out:
                out[m]=None
                oid=db.lookup(rt,m)
                if oid:
                    ds=db.imports(oid)
                    if ds is not None:
                        row=[*base,m,oid,*[visit(d)for d in ds]]
                        if all(row):out[m]=blob_sha("\0".join(row).encode())
            return out[m]
        return {m:visit(m) for m in requested if visit(m)}
def wanted(rev):
    return keys(rev)
base=keys('fad22ebf27967686bc16c8b31f1fa8b7cfa1a070')
goal=keys('cb9049407fe1b22ce679d62f89f82621f4024f2a')
for m,k in keys('daddae7beee5a8dcbc43fe80d56603f0ecfb7087').items():
    if m not in goal:goal[m]=k
for m,k in base.items():goal.setdefault(m,k)
root=Path("editor-ready")
root.mkdir(exist_ok=True)
src=nb.ROOT/"lib/lean"
done={}
exts=['olean','olean.private','olean.server','ir','ilean']
def emit(m):
    if m in done:return
    p=m.replace('.','/')
    if not (src/(p+".olean")).is_file():return
    files={}
    for ext in exts:
        n=p+"."+ext;old=src/n
        if old.is_file() and not old.is_symlink():
            dst=root/n;dst.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(old,dst)
            files[n]=old.stat().st_size
    done[m]=[goal[m],files]
for m,k in goal.items():
    if k==base.get(m):emit(m)
print("base",len(done),"target",len(goal),flush=True)
entries=nr.artifact_pages()
def get(art):
    try:
        run=nr.api("runs/"+str(art['workflow_run']['id']))
        if not nr.trusted(run,'main') or run["head_sha"]!=art['workflow_run']['head_sha']:return
        with nr.request(f"artifacts/{art['id']}/zip")as conn:
            z=tempfile.TemporaryFile();h=hashlib.sha256()
            for b in iter(lambda:conn.read(1048576),b""):
                if len(b)+z.tell()>art['size_in_bytes']:return
                z.write(b);h.update(b)
        if z.tell()==art["size_in_bytes"] and art["digest"]=="sha256:"+h.hexdigest():return z
    except Exception as exc:print("skip",art['id'],type(exc).__name__)
remaining={m:k for m,k in goal.items() if m not in done}
used=0
with ThreadPoolExecutor(max_workers=3)as pool:
    candidates=nr.select(entries,remaining)
    for _ in range(12):
        batch=[]
        for art in candidates:
            if used+art['size_in_bytes']>1073741824:continue
            used+=art['size_in_bytes'];batch.append(art)
            if len(batch)==3:break
        if not batch:break
        for a,z in zip(batch,pool.map(get,batch)):
            if z:
                with z,zipfile.ZipFile(z) as bundle:
                    hit=nr.install(bundle,remaining)
                    for m in hit:emit(m);remaining.pop(m,None)
                    print("hit",a['workflow_run']['id'],len(hit),flush=True)
print("covered",len(done),"unavailable",sorted(set(requested)-set(done)),flush=True)
assert done
(root/'manifest.json').write_text(json.dumps(done,sort_keys=True))

"""Read-only probe of ZIP directory placement in existing upstream bundles."""
import json, os, io, zipfile, time, re
import urllib.request as req
from concurrent.futures import ThreadPoolExecutor
import neon_restore as nr
import neon_bundle as nb
def examine(artifact):
    ident=artifact['id']
    size=artifact["size_in_bytes"]
    start=max(0,size-384*1024)
    url="https://api.github.com/repos/"+os.environ["GITHUB_REPOSITORY"]+f"/actions/artifacts/{ident}/zip"
    r=req.Request(url,headers={"Range":f"bytes={start}-{size-1}","Accept-Encoding":"identity"})
    r.add_unredirected_header('Authorization','Bearer '+os.environ['GITHUB_TOKEN'])
    try:
        t=time.monotonic()
        with req.urlopen(r,timeout=10) as response:
            if response.status!=206 or response.headers.get('Content-Range')!=f"bytes {start}-{size-1}/{size}":
                print('range response',ident,response.status,response.headers.get('Content-Range'))
                return None
            data=response.read(size-start+1)
        if len(data)!=size-start: raise ValueError
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            member=archive.getinfo("manifest.json")
            if member.file_size>4000000 or member.header_offset<0:raise ValueError("bounds")
            payload=json.loads(archive.read(member))
            entries=payload['modules']
            if payload.get("schema")!=nb.PREFIX:raise ValueError("schema")
        print(ident,artifact["workflow_run"]["id"],"items",len(entries),"tail",len(data)-member.header_offset,"seconds",round(time.monotonic()-t,2))
        return {k:v[0]for k,v in entries.items()}
    except Exception as e:
        print(ident,"skip",type(e).__name__,getattr(e,"code",""))
        return None
items=nr.artifact_pages()
arts=[a for a in items if a["name"].startswith(nb.PREFIX) and a['name'].endswith("-all") and a["workflow_run"]["head_branch"]=="main" and not a.get("expired")][:15]
now=time.monotonic()
with ThreadPoolExecutor(max_workers=5) as pool:
    summary={a['id']:data for a,data in zip(arts,pool.map(examine,arts)) if data}
print("partial manifests",len(summary),len(arts),"seconds",round(time.monotonic()-now,2))
for target in ["Coefficients.NativeElectionSignedHistory","Coefficients.NativeOriginalMaterialSpectralRoom","Feedback.Neon2MainBandExecution","Coefficients.NativeMeasuredFixedHaarColumns","Feedback.Neon2MainTwoBandCarrierGlue"]:
    name="CriticalEmbedding."+target
    keys=nb.plan(dict(commit_sha='1e8f6027b4c4475041d5801d23eff682cafd4071',req=dict(targets=[name],overlays=[],files=[],allow_top=False)))
    keys.pop(name,None)
    scores=[(sum(keys.get(m)==key for m,key in meta.items()),i)for i,meta in summary.items()]
    print(target,len(keys),"potential",sorted(scores,reverse=True)[:6])

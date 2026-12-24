"""Replay the original and proposed download orders against identical module keys."""
import time
import neon_restore as nr, neon_bundle as nb
from concurrent.futures import ThreadPoolExecutor
items=nr.artifact_pages()
before=time.monotonic()
# Read-only simulation of main. This workflow never installs or publishes cache files.
index,spent=nr.index_large(items,"main",before+12)
print("metadata",len(index),spent,round(time.monotonic()-before,2))
def choose(wanted,new):
    live=dict(wanted);used=set();n=spent if new else 0;hits=0;zero=0
    while len(used)<10:
        b=set();selected=[]
        for art in nr.select([a for a in items if a["id"] not in used],live,index=index if new else {},reserved=b):
            if art["size_in_bytes"]+n>nr.MAX_DOWNLOAD:continue
            n+=art['size_in_bytes'];used.add(art['id']);selected.append(art)
            if new:b.update(nr.keys_for(art,index))
            if len(selected)>=3 or len(used)>=nr.MAX_ARCHIVES:break
        if not selected:break
        for a in selected:
            matches=[k for k,v in live.items()if v[:10]in nr.keys_for(a,index)]
            for k in matches:live.pop(k)
            zero+=not matches;hits+=len(matches)
    return hits,zero,n//1048576,len(used)
for target in ["Coefficients.NativeElectionSignedHistory","Coefficients.NativeOriginalMaterialSpectralRoom","Feedback.Neon2MainBandExecution","Coefficients.NativeMeasuredFixedHaarColumns","Feedback.Neon2MainTwoBandCarrierGlue","Feedback.Neon2MainRoomSubBallCore"]:
    name="CriticalEmbedding."+target
    keys=nb.plan(dict(commit_sha="1e8f6027b4c4475041d5801d23eff682cafd4071",req=dict(targets=[name],overlays=[],files=[],allow_top=False)))
    keys.pop(name,None)
    print('coverage',target,choose(keys,False),choose(keys,True))

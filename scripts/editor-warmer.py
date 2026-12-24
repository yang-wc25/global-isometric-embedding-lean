"""Prepare Colab editor artifacts. Never a verification result."""
from pathlib import Path
import json,os,sys,shutil,subprocess
import neon_bundle as nb
import neon_restore as nr
stage=os.environ['GROUP']
mods=["CriticalEmbedding.Coefficients.NativeMeasuredHaarField","CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields"]
sha='82af3b9973eb13d126e43a633a3d7d2f7770b25b'
keys={}
for m in mods:
    spec={"commit_sha":sha,"req":{"targets":[m],"files":[],"overlays":[],"allow_top":False}}
    k=nb.plan(spec)
    if not k.get(m): raise ValueError(m)
    keys.update(k)
if sys.argv[1]=="restore":
    nr.restore(keys,"editor")
    print("sources",len(keys),len(mods))
elif sys.argv[1]=="build":
    # Only already-covered upstream dependencies, no new proof targets.
    result = subprocess.run(["lake","build",*mods], stdout=open('/tmp/prepare.log','w'),stderr=subprocess.STDOUT)
    print("return",result.returncode)
    for line in Path('/tmp/prepare.log').read_text(errors='replace').splitlines():
        if line.startswith(('error:', '✔','✖','Build completed')): print(line[:200])
    result.check_returncode()
elif sys.argv[1]=="export":
    src=nb.ROOT/"lib/lean"
    d=Path('editor-extra');d.mkdir(exist_ok=True)
    manifest={}
    for m in mods:
        stem=m.replace(".","/")+"."
        files={}
        for ext in ['olean','olean.server','olean.private','ilean','ir']:
            f=stem+ext
            if (src/f).is_file():
                (d/f).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(src/f,d/f)
                files[f]=(d/f).stat().st_size
        assert stem+'olean' in files
        manifest[m]=[keys[m],files]
    (d/'manifest.json').write_text(json.dumps(manifest))
    print("packed",len(manifest))
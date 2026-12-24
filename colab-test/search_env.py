"""Read the package environment once per unchanged project configuration."""
import subprocess,os,time,tempfile,json
from pathlib import Path
import ce_live_runtime as rt
env=dict(os.environ)
root=Path('/content/repo')
count=[]
original=subprocess.check_output
def countcalls(*args,**kwargs):
    if args[0]==['lake','env','printenv','LEAN_PATH']:count.append(1)
    return original(*args,**kwargs)
subprocess.check_output=countcalls
def fetch():
    start=time.monotonic()
    path=rt._search_path(root,env,15)
    print('path read',round(time.monotonic()-start,5),'cold calls',len(count),flush=True)
    return path
try:
    (root/'lakefile.lean').write_text("import Lake\nopen Lake DSL\npackage envMemo\n")
    v=fetch()
    assert v and fetch()==v and len(count)==1
    (root/'lakefile.lean').write_text("import Lake\nopen Lake DSL\npackage envMemo\n-- changed\n")
    w=fetch()
    assert w and len(count)==2
    assert fetch()==w and len(count)==2
    env['LEAN_PATH']='/tmp/ce-search-test'
    assert '/tmp/ce-search-test' in fetch() and len(count)==3
    print('PASS lookup, cached lookup, manifest and environment invalidation')
finally:
    subprocess.check_output=original

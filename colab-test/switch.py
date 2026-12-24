"""Isolated real Lean tests for the two editor slots. Does not check any project proof."""
import time, os, sys, subprocess,tempfile,types
from pathlib import Path
import ce_live_runtime as rt
import stage_input as sh
root=Path('/content/repo')
(root/'lean-toolchain').write_text(Path('lean-toolchain').read_text())
lib=subprocess.check_output(['lean','--print-prefix'],text=True).strip()+'/lib/lean'
rt._free_memory=lambda: 7*1024**3
def run(file,text,kind):
    assert rt.check(file,kind="lean",root=root,search_path=lib,text=text,wait=30)
    v=rt._client
    stat=v.wait(20)
    print('observe',file,v.proc.pid,v.version,stat['state'],stat['errors'],flush=True)
    assert stat['state']==kind and v.source==text and v.path==root/file
    return v
with tempfile.TemporaryDirectory()as folder:
    wt=Path(folder)
    a="import Init\nexample : Nat := 12\n"
    b="import Init\nexample : Bool := true\n"
    bad="import Init\nexample : Nat := true\n"
    (wt/'X.lean').write_bytes(a.replace('\n','\r\n').encode())
    msgA=sh._inline_source(wt,'X.lean')
    (wt/'X.lean').write_text(bad)
    msgB=sh._inline_source(wt,'X.lean')
    try:
        ns={};exec(msgB,ns); assert ns['_ce_source']==bad
        exec(msgA,ns);assert ns['_ce_source']==a and (root/'X.lean').read_text()==a
        assert not (root/'hot_single.lean').exists()
        print("versions isolated")
        x=run('X.lean',a,'diagnostics-complete')
        saved=rt.LeanLive
        def fail_start(*args,**kwargs):
            raise TimeoutError('simulated Lake setup timeout')
        rt.LeanLive=fail_start
        assert not rt.check('Cold.lean',kind='lean',root=root,search_path=lib,text=b)
        assert rt._client is x and rt.ready(x)
        rt.LeanLive=saved
        # Simulate a hot upgrade from an older version with a vacant front slot.
        rt._set_pool([(None,None),*rt._pool()])
        assert run('X.lean',a,'diagnostics-complete') is x
        assert rt._client is x and len(rt.clients())==1
        print('PASS keep active document on launch failure and recover after sparse migration')
        y=run('Y.lean',b,'diagnostics-complete')
        assert x is not y and rt.ready(x)
        z=run('X.lean',bad,'errors')
        assert z is x and x.version==2 and len(rt.clients())==2
        assert run('Y.lean',b,'diagnostics-complete') is y
        assert run('X.lean',a,'diagnostics-complete') is x and x.version==3
        stamp=rt._inputs
        (root/'lakefile.lean').write_text('-- test reinitialization\n')
        x2=run('X.lean',a,'diagnostics-complete')
        assert x2 is not x and not rt.ready(x)
        assert rt.ready(y)
        rt._free_memory=lambda: 3*1024**3
        z=run('Z.lean',a,'diagnostics-complete')
        assert len(rt.clients())==1 and rt.ready(z)
        assert not rt.check('Bad.lean',kind='lean',root=root,text="import CriticalEmbedding.Unavailable\n",search_path=lib)
        assert rt.ready(z)
        print("PASS exact source, two live servers, return to first, error recovery, invalidation, memory bounds, missing import")
    finally:
        rt.release()
        assert not rt.clients()

"""Exercise the real Lean server and the generated notebook cells on a Linux runner."""
from pathlib import Path
import tempfile,subprocess,os,sys,json,shutil,uuid,time,contextlib,io
import stage_input as cli
import ce_live_runtime as rt
root=Path('/content/repo')
lib=subprocess.check_output(['lean','--print-prefix'],text=True).strip()+'/lib/lean'
rt._free_memory=lambda: 9*1024**3
cli.COLAB_BIN="transfer"
def transfer(argv,timeout):
    shutil.copyfile(argv[-2],argv[-1])
cli.sh=transfer
def submit(file, text):
    token=uuid.uuid4().hex
    begin=time.monotonic()
    assert rt.check(file,kind='lean',origin='selftest',root=root,search_path=lib,
                    text=text,wait=20,ticket=token)
    t=time.monotonic()-begin
    v=rt._client
    state=Path('/content/neon24/lean-live')/(token+'.json')
    d=json.loads(state.read_text())
    assert (d['ticket'],d['pid'],d['version'])==(token,v.proc.pid,v.version)
    print('EDIT',file,round(t,2),'s',d['status']['state'])
    return token,file,v.version,v.proc.pid
def wait(key):
    return cli._read_diagnostics('gha',*key,wait=45)
ok="import Init\nexample : Nat := 2\n"
bad="import Init\nexample : Nat := true\n"
slow="import Init\n#eval IO.sleep 2000\nexample : Nat := 2\n"
try:
    a=submit('A.lean',slow)
    assert not rt._client.final
    b=submit('B.lean',bad)
    c=submit('C.lean',ok)
    assert len(rt.clients())==3 and len(set(k[3] for k in (a,b,c)))==3
    assert wait(c)=='diagnostics-complete'
    assert wait(a)=='diagnostics-complete'
    assert wait(b)=='errors'
    fixed=submit('B.lean',ok)
    assert fixed[3]==b[3] and fixed[2]==b[2]+1 and wait(fixed)=='diagnostics-complete'
    assert wait(b)=='errors'
    paused=submit('C.lean',slow)
    newer=submit('C.lean',bad)
    assert paused[3]==newer[3] and wait(newer)=='errors'
    assert wait(paused) is None
    try:wait((*newer[:2],newer[2]+1,newer[3]));raise AssertionError('unverified ID accepted')
    except ValueError:pass
    flag=rt._pending
    rt._pending=lambda c:True
    assert not rt.check('Busy.lean',kind='lean',root=root,search_path=lib,text=ok)
    assert len(rt.clients())==3
    rt._pending=flag
    rt._free_memory=lambda: 3*1024**3
    assert wait(submit('D.lean',ok))=='diagnostics-complete'
    assert len(rt.clients())==1
    print('PASS three concurrent editors, early cell release, errors, old ticket, rapid revision, memory')
finally:
    rt.release()
# Execute the normal command, with a local transport for this test.
(root/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage demo\n')
ns={}
def kernel(sess,py,timeout,stream):
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):exec(py,ns)
    s=buf.getvalue()
    assert 'CE_LIVE_STARTED' in s,s
    print(s)
    return s
cli.colab_exec_py=kernel
cli._invalidate_cached_file=lambda *args: None
try:
    with tempfile.TemporaryDirectory()as tmp:
        (Path(tmp)/'Test.lean').write_text(bad)
        cli.cmd_lean('gha',tmp,'Test.lean',timeout=55)
        v=ns['_ce_runtime']._client
        assert v.status()['state']=='errors' and v.source==bad
        (Path(tmp)/'Test.lean').write_text(ok)
        cli.cmd_lean('gha',tmp,'Test.lean',timeout=55)
        assert v.version==2 and v.status()['state']=='diagnostics-complete'
        print('PASS generated cell, client polling, same PID and no old error')
finally:
    if ns.get('_ce_runtime'): ns['_ce_runtime'].release()

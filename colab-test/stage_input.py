import sys,time,tempfile,os,shutil,json,subprocess,hashlib,uuid,base64,zlib,tarfile,io
from pathlib import Path
def _inline_source(wt: Path, rel: str):
    """Write one exact version in the same remote cell that consumes it."""
    base=wt.resolve()
    fp=(base / rel).resolve()
    if not fp.is_relative_to(base) or fp.suffix!='.lean':
        raise ValueError('Expected a project .lean file')
    data=fp.read_bytes().replace(b"\r\n",b"\n")
    payload=base64.b64encode(zlib.compress(data,3)).decode('ascii')
    return f"""
def _ce_stage():
    from pathlib import Path
    import base64,zlib,tempfile,os
    base=Path('/content/repo').resolve()
    p=(base/{rel!r}).resolve()
    if not p.is_relative_to(base) or p.suffix!='.lean': raise ValueError(p)
    data=zlib.decompress(base64.b64decode({payload!r}))
    changed=not p.is_file() or p.read_bytes()!=data
    if changed:
        p.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as f:
            f.write(data)
        os.replace(f.name,p)
    print('[CE-LSP] source',p.name,'updated' if changed else 'unchanged',flush=True)
    return data.decode('utf-8-sig')
_ce_source=_ce_stage()
"""

def upload_single_file(sess: str, wt: Path, rel: str):
    rel=rel.replace("\\","/")
    _invalidate_cached_file(sess,rel)
    result=colab_exec_py(sess,_inline_source(wt,rel),timeout=60)
    return 'updated' in result

# CE-LSP: only the Python launcher runs here. The editor process, messages
# and source checks stay inside this session's Colab kernel.
def live_bootstrap(enabled=True):
    if not enabled or os.environ.get("CE_LSP","1").lower() in ("0","false","off"):
        return "_ce_runtime = None\n"
    src = Path(__file__).with_name("ce_live_runtime.py")
    if not src.is_file():
        print("[CE-LSP] No runtime bundle, using native Lean",flush=True)
        return "_ce_runtime = None\n"
    import base64, zlib
    raw=src.read_bytes()
    payload = base64.b64encode(zlib.compress(raw, 4)).decode()
    rev = hashlib.sha256(raw).hexdigest()[:16]
    caller = "selftest" if os.environ.get("CE_LSP_SELFTEST")=="1" else "workflow"
    return f"""
# CE-LSP auto / {caller}
def _ce_load():
    import base64, zlib, sys, types
    old = sys.modules.get('_ce_live_runtime')
    if getattr(old,'_revision',None)=={rev!r}: return old
    new=types.ModuleType('_ce_live_runtime')
    exec(compile(zlib.decompress(base64.b64decode({payload!r})), '<ce_live_runtime>', 'exec'),vars(new))
    new._revision={rev!r}
    if old is not None:
        if hasattr(new,'_spare') and hasattr(old,'_inputs'):
            for k in ('_client','_inputs','_spare','_spare_inputs','_third','_third_inputs'):
                setattr(new,k,getattr(old,k,None))
                setattr(old,k,None)
        else: old.release()
    sys.modules['_ce_live_runtime']=new
    return new
try:
    _ce_runtime = _ce_load()
except Exception as _ce_problem:
    _ce_runtime = None
    print('[CE-LSP] load failed; using native Lean',str(_ce_problem)[:160],flush=True)
_ce_caller = {caller!r}
"""


def live_draft(native_cell, rel, draft, wait=90):
    """For one-off Colab proof snippets. No .lean is written during LSP use."""
    import textwrap
    return live_bootstrap()+f"""
_ce_done = _ce_runtime is not None and _ce_runtime.check(
    {rel!r},kind='lean',origin=_ce_caller,text={draft!r},probe=True,
    wait={int(wait)},controller=globals().get('live'))
if _ce_done:
    print('[CE-LSP] Draft only. Set CE_LSP=0 for the original native probe.',flush=True)
else:
"""+textwrap.indent(native_cell,"    ")

def cmd_lsp(args):
    py = live_bootstrap() + f"""
def _ce_inspect():
    import time
    m=_ce_runtime
    if m is None: return print('[CE-LSP] disabled')
    x=m._client
    query={getattr(args,'file',None)!r}
    clients=m.clients() if hasattr(m,'clients') else [x] if m.ready(x) else []
    if {getattr(args,'list',False)!r}:
        for c in clients:
            try: state=c.wait(0.2) if c.version else c.status()
            except Exception: state=c.status()
            print('FILE',c.path,'PID',c.proc.pid,'VERSION',c.version,'STATE',state['state'])
        return
    if query:
        from pathlib import Path
        dest=(Path('/content/repo')/query).resolve()
        x=next((c for c in clients if c.path==dest),None)
        if x is None:return print('[CE-LSP] file not open:',query)
    if {args.close!r} and query:
        m.forget(x)
        return print('[CE-LSP] released',query)
    if {args.close!r}:
        m.release()
        return print('[CE-LSP] released automatic checker')
    if not m.ready(x):
        x=globals().get('live')
        if not m.ready(x): return print('[CE-LSP] no open document')
    state=x.wait({args.wait}) if {args.wait}>0 else x.status()
    m._summary('inspect',_ce_caller,str(x.path),x,time.monotonic(),'query',state)
    print('FILE',str(x.path),'FEEDBACK',state,flush=True)
    if {getattr(args,'diags',False)!r}: m._extra(x,limit=80)
    if {args.line!r}:
        print('AT',x.at({args.line!r},{args.column!r},{args.kind!r},timeout=12))
_ce_inspect()
"""
    colab_exec_py(args.session,py,timeout=args.wait+45,stream=True)

def _read_diagnostics(sess, token, rel, version, pid, wait):
    """Request this ticket's snapshots through file transfer. No Jupyter execution."""
    import re
    if not re.fullmatch('[0-9a-f]{32}',token): raise ValueError('invalid diagnostic ID')
    path='/content/neon24/lean-live/'+token+'.json'
    deadline=time.monotonic()+max(0,wait)
    printed=set()
    last=None
    delay=2
    with tempfile.TemporaryDirectory() as td:
        dst=Path(td)/'report.json'
        while True:
            try:
                if dst.exists():dst.unlink()
                sh([COLAB_BIN,'download','-s',sess,path,str(dst)],timeout=25)
                report=json.loads(dst.read_text())
                if (report['ticket'],report['path'],report['version'],report['pid'])!=(token,rel,version,pid):
                    raise ValueError('wrong diagnostic version')
                state=report['status']
                marker=(state['state'],state.get('errors'),state.get('warnings'))
                if marker!=last:
                    print('[CE-LSP]',rel,'v'+str(version),state['state'],'errors',marker[1],'warnings',marker[2],
                          str(report['elapsed'])+'s',flush=True)
                    last=marker
                for line,col,msg in state.get('locations',[]):
                    level='warning' if msg.startswith('[incomplete-proof]') else 'error'
                    if (line,col,msg) not in printed:
                        print(f'{rel}:{line}:{col}: {level}: {msg}',flush=True)
                        printed.add((line,col,msg))
                if state['state'] in ('diagnostics-complete','errors','incomplete-proof'):
                    for item in report.get('notes',[]): print(item,flush=True)
                    if state.get('proof_alerts'):print('[CE-LSP] Incomplete proof in this version.',flush=True)
                    return state['state']
                if state['state']!='checking' or printed:break
            except (OSError,RuntimeError,subprocess.TimeoutExpired,json.JSONDecodeError) as exc:
                print('[CE-LSP] status transfer unavailable',type(exc).__name__,flush=True)
            left=deadline-time.monotonic()
            if left<=0:break
            time.sleep(min(left,delay))
            delay=min(9,delay+3)
    print('[CE-LSP] Pending or superseded. Inspect the current file with hotcheck.py lsp',
          sess,'--file',rel,'--wait 3 --diags',flush=True)
    return None

def cmd_lean(sess: str, wt_str: str, rel: str, timeout: int = 300, native=False):
    t0 = time.time()
    rel = rel.replace("\\", "/")
    wt = Path(wt_str)
    inline = _inline_source(wt,rel)
    _invalidate_cached_file(sess,rel)
    t_up = time.time() - t0
    rem_to = max(30, timeout - 15)
    py = f"""
import os, subprocess, time
e = dict(os.environ)
e['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + e.get('PATH', '')
t0 = time.time()
p = subprocess.Popen(['timeout', '--kill-after=10', '{rem_to}', 'lake', 'env', 'lean', {rel!r}], cwd='/content/repo', env=e, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, bufsize=1)
for ln in p.stdout:
    print(ln, end='', flush=True)
rc = p.wait()
dt = time.time() - t0
print(f'=== HOT LEAN rc={{rc}} dur={{dt:.2f}}s file={rel} ===', flush=True)
"""
    import textwrap
    budget=max(1,min(90,int(timeout*0.5)))
    ticket=None if native or os.environ.get('CE_LSP_BLOCKING')=='1' else uuid.uuid4().hex
    py=inline+live_bootstrap(not native)+f"""
_ce_done = _ce_runtime is not None and _ce_runtime.check(
    {rel!r},kind='lean',origin=_ce_caller,wait={budget},text=_ce_source,controller=globals().get('live'),ticket={ticket!r})
if _ce_done:
    print('[CE-LSP] Interactive diagnostics only. Use --native or a build for verification.',flush=True)
else:
    print('[hotcheck] native lean',flush=True)
"""+textwrap.indent(py,'    ')
    out=colab_exec_py(sess, py, timeout=timeout+budget+30, stream=True)
    if ticket:
        import re
        marker=re.search(r'CE_LIVE_STARTED '+ticket+r' (\d+) (\d+)',out)
        if marker:
            _read_diagnostics(sess,ticket,rel,int(marker[1]),int(marker[2]),max(1,budget-(time.time()-t0)))
    print(f"[{sess}] source packed in {t_up:.2f}s total={time.time()-t0:.1f}s", flush=True)



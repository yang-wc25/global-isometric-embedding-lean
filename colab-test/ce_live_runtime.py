"""A Lean 4.35 notebook client. Runs inside the Colab kernel, no network listener.
Reuse one instance per file and session, after building its imports in the same tree.
Use only trusted sources. This is editing feedback, not an acceptance check.
"""
from pathlib import Path
import json, os, signal, subprocess, threading, time, tempfile, shutil, sys
from collections import deque

def _search_path(root,env,timeout):
    """Memoize only the toolchain/package search path, never a verification result."""
    import hashlib
    root=Path(root).resolve()
    def signature():
        data=[str(root),str(Path.home())]
        for key in ('ELAN_TOOLCHAIN','LEAN_PATH','LEAN_SYSROOT','LAKE_HOME','LAKE_PACKAGES_DIR'):
            data.append((key,env.get(key)))
        for name in ('lean-toolchain','lake-manifest.json','lakefile.lean','lakefile.toml'):
            f=root/name
            data.append((name,hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None))
        for folder in (root/'.lake/packages',Path.home()/'.elan/toolchains'):
            data.append((str(folder),folder.stat().st_mtime_ns if folder.exists() else None))
        return hashlib.sha256(json.dumps(data).encode()).hexdigest()
    key=signature()
    directory=Path('/content/neon24/lean-env')
    dst=directory/(key+'.json')
    try:
        if not dst.is_symlink():
            cached=json.loads(dst.read_text())
            if cached.get('key')==key and isinstance(cached.get('path'),str) and cached['path']:
                return cached['path']
    except (OSError,ValueError,TypeError,AttributeError):
        pass
    val=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=root,
                        env=env,text=True,timeout=max(45,min(90,timeout))).strip()
    if not val: raise RuntimeError('Missing LEAN_PATH')
    if signature()!=key: raise RuntimeError('Lake configuration changed during setup')
    try:
        directory.mkdir(parents=True,exist_ok=True,mode=0o700)
        with tempfile.NamedTemporaryFile('w',delete=False,dir=directory)as f:
            json.dump(dict(key=key,path=val),f)
        os.replace(f.name,dst)
    except OSError:
        pass
    return val

class LeanLive:
    def __init__(self, path, root="/content/repo", threads=2, timeout=90, *, search_path=None, snapshot=True):
        self.root = Path(root).resolve()
        file = (self.root / path).resolve()
        if file.suffix != ".lean" or not file.is_relative_to(self.root):
            raise ValueError("expected a project .lean file")
        self.path = file
        self.uri = file.as_uri()
        self.version = self.serial = 0
        self.source = None
        self.started = None
        self.diags, self.pending, self.results = [], set(), {}
        self.cond = threading.Condition()
        self.messages = deque(maxlen=8)
        self.ended = None
        self.final = False
        self.seen = False
        self.progress = []
        env = {**os.environ, "LEAN_NUM_THREADS":str(threads),
               "PATH":str(Path.home()/".elan/bin")+":"+os.environ.get("PATH","")}
        # A raw lean -o hot tree has no Lake trace for most edited modules.
        # Keep this editor process away from Lake's build graph. Use exactly
        # the same package search path as direct Lean, including project oleans.
        self.workspace = self.root
        self.tmp = None
        self.mode = "lake"
        cmd = ["lake","env","lean","--server"]
        if snapshot:
            if not search_path:
                search_path = _search_path(self.root,env,timeout)
            if not search_path:
                raise RuntimeError("Missing LEAN_PATH")
            env["LEAN_PATH"] = os.pathsep.join(str((self.root / part).resolve())
                             for part in search_path.split(os.pathsep) if part)
            version=(self.root/"lean-toolchain").read_text().strip()
            binary=Path.home()/".elan/toolchains"/version.replace("/","--").replace(":","---")/"bin/lean"
            if not binary.is_file():
                binary=Path(subprocess.check_output(["elan","which","lean"],cwd=self.root,env=env,text=True,timeout=10).strip())
            self.tmp=tempfile.TemporaryDirectory(prefix="ce-live-")
            self.workspace=Path(self.tmp.name)
            self.uri=(self.workspace / file.relative_to(self.root)).as_uri()
            self.mode="hot-olean"
            cmd=[str(binary),"--server"]
            env["PATH"]=str(binary.parent)+":"+env["PATH"]
        self.proc = subprocess.Popen(cmd,cwd=self.workspace,
                  env=env, stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                  stderr=subprocess.PIPE,start_new_session=True)
        threading.Thread(target=self._listen, daemon=True).start()
        threading.Thread(target=self._log, daemon=True).start()
        try:
            self._rpc("initialize",{"processId":os.getpid(), "rootUri":self.workspace.as_uri(),
                      "capabilities":{"textDocument":{"publishDiagnostics":{"versionSupport":True}}},
                      "clientInfo":{"name":"LeanLive","version":"1"}} ,timeout)
            self._send(method="initialized",params={})
        except BaseException:
            self.close()
            raise

    def _log(self):
        for line in self.proc.stderr:
            self.messages.append(line.decode(errors="replace")[:600])

    def _send(self, **body):
        data = json.dumps({"jsonrpc":"2.0",**body},ensure_ascii=False).encode()
        with self.cond:
            self.proc.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode()+data)
            self.proc.stdin.flush()

    def _listen(self):
        try:
            while True:
                length = None
                while True:
                    line = self.proc.stdout.readline()
                    if not line:
                        raise EOFError("Lean server exited")
                    if not line.strip():
                        break
                    if line.lower().startswith(b"content-length:"):
                        length = int(line.split(b":")[1])
                if length is None:
                    raise ValueError("invalid LSP frame")
                msg = json.loads(self.proc.stdout.read(length))
                method, p = msg.get("method"), msg.get("params") or {}
                with self.cond:
                    if "id" in msg:
                        i = msg["id"]
                        if method:
                            if method == "workspace/configuration":
                                self._send(id=i,result=[None]*len(p.get("items",[])))
                            elif method in ("client/registerCapability","window/workDoneProgress/create"):
                                self._send(id=i,result=None)
                            else:
                                self._send(id=i,error={"code":-32601,"message":"Unsupported request"})
                        elif i in self.pending:
                            self.results[i] = msg
                    elif method=="textDocument/publishDiagnostics" and p.get("uri")==self.uri:
                        if p.get("version")==self.version:
                            if p.get("isIncremental"):
                                self.diags.extend(p["diagnostics"])
                            else:
                                self.diags = list(p["diagnostics"])
                            self.seen = True
                    elif method=="$/lean/fileProgress":
                        doc=p.get("textDocument",{})
                        if doc.get("uri")==self.uri and doc.get("version")==self.version:
                            self.progress = p.get("processing",[])
                    elif method in ("window/showMessage","window/logMessage"):
                        self.messages.append(p.get("message","")[:700])
                    self.cond.notify_all()
        except Exception as ex:
            with self.cond:
                self.ended=repr(ex)
                self.cond.notify_all()

    def _rpc(self, method, params, timeout=40):
        with self.cond:
            self.serial += 1
            i=self.serial
            self.pending.add(i)
            try:
                self._send(id=i,method=method,params=params)
                if not self.cond.wait_for(lambda:i in self.results or self.ended,timeout):
                    self._send(method="$/cancelRequest",params={"id":i})
                    raise TimeoutError(method)
                if i not in self.results:
                    raise RuntimeError((self.ended,list(self.messages)))
                msg=self.results.pop(i)
                if "error" in msg:
                    raise RuntimeError(msg["error"])
                return msg.get("result")
            finally:
                self.pending.discard(i)

    def edit(self, text=None):
        """Send one complete editor buffer. File on disk stays untouched."""
        if text is None:
            text=self.path.read_text(encoding="utf-8-sig")
        text=text.replace("\r\n","\n")
        with self.cond:
            if self.ended or self.proc.poll() is not None:
                raise RuntimeError(self.ended or "Lean server has stopped")
            if text == self.source:
                return self.version
            self.version+=1
            self.diags,self.progress=[],[]
            self.seen=self.final=False
            self.source=text
            self.started=time.monotonic()
            doc={"uri":self.uri,"version":self.version}
            if self.version==1:
                self._send(method="textDocument/didOpen",params={
                    "textDocument":dict(doc,languageId="lean4",text=text),
                    "dependencyBuildMode":"never"})
            else:
                self._send(method="textDocument/didChange",params={
                    "textDocument":doc,"contentChanges":[{"text":text}]})
            return self.version

    def wait(self, timeout=60):
        """A timeout is always 'pending', never success."""
        v=self.version
        if not v: raise ValueError("call edit first")
        if not self.final:
            try:
                self._rpc("textDocument/waitForDiagnostics",{"uri":self.uri,"version":v},timeout)
            except TimeoutError:
                return self.status()
            with self.cond:
                if v==self.version:
                    self.final=True
        return self.status()

    def _column(self,pos):
        rows=self.source.split("\n")
        if pos["line"]>=len(rows): return pos["character"]+1
        raw=rows[pos["line"]].encode("utf-16-le")
        return len(raw[:2*pos["character"]].decode("utf-16-le",errors="ignore"))+1

    @staticmethod
    def _incomplete(d):
        msg=d.get('message','')
        return (d.get('severity')==2 and
                ('declaration uses `sorry`' in msg or "declaration uses 'sorry'" in msg)) or (
                d.get('severity')==3 and 'depends on axioms:' in msg and 'sorryAx' in msg)

    def status(self, limit=4, chars=1000):
        with self.cond:
            errors=sorted((d for d in self.diags if d.get("severity")==1),
                          key=lambda d: (d["range"]["start"]["line"],d["range"]["start"]["character"]))
            blocked=[d for d in self.diags if self._incomplete(d)]
            fatal=any(a.get("kind")==2 for a in self.progress)
            state=("disconnected" if self.ended else "setup-failed" if fatal else
                   "checking" if not self.final else "no-report" if not self.seen else
                   "errors" if errors else "incomplete-proof" if blocked else "diagnostics-complete")
            shown=[(d,d["message"][:chars]) for d in errors[:limit]]
            shown.extend((d,"[incomplete-proof] "+d["message"][:chars])
                         for d in blocked[:max(0,limit-len(shown))])
            return dict(version=self.version,state=state,errors=len(errors),
                        proof_alerts=len(blocked),
                        warnings=sum(d.get("severity")==2 for d in self.diags),
                        locations=[(d["range"]["start"]["line"]+1,
                           self._column(d["range"]["start"]),msg) for d,msg in shown])

    def at(self,line,column=1,what="goal",timeout=20):
        """One-based editor line and Unicode character column. Lean uses UTF-16."""
        v=self.version
        lines=self.source.split("\n")
        if not 1<=line<=len(lines) or not 1<=column<=len(lines[line-1])+1:
            raise ValueError("position outside buffer")
        n=len(lines[line-1][:column-1].encode("utf-16-le"))//2
        method={"goal":"$/lean/plainGoal","expected":"$/lean/plainTermGoal","hover":"textDocument/hover"}[what]
        out=self._rpc(method,{"textDocument":{"uri":self.uri},"position":{"line":line-1,"character":n}},timeout)
        if v!=self.version:
            raise RuntimeError("outdated query")
        return out

    def replace(self, old, new, *, version=None, seconds=3, cursor=None):
        """Change a unique fragment in memory. See status() again if still checking."""
        if self.source is None:
            raise ValueError("call edit() on the file first")
        if version is not None and version!=self.version:
            raise ValueError("stale buffer; inspect status()")
        if not old or self.source.count(old)!=1:
            raise ValueError("select a unique block of source")
        self.edit(self.source.replace(old,new,1))
        return self.feedback(seconds=seconds,cursor=cursor)

    def feedback(self, *, seconds=3, cursor=None):
        start=time.monotonic()
        result=self.wait(seconds)
        if cursor:
            try:
                result["cursor"]=self.at(*cursor,timeout=seconds)
            except (TimeoutError,RuntimeError) as e:
                result["cursor"]=str(e) or "pending"
        result["query_s"]=round(time.monotonic()-start,3)
        return result

    def snippet(self,line,span=2):
        """Read a few lines from the in-memory draft."""
        rows=self.source.split("\n")
        return "\n".join(f"{n}: {rows[n-1]}" for n in range(max(1,line-span),min(len(rows),line+span)+1))


    def panel(self, text=None, debounce=0.45):
        """Optional notebook editor. Changes never touch the repository on disk."""
        import asyncio, html
        import ipywidgets as w
        from IPython.display import display
        if text is None:
            text = self.source if self.source is not None else self.path.read_text(encoding="utf-8-sig")
        editor=w.Textarea(value=text,continuous_update=True,layout=w.Layout(width='100%',height='340px'))
        line=w.BoundedIntText(value=1,min=1,max=1000000,description="Line")
        col=w.BoundedIntText(value=1,min=1,max=1000000,description="Column")
        kind=w.Dropdown(options=['goal','expected','hover'],value='goal')
        query=w.Button(description="Inspect")
        stop=w.Button(description="Close Lean")
        report=w.HTML()
        answer=w.HTML()
        loop=asyncio.get_running_loop()
        token=0
        task=None
        def block(txt):
            return "<pre style='white-space:pre-wrap;max-height:300px;overflow:auto'>"+html.escape(txt)+"</pre>"
        async def update(v,src):
            try:
                await asyncio.sleep(debounce)
                if v!=token: return
                self.edit(src)
                while v==token:
                    s=await asyncio.to_thread(self.wait,1.0)
                    if v!=token: return
                    head=f"v{s['version']}  {s['state']}  {s['errors']} errors  {s['warnings']} warnings  {s.get('proof_alerts',0)} proof alerts"
                    report.value=block(head+''.join(f"\n{r}:{c}  {msg}" for r,c,msg in s['locations']))
                    if s['state']!='checking': break
                    await asyncio.sleep(0.15)
            except Exception as ex:
                if v==token: report.value=block(str(ex))
        def changed(_=None):
            nonlocal token,task
            token+=1
            if task and not task.done(): task.cancel()
            answer.value=""
            report.value=block("Pending edit …")
            task=loop.create_task(update(token,editor.value))
        async def inspect(v):
            if editor.value!=self.source:
                answer.value=block("Waiting for the current edit")
                return
            try:
                out=await asyncio.to_thread(self.at,line.value,col.value,kind.value,10)
                if v!=token: return
                if not out: txt="No information here. Try the first character of a tactic."
                elif "goals" in out: txt="\n\n".join(out["goals"]) or "No goals"
                elif "contents" in out:
                    c=out["contents"]
                    txt=c.get("value",str(c)) if isinstance(c,dict) else str(c)
                else: txt=out.get("goal",str(out))
                answer.value=block(txt[:5000])
            except Exception as ex:
                if v==token: answer.value=block(str(ex))
        def end(_):
            nonlocal token
            token+=1
            if task: task.cancel()
            editor.unobserve(changed,names='value')
            query.disabled=stop.disabled=True
            loop.create_task(asyncio.to_thread(self.close))
            report.value=block("Stopped. Draft remains in memory only.")
        editor.observe(changed,names='value')
        query.on_click(lambda _:loop.create_task(inspect(token)))
        stop.on_click(end)
        display(w.VBox([editor, report,w.HBox([line,col]),w.HBox([kind,query,stop]),answer]))
        changed()
        return editor

    def close(self):
        try:
            self._stop()
        finally:
            if self.tmp: self.tmp.cleanup()

    def _stop(self):
        if self.proc.poll() is not None: return
        try:
            self._rpc("shutdown",None,2)
            self._send(method="exit",params=None)
            self.proc.wait(timeout=3)
        except Exception:
            if self.proc.poll() is None:
                try: os.killpg(self.proc.pid,signal.SIGTERM)
                except ProcessLookupError: pass
                try: self.proc.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    os.killpg(self.proc.pid,signal.SIGKILL)
                    self.proc.wait()
    def __enter__(self): return self
    def __exit__(self,*_): self.close()

# Only for interactive Colab checks. No global compiler, Lake, or CI hooks.
import re

_client = None
_inputs = None
_counter = 0

def _snapshot(root, file, buffer=None):
    from io import StringIO
    # Invalidate on changed upstream project oleans or configuration. The
    # source check below also detects edited imports whose .olean is stale.
    data=[]
    for name in ('lakefile.lean','lake-manifest.json','lean-toolchain'):
        x=root/name
        if x.is_file():
            data.append((name,x.stat().st_mtime_ns))
    base=root/'.lake/build/lib/lean'
    todo=[file]
    seen=set()
    missing=[]
    while todo:
        f=todo.pop()
        if f in seen: continue
        seen.add(f)
        if f!=file:
            o=(base/f.relative_to(root)).with_suffix('.olean')
            if not o.is_file() or not f.is_file():
                missing.append(str(f.relative_to(root)))
                continue
            data.append((str(o),o.stat().st_mtime_ns,f.stat().st_mtime_ns))
        with (StringIO(buffer) if f==file and buffer is not None else f.open(encoding='utf-8-sig')) as inp:
            # Only the import preamble; comments may precede imports.
            depth=0
            for raw in inp:
                s=raw.strip()
                if not s: continue
                if depth or s.startswith('/-'):
                    depth+=s.count('/-')-s.count('-/')
                    depth=max(depth,0)
                    continue
                if s.startswith('--') or s in ('module','prelude'): continue
                match=re.match(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)',s)
                if not match: break
                mod=match[1].replace('«','').replace('»','')
                if mod.startswith('CriticalEmbedding.') and re.fullmatch(r'[\w.-]+',mod):
                    todo.append(root/(mod.replace('.','/')+'.lean'))
    return tuple(sorted(data)),missing

def _summary(label, source, rel, lv, start, stage, info, **extra):
    rec=dict(utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),caller=label,
             origin=source,file=rel,stage=stage,pid=lv.proc.pid if lv else None,
             version=lv.version if lv else None,seconds=round(time.monotonic()-start,3),
             state=info.get('state'),errors=info.get('errors'),proof_alerts=info.get('proof_alerts',0),**extra)
    print('[CE-LSP]',json.dumps(rec,ensure_ascii=False),flush=True)
    try:
        log=Path('/content/ce_live_events.jsonl')
        if log.exists() and log.stat().st_size>512000: log.replace(log.with_suffix('.previous'))
        with log.open('a') as f: f.write(json.dumps(rec)+'\n')
    except OSError: pass

_spare=None
_spare_inputs=None
_third=None
_third_inputs=None

def _free_memory():
    try:
        return int(re.search(r'MemAvailable:\s*(\d+)',Path('/proc/meminfo').read_text())[1])*1024
    except (OSError,TypeError,ValueError):
        return 0

def _close(lv):
    if lv is not None:
        try: lv.close()
        except Exception: pass

def _pool():
    return [(v,key) for v,key in ((_client,_inputs),(_spare,_spare_inputs),
                                   (_third,_third_inputs)) if v is not None]

def _set_pool(entries):
    global _client,_inputs,_spare,_spare_inputs,_third,_third_inputs
    assert len(entries)<=3
    (_client,_inputs),(_spare,_spare_inputs),(_third,_third_inputs)=entries+[(None,None)]*(3-len(entries))

def release():
    previous=_pool()
    _set_pool([])
    for lv,_ in previous: _close(lv)

def forget(lv):
    previous=_pool()
    if not any(c is lv for c,_ in previous): return
    _set_pool([(c,k) for c,k in previous if c is not lv])
    _close(lv)

def ready(lv):
    return lv is not None and lv.proc.poll() is None and not lv.ended

def clients():
    return [c for c,_ in _pool() if ready(c)]

def _pending(lv):
    if not ready(lv): return False
    if lv.status()['state']!='checking': return False
    try: return lv.wait(0.25)['state']=='checking'
    except Exception: return ready(lv) and not lv.final

def _reserve(path,stamp,controller):
    """Keep active edits. Allow a third warm file only with enough free RAM."""
    # Recover sparse pools left by an interrupted startup or an older client.
    _set_pool(_pool())
    for c,tag in _pool():
        if not ready(c) or c.status()['state']=='setup-failed' or (c.path==path and tag!=stamp):
            forget(c)
    previous=_pool()
    for i,(c,tag) in enumerate(previous):
        if c.path==path and tag==stamp:
            if i:
                _set_pool([previous[i],*previous[:i],*previous[i+1:]])
                return 'resume'
            return 'reuse'
    manual=ready(controller) and controller not in clients()
    free=_free_memory()
    slots=1 if manual or free<5*1024**3 else (3 if free>=8*1024**3 else 2)
    if manual and free<4*1024**3:return 'busy'
    while len(clients())>=slots:
        victim=next((c for c in reversed(clients()) if not _pending(c)),None)
        if victim is None: return 'busy'
        forget(victim)
    # Commit the new entry only once the new server is ready.
    return 'open'

def _watch_document(lv, token, rel, origin, started):
    """Publish diagnostics from this revision without occupying a notebook cell."""
    if not re.fullmatch('[0-9a-f]{32}',token): raise ValueError("invalid diagnostic ID")
    directory=Path('/content/neon24/lean-live')
    directory.mkdir(parents=True,exist_ok=True)
    path=directory/(token+'.json')
    if path.exists(): raise FileExistsError(path)
    version=lv.version
    pid=lv.proc.pid
    def publish(state, extras=()):
        doc=dict(ticket=token,path=rel,version=version,pid=pid,elapsed=round(time.monotonic()-started,2),
                 status=state,notes=extras)
        tmp=path.with_suffix('.part')
        tmp.write_text(json.dumps(doc,ensure_ascii=False))
        tmp.replace(path)
    def render():
        with lv.cond:
            if lv.version!=version:return {'state':'superseded'},[]
            current=lv.status(limit=24,chars=1500)
            notes=[d.get('message','')[:720] for d in lv.diags if d.get('severity') in (2,3,4)][-15:]
            return current,notes
    def observe():
        try:
            while True:
                state,notes=render()
                if state['state']!='checking':break
                if time.monotonic()-started>1800:
                    state['state']='pending'
                    break
                try: lv.wait(5)
                except Exception:
                    state,notes=render()
                    if state['state']=='checking': state['state']='interrupted'
                    break
                state,notes=render()
                if state['state']!='checking':break
                publish(state)
            publish(state,notes)
            rec=dict(utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),caller='lean',origin=origin,
                     file=rel,stage='background',version=version,pid=pid,
                     seconds=round(time.monotonic()-started,2),state=state['state'],
                     errors=state.get('errors'),proof_alerts=state.get('proof_alerts',0))
            with Path('/content/ce_live_events.jsonl').open('a')as log: log.write(json.dumps(rec)+'\n')
        except Exception:
            if not path.is_file() or json.loads(path.read_text())['status']['state']=='checking':
                publish({'state':'interrupted'})
    publish(*render())
    threading.Thread(target=observe,daemon=True,name='diagnostics-'+token[:8]).start()
    print('CE_LIVE_STARTED',token,version,pid,flush=True)

def _extra(lv,seen=None,limit=40):
    """Show later failures and logInfo even when a draft is still checking."""
    seen = set() if seen is None else seen
    with lv.cond:
        ds=list(lv.diags)
        ranges=list(lv.progress)
    if ranges:
        spans=[(p['range']['start']['line']+1,p['range']['end']['line']+1) for p in ranges]
        print('[CE-LSP] still processing lines',spans[:5],flush=True)
    items=[]
    for d in ds:
        pos=d['range']['start']
        row=pos['line']+1
        col=lv._column(pos)
        severity=d.get('severity')
        msg=d.get('message','')
        tag=(row,col,severity,msg)
        if tag not in seen:
            seen.add(tag)
            items.append(tag)
    for row,col,sev,msg in items[-limit:]:
        print(f"L{row}:{col} sev={sev} {msg[:1400]}",flush=True)
    if len(items)>limit:
        print('[CE-LSP] Earlier messages omitted; total new',len(items),flush=True)

def check(rel, *, kind, origin='workflow', wait=10, search_path=None, controller=None,
          root='/content/repo', warm_only=False, text=None, probe=False, ticket=None):
    """Read the current source without touching it. True means editor feedback
    delivered, never proof acceptance. On setup failure use the native path."""
    global _client,_inputs
    t=time.monotonic()
    lv=None
    stage='start'
    try:
        root=Path(root).resolve()
        path=(root/rel).resolve()
        if not path.is_relative_to(root) or path.suffix!='.lean': raise ValueError(rel)
        rel=path.relative_to(root).as_posix()
        src=text if text is not None else path.read_text(encoding='utf-8-sig')
        src=src.replace('\r\n','\n')
        # Interactive drafts that inspect the compiler need the tail too.
        probe=kind=='lean' and (probe or 'PROBE_DONE' in src or 'probe_pieces' in src or 'KCHK_' in src)
        if probe and re.search(r'\bIO\.(?:getStdout|getStderr|println|eprintln)\b',src):
            _summary(kind,origin,rel,None,t,'native',{'state':'probe-stdio'})
            print('[CE-LSP] Explicit compiler stdout/stderr requested. Running original native probe.',flush=True)
            return False
        if ready(controller) and controller is not _client and controller.path==path and controller.source==src and controller.status()['state']!='setup-failed':
            # Existing open document owned by the current seat. Never overwrite its draft.
            lv=controller
            stage='shared'
        else:
            stamp,missing=_snapshot(root,path,src)
            if missing:
                _summary(kind,origin,rel,None,t,'skip',{'state':'missing-imports'},missing=missing[:3])
                return False
            stage=_reserve(path,stamp,controller)
            if stage=='busy':
                _summary(kind,origin,rel,None,t,'skip',{'state':'busy'},active=[str(x.path) for x in clients()])
                return False
            if stage in ('reuse','resume'):
                lv=_client
            else:
                lv=LeanLive(rel,root=root,threads=1 if len(clients())>=2 else 2,timeout=22,search_path=search_path)
                try:
                    fresh,missing=_snapshot(root,path,src)
                    if missing or fresh!=stamp:
                        raise RuntimeError('Dependencies changed during server startup')
                except Exception:
                    _close(lv)
                    raise
                _set_pool([(lv,fresh),*_pool()])
            lv.edit(src)
        _summary(kind,origin,rel,lv,t,stage,lv.status())
        if warm_only: return True
        if ticket and kind=='lean' and not probe:
            try:
                _watch_document(lv,ticket,rel,origin,t)
                return True
            except Exception as exc:
                print('[CE-LSP] Watching in cell', type(exc).__name__,flush=True)
        until=t+max(1,wait)
        seen=set()
        detailed=set()
        while True:
            left=until-time.monotonic()
            result=lv.wait(min(6,max(0.1,left))) if left>0 else lv.status()
            if probe: _extra(lv,detailed,80)
            for line,col,msg in ([] if probe else result['locations']):
                if (line,col,msg) not in seen:
                    level='warning' if msg.startswith('[incomplete-proof]') else 'error'
                    print(f'{rel}:{line}:{col}: {level}: {msg}',flush=True)
                    seen.add((line,col,msg))
            if result['state']!='checking' or time.monotonic()>=until: break
            if seen and kind=='lean' and not probe:
                # Leave the rest of this version running on the server.
                break
        _summary(kind,origin,rel,lv,t,'result',result)
        if result.get('proof_alerts'):
            print('[CE-LSP] Incomplete proof detected (sorry or sorryAx). Inspect the declaration before sending it to verification.',flush=True)
        if result['state'] in ('errors','diagnostics-complete','incomplete-proof'):
            if kind=='lean' and not probe:
                with lv.cond: diags=list(lv.diags)
                for d in [d for d in diags if d.get('severity')==1][4:24]:
                    pos=d['range']['start']
                    print(f"{rel}:{pos['line']+1}:{lv._column(pos)}: error: {d['message'][:1200]}")
                for d in [d for d in diags if d.get('severity') in (2,3,4)][-15:]:
                    print(d['message'][:720])
            return True
        if result['state']=='checking' and kind=='lean':
            if probe and text is not None and lv is _client:
                print('[CE-LSP] Probe deadline reached. Incomplete; closing only this automatic probe.',flush=True)
                forget(lv)
                return True
            print('[CE-LSP] Pending, NOT a pass. Use hotcheck.py lsp <session> --wait 15, or --native for CLI output.',flush=True)
            return True
        if lv is not None and lv is _client: forget(lv)
    except Exception as exc:
        _summary(kind,origin,str(rel),lv,t,'fallback',{'state':'unavailable'},reason=str(exc)[:220])
        if lv is not None and lv is _client: forget(lv)
    return False

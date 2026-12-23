"""A Lean 4.35 notebook client. Runs inside the Colab kernel, no network listener.
Reuse one instance per file and session, after building its imports in the same tree.
The default uses the direct Lean .olean search path, without replaying Lake.
Pass snapshot=False to require a trace-checked Lake setup. Reopen after
dependency changes. Use only trusted sources. Editing feedback only.
"""
from pathlib import Path
import json, os, signal, subprocess, threading, time, tempfile, shutil, sys
from collections import deque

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
                search_path = subprocess.check_output(
                    ["lake","env","printenv","LEAN_PATH"], cwd=self.root,
                    env=env, text=True, timeout=min(timeout,35)).strip()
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

    def status(self, limit=4, chars=1000):
        with self.cond:
            errors=sorted((d for d in self.diags if d.get("severity")==1),
                          key=lambda d: (d["range"]["start"]["line"],d["range"]["start"]["character"]))
            fatal=any(a.get("kind")==2 for a in self.progress)
            state=("disconnected" if self.ended else "setup-failed" if fatal else
                   "checking" if not self.final else "no-report" if not self.seen else
                   "errors" if errors else "diagnostics-complete")
            return dict(version=self.version,state=state,errors=len(errors),mode=self.mode,
                        warnings=sum(d.get("severity")==2 for d in self.diags),
                        locations=[(d["range"]["start"]["line"]+1,
                           self._column(d["range"]["start"]),d["message"][:chars]) for d in errors[:limit]])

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
                    head=f"v{s['version']}  {s['state']}  {s['errors']} errors  {s['warnings']} warnings"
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

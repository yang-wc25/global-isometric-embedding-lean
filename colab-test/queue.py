"""Check detach / reconnect / error propagation using a real temporary Lake project."""
from pathlib import Path
import os,json,subprocess,sys,shutil,time,uuid,tempfile,base64,zlib
_BUILD_WORKER="\"\"\"A finite Lean build, with a read-only progress file for other Colab clients.\"\"\"\nimport fcntl,json,os,subprocess,sys,time,traceback\nfrom pathlib import Path\nfolder=Path(__file__).resolve().parent\nspec=json.loads((folder/'spec.json').read_text())\nstate=dict(job=folder.name,status='queued',active=spec['targets'],pid=os.getpid(),rc=None)\nstarted=time.monotonic()\ndef publish():\n    state['elapsed']=round(time.monotonic()-started,2)\n    state['time']=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())\n    tmp=folder/'state.tmp'\n    tmp.write_text(json.dumps(state))\n    tmp.replace(folder/'state.json')\ndef run():\n    publish()\n    # Serialize writes to the shared Lake output tree, outside the notebook kernel.\n    with (folder.parent/'writer.lock').open('a') as lock:\n        while True:\n            try:\n                fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)\n                break\n            except BlockingIOError:\n                if time.monotonic()-started>spec['timeout']:\n                    state.update(status='expired',rc=124)\n                    publish()\n                    return\n                time.sleep(4)\n                publish()\n        state['status']='running'\n        env=dict(os.environ,LEAN_NUM_THREADS='2')\n        env['PATH']='/root/.elan/bin:'+env['PATH']\n        out=folder/'lake.log'\n        with out.open('w') as stream:\n            cmd=['timeout','--kill-after=10',str(spec['timeout']),'lake','build',*spec['targets']]\n            child=subprocess.Popen(cmd,cwd='/content/repo',env=env,stdin=subprocess.DEVNULL,stdout=stream,stderr=subprocess.STDOUT)\n            state.update(lake_pid=child.pid)\n            publish()\n            while child.poll() is None:\n                try:child.wait(timeout=15)\n                except subprocess.TimeoutExpired:\n                    state['bytes']=out.stat().st_size\n                    publish()\n        state.update(status='success' if child.returncode==0 else 'failure',rc=child.returncode,bytes=out.stat().st_size)\n        with out.open('rb') as f:\n            f.seek(max(out.stat().st_size-48000,0))\n            tail=f.read().decode('utf-8','replace')\n        if child.returncode:\n            # Keep the first target error even when profiles fill the tail.\n            with out.open(errors='replace') as inp:\n                first=next((line for line in inp if 'error:' in line or 'error(' in line),None)\n                if first and first not in tail:tail=first+inp.read(4000)+'\\n ... \\n'+tail\n        state['tail']=tail\n        publish()\ntry:run()\nexcept BaseException as exc:\n    state.update(status='failure',rc=1,tail=str(exc)[:400])\n    publish()\n    raise\n"

def _job_path(token):
    if len(token)!=32 or any(c not in '0123456789abcdef' for c in token):
        raise ValueError('Invalid Colab build ID')
    return '/content/neon24/lean-jobs/'+token

def _job_start(token,modules,seconds):
    spec=json.dumps(dict(targets=list(modules),timeout=int(seconds)))
    payload=base64.b64encode(zlib.compress(_BUILD_WORKER.encode(),4)).decode('ascii')
    return f"""
def _ce_begin_job():
    import sys,os,subprocess,base64,zlib
    from pathlib import Path
    folder=Path({_job_path(token)!r})
    folder.mkdir(parents=True,exist_ok=False)
    script=folder/'build.py'
    script.write_bytes(zlib.decompress(base64.b64decode({payload!r})))
    (folder/'spec.json').write_text({spec!r})
    with (folder/'worker.log').open('w') as log:
        env={{k:os.environ[k] for k in ('HOME','PATH','LANG') if k in os.environ}}
        pr=subprocess.Popen([sys.executable,'-u',str(script)],cwd=folder,env=env,
              stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    print('CE_JOB_STARTED',folder.name,pr.pid,flush=True)
_ce_begin_job()
"""

def cmd_job(sess,token,wait=0):
    """Read status without occupying the kernel or resubmitting a build."""
    deadline=time.monotonic()+max(0,wait)
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'state.json'
        while True:
            try:
                sh([COLAB_BIN,"download","-s",sess,_job_path(token)+"/state.json",str(f)],timeout=30)
                data=json.loads(f.read_text())
                if data["job"]!=token:raise ValueError("wrong job")
                if data["rc"] is not None:
                    print(data.get("tail",""),flush=True)
                    print("=== HOT BUILD rc={} dur={:.2f}s targets={} ===".format(
                        data['rc'],data['elapsed'],data['active']),flush=True)
                    return data["rc"]
                print("[CE-JOB] {} {} {}s {} bytes".format(token,data['status'],data['elapsed'],data.get('bytes',0)),flush=True)
            except (OSError,RuntimeError,subprocess.TimeoutExpired,json.JSONDecodeError) as e:
                print("[CE-JOB] status temporarily unavailable",token,type(e).__name__,flush=True)
            left=deadline-time.monotonic()
            if left<=0:
                print("[CE-JOB] pending, not a result. Inspect with hotcheck.py job",sess,token,flush=True)
                return None
            time.sleep(min(18,left))

def cmd_build(sess: str, wt_str: str, modules: list, timeout: int = 900, skip_sync: bool = False, detach=False):
    t0=time.time()
    if not skip_sync:cmd_sync(sess,wt_str)
    token=uuid.uuid4().hex
    print('[CE-JOB] status command: hotcheck.py job',sess,token,flush=True)
    out=colab_exec_py(sess,_job_start(token,modules,max(30,timeout-15)),timeout=120)
    if "CE_JOB_STARTED "+token not in out:raise RuntimeError("unknown launch state for "+token)
    print(out.strip(),flush=True)
    if detach:return
    time.sleep(1)
    rc=cmd_job(sess,token,wait=2*timeout+15)
    print(f"[{sess}] total={time.time()-t0:.1f}s",flush=True)
    if rc is None:raise SystemExit(124)
    if rc:raise SystemExit(rc)



root=Path('/content/repo')
root.mkdir(exist_ok=True)
(root/'lean-toolchain').write_text(Path('lean-toolchain').read_text())
(root/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage demo\nlean_lib Sample\n')
def run(source):
    (root/'Sample.lean').write_text(source)
    token=uuid.uuid4().hex
    begin=time.monotonic()
    child=subprocess.run([sys.executable,'-c',_job_start(token,["Sample"],60)],text=True,capture_output=True)
    print("returned",round(time.monotonic()-begin,3),child.stdout)
    assert child.returncode==0,child.stderr
    directory=Path(_job_path(token))
    done=directory/'state.json'
    since=time.monotonic()
    while time.monotonic()-since<90:
        if done.exists():
            d=json.loads(done.read_text())
            if d["rc"] is not None:break
        time.sleep(.25)
    else:raise AssertionError((directory/'worker.log').read_text())
    print('RESULT',d['status'],d['rc'],d['elapsed'])
    return token,d
a,first=run("import Init\nexample : Nat := 1\n")
assert first['rc']==0 and first['status']=='success',first
b,second=run("import Init\nexample : Nat := true\n")
assert second['rc']!=0 and 'error' in second['tail'],second
assert a!=b and json.loads((Path(_job_path(a))/'state.json').read_text())==first
COLAB_BIN='mock-transport'
def sh(argv,timeout):
    shutil.copyfile(argv[-2],argv[-1])
assert cmd_job('test',a)==0 and cmd_job('test',b)!=0
print('PASS detached, persistent IDs, independent logs, resumed status, error exit')

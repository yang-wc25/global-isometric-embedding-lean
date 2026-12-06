import argparse,datetime,fcntl,hashlib,json,os,pathlib,subprocess,sys,time
p=argparse.ArgumentParser()
p.add_argument("label");p.add_argument("source");p.add_argument("--output");p.add_argument("--timeout",type=int,default=240)
a=p.parse_args()
root=pathlib.Path("/workspace/scratch/6c2fc578a50e/critical-lean")
tool=pathlib.Path("/workspace/scratch/6c2fc578a50e/toolchain/lean-4.35.0-linux/bin")
logs=root/"CriticalEmbedding/ThirdBatch04/GramRegularity/verification";logs.mkdir(parents=True,exist_ok=True)
log=logs/(a.label+".log");receipt=logs/(a.label+".json")
if log.exists() or receipt.exists(): raise SystemExit("Unique label required")
env=dict(os.environ);env["PATH"]=str(tool)+os.pathsep+env["PATH"];env["LEAN_NUM_THREADS"]="1"
getpath=subprocess.run([str(tool/"lake"),"env","printenv","LEAN_PATH"],cwd=root/".lake/packages/mathlib",env=env,capture_output=True,text=True)
if getpath.returncode: print(getpath.stderr);raise SystemExit(getpath.returncode)
env["LEAN_PATH"]=str(root/".lake/build/lib/lean")+os.pathsep+getpath.stdout.strip()
cmd=[str(tool/"lean"),"-j1","-DwarningAsError=true"]
if a.output:
 out=root/a.output;out.parent.mkdir(parents=True,exist_ok=True);cmd+=["-o",str(out)]
cmd+=[a.source]
src=root/a.source;b=src.read_bytes()
r={"label":a.label,"source":a.source,"source_sha256":hashlib.sha256(b).hexdigest(),"source_git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"command":cmd,"cwd":str(root),"lean_path":env["LEAN_PATH"],"start_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"status":"waiting_for_shared_lock"}
receipt.write_text(json.dumps(r,indent=2)+"\n")
lockpath=pathlib.Path("/workspace/shared/critical-lean-build.lock");lockpath.parent.mkdir(parents=True,exist_ok=True)
fd=os.open(lockpath,os.O_CREAT|os.O_RDWR,0o600)
with os.fdopen(fd,"a+") as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 r["status"]="running";r["native_start_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat();receipt.write_text(json.dumps(r,indent=2)+"\n")
 with log.open("wb") as out:
  try:
   proc=subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=a.timeout);r["exit_code"]=proc.returncode;r["status"]="completed"
  except subprocess.TimeoutExpired:
   r["exit_code"]=124;r["status"]="timeout"
r["end_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat();r["source_unchanged"]=src.read_bytes()==b
r["log_sha256"]=hashlib.sha256(log.read_bytes()).hexdigest()
receipt.write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps({k:r[k] for k in ["label","exit_code","status","source_unchanged","log_sha256"]}))
print(log.read_text())
sys.exit(r["exit_code"])

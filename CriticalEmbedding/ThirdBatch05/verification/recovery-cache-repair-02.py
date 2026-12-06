#!/usr/bin/env python3
"""Repair only TB05 local dangling cache links; run inside the recorded read-only bwrap."""
import datetime, errno, fcntl, hashlib, json, os, pathlib, stat, subprocess, sys, time
ROOT = pathlib.Path("/workspace/scratch/ec7446f7885e")
REPO = ROOT / "repo"
OWN = REPO / "CriticalEmbedding/ThirdBatch05"
INV = OWN / "verification/recovery-cache-inventory-01.json"
OUT = OWN / "verification/recovery-cache-repair-02.json"
LOCK = pathlib.Path("/workspace/shared/critical-lean-build.lock")
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def identity(b):
    return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def file_sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""): h.update(b)
    return h.hexdigest()
def get_head(p):
    return subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()
def assert_identity(p, expected):
    got=identity(p.read_bytes())
    assert all(got[k]==expected[k] for k in ("bytes","git_blob","sha256")), (str(p),got,expected)
    return got
def ds(s): return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_mode,s.st_uid,s.st_gid,s.st_nlink]
def ensure_ro(p):
    try:
        fd=os.open(p,os.O_WRONLY)
    except OSError as e:
        assert e.errno==errno.EROFS, (str(p),e.errno)
        return {"errno":e.errno,"name":"EROFS","operation":"open O_WRONLY only; no write or truncate"}
    else:
        os.close(fd)
        raise AssertionError("Donor not protected read-only: "+str(p))
assert not OUT.exists(), str(OUT)
report={"schema":"TB05-local-cache-repair-02","started_utc":now(),"status":"RUNNING",
        "scope":"Only inventoried local dangling data symlinks. Donor and all metadata stay unchanged.",
        "native_result":"No Lean or Lake process is invoked by this repair program.",
        "old_fresh20_02_status":"UNKNOWN_AFTER_TRANSPORT_LOSS",
        "inventory":assert_identity(INV,{"bytes":3454779,"git_blob":"702290bc5e3bde8b55a9e7b64c7ef4a0691d233b","sha256":"6805da61ac7bed3f4d94e7a2a63d1bdbf2401583a48395c82aabcc3ded09db7b"}),
        "program":identity(pathlib.Path(__file__).read_bytes()),
        "bwrap_argv":["/usr/bin/bwrap","--ro-bind","/","/","--dev","/dev","--tmpfs","/tmp","--bind",str(ROOT),str(ROOT),"--bind",str(LOCK),str(LOCK),"--chdir",str(REPO),"python3",str(pathlib.Path(__file__).absolute())],
        "changed":{},"data_entry_order":["old_local_inode","new_local_inode","donor_stat_dev_inode_size_mtime_mode_uid_gid_nlink","payload_sha256"]}
lock=None
try:
    inv=json.loads(INV.read_text())
    bp=inv["build_paths"]
    local=pathlib.Path(bp["local_mathlib"]); donor=pathlib.Path(bp["donor_original_shared"])
    legacy=pathlib.Path(bp["broken_first_target_prefix"]); missing=pathlib.Path(bp["missing_final_target_prefix"])
    assert local==REPO/".lake/packages/mathlib/.lake/build"
    assert donor==pathlib.Path("/workspace/shared/critical-lean-runtime-v4.35.0/packages/mathlib/.lake/build")
    assert legacy==pathlib.Path("/workspace/shared/critical-mathlib-56a00585/packages/mathlib/.lake/build")
    assert not str(donor.resolve()).startswith(str(ROOT)+"/")
    assert inv["counts"]["data_dangling_local_and_readable_regular_in_donor"]==15281
    assert len(inv["affected"])==2183
    assert inv["affected_module_order"]=="sorted lexicographic module keys"
    modules=sorted(inv["affected"])
    lock=open(LOCK,"r+")
    assert (os.fstat(lock.fileno()).st_dev,os.fstat(lock.fileno()).st_ino)==(65040,934756)
    fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
    report["lock"]={"device":65040,"inode":934756,"exclusive_acquired_utc":now(),"nonblocking":True}
    freeze=json.loads((OWN/"verification/fresh20-03/input-freeze.json").read_text())
    report["source_freeze_before"]={p:assert_identity(REPO/p, d) for p,d in freeze.items()}
    assert_identity(OWN/"fresh_verify.py",{"bytes":10055,"git_blob":"1bbcceab2e2ca69ab1837ada13b704208ec1580a","sha256":"d9908520aa39bf0bc907cce583e2772fac9e9de9575f06c1ecf05fbf7c61bcdb"})
    report["pins_before"]={}
    for name,pin in inv["pins"]["all_ten"].items():
        expected=pin["manifest"]
        assert len({expected,pin["donor"],pin["local"],pin["ready"]})==1
        got={"local":get_head(REPO/".lake/packages"/name),"donor":get_head(donor.parents[2]/name)}
        assert got["local"]==got["donor"]==expected,(name,got,expected)
        report["pins_before"][name]=got
    assert report["pins_before"]["mathlib"]["local"]==PIN
    report["ready"]=assert_identity(pathlib.Path(inv["pins"]["READY"]["path"]),inv["pins"]["READY"])
    report["runtime"]={}
    for rel,ri in inv["pins"]["runtime_identity"].items():
        p=pathlib.Path(ri["local"]["path"])
        report["runtime"][rel]=assert_identity(p,ri["local"])
    sample=donor/"lib/lean/Mathlib/Analysis/Calculus/FDeriv/Congr.olean"
    report["read_only_probe"]=ensure_ro(sample)
    report["mountinfo_matching"]= [l for l in pathlib.Path("/proc/self/mountinfo").read_text().splitlines()
        if any((" "+x+" ") in l for x in ["/",str(ROOT),str(LOCK)])]
    source_count=0; meta_count=0; payload_bytes=0; tasks=[]; metadata_stats={}
    for mod in modules:
        entry=inv["affected"][mod]
        src,n,blob,sha=entry["source"]
        exp={"bytes":n,"git_blob":blob,"sha256":sha}
        assert_identity(local.parents[1]/src,exp); assert_identity(donor.parents[1]/src,exp)
        source_count+=1
        for (directory,suffix),msha in zip(inv["metadata_facet_order"],entry["metadata"],strict=True):
            rel=pathlib.Path(directory)/(mod.replace(".","/")+suffix)
            lp=local/rel;dp=donor/rel
            ls=lp.lstat();ds0=dp.lstat()
            assert stat.S_ISREG(ls.st_mode) and stat.S_ISREG(ds0.st_mode)
            assert (ls.st_dev,ls.st_ino)!=(ds0.st_dev,ds0.st_ino)
            metadata_stats[str(rel)]=[ds(ls),ds(ds0)]
            lb=lp.read_bytes();db=dp.read_bytes()
            assert lb==db and hashlib.sha256(lb).hexdigest()==msha,(mod,suffix,"metadata")
            meta_count+=1
        for (directory,suffix),old in zip(inv["data_facet_order"],entry["data"],strict=True):
            rel=pathlib.Path(directory)/(mod.replace(".","/")+suffix)
            lp=local/rel;dp=donor/rel;gp=legacy/rel
            assert lp.parent.resolve()==lp.parent and dp.parent.resolve()==dp.parent
            ls=lp.lstat();gs=gp.lstat();s=dp.lstat()
            assert stat.S_ISLNK(ls.st_mode) and ls.st_ino==old[0]
            assert str(lp.readlink())==str(gp) and not lp.exists()
            assert stat.S_ISLNK(gs.st_mode) and gs.st_ino==old[1]
            assert str(gp.readlink())==str(missing/rel) and not gp.exists()
            assert stat.S_ISREG(s.st_mode)
            assert [s.st_ino,s.st_size,s.st_mtime_ns,s.st_nlink,s.st_dev,s.st_ino]==old[2:8],(mod,suffix,ds(s),old)
            assert ["regular",format(stat.S_IMODE(s.st_mode),"04o"),s.st_uid,s.st_gid,s.st_dev]==old[10]
            assert not os.access(dp,os.W_OK),str(dp)
            sh=file_sha(dp)
            assert ds(dp.stat())==ds(s)
            tasks.append((mod,rel,lp,dp,gp,ls.st_ino,ds(s),sh))
            payload_bytes+=s.st_size
    assert source_count==2183 and meta_count==17464 and len(tasks)==15281
    assert payload_bytes==1842500723
    report["preflight"]={"finished_utc":now(),"sources":source_count,"metadata_byte_pairs":meta_count,
        "hashed_payloads":len(tasks),"hashed_payload_bytes":payload_bytes,"all_original_links_and_donor_stats_match_inventory":True}
    print(json.dumps({"stage":"preflight_pass","sources":source_count,"metadata":meta_count,"payloads":len(tasks),"payload_bytes":payload_bytes}),flush=True)
    for mod,rel,lp,dp,gp,oldino,dstat,sh in tasks:
        assert lp.is_symlink() and lp.lstat().st_ino==oldino and str(lp.readlink())==str(gp) and not lp.exists()
        assert ds(dp.stat())==dstat
        tmp=lp.with_name(lp.name+".tb05-repair02")
        assert not os.path.lexists(tmp)
        os.symlink(str(dp),str(tmp))
        os.replace(str(tmp),str(lp))
        assert lp.is_symlink() and str(lp.readlink())==str(dp)
        assert ds(lp.stat())==dstat
        report["changed"].setdefault(mod,[]).append([oldino,lp.lstat().st_ino,dstat,sh])
    postmeta=0
    for mod in modules:
        entry=inv["affected"][mod]
        for (directory,suffix),msha in zip(inv["metadata_facet_order"],entry["metadata"],strict=True):
            rel=pathlib.Path(directory)/(mod.replace(".","/")+suffix)
            lp=local/rel;dp=donor/rel
            assert [ds(lp.lstat()),ds(dp.lstat())]==metadata_stats[str(rel)]
            lb=lp.read_bytes();db=dp.read_bytes()
            assert lb==db and hashlib.sha256(lb).hexdigest()==msha,(mod,suffix,"post metadata")
            postmeta+=1
    for mod,rel,lp,dp,gp,oldino,dstat,sh in tasks:
        assert str(lp.readlink())==str(dp) and ds(lp.stat())==ds(dp.stat())==dstat
        assert str(gp.readlink())==str(missing/rel) and not gp.exists()
    report["source_freeze_after"]={p:assert_identity(REPO/p,d) for p,d in freeze.items()}
    report["pins_after"]={}
    for name,pin in inv["pins"]["all_ten"].items():
        got={"local":get_head(REPO/".lake/packages"/name),"donor":get_head(donor.parents[2]/name)}
        assert got==report["pins_before"][name]
        report["pins_after"][name]=got
    report["read_only_probe_after"]=ensure_ro(sample)
    report["postflight"]={"finished_utc":now(),"metadata_pairs_still_identical":postmeta,"metadata_file_stats_unchanged":True,
        "all_new_links_resolve_exact_original_regular_donor":True,"donor_stats_all_unchanged":True,
        "legacy_links_unmodified":True,"frozen_inputs_unchanged":True,"payloads_sha256_hashed_before_mutation_only":True}
    report["status"]="PASS_LOCAL_CACHE_REPAIRED"
except BaseException as e:
    report["status"]="FAIL_OR_PARTIAL"
    report["error"]={"type":type(e).__name__,"message":str(e)}
    raise
finally:
    report["finished_utc"]=now()
    report["changed_payloads"]=sum(len(v) for v in report["changed"].values())
    if lock:
        if "lock" in report: report["lock"]["released_after_report_utc"]=report["finished_utc"]
    raw=(json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
    with open(OUT,"xb") as f: f.write(raw)
    print(json.dumps({"status":report["status"],"changed_payloads":report["changed_payloads"],"report_path":str(OUT),**identity(raw)}),flush=True)
    if lock: lock.close()

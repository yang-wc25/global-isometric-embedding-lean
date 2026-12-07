"""Independent T28F read-only preflight. Supply actual root freeze and spec identities.
Reads and stdout only. Neither the controller's main/worker nor its native path is invoked.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import types


E = Path("/tmp/b10-s1-evidence-01")
R = Path("/workspace/scratch/b4ae3891f810/recovery-20261206-03/runtime-restoration-01")
SELF = E / "t28f_independent_readonly_pre_01a.py"
DRIVER = E / "t28f_validation_control_01a.py"
DRIVER_SHA = "0aff3391b98df93f6e7d672a392a57fda12df46caef9e3d6917eb0e972f2fa84"
SOURCE = Path("/tmp/b10-native-overlay-03")
TARGET = Path("/tmp/b10-s1-validation-01")
STAGE = TARGET / "T28F"
SUPPLY = Path("/tmp/b10-s1-d6-inputs-01")
PROJECT = SOURCE / "repo"
LAKE = SOURCE / "lake"
UTC = datetime.timezone.utc
sys.dont_write_bytecode = True


def need(ok, message):
    if not ok:
        raise ValueError(str(message))


def identity(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return dict(bytes=len(data), git_sha=hashlib.sha1(header + data).hexdigest(),
                sha256=hashlib.sha256(data).hexdigest())


def fixed(path, sha):
    need(re.fullmatch("[0-9a-f]{64}", sha), "expected a complete SHA-256")
    need(path.is_absolute() and path.resolve(strict=True) == path, path)
    with os.fdopen(os.open(path, os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK), "rb") as src:
        st = os.fstat(src.fileno())
        need(stat.S_ISREG(st.st_mode), path)
        data = src.read()
        def stamp(s):
            return (s.st_dev,s.st_ino,s.st_size,s.st_mode,s.st_mtime_ns,s.st_ctime_ns)
        need(stamp(os.fstat(src.fileno())) == stamp(st) == stamp(path.lstat()), ("changed",path))
    need(len(data) == st.st_size and identity(data)["sha256"] == sha, path)
    return data


def source_and_authority(cfg):
    need(Path(__file__).absolute() == SELF and SELF.parent.resolve(strict=True) == E
         and E.stat().st_uid == os.geteuid() and stat.S_IMODE(E.stat().st_mode) == 0o700, E)
    fixed(SELF,cfg.reader_sha256)
    need(cfg.spec.parent == E and cfg.freeze.parent.parent == E and cfg.freeze.name == "receipt.json"
         and re.fullmatch(r"t28f-freeze-[0-9]{2,}",cfg.freeze.parent.name), "freeze or spec scope")
    fixed(cfg.spec,cfg.spec_sha256)
    body = json.loads(fixed(cfg.freeze,cfg.freeze_sha256))
    counts = {"exit_code":0, "wrapper_exit":0, "accepted_new_names":0, "historical_names":107}
    need(all(type(body[k]) is int and body[k] == value for k,value in counts.items()),
         "invalid freeze exit or acceptance counters")
    need(body["schema"] == "B10.T28F.validation.v1" and body["state"] == "VERIFIED_T28F_PREBUILD_VIEW"
         and body["mode"] == "freeze"
         and body["native_started"] is False and body["locks"] == body["commands"] == []
         and body["input_spec"] == dict(path=str(cfg.spec),sha256=cfg.spec_sha256)
         and body["bindings"]["driver_sha256"] == DRIVER_SHA, "completed bound freeze required")
    for key in ("worker/state.json", "wrapper.stdout", "wrapper.stderr"):
        path = cfg.freeze.parent / key
        meta = body[key]
        content = fixed(path,meta["sha256"])
        need(type(meta["bytes"]) is int and meta == dict(path=str(path),**identity(content)),
             ("original freeze output",key))
        if key == "worker/state.json":
            w = json.loads(content)
            need(w["state"] == body["state"] and w["mode"] == "freeze" and w["commands"] == []
                 and w["native_started"] is False and type(w["accepted_new_names"]) is int
                 and w["accepted_new_names"] == body["accepted_new_names"] and w["bindings"] == body["bindings"]
                 and w["records"] == body["records"], "worker/outer records differ")
        else:
            need(content == b"", ("nonempty freeze wrapper stream",key))
    ctl = types.ModuleType("frozen_t28f_readers")
    ctl.__file__ = str(DRIVER)
    exec(compile(fixed(DRIVER,DRIVER_SHA),str(DRIVER),"exec"),ctl.__dict__)
    ctl.args = argparse.Namespace(spec=cfg.spec,spec_sha256=cfg.spec_sha256)
    ctl.load_reviewed()
    ctl.read_inputs()
    need(ctl.binding() == body["bindings"], "live input bindings")
    return ctl, body


def original_lock_names(ctl):
    result = []
    for path, expected in ctl.B.LOCKS.items():
        s = path.lstat()
        need(stat.S_ISREG(s.st_mode) and (s.st_dev,s.st_ino) == expected,path)
        result.append([str(path),s.st_dev,s.st_ino])
    need(len(result) == 2, "original lock names")
    return result


def proc_scope():
    status = dict(x.split(":", 1) for x in Path("/proc/self/status").read_text().splitlines() if ":" in x)
    return {"mnt": os.readlink("/proc/self/ns/mnt"), "pid": os.readlink("/proc/self/ns/pid"),
            "net": os.readlink("/proc/self/ns/net"), "filters": int(status["Seccomp_filters"]),
            "caps": int(status["CapEff"].strip(), 16)}


def mount_rows(paths):
    system = {}
    for row in Path("/proc/self/mountinfo").read_text().splitlines():
        left, right = row.split(" - ", 1)
        fields, fs = left.split(), right.split()
        system[int(fields[0])] = (Path(fields[4]), fs[0], fields[5].split(","), fs[2].split(","))
    result = []
    for path, exact, overlay in paths:
        fd = os.open(path, os.O_PATH | os.O_NOFOLLOW | os.O_DIRECTORY)
        try:
            fdinfo = dict(x.split(":", 1) for x in Path(f"/proc/self/fdinfo/{fd}").read_text().splitlines()
                          if ":" in x)
            mid = int(fdinfo["mnt_id"])
            base, fs, vfs, sup = system[mid]
            need(path.is_relative_to(base) and (not exact or base == path) and
                 (not overlay or fs == "overlay") and os.fstatvfs(fd).f_flag & os.ST_RDONLY and
                 ("ro" in vfs or "ro" in sup), ("unexpected mount", path, mid, fs))
            result.append([str(path), mid, fs])
        finally:
            os.close(fd)
    return result


HISTORICAL_STAGE = {
    "d6_supply": "8308916747a836b92bc707a5d044111d8822865cc5365e72881c3e4e15046ad2",
    "d6_post": "29e94ba4446ed25d978cf21c6e8468baf69bfb1c51ca1c597a0ec8c5ccd5b817",
    "snapshot": "510c3530f486cf873916e0b94d07a914a6079fdccffcc40531b901135cb70476",
    "snapshot_post": "ff78298103aa85b03845440d3c16fd9c5eda6676acf8d141f6d2d02dd62c67dd",
    "stage_dirs": "0c70d889bdae6719bc9d001d9809580aeb4fe1e80a989d93067622c12dffe5e9",
    "stage_dirs_post": "c9ea48d28006150da39fbadffea8fd480738086be0ad50727af3f03aa9fbf58e",
}


def physical_stage(ctl):
    need(all(ctl.spec[k]["sha256"] == expected for k,expected in HISTORICAL_STAGE.items()),
         "three actual supply/post pairs")
    tree = ctl.stage_tree(fresh=True)
    dirs, files = [], {}
    def fail(err):
        raise err
    for name, children, entries in os.walk(TARGET, followlinks=False, onerror=fail):
        folder = Path(name)
        st = folder.lstat()
        need(folder.resolve(strict=True) == folder and stat.S_ISDIR(st.st_mode)
             and stat.S_IMODE(st.st_mode) == 0o700 and st.st_uid == os.geteuid(),folder)
        dirs.append(folder)
        for item in children:
            need(stat.S_ISDIR((folder/item).lstat().st_mode),folder/item)
        for item in entries:
            p = folder/item
            data,_,s = ctl.C.read(p)
            need(p.is_relative_to(TARGET/"H") and s[6] == os.geteuid() and s[7] == 1
                 and stat.S_IMODE(s[5]) == 0o444,p)
            files[str(p.relative_to(TARGET))] = dict(**identity(data),dev=s[0],inode=s[1])
    stage_dirs = json.loads(fixed(Path(ctl.spec["stage_dirs"]["path"]),HISTORICAL_STAGE["stage_dirs"]))
    # Both physical POSTs counted the target itself and its 59 descendant directories.
    need(type(stage_dirs["actual_root_directories"]) is int and stage_dirs["actual_root_directories"] == len(dirs) == 60
         and len(files) == len(tree["source_files"]) == 5
         and sum(x["bytes"] for x in files.values()) == 7609,"source preparation census")
    s1 = TARGET/"S1F"
    need(s1 in dirs and all(not (TARGET/name).is_relative_to(s1) for name in files),
         "S1F must retain its empty output layout")
    return dict(recorded_directories=60,directories_with_target=len(dirs),directories_below_target=len(dirs)-1,
                source_files=files,s1f_directories=[str(p.relative_to(TARGET)) for p in sorted(dirs) if p.is_relative_to(s1)])


def inner(cfg, saved_scope):
    actual = proc_scope()
    need(actual["mnt"] != saved_scope["mnt"] and actual["pid"] != saved_scope["pid"] and
         actual["net"] == saved_scope["net"] and actual["filters"] == saved_scope["filters"] + 1 and
         actual["caps"] == 0,("namespace",actual))
    for fd in os.listdir("/proc/self/fd"):
        try:
            s = os.fstat(int(fd))
        except OSError:
            continue
        need(int(fd) <= 2 and (stat.S_ISCHR(s.st_mode) or stat.S_ISFIFO(s.st_mode)),("inherited fd",fd))
    ctl, freeze = source_and_authority(cfg)
    first = physical_stage(ctl)
    locks = original_lock_names(ctl)
    ordinary = {Path("/"),E,R,SOURCE,TARGET,STAGE,TARGET/"H",TARGET/"S1F",ctl.A,ctl.I,PROJECT,
                LAKE/"packages",SUPPLY,cfg.freeze.parent/"worker",ctl.B.BIN,ctl.OLD_REPO,ctl.OLD_S1.parent,
                ctl.D.DONOR,*[LAKE/"packages"/k for k in ctl.pins]}
    for key,order in ctl.order.items():
        ordinary.update(order)
        ordinary.update([STAGE/"overlays"/key/"upper",STAGE/"overlays"/key/"work"])
        if any(pkg == key for pkg,_ in ctl.fixes):
            ordinary.add(SOURCE/"overlays"/key/"fix")
    ordinary.update(ctl.project_binds())
    checks = [(p,False,False) for p in sorted(ordinary)]
    for src,dst in ctl.project_binds().items():
        need(os.path.samestat(src.stat(),dst.stat()),("RO project alias",src,dst))
        checks.append((dst,True,False))
    checks.extend((ctl.buildpoint(k),True,True) for k in sorted(ctl.order))
    mounts = mount_rows(checks)
    ctl.fresh_start()
    records = freeze["records"]
    src = ctl.read_contract()
    need(src == records["source"] and len(src["mapped"]["38"]) == 38 and len(src["mapped"]["93"]) == 93
         and len(src["heads"]) == 10 and len(src["trees"]) == 11 and len(src["actual_direct_roots"]) == 8
         and src["effective_project"] == ctl.plan["historical_trees"]["project"]
         and src["effective_project"]["count"] == 1502,"source guards or roots changed")
    donor = ctl.underlying_inputs()
    base = ctl.relevant_files(None,"independent")
    physical = ctl.extra_physical()
    added = ctl.extra_merged(False)
    need(donor == records["donors_before"] and base == records["before_artifacts"]
         and physical == records["extra_donors"] and added == records["extra"],"freeze/actual differences")
    present = {(x[1],x[2]) for x in ctl.facets if x[9] is not None}
    missing = {(x[1],x[2]) for x in ctl.facets if x[9] is None}
    rows = [line.split("\t") for line in ctl.D.frozen("tsv").decode().splitlines()[1:]]
    supplied = {tuple(row[2].split("/",1)) for row in rows}
    need(len(present) == donor["files"] == base["files"] == 46642 and
         len(missing) == physical["files"] == added["files"] == 225 and
         supplied == missing and not present & missing and len(present|missing) == 46867 and
         len(ctl.fixes) == 55 and physical["directories"] == 45 and len(added["families"]) == 15 and
         donor["bytes"] == base["bytes_expected"] == 2694676830 and
         physical["bytes"] == added["expected_bytes"] == 15438628 and
         base["changes"] == added["changes"] == [],"physical/merged universe")
    formal = ctl.formal_resolution(built=False)
    need(len(formal["configs"]) == 11 and len(formal["excluded_module_roots"]) == 10
         and len(formal["excluded_executables"]) == 11 and formal["formal_P"] is formal["owned_P"] is None,
         "supplemental formal lookup before any build")
    final = {"donors_before":ctl.underlying_inputs(), "before_artifacts":ctl.relevant_files(None,"independent-end"),
             "extra_donors":ctl.extra_physical(), "extra":ctl.extra_merged(False)}
    for key,initial in (("donors_before",donor),("before_artifacts",base),("extra_donors",physical),("extra",added)):
        need(final[key] == initial == records[key],("end/start/freeze artifact census",key))
    ctl.fresh_start()
    need(physical_stage(ctl) == first and ctl.read_contract() == src and original_lock_names(ctl) == locks,
         "staging, source or historical lock metadata changed")
    ctl.check_anchor()
    return dict(freeze_sha256=cfg.freeze_sha256,base_files=46642,d6_files=225,source_files=5,
                formal_sources=1502,heads=10,source_trees=11,unused_s1f_empty=True,merged_files=46867,artifact_full_passes=2,
                merged_bytes=base["bytes_expected"]+added["expected_bytes"],source_mappings=[38,93],
                stage=first,source_project=src["effective_project"],historical_stage=HISTORICAL_STAGE,
                base_donors=donor,base_merged=base,d6_physical=physical,d6_merged=added,
                supplemental_prebuild_search=formal,readonly_mounts=mounts,scope=actual,
                locks_metadata_only=locks,bindings=freeze["bindings"],historical_names=107,
                new_native=0,new_accepted=0)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--spec",required=True,type=Path)
    parser.add_argument("--spec-sha256",required=True)
    parser.add_argument("--freeze",required=True,type=Path)
    parser.add_argument("--freeze-sha256",required=True)
    parser.add_argument("--reader-sha256",required=True)
    parser.add_argument("--inner-scope")
    cfg = parser.parse_args()
    if cfg.inner_scope:
        print(json.dumps(inner(cfg,json.loads(cfg.inner_scope)),separators=(",",":")))
        return
    start = datetime.datetime.now(UTC).isoformat()
    ctl, freeze = source_and_authority(cfg)
    first, anchors = physical_stage(ctl), original_lock_names(ctl)
    saved_scope = proc_scope()
    argv = [str(ctl.BWRAP),"--unshare-user","--unshare-pid","--ro-bind","/","/","--proc","/proc"]
    for src,dst in ctl.project_binds().items():
        argv.extend(("--ro-bind",str(src),str(dst)))
    for key, high_to_low in sorted(ctl.order.items()):
        layers = list(reversed(high_to_low))
        if any(k == key for k,_ in ctl.fixes):
            layers.append(SOURCE/"overlays"/key/"fix")
        if key == "mathlib":
            layers.append(SUPPLY/key)
        layers.append(STAGE/"overlays"/key/"upper")
        for path in layers:
            argv.extend(("--overlay-src",str(path)))
        argv.extend(("--ro-overlay",str(ctl.buildpoint(key))))
    need(len(ctl.project_binds()) == 6 and argv.count("--ro-overlay") == 9
         and "--bind" not in argv and "--overlay" not in argv,"unexpected namespace layout")
    child = None
    fd = os.open(ctl.FILTER_PATH,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        seccomp = os.read(fd,97)
        need(len(seccomp) == 96 and identity(seccomp)["sha256"] == ctl.FILTER_SHA,"child filter")
        os.lseek(fd,0,os.SEEK_SET)
        argv.extend(("--die-with-parent","--disable-userns","--chdir",str(PROJECT),"--seccomp",str(fd),
                     "--","/usr/bin/python3","-I","-S","-B",str(SELF),"--spec",str(cfg.spec),"--spec-sha256",
                     cfg.spec_sha256,"--freeze",str(cfg.freeze),"--freeze-sha256",cfg.freeze_sha256,
                     "--reader-sha256",cfg.reader_sha256,"--inner-scope",json.dumps(saved_scope,separators=(",",":"))))
        child = subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                                 env={"PATH":"/usr/bin:/bin","LC_ALL":"C.UTF-8","PYTHONDONTWRITEBYTECODE":"1"},
                                 start_new_session=True,close_fds=True,pass_fds=(fd,))
        try:
            stdout,stderr = child.communicate(timeout=900)
        finally:
            if child.poll() is None:
                try:
                    os.killpg(child.pid,signal.SIGKILL)
                except ProcessLookupError:
                    pass
                child.communicate()
    finally:
        os.close(fd)
    need(child.returncode == 0 and stderr == b"",(child.returncode,stderr.decode(errors="replace")))
    out = json.loads(stdout)
    need(out["stage"] == first and out["locks_metadata_only"] == anchors and
         out["freeze_sha256"] == cfg.freeze_sha256 and out["bindings"] == freeze["bindings"],
         "outer/inner views or initial bindings differ")
    need(physical_stage(ctl) == first and original_lock_names(ctl) == anchors,"physical before/after")
    fixed(SELF,cfg.reader_sha256); fixed(cfg.spec,cfg.spec_sha256); fixed(cfg.freeze,cfg.freeze_sha256)
    ctl.check_anchor()
    out.update(decision="PASS_ACTUAL_T28F_PREBUILD",started_utc=start,finished_utc=datetime.datetime.now(UTC).isoformat(),
               host_scope=saved_scope,driver_sha256=DRIVER_SHA,reader_sha256=cfg.reader_sha256,
               spec_sha256=cfg.spec_sha256,wrapper_exit=child.returncode,stdout=identity(stdout),stderr=identity(stderr),
               method="Independent successful read-only child namespace; fresh proc; no writable evidence or data bind.",
               freeze_path=str(cfg.freeze))
    print(json.dumps(out,separators=(",",":")))


if __name__ == "__main__":
    main()

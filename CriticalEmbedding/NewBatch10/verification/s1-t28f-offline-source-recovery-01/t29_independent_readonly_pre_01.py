"""Independent T29 PRE reader. Requires a successful root freeze pinned by CLI SHA.
Only this process's stdout carries evidence. There is no native, write or lock path.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import types


R = Path("/workspace/scratch/b4ae3891f810/recovery-20261206-03/runtime-restoration-01")
DRIVER = R / "t29_independent_control_01a.py"
SPEC = R / "t29-control-01a-freeze.json"
DRIVER_SHA = "935e5fff293c500edd2abdb9c4ad525c26c1e03945da10dc549570d34344737a"
SPEC_SHA = "2ececb5461417151401c8915f0b3743a2f92553d95541a6a65d9beeaf295c6ec"
TICKET_SHA = "ca4fd029c4dea58e6b9a12591a635704270a5df00915951fb1b73835e394930f"
SELF = Path(__file__).resolve()
SOURCE = Path("/tmp/b10-native-overlay-03")
TARGET = Path("/tmp/b10-t29-validation-01")
SUPPLY = Path("/tmp/b10-t29-inputs-01")
PROJECT = SOURCE / "repo"
LAKE = SOURCE / "lake"
NB = Path("CriticalEmbedding/NewBatch10")
UTC = datetime.timezone.utc


def need(ok, message):
    if not ok:
        raise ValueError(str(message))


def identity(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return dict(bytes=len(data), git_sha=hashlib.sha1(header + data).hexdigest(),
                sha256=hashlib.sha256(data).hexdigest())


def fixed(path, sha):
    need(path.is_absolute() and path.resolve(strict=True) == path, path)
    data = path.read_bytes()
    need(identity(data)["sha256"] == sha, path)
    return data


def source_and_authority(cfg):
    fixed(SPEC, SPEC_SHA)
    fixed(R / "t29-independent-control-01a-static-independent.json", TICKET_SHA)
    need(cfg.receipt.parent.parent == R and cfg.receipt.name == "receipt.json" and
         cfg.receipt.parent.name == "t29-freeze-01", "only the actual freeze-01")
    body = json.loads(fixed(cfg.receipt, cfg.receipt_sha))
    need(body["state"] == "VERIFIED_T29_PREBUILD_VIEW" and body["mode"] == "freeze" and
         body["exit_code"] == 0 and body["wrapper_exit"] == 0 and body["native_started"] is False and
         body["locks"] == body["commands"] == [] and body["input_spec"]["sha256"] == SPEC_SHA and
         body["bindings"]["driver_sha256"] == DRIVER_SHA, "completed, bound read-only freeze required")
    controller = types.ModuleType("audited_readonly_primitives")
    controller.__file__ = str(DRIVER)
    exec(compile(fixed(DRIVER, DRIVER_SHA), str(DRIVER), "exec"), controller.__dict__)
    controller.args = argparse.Namespace(spec=SPEC, spec_sha256=SPEC_SHA)
    controller.load_reviewed()
    controller.read_inputs()
    need(controller.binding() == body["bindings"], "live bindings")
    return controller, body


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


def inner(cfg, saved_scope):
    ctl, freeze = source_and_authority(cfg)
    actual = proc_scope()
    need(actual["mnt"] != saved_scope["mnt"] and actual["pid"] != saved_scope["pid"] and
         actual["net"] == saved_scope["net"] and actual["filters"] == saved_scope["filters"] + 1 and
         actual["caps"] == 0, ("namespace", actual))
    for fd in os.listdir("/proc/self/fd"):
        try:
            st = os.fstat(int(fd))
        except OSError:
            continue
        need(int(fd) <= 2 and (stat.S_ISFIFO(st.st_mode) or stat.S_ISCHR(st.st_mode)), ("inherited fd", fd))
    checks = [(p, False, False) for p in [Path("/"), R, PROJECT, LAKE/"packages", TARGET, TARGET/"panel",
              TARGET/"H", SUPPLY, *set(x for seq in ctl.order.values() for x in seq)]]
    checks.append((PROJECT/NB, True, True))
    for src, dst in ctl.project_binds().items():
        checks += [(src,False,False),(dst,True,False)]
        need(os.path.samestat(src.stat(),dst.stat()), ("alias",src,dst))
    for name in ctl.order:
        checks.append((ctl.buildpoint(name),True,True))
    observations = mount_rows(checks)
    ctl.S.validate_sources(include_outputs=False)
    need(all(not any((TARGET/x).iterdir()) for x in ctl.S.EMPTY), "empty 26")
    records = freeze["records"]
    source = ctl.read_contract()
    need(source == records["source"] and source["effective_project"] == dict(
         count=1504,sha256="50600c7d5dcdbc9d80e6909415c4bbb472f9bd2adb2be2f8ca801a7d2fddf763",
         retained=1502,registered_additions=2), "project and package readback")
    merged = ctl.relevant_files(None, "independent")
    old_donors = ctl.underlying_inputs()
    physical = ctl.extra_physical()
    added = ctl.extra_merged(False)
    need(merged == records["before_artifacts"] and not merged["changes"] and
         old_donors == records["donors_before"] and physical == records["extra_donors"] and
         added == records["extra"] and not added["changes"], "fresh byte/mode evidence differs")
    need(len(ctl.fixes) == 55 and len(source['mapped']['93']) == 93 and len(source['mapped']['38']) == 38 and
         len(source['trees']) == 11 and len(source['heads']) == 10 and len(source['six_sources']) == 6,
         "frozen cardinalities")
    need(merged["files"] == old_donors["files"] == 46642 and physical["files"] == added["files"] == 682,
         "actual artifact cardinalities")
    modal = sum(row[4] == "EXISTING" and row[5] == "0o600" and row[6] == "0o644" for row in ctl.rows682)
    need(modal == 28 and physical["supply_tree"] == {"files":294,"directories":53}, "selected tree or modes")
    return dict(decision="PASS_ACTUAL_T29_INDEPENDENT_PRE",freeze_sha256=cfg.receipt_sha,
                effective_manifest_sha256=ctl.EFFECTIVE_SHA,existing_files=merged["files"],extra_files=added["files"],
                source_mappings=93,source_trees=11,heads=10,project_files=1504,snapshot_files=6,
                retained_mode_exceptions=modal,expected_directories_empty=True,
                source_mapping38=38,source_retained=1502,source_project_sha256=source["effective_project"]["sha256"],
                base_merged=merged,base_donors=old_donors,extra_merged=added,extra_physical=physical,
                fix_supplied=55,readonly_mountpoints=observations,scope=actual,
                driver_sha256=DRIVER_SHA,static_review_sha256=TICKET_SHA,bindings=freeze["bindings"],
                fresh_independent_view=True, new_native_or_accepted=0,accepted_public_names=107)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("receipt", type=Path)
    parser.add_argument("receipt_sha")
    parser.add_argument("--inner-scope")
    cfg = parser.parse_args()
    if cfg.inner_scope:
        print(json.dumps(inner(cfg,json.loads(cfg.inner_scope)),ensure_ascii=False,separators=(",",":")))
        return
    start = datetime.datetime.now(UTC).isoformat()
    ctl, _ = source_and_authority(cfg)
    ctl.S.validate_sources(include_outputs=False)
    need(all(not any((TARGET/x).iterdir()) for x in ctl.S.EMPTY), "initial empty directories")
    argv = [str(ctl.BWRAP),"--unshare-user","--unshare-pid","--ro-bind","/","/","--proc","/proc"]
    for src,dst in ctl.project_binds().items():
        argv += ["--ro-bind",str(src),str(dst)]
    argv += ["--overlay-src",str(PROJECT/NB),"--overlay-src",str(TARGET/"panel"),"--ro-overlay",str(PROJECT/NB)]
    for key, high_to_low in sorted(ctl.order.items()):
        layers=list(reversed(high_to_low))
        if any(k == key for k,_ in ctl.fixes):
            layers.append(SOURCE/"overlays"/key/"fix")
        if key in ("globalEmbedding","mathlib"):
            layers.append(SUPPLY/key)
        layers.append(TARGET/"overlays"/key/"upper")
        for lower in layers:
            argv += ["--overlay-src",str(lower)]
        argv += ["--ro-overlay",str(ctl.buildpoint(key))]
    need("--bind" not in argv and "--overlay" not in argv, "write mount forbidden")
    fd=os.open(ctl.FILTER_PATH,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        need(identity(os.read(fd,97))["sha256"]==ctl.FILTER_SHA,"seccomp filter")
        os.lseek(fd,0,os.SEEK_SET)
        argv += ["--die-with-parent","--disable-userns","--chdir",str(PROJECT),"--seccomp",str(fd),
                 "--","/usr/bin/python3","-B",str(SELF),str(cfg.receipt),cfg.receipt_sha,"--inner-scope",
                 json.dumps(proc_scope(),separators=(",",":"))]
        result=subprocess.run(argv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                              close_fds=True,pass_fds=(fd,),check=False,timeout=600,
                              env={"PATH":"/usr/bin:/bin","LC_ALL":"C.UTF-8"})
    finally:
        os.close(fd)
    need(result.returncode == 0 and result.stderr == b"", (result.returncode,result.stderr.decode(errors="replace")))
    out=json.loads(result.stdout)
    out.update(started_utc=start,finished_utc=datetime.datetime.now(UTC).isoformat(),
               method="New separate readonly BWrap namespace; hashes from actual opened merged files and physical donors; no evidence-directory bind.",
               reader=identity(SELF.read_bytes()),child_stdout=identity(result.stdout),child_stderr=identity(result.stderr))
    print(json.dumps(out,ensure_ascii=False,separators=(",",":")))


if __name__ == "__main__":
    main()

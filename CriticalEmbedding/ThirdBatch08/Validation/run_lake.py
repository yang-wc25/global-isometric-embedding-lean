"""Run the batch's genuine Lake targets with read-only package sources and private COW outputs."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


VALIDATION = Path(__file__).resolve().parent
REPO = VALIDATION.parents[2]
WORK = REPO.parent
LOCK = Path("/workspace/shared/critical-lean-build.lock")
TOOLCHAIN = Path("/workspace/shared/critical-lean-runtime-v4.35.0/lean-4.35.0-linux")
LAKE = TOOLCHAIN / "bin/lake"
INNER = Path("/tmp/tb08-packages")
MODULE = "CriticalEmbedding.ThirdBatch08."


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def local_hashes():
    paths = [REPO / name for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                                       "CriticalEmbedding.lean", "CriticalEmbedding/Foundations/Target.lean")]
    paths.extend(sorted(VALIDATION.parent.glob("*.lean")))
    return {str(p.relative_to(REPO)): sha(p) for p in paths}


def real_files_layer(build, dest):
    # Ignore fallback symlinks into other windows. The real baseline forms the lower mount.
    # Private hard links only reference this window's restored artifacts, under a read-only mount.
    count = 0
    dest.mkdir(parents=True)
    if not build.is_dir():
        return count
    for directory, dirs, files in os.walk(build, followlinks=False):
        directory = Path(directory)
        dirs[:] = [d for d in dirs if not (directory / d).is_symlink()]
        out = dest / directory.relative_to(build)
        out.mkdir(exist_ok=True)
        for name in files:
            p = directory / name
            if not p.is_symlink() and p.is_file():
                os.link(p, out / name)
                count += 1
    return count


def package_identity(source, entry):
    head = subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(source), "rev-parse", "--verify", "HEAD"],
        text=True).strip()
    if head != entry["rev"]:
        raise ValueError(f"{entry['name']} checkout {head} differs from locked {entry['rev']}")
    return {"head": head, "expected": entry["rev"], "source": str(source),
            "config_sha256": sha(source / entry["configFile"])}


def prepare(attempt, mode):
    manifest = json.loads((REPO / "lake-manifest.json").read_text())
    records = json.loads((WORK / "meta/cache-overlay.json").read_text())["records"]
    by_name = {Path(rec["source"]).name: rec for rec in records}
    private = REPO / ".lake" / "third-batch08" / attempt.name
    private.mkdir(parents=True, exist_ok=False)
    overrides = []
    identities = {}
    shared = []
    targets = []
    cmd = ["/usr/bin/bwrap", "--die-with-parent", "--ro-bind", "/", "/",
           "--bind", str(REPO / ".lake"), str(REPO / ".lake"),
           "--dev-bind", "/dev/null", "/dev/null", "--dev-bind", "/dev/urandom", "/dev/urandom",
           "--tmpfs", "/tmp", "--dir", str(INNER)]
    for entry in manifest["packages"]:
        name = entry["name"]
        rec = by_name[name]
        source = Path(rec["source"]).resolve(strict=True)
        patch = Path(rec["overlay"]) / ".lake/build"
        dest = INNER / name
        identity = package_identity(source, entry)
        identities[name] = identity
        shared.append(str(source))
        targets.append(str(dest))
        cmd += ["--dir", str(dest), "--overlay-src", str(source), "--tmp-overlay", str(dest),
                "--tmpfs", str(dest / ".lake"), "--dir", str(dest / ".lake/build")]
        shared_build = source / ".lake/build"
        layers = []
        if shared_build.is_dir():
            actual = shared_build.resolve(strict=True)
            shared.append(str(actual))
            layers.append(actual)
        patch_layer = private / "patches" / name
        identity["private_files"] = real_files_layer(patch, patch_layer)
        if identity["private_files"]:
            layers.append(patch_layer)
        identity["ordered_build_layers"] = list(map(str, layers))
        # bwrap gives the last lower source priority; the tmpfs upper receives all package writes.
        if layers:
            for layer in layers:
                cmd += ["--overlay-src", str(layer)]
            cmd += ["--tmp-overlay", str(dest / ".lake/build")]
        overrides.append({key: entry[key] for key in (
            "name", "scope", "configFile", "manifestFile", "inherited")} |
            {"type": "path", "dir": str(dest), "copy": False})
    override_file = private / "overrides.json"
    override_file.write_text(json.dumps({"version": manifest["version"], "packages": overrides}, indent=2))
    cmd += ["--chdir", str(REPO), "--setenv", "PATH", str(TOOLCHAIN / "bin") + ":" + os.environ["PATH"],
            "--setenv", "TMPDIR", "/tmp", "--setenv", "LAKE_CACHE_DIR", "",
            "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "GIT_OPTIONAL_LOCKS", "0",
            "--unsetenv", "LEAN_PATH", "--unsetenv", "LEAN_SRC_PATH"]
    if mode == "probe":
        probe = """import json, os, pathlib, sys
shared, targets, own, checks = json.loads(sys.argv[1])
def ro(p): return bool(os.statvfs(p).f_flag & os.ST_RDONLY)
readonly = {p: ro(p) for p in shared}
writable = {p: not ro(p) for p in [own] + targets}
config = {p: pathlib.Path(p).is_file() for p in checks}
with open('/dev/urandom', 'rb', buffering=0) as device:
    entropy_readable = len(device.read(1)) == 1
print(json.dumps(dict(readonly=readonly, writable=writable, configs=config,
                      entropy_device_readable=entropy_readable), indent=2))
sys.exit(0 if all(readonly.values()) and all(writable.values()) and all(config.values())
         and entropy_readable else 1)
"""
        checks = [str(INNER / e["name"] / e["configFile"]) for e in manifest["packages"]]
        for module in ["Mathlib/Analysis/PSeries", "Mathlib/MeasureTheory/Measure/Lebesgue/Basic",
                       "Mathlib/Analysis/SpecialFunctions/Pow/NNReal"]:
            checks.append(str(INNER / "mathlib/.lake/build/lib/lean" / (module + ".olean")))
        args = [shared + [str(REPO / "lakefile.lean")], targets, str(REPO / ".lake"), checks]
        cmd += ["--", sys.executable, "-c", probe, json.dumps(args)]
    else:
        cmd += ["--", str(LAKE), "--packages=" + str(override_file), "--no-cache", "--fail-fast",
                "--no-ansi", "build"]
        if mode == "targets":
            cmd.extend(["+" + MODULE + "DiophantineBadSet", "+" + MODULE + "IndependentChecks"])
    return cmd, identities, sha(override_file)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["probe", "targets", "default"])
    parser.add_argument("label")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.label):
        parser.error("choose an alphanumeric, hyphen or underscore label")
    attempt = VALIDATION / "lake-attempts" / args.label
    attempt.mkdir(parents=True, exist_ok=False)
    receipt = {"mode": args.mode, "created": time.time(), "runner_sha256": sha(Path(__file__)),
               "sources_before": local_hashes(), "status": "preparing",
               "is_build": args.mode != "probe", "exit_code": None}
    record = attempt / "receipt.json"

    def save():
        record.write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    try:
        with LOCK.open("r") as lock:
            stat = os.fstat(lock.fileno())
            receipt["lock"] = {"path": str(LOCK), "device": stat.st_dev, "inode": stat.st_ino,
                               "required": args.mode != "probe"}
            if args.mode != "probe":
                receipt["status"] = "waiting-for-existing-lock"
                save()
                print(f"{args.label}: waiting on the existing build lock", flush=True)
                fcntl.flock(lock, fcntl.LOCK_EX)
                current = LOCK.stat()
                if (current.st_dev, current.st_ino) != (stat.st_dev, stat.st_ino):
                    raise RuntimeError("existing lock path changed while waiting")
            command, packages, override_sha = prepare(attempt, args.mode)
            receipt.update(status="running", started=time.time(), command=command,
                           packages=packages, overrides_sha256=override_sha,
                           sources_at_start=local_hashes())
            save()
            print(f"{args.label}: starting {args.mode}", flush=True)
            log = attempt / "output.log"
            with log.open("w") as out:
                result = subprocess.run(command, stdout=out, stderr=subprocess.STDOUT)
            after = local_hashes()
            manifest = json.loads((REPO / "lake-manifest.json").read_text())
            pkg_after = {entry["name"]: package_identity(Path(packages[entry["name"]]["source"]), entry)
                         for entry in manifest["packages"]}
            shared_unchanged = all(all(packages[n][k] == v for k, v in item.items())
                                   for n, item in pkg_after.items())
            unchanged = after == receipt["sources_before"] == receipt["sources_at_start"] and shared_unchanged
            receipt.update(status="completed", exit_code=result.returncode, ended=time.time(),
                           log_sha256=sha(log), sources_after=after, packages_after=pkg_after,
                           shared_pins_and_configs_unchanged=shared_unchanged, inputs_unchanged=unchanged)
            save()
            print(json.dumps({"exit_code": result.returncode, "unchanged": unchanged, "log": str(log)}))
            return result.returncode if unchanged else 76
    except Exception as exc:
        receipt.update(status="runner-error", ended=time.time(), error=repr(exc))
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())

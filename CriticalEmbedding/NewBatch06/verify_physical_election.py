#!/usr/bin/env python3
"""Verify the NewBatch06 physical chart and plane election."""
from pathlib import Path
import argparse, datetime, fcntl, hashlib, json, os, re, shutil, subprocess, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCES = ['PhysicalCompatibilityChart',
 'PhysicalCompatibilityForms',
 'PhysicalLeftRestriction',
 'PhysicalPlaneElection',
 'PhysicalElectionChecks']
EXPECTED = {
    "rightChartColumns",
    "physicalCompatibilityCurve",
    "physicalRightColumns",
    "rightPhysicalTable",
    "compatibilityChart_eq_physicalCurve",
    "hermitianOffDiagonal_eq_phaseRowGram",
    "physicalCompatibility_simple_root",
    "phaseCompatibilityMatrix",
    "physicalCompatibilityRealForm",
    "physicalCompatibilityImagForm",
    "physicalReadingForms",
    "phaseCompatibilityMatrix_realPair_apply",
    "physicalReadingForms_isAlt",
    "phaseCompatibilityMatrix_realPair_eq_zero_iff",
    "physicalCompatibilityForms_conjugate",
    "physicalReadingForms_conjugate_independent_iff",
    "restrictPhysicalLeftPair",
    "physicalRightColumns_restrictPhysicalLeftPair",
    "exists_physical_plane_election",
    "PhysicalElectionChecks.imaginary_hessian_compatibility_chart",
}
NAMESPACE = "CriticalEmbedding.NewBatch06."
parser = argparse.ArgumentParser()
parser.add_argument("--toolchain-bin", type=Path)
parser.add_argument("--label", default="physical-election")
args = parser.parse_args()
env = os.environ.copy()
if args.toolchain_bin:
    env["PATH"] = str(args.toolchain_bin) + os.pathsep + env.get("PATH", "")
env["LEAN_NUM_THREADS"] = "1"
env["GIT_TERMINAL_PROMPT"] = "0"
lean = shutil.which("lean", path=env["PATH"])
lake = shutil.which("lake", path=env["PATH"])
if not lean or not lake:
    raise SystemExit("lean and lake must be installed or --toolchain-bin supplied")
stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
outdir = HERE / "logs" / (stamp + "-" + args.label)
outdir.mkdir(parents=True, exist_ok=False)
paths = [HERE / (name + ".lean") for name in SOURCES]
def hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
before = hashes()
manifest = json.loads((ROOT / "lake-manifest.json").read_text())
search = [ROOT / ".lake/build/lib/lean"]
search += [ROOT / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
direct_env = env.copy()
direct_env["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in search)
lock_path = Path(env.get("CRITICAL_LEAN_LOCK", "/workspace/shared/critical-lean-build.lock"))
if not lock_path.parent.exists():
    lock_path = ROOT / ".lake/new-batch06-verify.lock"
lock_path.parent.mkdir(parents=True, exist_ok=True)
commands = [
    ("versions", [lean, "--version"], env, 30),
    ("lake-explicit", [lake, "build", "CriticalEmbedding.NewBatch06.PhysicalElectionChecks"], env, 900),
    ("lake-default", [lake, "build"], env, 300),
    ("strict-axioms", [lean, "-j1", "-DwarningAsError=true",
     "CriticalEmbedding/NewBatch06/PhysicalElectionChecks.lean"], direct_env, 120),
]
records = []
status = 0
print("Queued one verification batch: " + str(outdir), flush=True)
with lock_path.open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    for label, cmd, command_env, timeout in commands:
        log = outdir / (label + ".log")
        print("Starting " + label + ": " + str(log), flush=True)
        started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        tic = time.monotonic()
        with log.open("w") as stream:
            stream.write("START_UTC: " + started + "\n")
            stream.write("CWD: " + str(ROOT) + "\n")
            stream.write("COMMAND_JSON: " + json.dumps(cmd) + "\n")
            stream.write("LEAN_NUM_THREADS=1\n\n")
            stream.flush()
            try:
                proc = subprocess.run(cmd, cwd=ROOT, env=command_env, stdout=stream,
                                      stderr=subprocess.STDOUT, timeout=timeout)
                code = proc.returncode
            except subprocess.TimeoutExpired:
                code = 124
                stream.write("\nTIMEOUT: no success claimed.\n")
            elapsed = round(time.monotonic() - tic, 3)
            stream.write("\nEXIT_STATUS=" + str(code) + "\nELAPSED_SECONDS=" + str(elapsed) + "\n")
        records.append({"label": label, "command": cmd, "exit_status": code,
                        "elapsed_seconds": elapsed, "log": str(log.relative_to(ROOT))})
        print(label + " exit=" + str(code) + " seconds=" + str(elapsed), flush=True)
        if code:
            status = code
            break
after = hashes()
if before != after:
    status = status or 125
axioms = []
if records and records[-1]["label"] == "strict-axioms" and records[-1]["exit_status"] == 0:
    content = (outdir / "strict-axioms.log").read_text()
    axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", content)
    axioms += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", content)]
    forbidden = {x.strip() for _, raw in axioms for x in raw.split(",")
                 if x.strip() not in {"", "propext", "Classical.choice", "Quot.sound"}}
    expected_names = {NAMESPACE + name for name in EXPECTED}
    names = [name for name, _ in axioms]
    signatures = re.findall(r"^(CriticalEmbedding\.NewBatch06(?:\.\w+)+)", content, re.MULTILINE)
    if (forbidden or set(names) != expected_names or len(names) != len(expected_names) or
            set(signatures) != expected_names or len(signatures) != len(expected_names)):
        status = status or 126
    axiom_record = {
        "declaration_count": len(names), "signature_count": len(signatures),
        "declarations": {name: sorted(x.strip() for x in raw.split(",") if x.strip())
                         for name, raw in axioms},
        "missing_axiom_names": sorted(expected_names - set(names)),
        "unexpected_axiom_names": sorted(set(names) - expected_names),
        "missing_signature_names": sorted(expected_names - set(signatures)),
        "unexpected_signature_names": sorted(set(signatures) - expected_names),
        "union": sorted({x.strip() for _, raw in axioms for x in raw.split(",") if x.strip()}),
        "forbidden": sorted(forbidden),
    }
else:
    axiom_record = {"not_checked": True}
report = {"checked_source_sha256": before, "final_source_sha256": after,
          "commands": records, "axioms": axiom_record,
          "exit_status": status,
          "scope": "Physical compatibility, right and left restrictions, and the same-table plane election."}
(outdir / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print("RESULT: " + str(outdir / "result.json"), flush=True)
raise SystemExit(status)

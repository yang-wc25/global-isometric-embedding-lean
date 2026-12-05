#!/usr/bin/env python3
"""Verify the NewBatch06 physical certificates, hitting time and shifted divisor results in a single build."""
from pathlib import Path
import argparse, datetime, fcntl, hashlib, json, os, re, shutil, subprocess, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCES = [
    "PhysicalCrossingCertificate",
    "PhysicalPlaneElection",
    "PhysicalRightElection",
    "ElectedPhysicalSpectralChart",
    "SmoothBracketTime",
    "PhysicalRootTime",
    "QuadraticDiophantine",
    "PhysicalRootDivisors",
    "PhysicalClosureChecks",
]
EXPECTED = {
    "exists_physical_crossing_certificate",
    "exists_physical_right_crossing_certificate",
    "exists_physical_plane_election",
    "exists_physical_right_election",
    "exists_elected_physical_spectral_chart",
    "exists_contDiffOn_bracket_time_of_residual",
    "exists_smooth_continued_physical_spectral_time",
    "exists_quadraticSurd_diophantine_bound",
    "exists_uniform_quadratic_shifted_floor",
    "exists_uniform_physical_shifted_divisor_reserve",
}
NAMESPACE = "CriticalEmbedding.NewBatch06."
parser = argparse.ArgumentParser()
parser.add_argument("--toolchain-bin", type=Path)
parser.add_argument("--label", default="physical-closure")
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
ARCHIVE = HERE / "logs/history/e1-complete-certificate-refactor"
HISTORICAL_SHA256 = {
    "archived_E1": "24a200194cea904813d541a4df7d249e27d5d9e9ed4862d4aee6c3a32bd61c18",
    "archived_statement": "ea1b1b4ee6f172354c118363153c4fe30f15bb90ce39107e83c9f418e84838bb",
    "E2": "8a32b569554fa45b46814c67fcc33e6a251a8800f93ff08028285b7cd28de14e",
    "H6": "2261ab7ca4c1cdae151a8b0f10250dea41bbbb280ff39ed55a80e8bd201bcf6d",
}


def historical_contract():
    old = (ARCHIVE / "PhysicalPlaneElection-before.txt").read_bytes()
    current = (HERE / "PhysicalPlaneElection.lean").read_bytes()
    saved = (ARCHIVE / "public-statement-before.txt").read_bytes()
    blobs = {"archived_E1": old, "archived_statement": saved,
             "E2": (HERE / "PhysicalRightElection.lean").read_bytes(),
             "H6": (HERE / "ElectedPhysicalSpectralChart.lean").read_bytes()}
    digests = {name: hashlib.sha256(data).hexdigest() for name, data in blobs.items()}
    needle = b"theorem exists_physical_plane_election ("
    proof = b":= by\n"
    statements = []
    for body in (old, current):
        if body.count(needle) != 1:
            statements.append(None)
            continue
        start = body.index(needle)
        end = body.find(proof, start)
        statements.append(body[start:end + len(proof) - 1] if end >= 0 else None)
    tail = b"  have hA := physicalReadingForms_isAlt"
    same_tail = (old.count(tail) == current.count(tail) == 1 and
                 old[old.index(tail):] == current[current.index(tail):])
    same_statement = len(saved) == 1472 and statements == [saved, saved]
    return {"sha256": digests, "statement_bytes": len(saved),
            "identical_E1_declaration": same_statement, "identical_E1_proof_suffix": same_tail,
            "passed": digests == HISTORICAL_SHA256 and same_statement and same_tail}


before = hashes()
historical_before = historical_contract()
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
    ("lake-explicit", [lake, "build", "CriticalEmbedding.NewBatch06.PhysicalClosureChecks"], env, 900),
    ("lake-default", [lake, "build"], env, 300),
    ("strict-axioms", [lean, "-j1", "-DwarningAsError=true",
     "CriticalEmbedding/NewBatch06/PhysicalClosureChecks.lean"], direct_env, 120),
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
historical_after = historical_contract()
if not (historical_before["passed"] and historical_after["passed"]):
    status = status or 127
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
          "historical_contract_before": historical_before, "historical_contract_after": historical_after,
          "exit_status": status,
          "scope": "Joint release check of seven new results and three established consumers for the physical crossing certificates, the smooth hitting time and the shifted divisors."}
(outdir / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print("RESULT: " + str(outdir / "result.json"), flush=True)
raise SystemExit(status)

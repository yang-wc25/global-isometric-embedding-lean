#!/usr/bin/env python3
"""Verify the registered visibility edit, same-immersion consumer and 96 names."""

from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_restriction import ROOT, hashes, without_comments

BASE = Path("CriticalEmbedding/NewBatch10")
PREFIX = "CriticalEmbedding.NewBatch10."
MANIFEST = BASE / "normal-inclusion-export-manifest.json"
MANIFEST_BLOB = "c0eab69fbaab5560aad5cf229e20e196c6ec0f64"
PLAN = BASE / "NormalInclusionExportPlan.md"
PLAN_PREFIX_BYTES = 11621
PLAN_PREFIX_BLOB = "88fd6011a650c676ed1d3944b6446bcca4b797f7"
OLD_RUNNER_BLOB = "6ae14b9b33ad54b1b93580f9f979a44b0752c7e1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {
    Path(".lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean"):
        "d92d5ddd8741ccf5cf789d38c5c70db93b435092",
    Path(".lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean"):
        "6ebd345b1c7c178610256fda863ec6448dead6cf",
}


def now():
    return datetime.now(timezone.utc).isoformat()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def is_project(name):
    return name == "CriticalEmbedding" or name.startswith("CriticalEmbedding.")


def direct_imports(name):
    path = ROOT / (name.replace(".", "/") + ".lean")
    imports = []
    for line in without_comments(path.read_text()).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|private)\s+)?import\s+(.+)", line)
        if not match:
            break
        imports.extend(match.group(1).split())
    return imports


def closure(roots):
    pending, seen = list(roots), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        pending.extend(n for n in direct_imports(name) if is_project(n))
    return sorted(seen)


def prepare():
    manifest_data = (ROOT / MANIFEST).read_bytes()
    if blob(manifest_data) != MANIFEST_BLOB:
        raise RuntimeError("The registered manifest changed")
    manifest = json.loads(manifest_data)
    plan = (ROOT / PLAN).read_bytes()
    if blob(plan[:PLAN_PREFIX_BYTES]) != PLAN_PREFIX_BLOB:
        raise RuntimeError("The registered plan prefix changed")
    names = [entry["name"] for entry in manifest["declarations"]]
    if len(names) != 96 or len(set(names)) != 96:
        raise RuntimeError("The 96-name inventory changed")

    promotion = manifest["promotion"]
    producer = Path(promotion["path"])
    candidate = (ROOT / producer).read_bytes()
    offset = promotion["byte_offset_zero_based"]
    original = candidate[:offset] + promotion["deleted_utf8"].encode() + candidate[offset:]
    if (blob(candidate) != promotion["expected"]["git_blob"]
            or blob(original) != promotion["published"]["git_blob"]
            or len(original) - len(candidate) != 8):
        raise RuntimeError("The producer edit is not exactly the registered visibility deletion")

    observer = Path(manifest["proposed_observer"]["path"])
    code = without_comments((ROOT / observer).read_text())
    expected_imports = ["import " + n
                        for n in manifest["proposed_observer"]["direct_ordinary_imports"]]
    actual_imports = re.findall(r"^(?:(?:public|private)\s+)?import .+$", code, re.M)
    if actual_imports != expected_imports:
        raise RuntimeError("The four ordinary imports changed")
    if re.findall(r"^#print axioms (\S+)\s*$", code, re.M) != names:
        raise RuntimeError("The native query order changed")
    if re.findall(r"^#check @(\S+)\s*$", code, re.M) != names:
        raise RuntimeError("The full-type query order changed")
    if re.findall(r"^set_option .+$", code, re.M) != ["set_option pp.deepTerms true"]:
        raise RuntimeError("The observer options changed")
    if len(re.findall(r"^example\b", code, re.M)) != 1:
        raise RuntimeError("Expected one anonymous consumer")
    if re.search(r"^(?:(?:private|protected|noncomputable)\s+)*"
                 r"(?:def|abbrev|theorem|lemma|instance|axiom|opaque|constant|structure|class|inductive)\b",
                 code, re.M):
        raise RuntimeError("The observer contains a named declaration")
    blocks = re.findall(r"~~~lean\n(.*?)\n~~~", plan[:PLAN_PREFIX_BYTES].decode(), re.S)
    consumer_head = blocks[1][blocks[1].index("example "):].rstrip()
    if code.count(consumer_head + " := by") != 1:
        raise RuntimeError("The complete registered consumer header changed")
    for source in [producer, observer]:
        clean = without_comments((ROOT / source).read_text())
        forbidden = re.findall(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide)\b",
                               clean)
        if forbidden:
            raise RuntimeError("Forbidden candidate proof token: " + repr(forbidden))

    expected_modules = {e["module"]: e for e in manifest["project_import_closure"]}
    all_modules, external = set(), set()
    actual_gates = []
    for gate in manifest["gates"]:
        actual = closure(gate["roots"])
        if actual != gate["project_modules"] or len(actual) != gate["project_module_count"]:
            raise RuntimeError("A gate's actual project closure differs from the registered graph")
        all_modules.update(actual)
        actual_gates.append({"gate": gate["gate"], "roots": gate["roots"],
                             "project_modules": actual})
    if all_modules != set(expected_modules) or len(all_modules) != 70:
        raise RuntimeError("The union of all four gates changed")
    for name, entry in expected_modules.items():
        imports = direct_imports(name)
        project_imports = [n for n in imports if is_project(n)]
        other_imports = [n for n in imports if not is_project(n)]
        if (project_imports != entry["project_imports"]
                or other_imports != entry["external_imports"]):
            raise RuntimeError("An actual direct-import edge changed: " + name)
        external.update(other_imports)
    if sorted(external) != manifest["external_module_roots"] or len(external) != 84:
        raise RuntimeError("The immediate external entry list changed")
    fixed = {e["path"]: e["expected_git_blob"] for e in expected_modules.values()
             if e["expected_git_blob"] is not None}
    fixed.update({p: v["git_blob"] for p, v in manifest["root_control_files"].items()})
    fixed_hashes = hashes(map(Path, fixed))
    if len(fixed) != 72 or any(fixed_hashes[p]["git_blob_sha1"] != h for p, h in fixed.items()):
        raise RuntimeError("A registered source/control hash changed")
    paths = sorted(set(map(Path, fixed)) | {observer})
    if len(paths) != 73:
        raise RuntimeError("The 73-path source/control scope changed")

    historical_expected = {
        manifest["historical_i1_manifest"]["path"]: manifest["historical_i1_manifest"]["git_blob"],
        manifest["historical_i1_receipt"]["path"]: manifest["historical_i1_receipt"]["git_blob"],
        str(BASE / "verify_published_integration.py"): OLD_RUNNER_BLOB,
    }
    historical_expected.update({v["receipt"]: v["receipt_blob"]
                               for v in manifest["historical_scope_receipts"].values()})
    historical = set(map(Path, historical_expected))
    for folder in ["published-integration-2026-12-05", "stabilized-normal-2026-12-05"]:
        historical.update(p.relative_to(ROOT)
                          for p in (ROOT / BASE / "verification" / folder).rglob("*") if p.is_file())
    historical = sorted(historical)
    historical_hashes = hashes(historical)
    if any(historical_hashes[p]["git_blob_sha1"] != h for p, h in historical_expected.items()):
        raise RuntimeError("An original receipt, manifest or I1 runner changed")
    old_manifest = json.loads((ROOT / manifest["historical_i1_manifest"]["path"]).read_text())
    for old, new in zip(old_manifest["declarations"], manifest["declarations"][:91]):
        if any(new.get(k) != v for k, v in old.items()):
            raise RuntimeError("An I1 declaration's original metadata changed")
    if len(old_manifest["declarations"]) != 91:
        raise RuntimeError("The historical I1 scope changed")
    for path, expected in EXTERNAL.items():
        if blob((ROOT / path).read_bytes()) != expected:
            raise RuntimeError("A pinned Mathlib entry source changed")

    legacy = re.findall(r"^#print axioms (\S+)\s*$",
                        without_comments(candidate.decode()), re.M)
    if len(legacy) != 6:
        raise RuntimeError("The producer's six historical queries changed")
    legacy = [n if n.startswith(PREFIX) else PREFIX + n for n in legacy]
    return manifest, names, paths, historical, [producer, observer], legacy, actual_gates


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=False)
    manifest, names, paths, historical, sources, legacy, graph = prepare()
    implementation = [BASE / "verify_normal_inclusion_export.py", BASE / "verify_restriction.py",
                      MANIFEST, PLAN]
    commands = [
        ("published-observers-build.log", ["lake", "build", *manifest["gates"][0]["roots"]]),
    ]
    for source in sources:
        commands.append((source.stem + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o",
            ".lake/build/lib/lean/" + str(source.with_suffix(".olean")), str(source)]))
    commands.append(("lake-build.log", ["lake", "build", *manifest["gates"][3]["roots"]]))
    receipt = {
        "queued_at": now(), "claim": 7447543429,
        "registration_main": "789b3743256e1ef3e0a6d149e00bbe61b5d912f5",
        "scope": "Export the existing literal normal inclusion with only its private prefix deleted; "
                 "observe all 96 public names and a real same-immersion section-zero consumer.",
        "commands": [], "input_hashes": hashes(paths),
        "verification_implementation_hashes": hashes(implementation),
        "historical_evidence_hashes": hashes(historical),
        "pinned_external_entry_hashes": hashes(EXTERNAL),
        "actual_project_graph": graph, "direct_external_entries": manifest["external_module_roots"],
        "expected_axiom_names": names, "expected_complete_types": names,
        "legacy_source_axiom_names": legacy,
        "anonymous_consumers": 1, "new_named_mathematical_proofs": 0,
        "public_visibility_promotions": 1, "public_names_after_publication": 96,
        "full_theorem_one": "open", "candidate_source_snapshots": [],
        "historical_I1_scope": 91, "historical_T8_scope": 8,
    }
    for source in sources:
        data = (ROOT / source).read_bytes()
        if blob(data) != receipt["input_hashes"][str(source)]["git_blob_sha1"]:
            raise RuntimeError("A candidate changed before snapshot")
        snapshot = source.name + ".txt"
        (out / snapshot).write_bytes(data)
        receipt["candidate_source_snapshots"].append({
            "source": str(source), "snapshot": snapshot, "git_blob_sha1": blob(data)})
    (out / "runner.py.txt").write_bytes((ROOT / implementation[0]).read_bytes())

    def unchanged():
        return (receipt["input_hashes"] == hashes(paths)
                and receipt["verification_implementation_hashes"] == hashes(implementation)
                and receipt["historical_evidence_hashes"] == hashes(historical)
                and receipt["pinned_external_entry_hashes"] == hashes(EXTERNAL))

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        receipt["inputs_unchanged"] = unchanged()
        save()
        if not receipt["inputs_unchanged"]:
            receipt.update(result="input-changed-before-commands", finished_at=now())
            save()
            return 1
        for filename, command in commands:
            if not unchanged():
                receipt.update(result="input-changed-before-command", finished_at=now(),
                               inputs_unchanged=False)
                save()
                return 1
            record = {"command": command, "started_at": now(), "log": filename}
            with (out / filename).open("w") as log:
                log.write("COMMAND: " + repr(command) + "\n")
                log.flush()
                result = subprocess.run(command, cwd=ROOT,
                    env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=log, stderr=subprocess.STDOUT)
            record.update(exit_code=result.returncode, finished_at=now())
            receipt["commands"].append(record)
            receipt["inputs_unchanged"] = unchanged()
            save()
            print(f"{filename}: exit {result.returncode}", flush=True)
            if result.returncode != 0 or not receipt["inputs_unchanged"]:
                receipt.update(result="failed", finished_at=now())
                save()
                return result.returncode or 1

    def reports(filename):
        output = (out / filename).read_text()
        found = re.findall(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
            output)
        return output, [(name, [p.strip() for p in body.split(",") if p.strip()])
                        for name, body, _ in found]

    output, observed = reports(sources[1].stem + "-strict.log")
    _, observed_legacy = reports(sources[0].stem + "-strict.log")
    native_types = re.findall(r"^@?(CriticalEmbedding\.NewBatch10\.[\w.]+)(?=\s|:)", output, re.M)
    unexpected = {name: deps for name, deps in observed + observed_legacy
                  if set(deps) - ALLOWED_AXIOMS}
    complete = ([name for name, _ in observed] == names
                and [name for name, _ in observed_legacy] == legacy
                and native_types == names and not unexpected and unchanged())
    receipt.update(axiom_checks=dict(observed), legacy_source_axiom_checks=dict(observed_legacy),
                   actual_complete_type_headers=native_types, nonstandard_axioms=unexpected,
                   inputs_unchanged=unchanged(), result="verified" if complete else "audit-failed",
                   finished_at=now())
    save()
    print(f"Joint native axiom/type observations: {len(observed)}/96; {receipt['result']}",
          flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())

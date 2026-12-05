#!/usr/bin/env python3
"""Verify the registered joint environment of the 91 published B10 names."""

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

PREFIX = "CriticalEmbedding.NewBatch10."
OWN = Path("CriticalEmbedding/NewBatch10")
MANIFEST = OWN / "published-integration-manifest.json"
MANIFEST_BLOB = "37d9a3af655edab379e5776a7d19835ef2e9bdd9"
SOURCES = [OWN / "PublishedAll.lean", OWN / "PublishedChecks.lean"]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def now():
    return datetime.now(timezone.utc).isoformat()


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=False)
    if hashes([MANIFEST])[str(MANIFEST)]["git_blob_sha1"] != MANIFEST_BLOB:
        raise RuntimeError("The registered declaration manifest changed.")
    manifest = json.loads((ROOT / MANIFEST).read_text())
    specs = manifest["proposed_sources"]
    expected = specs["published_checks"]["axiom_queries"]
    type_names = specs["published_checks"]["complete_type_queries"]
    names = [entry["name"] for entry in manifest["declarations"]]
    if len(expected) != 91 or len(set(expected)) != 91 or expected != type_names or names != expected:
        raise RuntimeError("The exact 91-name inventory changed.")

    all_text = without_comments((ROOT / SOURCES[0]).read_text())
    all_lines = [line.strip() for line in all_text.splitlines() if line.strip()]
    imports = ["import " + name for name in specs["published_all"]["direct_imports"]]
    if all_lines != imports or len(imports) != 7:
        raise RuntimeError("PublishedAll contains more than its registered seven imports.")
    check_text = without_comments((ROOT / SOURCES[1]).read_text())
    queries = re.findall(r"^#print axioms (\S+)\s*$", check_text, re.M)
    types = re.findall(r"^#check @(\S+)\s*$", check_text, re.M)
    if queries != expected or types != type_names:
        raise RuntimeError("The exact native/type query order changed.")
    allowed_lines = {"import " + PREFIX + "PublishedAll"}
    allowed_lines.update("#print axioms " + name for name in expected)
    allowed_lines.update("#check @" + name for name in expected)
    lines = [line.strip() for line in check_text.splitlines() if line.strip()]
    if len(lines) != 183 or any(line not in allowed_lines for line in lines):
        raise RuntimeError("The observer contains an unregistered command.")

    fixed = {entry["path"]: entry["git_blob"] for entry in manifest["project_import_closure"]}
    fixed.update({path: data["git_blob"] for path, data in manifest["root_control_files"].items()})
    if len(fixed) != 63:
        raise RuntimeError("The existing source/control closure changed.")
    fixed_hashes = hashes(map(Path, fixed))
    if any(fixed_hashes[path]["git_blob_sha1"] != blob for path, blob in fixed.items()):
        raise RuntimeError("A published input differs from its registered source.")
    paths = sorted(set(map(Path, fixed)) | set(SOURCES))
    if len(paths) != 65:
        raise RuntimeError("The 65-input closure changed.")
    verification_paths = [OWN / "verify_published_integration.py", OWN / "verify_restriction.py", MANIFEST]
    receipt = {
        "queued_at": now(), "claim": 7445791165,
        "scope": "Joint import and native observation of the existing 91 published B10 names; zero new declarations.",
        "commands": [], "input_hashes": hashes(paths),
        "verification_implementation_hashes": hashes(verification_paths),
        "expected_axiom_names": expected, "expected_complete_types": type_names,
        "source_snapshot_commit": manifest["snapshot_commit"],
        "registration_main": "6045657af4aab039070d9a3a529b09b1295f27f3",
        "new_mathematical_declarations": 0,
        "legacy_anonymous_examples_reexecuted": False,
        "full_theorem_one": "open", "candidate_source_snapshots": [],
    }
    for source in SOURCES:
        data = (ROOT / source).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != receipt["input_hashes"][str(source)]["git_blob_sha1"]:
            raise RuntimeError("Candidate changed before its snapshot.")
        snapshot = source.name + ".txt"
        (out / snapshot).write_bytes(data)
        receipt["candidate_source_snapshots"].append({"source": str(source), "snapshot": snapshot,
            "git_blob_sha1": blob})

    def unchanged():
        return (receipt["input_hashes"] == hashes(paths)
            and receipt["verification_implementation_hashes"] == hashes(verification_paths))

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    commands = [("joint-import-build.log", ["lake", "build", PREFIX + "PublishedAll", "CriticalEmbedding"])]
    for source in SOURCES:
        commands.append((source.stem + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o", ".lake/build/lib/lean/" + str(source.with_suffix(".olean")),
            str(source)]))
    commands.append(("lake-build.log", ["lake", "build", PREFIX + "PublishedChecks", "CriticalEmbedding"]))
    save()
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        receipt["inputs_unchanged"] = unchanged()
        if not receipt["inputs_unchanged"]:
            receipt.update(result="inputs-changed-before-build", finished_at=now())
            save()
            return 1
        save()
        for filename, command in commands:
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

    output = (out / "PublishedChecks-strict.log").read_text()
    pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    pairs.extend((name, "") for name in re.findall(r"'([^']+)' does not depend on any axioms", output))
    axioms = {name: [part.strip() for part in body.split(",") if part.strip()] for name, body in pairs}
    unexpected = {name: deps for name, deps in axioms.items() if set(deps) != STANDARD_AXIOMS}
    complete = (len(pairs) == 91 and [name for name, _ in pairs] == expected
        and not unexpected and receipt["inputs_unchanged"])
    receipt.update(axiom_checks=axioms, nonstandard_or_changed_axioms=unexpected,
        complete_type_queries_in_successful_source=len(types),
        result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Joint axiom queries: {len(pairs)}/91; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())

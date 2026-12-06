#!/usr/bin/env python3
"""Verify the registered exact range of an operator-family evaluation derivative."""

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
NAMES = ["range_fderiv_clm_apply_eq_comap"]
SOURCES = ["OperatorEvaluationRange", "OperatorEvaluationRangeChecks"]
BASE = Path("CriticalEmbedding/NewBatch10")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLAN_PREFIX_BYTES = 13267
PLAN_PREFIX_BLOB = "9bdc3bc36fc62f65b464faec58915ee16920e359"
EXTERNAL = {
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/BilinearContraction.lean'): '63c1a3b8d8248f76dfa12b063419cf3553ecf944',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/QuotientContraction.lean'): '8c69f49912ae9e200d2a1781f6cd18cb74327ed5',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SupportedLocusLocalEquations.lean'): '7aca9a80b7414011b35be504d2779d51920e7469',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricBilinearDescend.lean'): '5751d7eba2065f3de595f2baf411cf2e377cb6c0',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricBilinearDescendEvaluation.lean'): '5ff52d223fee57bc25fa39e8e4c988c37b535468',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricBilinearDescendUnique.lean'): '67974707230a64d57d6a13178038fae4a0b239b1',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricBilinearRelations.lean'): '251d13af5a75789efcd1b60760e27f7af77a43ba',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquare.lean'): '2c27411d4e86a027f067633ade6d77fca3141117',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareLinearMap.lean'): 'd379f283d1193030b99aee823248ea74e4c1033b',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareLinearMapEquality.lean'): 'e2c43dc22eab579493a48c275c63a0590c250ad7',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMap.lean'): '51143cfccd3b8af147f22031356161d3c24c9b6d',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapComposition.lean'): '44c83480c0cf0fbd64b904f9753137f2a40c4983',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapIdentity.lean'): '836264bd8c493309f5731fcee9dacc415e257795',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapInverse.lean'): 'cc7b1509e88e084ec5b93ed47c844caf126c2eba',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapL.lean'): 'b9a98378d5abf3422d227201c983f1f3a20fd698',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapLEval.lean'): '60bd1d6e1c5601da889f052b1a237f336c1b19b7',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapProduct.lean'): '3631e755e2146797f77770f3de5947ffb18ae32e',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareMapRelations.lean'): '3d7f0cfe1a8c74fab0d539b54f1ea9b1bddcc7cd',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareNorms.lean'): 'c203ceac1df0bb4d57468bd8f916d686c0bcdb83',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/SymmetricSquareSelfAdjoint.lean'): '574a8bb17026cdc41d86845db9ffc70eaf223bbe',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/TensorContraction.lean'): '3a844ea2926edda7c469b5ee85c5a92ccd7648d8',
    Path('.lake/packages/globalEmbedding/src/Foundations/GlobalEmbedding/Paper/TensorContractionRelations.lean'): '2694488b83478a2f5a1e45a2d72722ba215cb191',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Round2/GaugeOrbit.lean'): 'da29a3b397296dd5479db016ce11e96877c310a2',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Round2/GaugeProduct.lean'): '567216f4e30beb6db13329e18d0c7a59ab14e106',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Upgrade/RankQSchur.lean'): 'e391ae109b2133f9e20354cb6991393d1b5a10a9',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Upgrade/RankQSchurDifferential.lean'): '7279736f1729b4392afb2bb94b540fcb339db6d4',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Upgrade/RankQSchurRank.lean'): '6cee563f4d399342aa682e4e505f1b51308f3f4e',
    Path('.lake/packages/globalEmbedding/src/Upgrade/Upgrade/SupportedCoordinateTransport.lean'): 'd9b0b0ff916cb5d1e144db7294d73f9db4b6dc7c',
    Path('.lake/packages/mathlib/Mathlib/Algebra/Module/Submodule/Range.lean'): '68da160ea35f390e4fed6b75165cc7cb048f752a',
    Path('.lake/packages/mathlib/Mathlib/Analysis/CStarAlgebra/Basic.lean'): 'a29e35fa418ed407be30a3acbf5e7a0b6b98db7d',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Defs.lean'): 'c589e5644a4a5d3317e398c306ec04bea45041fd',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Operations.lean'): 'c36d516222b580b03d899cddcf972f6447575dc9',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean'): '6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/Defs.lean'): 'c479bbd434b4a8c90b5a3ed4e7a451839a748625',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/Prod.lean'): 'ca6c9ca11a73874b92fc7b30708b6af1fafb3c61',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Adjoint.lean'): '2995bf49eda5fd6260b55c717ab3b384f665d0e8',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/PiL2.lean'): 'faca794e57c6dbf186f94af4036b58d449d0d0d9',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean'): '7c3af8f7d146c991417bc871e7a2abb2c4d27f59',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean'): '025ff21969c375412cc29df4d4912ba754186195',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Quotient.lean'): 'e16c6446ec4b6ba93f9e1c771e9482460fe4f8ab',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean'): 'c395ae01086c6082615ff210dc321f0bfa40cc86',
    Path('.lake/packages/mathlib/Mathlib/Basic/Real/Basic.lean'): '0ecdc2aca32e50f6f09fb0566e8346fd951a5319',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/BilinearMap.lean'): 'ceac872c95024e0aa04ab7ca343e74c1631be9ea',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/Dimension/Finrank.lean'): 'fd96f2b223c7551d3618da2068b027bd7bc63520',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean'): 'df7fee03d9459669352f630d7631741e9f96314c',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/Quotient/Basic.lean'): '2b78c631dcb6f1fd373a5c9d09eff590cf1d8cdc',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/Span/Basic.lean'): '41164b1b77c2207f7d074a7cb3894c142869adb7',
    Path('.lake/packages/mathlib/Mathlib/LinearAlgebra/TensorProduct/Basic.lean'): 'c19497ef6d3e80560630e58a4e6788da55a51ec0',
    Path('.lake/packages/mathlib/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Quotient.lean'): '418cf7dacdef417ae7a6e701c7c5d39b4c9ba2cf',
    Path('.lake/packages/mathlib/Mathlib/Topology/Algebra/Module/FiniteDimension.lean'): '14ed5b52791ce6824bdd67e73021ccabdb947644',
}
ENTRY_MODULES = ['Round2.GaugeProduct', 'Mathlib.Analysis.Calculus.FDeriv.CompCLM', 'Mathlib.Analysis.Calculus.FDeriv.Prod', 'Mathlib.Algebra.Module.Submodule.Range', 'Mathlib.LinearAlgebra.Span.Basic']
EXISTING_PROJECT = {'CriticalEmbedding.lean': 'd7b2493ce2fe760d1fb1ff320162a4323aa50853', 'CriticalEmbedding/Foundations/Target.lean': 'ed0881b479ad7be23df395174b1b3fe962363e71', 'lakefile.lean': '2828c4903efb104bdf07630ebc7ebe733de92d07', 'lake-manifest.json': 'a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0', 'lean-toolchain': 'a6aff065db2882c535684f8c5bcd4f16e9a23915'}


def now():
    return datetime.now(timezone.utc).isoformat()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def inputs():
    pending, paths = [PREFIX + SOURCES[-1], "CriticalEmbedding"], set()
    while pending:
        name = pending.pop()
        path = Path(name.replace(".", "/") + ".lean")
        if path in paths:
            continue
        paths.add(path)
        for line in without_comments((ROOT / path).read_text()).splitlines():
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            found = re.fullmatch(r"(?:(?:public|private)\s+)?import\s+(.+)", line)
            if not found:
                break
            pending.extend(n for n in found.group(1).split()
                           if n == "CriticalEmbedding" or n.startswith("CriticalEmbedding."))
    paths.update(map(Path, ["lakefile.lean", "lake-manifest.json", "lean-toolchain"]))
    return sorted(paths)


def validate_candidate_sources(plan):
    fence = chr(96) * 3
    blocks = re.findall(fence + r"lean\n(.*?)\n" + fence,
                        plan[:PLAN_PREFIX_BYTES].decode(), re.S)
    if len(blocks) != 2:
        raise RuntimeError("The two registered Lean headers changed")
    for index, name in enumerate(SOURCES):
        code = without_comments((ROOT / BASE / (name + ".lean")).read_text())
        head = blocks[index].strip()
        if code.count(head + " := by") != 1:
            raise RuntimeError("A complete registered candidate header changed")
        imports = re.findall(r"^(?:(?:public|private)\s+)?import .+$", code, re.M)
        expected_imports = (["import " + n for n in ENTRY_MODULES]
                            if index == 0 else ["import " + PREFIX + SOURCES[0]])
        if imports != expected_imports:
            raise RuntimeError("A candidate's registered import list changed")
        declarations = re.findall(r"^(?:(?:private|protected|noncomputable)\s+)*"
            r"(?:def|abbrev|theorem|lemma|instance|axiom|opaque|constant|structure|class|inductive)\s+(\S+)",
            code, re.M)
        if declarations != ([NAMES[0]] if index == 0 else []):
            raise RuntimeError("The candidate named-declaration inventory changed")
        if len(re.findall(r"^example\b", code, re.M)) != index:
            raise RuntimeError("The single anonymous consumer inventory changed")
        options = re.findall(r"^set_option .+$", code, re.M)
        if options != ([] if index == 0 else ["set_option pp.deepTerms true"]):
            raise RuntimeError("An unregistered option was added")


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise RuntimeError("Use a fresh directory; previous attempts must not be overwritten")
    plan = (ROOT / BASE / "OperatorEvaluationRangePlan.md").read_bytes()
    if blob(plan[:PLAN_PREFIX_BYTES]) != PLAN_PREFIX_BLOB:
        raise RuntimeError("Registered plan prefix changed")
    for path, expected_blob in EXTERNAL.items():
        if blob((ROOT / path).read_bytes()) != expected_blob:
            raise RuntimeError("Pinned dependency source changed: " + str(path))
    paths = inputs()
    if len(paths) != 7:
        raise RuntimeError("Review the changed project import closure before verification")
    fixed = hashes(map(Path, EXISTING_PROJECT))
    if any(fixed[p]["git_blob_sha1"] != h for p, h in EXISTING_PROJECT.items()):
        raise RuntimeError("An existing project source/control differs from registration")
    validate_candidate_sources(plan)
    expected = [PREFIX + name for name in NAMES]
    for name in SOURCES:
        code = without_comments((ROOT / BASE / (name + ".lean")).read_text())
        holes = re.findall(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide)\b", code)
        if holes:
            raise RuntimeError("Forbidden candidate proof token: " + repr(holes))
    checks = without_comments((ROOT / BASE / (SOURCES[-1] + ".lean")).read_text())
    if re.findall(r"^#print axioms (\S+)\s*$", checks, re.M) != expected:
        raise RuntimeError("Observer axiom queries changed")
    if re.findall(r"^#check @(\S+)\s*$", checks, re.M) != expected:
        raise RuntimeError("Observer complete-type queries changed")
    implementation = [BASE / "verify_operator_evaluation_range.py",
                      BASE / "verify_restriction.py", BASE / "OperatorEvaluationRangePlan.md"]
    commands = [("published-dependencies.log", ["lake", "build",
                 *ENTRY_MODULES])]
    for name in SOURCES:
        path = str(BASE / (name + ".lean"))
        commands.append((name + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o",
            ".lake/build/lib/lean/" + path.removesuffix(".lean") + ".olean", path]))
    commands.append(("lake-build.log", ["lake", "build", PREFIX + SOURCES[-1], "CriticalEmbedding"]))
    receipt = {
        "queued_at": now(), "claim": 7448254876,
        "registration_main": "d52b9da6b0cb18e1cc7b33037e49c04adf385997",
        "scope": "Two differentiable real operator families with a local annihilation identity and pointwise kernel coverage identify the full range of the actual two-slot evaluation derivative as a constraint pullback; one anonymous actual-derivative surjectivity equivalence, no geometric or Sard assembly.",
        "commands": [], "input_hashes": hashes(paths),
        "verification_implementation_hashes": hashes(implementation),
        "pinned_external_entries": hashes(EXTERNAL),
        "expected_axiom_names": expected, "expected_complete_types": expected,
        "anonymous_consumers": 1, "candidate_source_snapshots": [],
        "full_theorem_one": "open",
    }
    for name in SOURCES:
        path = str(BASE / (name + ".lean"))
        data = (ROOT / path).read_bytes()
        if blob(data) != receipt["input_hashes"][path]["git_blob_sha1"]:
            raise RuntimeError("Candidate changed during snapshot")
        snapshot = name + ".lean.txt"
        (out / snapshot).write_bytes(data)
        receipt["candidate_source_snapshots"].append({
            "source": path, "snapshot": snapshot, "git_blob_sha1": blob(data)})
    (out / "runner.py.txt").write_bytes((ROOT / implementation[0]).read_bytes())

    def unchanged():
        return (receipt["input_hashes"] == hashes(paths)
                and receipt["verification_implementation_hashes"] == hashes(implementation)
                and receipt["pinned_external_entries"] == hashes(EXTERNAL))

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

    output = (out / (SOURCES[-1] + "-strict.log")).read_text()
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", output)
    axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
              for name, body, _ in reports}
    unexpected = {name: deps for name, deps in axioms.items() if set(deps) - ALLOWED_AXIOMS}
    native_types = re.findall(r"^@?(CriticalEmbedding\.NewBatch10\.[\w.]+)(?=\s|:)", output, re.M)
    source_output = (out / (SOURCES[0] + "-strict.log")).read_text()
    source_reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", source_output)
    source_axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
                     for name, body, _ in source_reports}
    unexpected_source = {name: deps for name, deps in source_axioms.items()
                         if set(deps) - ALLOWED_AXIOMS}
    complete = ([name for name, _, _ in reports] == expected and native_types == expected
                and [name for name, _, _ in source_reports] == expected
                and not unexpected and not unexpected_source and receipt["inputs_unchanged"])
    receipt.update(producer_axiom_checks=source_axioms,
                   producer_nonstandard_axioms=unexpected_source)
    receipt.update(axiom_checks=axioms, nonstandard_axioms=unexpected,
                   actual_complete_type_headers=native_types,
                   result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Native axiom and type queries: {len(reports)}/{len(NAMES)}; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())

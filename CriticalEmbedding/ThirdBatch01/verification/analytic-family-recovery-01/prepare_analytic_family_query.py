"""Prepare the R6.F private type/axiom query from the accepted family consumer."""

import argparse
import hashlib
import json
from pathlib import Path
import tempfile


MODULE = Path("CriticalEmbedding/ThirdBatch01")
CHECK = MODULE / "AnalyticPivotFamilyChecks.lean"
PLAN = MODULE / "AnalyticPivotFamilyCheckPlan.md"
QUERY = MODULE / "verification/AnalyticPivotFamilySignatureQuery.lean"
OLD = b"example {P M N : Type*}"
NEW = b"private theorem analyticPivotFamilyAudit {P M N : Type*}"
BINDERS = b"{P M N : Type*}"
HEAD_SHA256 = "e44d52a531e5d2d9ffa008d41429e831b8986695dc57290368f6bb5de777172a"
TRAILER = b"""

set_option pp.universes true
set_option pp.explicit false
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @analyticPivotFamilyAudit

set_option pp.universes false in
#print axioms analyticPivotFamilyAudit
"""


def metadata(data):
    prefix = f"blob {len(data)}\0".encode("ascii")
    return {
        "bytes": len(data),
        "git_blob": hashlib.sha1(prefix + data).hexdigest(),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def save(path, data):
    if path.exists() and path.read_bytes() == data:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp_path = Path(tmp.name)
        try:
            tmp.write(data)
            tmp.close()
            tmp_path.replace(path)
        finally:
            tmp_path.unlink(missing_ok=True)


def main():
    intake = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=intake.parent / "repo")
    parser.add_argument("--receipt", type=Path, default=intake / "analytic-pivot-family-query-identity.json")
    parser.add_argument("--accepted-source-sha256", required=True, help="Source digest from the targeted build")
    args = parser.parse_args()

    plan = (args.repo / PLAN).read_bytes()
    _, fence, rest = plan.partition(b"```lean\n")
    head, closing, _ = rest.partition(b"```\n")
    if not fence or not closing or len(head) != 1863 or metadata(head)["sha256"] != HEAD_SHA256:
        raise ValueError("The published plan does not contain the frozen R6.F header")

    source = (args.repo / CHECK).read_bytes()
    source_meta = metadata(source)
    if args.accepted_source_sha256 != source_meta["sha256"]:
        raise ValueError("The canonical source differs from the supplied build input digest")
    if not source.startswith(head):
        raise ValueError("The canonical source must begin with all 1863 bytes of the frozen header")
    if source.count(OLD) != 1 or source.count(NEW) or head.count(OLD) != 1:
        raise ValueError("Expected exactly one anonymous R6.F declaration")
    start = source.index(OLD)
    declaration = head[head.index(OLD):]
    if not source.startswith(declaration, start):
        raise ValueError("The canonical declaration differs from the frozen example header")
    body_start = start + len(declaration)
    source_body = source[body_start:]
    if not source_body.lstrip().startswith(b":="):
        raise ValueError("The family declaration has no implementation after its frozen header")

    renamed = source[:start] + NEW + source[start + len(OLD):]
    query = renamed + TRAILER
    delta = len(NEW) - len(OLD)
    source_type = source[start + len(OLD) - len(BINDERS):body_start]
    query_type = renamed[start + len(NEW) - len(BINDERS):body_start + delta]
    query_body = renamed[body_start + delta:]
    if source_type != query_type or source_body != query_body:
        raise ValueError("Type or implementation bytes differ")
    if query.removesuffix(TRAILER).replace(NEW, OLD, 1) != source:
        raise ValueError("Reversing the declaration rename and query trailer did not recover the source")

    record = {
        "phase_one_commit": "7f9a8e57a588793efb260807a2a099aed038a02c",
        "plan_header": metadata(head),
        "canonical": {"path": str(CHECK), **source_meta},
        "private_query": {"path": str(QUERY), **metadata(query)},
        "build_input_sha256_supplied": args.accepted_source_sha256,
        "binders_and_conclusion": {"canonical": metadata(source_type), "query": metadata(query_type)},
        "body_from_header_end_through_source_eof": {
            "canonical_offset": body_start,
            "query_offset": body_start + delta,
            "canonical": metadata(source_body),
            "query": metadata(query_body),
        },
        "declaration_rename_offset": start,
        "query_trailer": metadata(TRAILER),
        "full_source_recovered_byte_for_byte": True,
        "planned_query_command": ["lake", "env", "lean", "-j1", str(QUERY)],
        "scope": "Source identity only. Native results belong to the two command receipts.",
    }
    query_path = args.repo / QUERY
    if args.receipt.resolve() in {query_path.resolve(), (args.repo / CHECK).resolve(), (args.repo / PLAN).resolve()}:
        raise ValueError("The identity receipt must have a separate path")
    save(query_path, query)
    save(args.receipt, (json.dumps(record, ensure_ascii=False, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()

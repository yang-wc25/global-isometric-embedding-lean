from pathlib import Path
import hashlib
import json
import re

BASE = Path("/workspace/scratch/c07-recovery-20261207")
SRC = BASE / "strong-donor-hessian-proof-01"
OUT = BASE / "root-dh1-source-review-01"

def digest(data):
    return {"bytes": len(data),
            "git": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest()}

manifest = json.loads((SRC / "manifest.json").read_bytes())
second = json.loads((SRC / "query02-reverse.json").read_bytes())
head = (BASE / "strong-donor-hessian-candidate-01/Interface.lean.head.txt").read_bytes()
source = (SRC / "StrongDonorHessianChecks.lean.source.txt").read_bytes()
query1 = (SRC / "StrongDonorHessianQuery.lean.source.txt").read_bytes()
query2 = (SRC / "StrongDonorHessianQuery02.lean.source.txt").read_bytes()
tail1 = (SRC / "FullTypeAndAxioms.lean.query.txt").read_bytes()
tail2 = (SRC / "FullTypeAndAxioms02.lean.query.txt").read_bytes()
for key, data in [("head",head),("body",source[len(head):]),("anonymous",source),
                  ("privateQuery",query1),("queryTrailer",tail1)]:
    assert digest(data) == manifest["refs"][key], key
for key, data in [("anonymous",source),("query01",query1),("query02",query2),
                  ("trailer01",tail1),("trailer02",tail2)]:
    assert digest(data) == second[key], key
assert len(head) == 1253 and source.startswith(head)
assert source[len(head):].startswith(b"  := by\n")
assert source.count(b"\nexample ") == 1
assert source.count(b"\nimport ") == 1 and source.startswith(b"import ")
assert source.count(b"namespace ") == 0
assert not re.search(rb"\b(?:sorry|admit|axiom|unsafe|sorryAx|native_decide|ofReduceBool)\b", source)
prefix = manifest["reverse"]["removeFirst"].encode()
old, new = [item.encode() for item in manifest["reverse"]["replaceExactlyOnce"]]
assert old == b"private theorem audit_strong_donor_hessian_reference_jets"
assert new == b"example"
for query, tail in [(query1,tail1),(query2,tail2)]:
    assert query.startswith(prefix) and query.endswith(tail)
    inner = query[len(prefix):-len(tail)]
    assert inner.count(old) == 1
    inverse = inner.replace(old,new,1)
    assert inverse == source
    assert prefix + source.replace(new,old,1) + tail == query
added = b"set_option pp.all false in\nset_option pp.universes false in\n"
assert digest(added) == second["addedLineBytes"]
assert query2.count(added) == tail2.count(added) == 1
assert query2.replace(added,b"",1) == query1
assert tail2.replace(added,b"",1) == tail1
assert all(manifest[key] is None for key in
           ("actualKernelName","actualFullType","actualAxioms"))
assert all(second[key] is None for key in
           ("observedActualKernelName","observedActualFullType","observedActualAxioms"))
assert manifest["nativeInvocations"] == second["nativeInvocations"] == 0
files = {}
for path in sorted(SRC.iterdir()):
    assert path.is_file() and not path.is_symlink()
    files[path.name] = digest(path.read_bytes())
result = {
    "decision":"EXACT_FROZEN_HEAD_AND_BIDIRECTIONAL_SAME_BODY_QUERIES",
    "phase1_commit":manifest["phase1"],
    "frozen_head":digest(head),
    "proof_body":digest(source[len(head):]),
    "anonymous":digest(source),
    "original_query":digest(query1),
    "selected_query":digest(query2),
    "only_added_query_bytes":digest(added),
    "all_seven_original_files":files,
    "anonymous_source_declarations":1,
    "new_source_imports":0,
    "extra_mathematical_hypotheses":0,
    "forbidden_proof_tokens_found":[],
    "actual_Lean_build":None,
    "actual_strict_elaboration":None,
    "actual_full_type":None,
    "actual_axioms":None,
    "actual_private_kernel_name":None,
    "new_canonical_Lean":0,
    "new_accepted_public_names":0,
    "scope":"Bytewise source and query inspection, not Lean parsing, elaboration, a native run, type comparison or kernel acceptance."
}
data = (json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
with (OUT/"root-result.json").open("xb") as stream:
    stream.write(data)
assert (OUT/"root-result.json").read_bytes() == data
print(json.dumps(result,ensure_ascii=False))


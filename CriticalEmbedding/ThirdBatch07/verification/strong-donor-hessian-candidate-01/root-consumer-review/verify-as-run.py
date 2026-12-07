from pathlib import Path
import hashlib,json,stat
B=Path("/workspace/scratch/c07-recovery-20261207")
D=B/"independent-strong-donor-hessian-full-consumer-01"
OUT=B/"root-dh1-consumer-review-01"
def h(b):return {"bytes":len(b),"git":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
g=json.loads((D/"generation.json").read_bytes())
head=(B/"strong-donor-hessian-candidate-01/Interface.lean.head.txt").read_bytes()
source=(D/"StrongDonorHessianIndependentChecks.lean.source.txt").read_bytes()
assert h(head)==g["frozen_head"] and h(source)==g["independent_consumer"]
context=head[head.index(b"noncomputable section"):]
assert h(context)==g["frozen_context_after_original_two_imports"]
math=head[head.index(b"example "):]
assert h(math)==g["anonymous_binders_and_goal_including_example_and_final_LF"]
prefix=b"import CriticalEmbedding.ThirdBatch07.AuditEvidence.StrongDonorHessian\n\n"
assert source.startswith(prefix+context)
body=source[len(prefix+context):]
assert h(body)==g["computed_application_body"]
assert source.count(b"import ")==1 and source.count(b"\nexample ")==1
assert body.startswith(b"  := by_elab\n")
args=g["declaration_dimensions"]+g["declaration_explicit_arguments"]
assert len(args)==25
namebody=body.decode().split("#[",1)[1].split("].mapM",1)[0]
actual=[token.strip().removeprefix("`") for token in namebody.replace("\n","").split(",")]
assert actual==args
assert "Lean.mkPrivateNameCore" in body.decode()
assert "`CriticalEmbedding.ThirdBatch07.AuditEvidence.StrongDonorHessian" in body.decode()
assert "`audit_strong_donor_hessian_reference_jets" in body.decode()
assert "return Lean.mkAppN witness arguments" in body.decode()
assert all(token not in body.decode() for token in ["addDecl","skipKernelTC","sorry","admit","axiom","unsafe","evalConst"])
core=set((B/"dh1-input-closure-audit-01/all-platform-modules-with-Init.txt").read_text().splitlines())
stage=Path("/workspace/shared/critical-lean-staging-20261207-1adacf27")
mb=(stage/"MEMBERS.jsonl").read_bytes()
assert h(mb)["git"]=="a87a31e29edde2ead96f7b12bae32893f80f1e52"
members={r["archive_path"]:r for r in (json.loads(x) for x in mb.splitlines())}
sources={}
for rel,expected in g["staged_lean_sources_read"].items():
 module=rel.removesuffix(".lean").replace("/",".")
 assert module in core,module
 key="lean-4.35.0-linux/src/lean/"+rel
 p=stage/key;r=members[key];s=p.lstat();raw=p.read_bytes()
 assert stat.S_ISREG(s.st_mode)
 assert (s.st_dev,s.st_ino,s.st_mode&0o777)==(r["destination_dev"],r["destination_inode"],r["destination_mode"])
 assert h(raw)=={k:expected[k] for k in ["bytes","git","sha256"]}=={k:r[k] for k in ["bytes","git","sha256"]}
 sources[module]=h(raw)
arg=(D/"python-c-argument.exact.txt").read_bytes()
normal=(D/"generate-as-run.py").read_bytes()
assert not arg.endswith(b"\n") and normal==arg+b"\n"
result={"decision":"SOURCE_ONLY_FULL_SIGNATURE_CONSUMER","consumer":h(source),"frozen_complete_mathematical_head":h(math),"original_context_exact":True,"all_25_local_arguments_in_declared_order":args,"single_import":g["staged_import"],"six_core_sources_bound_to_actual_manifest":sources,"private_Name_num_constructor":"mkPrivateNameCore uses Name.mkNum of _private ++ module and zero; all observed runtime-name fields remain null.","no_new_direct_dependency_frontier":True,"exact_c_argument":h(arg),"readable_script_adds_only_one_LF":True,"actual_Lean":None,"actual_private_name":None,"actual_type":None,"actual_axioms":None,"scope":"Full source bytes, headers, actual pinned core source identities and proposed application checked; no elaborator or kernel executed."}
OUT.mkdir(exist_ok=False)
raw=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
with (OUT/"root-result.json").open("xb") as f:f.write(raw)
assert (OUT/"root-result.json").read_bytes()==raw
print(json.dumps(result,ensure_ascii=False))

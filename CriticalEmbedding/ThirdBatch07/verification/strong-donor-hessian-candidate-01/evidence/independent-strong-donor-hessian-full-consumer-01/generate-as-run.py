from pathlib import Path
import hashlib,json,os,re
root=Path('/workspace/scratch/c07-recovery-20261207')
stage=root/'strong-donor-hessian-candidate-01'
proof=root/'strong-donor-hessian-proof-01'
out=root/'independent-strong-donor-hessian-full-consumer-01'
query_review=root/'independent-strong-donor-hessian-query02-review-01'
frozen=(stage/'Interface.lean.head.txt').read_bytes()
original=(proof/'StrongDonorHessianChecks.lean.source.txt').read_bytes()
witness=(proof/'StrongDonorHessianQuery02.lean.source.txt').read_bytes()
def h(b):
 return {'bytes':len(b),'git':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
assert h(frozen)['git']=='e233766bd6c747a3f52f107e2fe40a3af3e6886d' and original.startswith(frozen) and h(original)['git']=='3fa20b1cc2ef261ddaf08eabbfea3360d67991f6' and h(witness)['git']=='8ff6a2e3b5bab187348c4002d71bc794728f813c'
module='CriticalEmbedding.ThirdBatch07.AuditEvidence.StrongDonorHessian'
user='audit_strong_donor_hessian_reference_jets'
expected='_private.'+module+'.0.'+user
sole_import=('import '+module+'\n\n').encode()
old_imports, context=frozen.split(b'\n\n',1)
assert old_imports==b'import CriticalEmbedding.Installation.DonorJets\nimport CriticalEmbedding.Installation.NativeRadialTensorJets'
prefix, typed=context.split(b'example ',1)
typed=b'example '+typed
dims=['n','N','q']
params='J O S hO hSO μ C t A B Q hμ hC b U Lft u₀ hb hU hdU hLft hrow'.split()
body="""  := by_elab
  let witness ← Lean.Meta.mkConstWithFreshMVarLevels <|
    Lean.mkPrivateNameCore
      `CriticalEmbedding.ThirdBatch07.AuditEvidence.StrongDonorHessian
      `audit_strong_donor_hessian_reference_jets
  let arguments ←
    #[`n, `N, `q, `J, `O, `S, `hO, `hSO, `μ, `C, `t, `A, `B, `Q, `hμ, `hC,
      `b, `U, `Lft, `u₀, `hb, `hU, `hdU, `hLft, `hrow].mapM Lean.Meta.getFVarFromUserName
  return Lean.mkAppN witness arguments
""".encode()
result=sole_import+prefix+typed+body
assert re.findall(r'`([^\s,\]]+)',body.decode().split('#[',1)[1].split(']',1)[0])==dims+params
assert original[original.index(b'example '):original.index(b'  := by\n')]==typed
named=b'private theorem '+user.encode()
assert witness[witness.index(named)+len(named):witness.index(b'  := by\n')]==typed[len(b'example'):]
assert result.count(b'\nexample ')==1 and result.count(b'\nimport ')==0
runtime=Path('/workspace/shared/critical-lean-staging-20261207-1adacf27/lean-4.35.0-linux/src/lean')
apis={'Lean/PrivateName.lean': ['def mkPrivateNameCore', 'Name.mkNum (privateHeader ++ mainModule) 0 ++ n'], 'Lean/Meta/Basic.lean':['def mkConstWithFreshMVarLevels','let info ← getConstInfo declName','def getFVarFromUserName'], 'Lean/Expr.lean':['def mkAppN'], 'Lean/Elab/BuiltinNotation.lean':['def elabRunElab'], 'Lean/Parser/Basic.lean':['partial def identFnAux'], 'Lean/Environment.lean':['cannot import non-`module`']}
pins={}
for name,need in apis.items():
 b=(runtime/name).read_bytes()
 ln=b.decode().splitlines()
 pins[name]={**h(b),'lines':[next(i for i,line in enumerate(ln,1) if token in line) for token in need]}
record={'scope':'Independent full-signature application source. Python byte generation and source checks only. No Lean, Lake or lock.','phase_one_commit':'ded887c180fc39af12ba77218568e676ebc7945e','staged_import':module,'expected_private_kernel_name':expected,'kernel_name_observed':None,'full_type_observed':None,'axioms_observed':None,'source_first_hit_observed':None,'native_commands':0,'frozen_head':h(frozen),'frozen_context_after_original_two_imports':h(context),'anonymous_binders_and_goal_including_example_and_final_LF':h(typed),'expected_witness_source':h(witness),'original_anonymous_source':h(original),'independent_consumer':h(result),'computed_application_body':h(body),'declaration_dimensions':dims,'declaration_explicit_arguments':params,'staged_lean_sources_read':pins,'type_checks_required':['Build and strictly check the original anonymous source and bind its observed source and olean first hits.','Build and strictly check query02 under the exact declared module. Bind its actual returned full name, complete type, named axiom set and olean first hit.','Compare the observed private name and binder order with this expected template and source binding. Run this independent full-signature application against that exact query02 olean. Record real raw output and exit.']}
out.mkdir(exist_ok=False)
def save(name,b):
 with (out/name).open('xb') as f:
  f.write(b);f.flush();os.fsync(f.fileno())
 (out/name).chmod(0o444)
 assert (out/name).read_bytes()==b
save('StrongDonorHessianIndependentChecks.lean.source.txt',result)
meta=(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode()
save('generation.json',meta)
print(json.dumps({'source':h(result),'context':h(context),'frozen_binders_goal':h(typed),'body':h(body),'record':h(meta),'application_argument_count':len(dims+params),'output':str(out),'native':0},ensure_ascii=False,indent=2))

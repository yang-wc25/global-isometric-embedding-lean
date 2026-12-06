# T28: actual real derivative of complex polynomial evaluation

## Status and narrow boundary

This is a **registered phase-one interface**, not an accepted theorem. T28 was registered in shared Issue #1 as comment 7461121340 after a fresh main/claim guard through 4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca and 649 comments (last 7461103022). The previous preclaim version and all three original reviews are preserved verbatim. This version changes only this status paragraph; its two exact headers and eight-node graph are unchanged. Root will publish and fully read back this graph/signature packet before any production proof body is written. The earlier assembly notice failed with API-limit 403 at 16:24:30 UTC and was actually reposted and read back as 7461089407; those two events remain distinct.

B10 proposes only `CriticalEmbedding/NewBatch10/MvPolynomialEval.lean`, one anonymous consumer in `MvPolynomialEvalChecks.lean`, this plan and its verification directory. No shared file, external package, target proposition, or another owner's path changes. There is one proposed public theorem, no public definition or analytic wrapper.

Original #8 owns the actual chirped two-row operators, Gaussian evaluation, occupation representation, curl inverse, smooth/Schwartz extension, and their physical estimates. B01's existing Gaussian handoffs already return those obligations to #8. This leaf supplies a general calculus identity for a fixed polynomial. It neither constructs a correction nor claims a uniform operator estimate. ThirdBatch08/10's arithmetic/slicing and ThirdBatch09's graded-history interfaces are separate and retained.

## Exact public statement

Namespace: `CriticalEmbedding.NewBatch10`. Header UTF-8 identity, including the final line feed: 409 bytes; Git `4df6764d43e737f99dbffa6b584fd3632fa552bb`; SHA-256 `62daaa06ea0b17dfc7f7f385c4d1e9816e26668f7b7d05eda92798f552cc9b47`.

```lean
theorem hasFDerivAt_mvPolynomial_eval {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X → ℂ)
    (z' : ι → X →L[ℝ] ℂ) (x : X)
    (hz : ∀ i, HasFDerivAt (z i) (z' i) x) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P)
      (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z' i) x
```

The finite coordinate index can be empty. The source X need not be finite dimensional or complete. Each coordinate is assumed differentiable only at the named x. The complex scalar in each term multiplies the output of an **ℝ-linear** continuous linear map. Neither complex differentiability nor complex linearity of z' is a premise.

P is fixed. If physical parameters also change the polynomial's coefficients, their derivative is a separate product-rule obligation. The statement describes the derivative of the same actual function y ↦ P(z(y)); it is not a formal substitution identity or an assumption of the desired derivative.

## Reuse already available

All Mathlib references are at `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding is at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No dependency pin changes.

| Existing result | Exact existing scope | Use or boundary |
|---|---|---|
| `AnalyticAt.aeval_mvPolynomial`, `AnalyticOnNhd.aeval_mvPolynomial` | Actual multivariate evaluation is analytic when the coordinates are analytic. | Reuse for analytic regularity when applicable. This does not state the displayed pderiv-weighted derivative under mere pointwise real differentiability. |
| `AnalyticOnNhd.eval_continuousLinearMap'` | Actual evaluation on a family of continuous linear maps is analytic. | Already supplies regularity for fixed scaled real coordinates; no new smoothness theorem is proposed. |
| `GlobalEmbedding.Paper.collarCKPolynomial_partial` | For real coefficients and standard finite real coordinates, fderiv evaluated on Pi.single equals eval of pderiv. | Its proof pattern is reused. It does not already cover complex coefficients and arbitrary real-differentiable complex coordinates. We do not claim the first formal-to-actual derivative bridge or reimplement this real coordinate special case. |
| `Polynomial.hasFDerivAt_aeval` | One variable. | Existing ordinary polynomial calculus; not a direct instantiation of the finite multivariable contract. |
| `MvPolynomial.induction_on` | Constants, sums, and multiplication by one variable. | Main algebraic induction; no new polynomial representation or monomial enumeration. |
| `pderiv_C`, `pderiv_X_self`, `pderiv_X_of_ne`, `pderiv_mul` | Formal derivatives in the same MvPolynomial algebra. | Produce the coefficient of each supplied actual coordinate derivative. |
| `HasFDerivAt.add`, `HasFDerivAt.mul`, constant derivative | Actual real Fréchet derivative rules. | Carry the true remainder estimates in the induction. |
| `Complex.conjCLE`, `Complex.ofRealCLM` | Actual real continuous linear maps into ℂ. | Nonholomorphic independent consumer and later physical coordinate instantiations. |

Primary sources include [multivariable analytic evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Analytic/Polynomial.lean), [formal pderiv](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/PDeriv.lean), [real product derivative](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Mul.lean), and [the accepted real-coordinate formula](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/CollarCKTaylorCoordinatePartial.lean). Their different contracts must remain explicit.

The Mathlib identity inventory contains 25 selected files totaling 497654B; all local bytes were checked against their fixed Git tree. Sixteen selected public-import witness edges are listed separately. They are a subset of the nineteen actual public edges induced between the selected files, not the entire import graph. The TSV contains file identities, not edge rows. The exact TSV is 3908B, Git `1ec60ea3b76c499d4ca69bf15565c7d90766ba80`, SHA-256 `fdd55ab36d0d6582ef65bebdb84f4b68375281f734e9f8f582fe854fd39d17e2`. Additional prior project/claim searches are scoped evidence, not an exhaustive semantic uniqueness claim. The existing real-coordinate producer was found by independent review and is explicitly retained here.

## Three direct imports and production-module visibility

The proposed production module will use the repository's module convention:

```lean
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
```

The namespace and the exact public header follow this prologue. The anonymous observer imports this producer. The separate statement-only proposition probe uses ordinary imports and has no module declaration or proof body; it does not validate the producer's public-export behavior.

PDeriv publicly reaches Eval and the polynomial induction APIs. FDeriv.Mul reaches real constant, addition and multiplication derivative rules. Complex.Basic supplies the normed complex instances and real conjugation map. None of these three roots is publicly reexported by either of the other two in the reviewed source graph. The source-graph counts are not a claim that compiled cache objects are present or that a native import succeeded. The real Mathlib header closure contains 1890 modules. A first whole-file regex cache inventory conservatively checked 1896: six came from two import examples inside block documentation (FunProp and MinImports). The 1890 real imports are all in that larger set. The separate provenance records preserve both observations and do not count those six as Lean import edges.

The already published external-asset inventory also remains in force: the configured globalEmbedding export includes its adapted SphereEversion material; its parallelizable, extra-dimension endpoint does not replace Theorem 1. JanetCartan at bfbed1e1b5b191c0932f05b597406dc6e9374db1 remains a local critical-dimensional result, with the recorded licensing and interface boundaries. SphereEversion at 33ab3d626854a0f0f04ed5772e3102d652e96475 is compatible with the existing Mathlib pin. This elementary calculus leaf needs no second package or PDE/embedding theorem, and changes neither Lake configuration nor those inventories.

## Fine dependency graph

| Node | Inputs | Required result | Public status |
|---|---|---|---|
| T28.1 | Exact public header; three imports | The expression is a well-formed proposition with complex scalars acting on real CLMs. | Statement-only #check; no assertion. |
| T28.2 | eval_C, pderiv_C, actual constant derivative | Constant polynomial has the displayed zero derivative. | Local induction branch. |
| T28.3 | Two induction hypotheses; eval_add; derivation map_add; HasFDerivAt.add | The same finite sum matches the actual derivative of a sum. | Local induction branch. |
| T28.4 | One induction hypothesis; actual hz j; pderiv_mul and pderiv_X; HasFDerivAt.mul | For P*X j the derivative is eval(P) • z' j + z j x • D_P. | Local induction branch. |
| T28.5 | T28.2–4; MvPolynomial.induction_on | Exact registered public statement for every P. | One theorem only. |
| T28.6 | T28.5, id/conj real continuous linear maps | One anonymous nonholomorphic composition consumer. | No public name. |
| T28.7 | Exact sources and pins; existing common lock | Strict author and independent builds, complete type, actual axioms, explicit and default Lake gates. | Native evidence only after execution. |
| T28.8 | All gates; fresh main and full claim ledger | Main-only expected_sha/force=false publication and full dual readback. | Publication is a continuation point. |

In T28.4, eval of the product rule splits the sum into
z j x • (sum_i eval(pderiv i P) • z' i)
and eval(P) • z' j.
The latter is the single surviving diagonal term i=j. Use the supplied derivative hz j; do not replace it with a formal coordinate projection unless z actually is that projection. A local classical decision procedure can discharge finite-set equality; no DecidableEq hypothesis is added to the public head.

## One meaningful anonymous consumer

The only planned anonymous consumer has this header:

```lean
example (x : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ y * star y)
      (star x • ContinuousLinearMap.id ℝ ℂ +
        x • Complex.conjCLE.toContinuousLinearMap) x
```

It must actually call T28.5 with ι=Fin 2, P=X 0*X 1, z=(id,conj), and their real continuous linear derivatives. Solving the example independently by the ordinary product rule would not test the new producer. At x=1 the resulting map sends 1 to 2 and I to 0; this distinguishes the real-linear conclusion from an incorrectly complex-linear one. The empty-index case is already admitted by the generic header and is reviewed mathematically; no second public convenience wrapper is planned.

For the original finite Gaussian polynomial application, choose the actual coordinates z_i(Y)=(sqrt(2m)*Y_i:ℂ). This formula then gives one real scaling factor per differentiated coordinate, and the already accepted Wick derivative identity can be read at those same coordinates. Multiplication by a Gaussian, the chirp, its scalar normalization, and any norm/Schwartz estimates remain the original owner's obligations. On `Fin n → ℝ`, the default norm is the sup norm; an intended radial Euclidean Gaussian must use the actual Euclidean structure or the explicit sum of coordinate squares.

## Actual status, failure records and acceptance gate

The three original direct agents have completed source/mathematical review; their original JSON tickets are preserved. Independent review corrected the early overly narrow description of existing regularity APIs and identified collarCKPolynomial_partial. Their approvals are phase-one source reviews, not Lean acceptance.

A statement-only check file contains imports and #check of the complete quantified proposition, with no theorem body, axiom, sorry, admit or placeholder. At version one's status cutoff, root had attempted to acquire the already existing common lock at 16:29:16 and 16:31:35 UTC. Both attempts exited 75 with native_started=false and no Lean/Lake command. A later third attempt at 16:35:03 UTC also exited 75 before any native command. All three separate records are preserved; subsequent observations will be dated rather than rewriting these historical outcomes. No theorem source has been written. A future successful type check will certify only the header's elaboration.

The new environment's current lock is /workspace/shared/critical-lean-build.lock, device65040/inode934756, created by ThirdBatch05 and verified by root. It is not the lost environment's lock inode132391. Root does not create or replace a competing lock or change another owner's files. Runtime and cached fixed dependencies are read-only inputs; generated outputs belong to B10's original directory.

After remote registration and publication of this graph/signature packet, implement the producer and the one consumer. Run Lean with -j 1 and warningAsError=true, preserve every failure, run separate author/independent output prefixes and actual complete type/#print axioms, and record exact input identities. Only standard Lean axioms are allowed. A default build of the unchanged root still elaborates the target proposition; it does not prove Theorem 1.

The B10 accepted inventory remains 106 names (89 theorem declarations, 17 definitions). Successful later acceptance of this exact single theorem would add one theorem only. Historical R3/R4 remain UNKNOWN and original full-main R5 remains UNEXECUTED. Theorem 1 remains OPEN. No new team, descendants, branches, schedules or automatic wakeups are created.

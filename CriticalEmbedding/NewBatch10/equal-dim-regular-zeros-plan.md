# T26 — Equal-dimensional material regular zeros from the actual total derivative

Status: **PHASE ONE FROZEN; NO PROOF BODY AUTHORIZED; NO NATIVE ACCEPTANCE.**

Prepared 2026-12-06 08:48:30 UTC. New batch #10 owns only `CriticalEmbedding/NewBatch10/`. This leaf is complementary to the original teams and keeps all original Reference and B01 geometric obligations with their owners. The paper's Theorem 1 remains **OPEN**.

## 1. Claim, baselines and immutable source scope

Issue #1 comment [7454517185](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7454517185) is the exact independent T26 registration. Its body is 7,532 UTF-8 bytes, Git `0ad8125b395f3ab7b1d3f0639f697918d1b253c4`, SHA256 `e5141586627b0468174844a85da6d3c1e20e368e365c1c06c05b126a884162c5`. Root and the independent role read the direct comment and the complete 576-comment ledger; author and definitions read the complete direct comment, without claiming a new complete-ledger pass.

The preparation baseline is main `6b5ad23da08488310346fe7353e5a155d4806949`, tree `02274dbc275460d15f213777dffe6d23044a402e`, 10978 blobs, not truncated. The complete ledger digest is `0c407d433dd8ce11968b34d7ad89f0d0671d360326e89dbfebba12cb2f42f06e`. A fresh main, tree and full ledger must be checked again immediately before the final compare-and-swap. Root uses `expected_sha` and `force=false`; no new branch.

Pinned dependencies remain Lean 4.35.0 / source `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The paper source is `60a95780c6dbbfca98a43b67b6837965cf17ff1d:papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`. No dependency or lockfile change is proposed.

The prior complete reuse inventory at `CriticalEmbedding/Foundations/Phase1/ReuseInventory.md` covers the local critical-dimension/Janet–Cartan work, parallelization work, global embedding, Mathlib and sphere-eversion survey. T26 reuses those decisions and the already connected modules.

## 2. Exact public interface

One public theorem; no new structures or named private helpers. Namespace: `CriticalEmbedding.NewBatch10`.

The following header is exactly 756 UTF-8 bytes and 13 lines, with no terminal newline in the frozen header object. Git `a058c256558b53c14330b60e3bdc881a545ed6e0`; SHA256 `79636d50094df9a74e4b87ec7be8cc622e514ae43b045565be844f58817c724e`.

```lean
theorem ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
    {p : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ F)
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin p → ℝ) × X → F) (hf : ContDiffOn ℝ ∞ f S)
    (hsur : ∀ z ∈ S, f z = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2) →
      Function.Surjective (fderiv ℝ f z)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f (a, x) = 0 →
        Function.Surjective (fderiv ℝ (fun y : X ↦ f (a, y)) x)
```

There are exactly the six caller-facing normed-group, real-normed-space and finite-dimensional instances displayed for X and F. The parameter P is the same `Fin p → ℝ` throughout. Standard topology, completeness and second countability are inferred for the finite-dimensional real normed spaces. Volume and Haar instances are used only on P = Fin p → ℝ; arbitrary X and F require no MeasureSpace. No new caller hypothesis is introduced.

The domain S is an arbitrary jointly open subset of P × X. Smoothness is `ContDiffOn ℝ ∞`; this leaf does not claim a C¹ version from the present graph API. The total derivative is assumed onto only at actual zeros whose actual material slice derivative is not onto. The conclusion uses that same f, the same parameter, and the actual `fderiv`, with AE parameter before every material point.

No positivity of p or either finrank, nonempty S, orientation, compactness, inner product, measurable bad set, unique derivative within the bad set, or graph immersion/injectivity is added. Empty S and p = dim X = dim F = 0 are included.

## 3. DAG frozen before any body

### ER0 — dependencies: none

Fix P=Fin p->R and R={z in S | f z=0 and the actual material slice fderiv is not surjective}. Preserve the same f,S,P and parameter projection.

Reuse: Frozen header, actual fderiv definitions; no new structure.

### ER1 — dependencies: ER0

At any z0 in R use actual total submersion and the existing local regular-level graph. With K=ker Df(z0), its exact rank-nullity plus hdim gives finrank K=p; choose e:P≃L K.

Reuse: regular_level_local_graph; ContinuousLinearEquiv.ofFinrankEq; finrank_prod/finrank_fin_fun. Do not infer g(0)=z0 from the exported statement.

### ER2 — dependencies: ER1

Set O=e^{-1}W, G=g∘e, q=fst∘G, B=O∩G^{-1}R. G is smooth on open O and f∘G=0 on O. The exact graph image yields fst''(R∩V)⊆q''B.

Reuse: Existing CL equivalence smoothness, ContDiffOn.comp, actual graph image. One inclusion is sufficient; no measurable B or inverse-chart construction.

### ER3 — dependencies: ER2

For each u in B, at z=G u, derive L.comp DG=0 from the zero germ, Dq=fst.comp DG, and actual material slice derivative=L.comp inr.

Reuse: Actual chain rule, HasFDerivAt congruence on a neighborhood, HasFDerivAt product projections and fixed-parameter product slice.

### ER4 — dependencies: ER3

Reapply hsur at the current bad z. If Dq were onto, lift arbitrary target w by L(a,xi)=w and cancel a using DG h=(a,eta), obtaining material preimage xi-eta. This contradicts the bad-point premise.

Reuse: Linearity and the two real derivative identities. No claim that DG is injective or spans ker L; no transport of central surjectivity to every z.

### ER5 — dependencies: ER4

Dq not surjective gives det Dq=0 as an endomorphism of the same P. Apply equal-dimensional Sard with chosen derivative family u↦fderiv R q u and HasFDerivWithinAt obtained by restriction from open O.

Reuse: ContinuousLinearMap.det; LinearMap.det_eq_zero_iff_ker_ne_bot and finite-dimensional injective/surjective equivalence; addHaar_image_eq_zero_of_det_fderivWithin_eq_zero. No replacement by default fderivWithin on arbitrary B.

### ER6 — dependencies: ER2, ER5

By outer-measure monotonicity obtain a local null projected image of R∩V. Use avoidance_image_null_of_locally_null on the original bad set R in P×X to get volume(fst''R)=0.

Reuse: Second countability from finite-dimensional real normed spaces; same witness/parameter projection, existing Lindelof result.

### ER7 — dependencies: ER6

Convert the zero outer measure to AE a then every x, and verify the two actual anonymous consumers, full type, actual axioms, strict compilation and bounded joint build.

Reuse: measure_eq_zero_iff_ae_notMem; no parameter changes between marks. All native gates remain pending until executed.

## 4. Derivative argument and domain boundaries

Let R be the bad zero set in S. At a center z₀ ∈ R, the existing local graph gives K = ker Df(z₀), an open V containing z₀, an open W in K, and g(W) = V ∩ f⁻¹({0}). Rank-nullity plus dim X = dim F gives dim K = p. Choose a continuous linear equivalence e : P ≃L K and set O = e⁻¹(W), G = g ∘ e, q = fst ∘ G, and B = O ∩ G⁻¹(R).

The graph export does **not** state g(0) = z₀. For each z ∈ R ∩ V, use the image equality to choose k ∈ W with g(k) = z, then u = e.symm(k). This proves fst '' (R ∩ V) ⊆ q '' B and requires only that inclusion.

At every u ∈ B, use the open O to turn f ∘ G = 0 on O into a genuine neighborhood equality at u. Set L = Df(G(u)). Actual derivative identities give L ∘ DG(u) = 0, Dq(u) = fst ∘ DG(u), and the actual material slice derivative L ∘ inr. The total derivative hypothesis must be reapplied at this current G(u), not transported silently from the center.

If Dq(u) were onto, choose L(a,ξ) = y and then h with fst(DG(u)h) = a. Writing DG(u)h = (a,η) and subtracting gives L(0,ξ−η) = y. Thus the material derivative is onto, contradicting membership in R. No proof of injectivity of DG or range(DG) = ker L is required.

For the endomorphism Dq(u) of P, non-surjectivity implies determinant zero. Apply the pinned Jacobian theorem with **explicit derivative family** u ↦ fderiv ℝ q u and restrict HasFDerivAt to B. Do not replace that family with a default fderivWithin on the arbitrary B. No measurability or UniqueDiffOn B hypothesis is needed. Projection and countable local nullity then use the same R and fst.

The mathematical proof plan was reviewed by the original author and independent auditor before registration. Their exact header and claim receipts are embedded in the registration JSON.

## 5. Reuse evidence and index semantics

The definitions role completed byte acquisition and hash verification for 1,538 canonical project Lean paths / 1,498 distinct objects / 7,542,269 distinct bytes, and 3,784 fixed globalEmbedding paths and objects / 27,919,782 bytes. Some objects were reused from earlier complete immutable reads; these counts do not assert 5,282 new network fetches. The project's 485 .lean.txt paths have 304 distinct objects, 159 shared with canonical Lean, plus 145 further fully checked objects / 544,034 bytes.

The lexical scan strips line and nested block comments, combines the documented broad predicate with independent explicit declaration anchors, and then reviews relevant neighboring declarations. It found no existing theorem with this exact contract. It is not an exhaustive semantic-equivalence proof of all repository code.

Persistent source indexes are in `verification/equal-dim-regular-zeros-source-index/`:

| File | Bytes | Purpose |
| --- | ---: | --- |
| project-lean.tsv | 164165 | Full canonical project path / Git SHA / byte-size map |
| global-embedding-lean.tsv | 408645 | Full fixed upstream path / Git SHA / byte-size map |
| broad-hits.json | 1033 | Original broad and separate anchor positions |
| selected-sources.tsv | 8626 | 37 root-verified complete source records |

The full TSVs were independently reconstructed by root and definitions from complete trees. For each repository, deduplicate its SHA column and sort SHA ascending before resolving the stored zero-based hit positions. The 44 project and 83 upstream broad hits total 127 objects; two further anchor objects outside the broad sets make the union 129. The two index orderings must never be mixed.

New or deleted SHA changes numerical positions. First decode old positions to SHA, then match by SHA in the new snapshot. Unchanged SHA reuses source bytes and the same lexical test, while path/import relationships still require review. A different mathematical question requires rerunning its own predicates over existing source bytes. These tables are provenance and retrieval aids, not native proof evidence.

Root separately verified all 37 selected complete sources, totaling 1,048,239 bytes: 23 Mathlib files / 685,000 bytes; two upstream globalEmbedding files / 8,976 bytes; 11 project files / 91,787 bytes; one paper / 262,476 bytes. This is not the complete Mathlib or import closure.

## 6. Module boundaries and actual consumers

Producer: `CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean`.
Observer: `CriticalEmbedding/NewBatch10/EqualDimRegularZerosChecks.lean`.

Use ordinary imports only:

```lean
import GlobalEmbedding.Paper.RegularLevelLocalGraph
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.MeasureTheory.Function.Jacobian
```

The pinned upstream modules are legacy modules; do not introduce `module` or `public import`. The observer imports only the producer. There is no dependency on uncompiled T19–T25 files. No aggregate, foreign path, lakefile, lockfile or target proposition is edited.

The observer has exactly two anonymous examples, both of which must actually apply the new theorem:

### C1

```lean
example :
    ∀ᵐ a : (Fin 1 → ℝ) ∂MeasureTheory.volume,
      ∀ x : ℝ, x ^ 2 - a 0 = 0 → x ≠ 0
```

Apply the proposed theorem to the genuine joint f(a,x)=x^2-a0 on univ, prove its actual total derivative surjective using direction ((fun _ => -v),0), compute the actual material derivative 2*x, and derive x!=0 from the returned material surjectivity.

### C2

```lean
example :
    ∀ᵐ a : (Fin 0 → ℝ) ∂MeasureTheory.volume,
      ∀ x : (Fin 0 → ℝ),
        Function.Surjective (fderiv ℝ (fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ)) x)
```

Apply the proposed theorem with p=0, X=F=Fin 0->R, S=univ, f=0 and equal finranks. Use the subsingleton target only to refute the bad-derivative premise, then specialize the actual returned AE statement.

The first distinguishes this contract from T25: at (a,x) = (0,0), x²−a₀ has onto total derivative, while its fixed-x parameter derivative of (value, material derivative) cannot be onto both slots. The second tests the genuine zero-dimensional case; its parameter volume is Dirac, and the proof must use the returned AE conclusion.

The observer ends with the actual requested queries:

```lean
#print CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
#print axioms CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
```

## 7. Ownership and excluded duplicate work

Original Reference L12 handles actual secant families, immersion and parameter selection; L15 handles actual normal families, relative endpoint regions and zero manifolds. B01 continues its actual normal-bundle zero cancellation. These geometric premises are not discharged by the generic Euclidean model. L16 has dimension excess one and is outside the present method/contract, not a counterexample to smooth parametric Sard.

Finite global scalar first jets, compact material-window parameter stability, and existing rectangular Schur chart tools were located and retained rather than reclaimed. T25 retains its stronger full-parameter-first-jet contract. Removing the T26 total-submersion premise is invalid for f(a,x) = x²; that example is not a counterexample to paper Theorem 1.

The foreign B01 advance `6b5ad23da08488310346fe7353e5a155d4806949` added eight documents / 183,478 bytes, preserving all old 10,970 files. Root and independent read all eight; definitions read its three relevant handoff documents only. Its notice 7454449945 was edited only from “同一真实磁盘” to “同一真实圆盘”; both notice versions are identified by byte length and hashes in the independent correction receipt; that receipt records the exact one-character change and the two ledger digests. No ownership collision was found.

## 8. Publication gate and original-runtime recovery

This phase-one packet contains documentation, source metadata and the two actual post-publication receipts for the T25 archive at `8d6d8ed23bb2b015b8d3fe2a50b1f9fe16746c63`. It contains **no T26 Lean proof body**. The T25 root receipt is 3,610 bytes and the independent receipt 1,129 bytes; neither is a predicted readback.

Root creates immutable objects, the independent auditor fully rereads the proposed commit/tree/all packet files, and root repeats fresh main/tree/complete ledger checks. Then root alone updates main using exact expected_sha and force=false. Both root and independent must actually read back the published commit/tree/all files. Only after those actual reads may root authorize the three existing roles to implement T26.

Latest manual recovery probe 2026-12-06 08:45:38 UTC: original exec process was rejected before creation with “No such file or directory (os error 2)”; original T18 R3 session 84598 still returned “Unknown process id”. The earlier HTTP502 evidence remains historical. There have been zero new Lean commands and zero alternate executors. T18 R3 is **UNKNOWN**; inspect its original receipt/log/artifacts before retry when access recovers.

Native work is root-only under `/workspace/shared/critical-lean-build.lock`, in the original environment. The exact future plan is in the registration JSON: dependency preparation, producer and observer with `lean -j 1 -DwarningAsError=true`, actual full declaration/axiom outputs, then the bounded 45-target joint build. The plan is not execution evidence. Allowed axioms are only a subset of propext, Classical.choice and Quot.sound. Any sorry/admit/sorryAx/custom axiom, signature discrepancy or warning fails acceptance. Do not publish canonical producer/observer paths as accepted before these gates pass.

Until original execution recovers, future source-complete candidates are explicitly marked `-- UNCOMPILED OFFLINE DRAFT` and may be archived only as .lean.txt with exact static-review evidence. The accepted B10 count remains 98 (= 81 theorems + 17 definitions, including four historical named checks); the latest joint native set remains 96 and legacy PublishedAll 91. T19–T26 add zero accepted declarations now.

## 9. Continue until an authorized stopping condition

Theorem 1 and its complete dependency closure are not proven; no fatal mathematical counterexample has been independently verified. No new teams, descendant agents, schedules, automatic wake-ups, branches or executors are created. The original three direct roles continue. An execution outage, phase-one publication, static proof completion or archive publication is not a stopping condition.

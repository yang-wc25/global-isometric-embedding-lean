# N02.J6d: the same actual carrier on a controlled segment

## Scope and stage-one status

This is one anonymous consumer under the existing TB10.N02 claim. Its additional registration is Issue #1 comment 7462578794. The proposed path is `CriticalEmbedding/ThirdBatch10/IntegerCarrierSegmentCheck.lean`; it introduces no public declaration. N02.J7 retains its existing meaning as the native verification gate. The public project DAG is still not frozen, and Theorem 1 remains OPEN.

The preparation snapshot is main `8af627fbbff082f9bf6f72f49736efc8788897ed`, tree `661dfbb965eefd003857917ecef3d67be06ce7ea`. The complete root and CriticalEmbedding trees had 13 and 30 entries. The own subtree was `8bdc6ebf5de192ab94d942601bb43efe12233325`, identical to the previously read 8960d9f0 snapshot with 71 files. Public controls, dependency pins and existing source inputs were unchanged; no applicable AGENTS.md or claims directory was present. The claim review covered the earlier 700 comments and all 43 comments on page 8 through 7462565339. This preparation base is not represented as the eventual publication parent. The publisher will reread current main and use its actual SHA with force=false.

At this phase-one publication, the proposed SegmentCheck source does not exist. Its proof body, Lean verification and axiom-query results are all absent. During preparation N02's first run was observed waiting; it later acquired the existing locks at 2026-12-06 18:35:16 UTC. Cache preparation ran 18:35:17–18:35:29 and exited 0. The actual IntegerCarrierChecks target ran 18:35:29–18:35:47 and exited 1: two constant-multiplication adaptations and four differentiability-order arguments failed in the producer. All 23 first-attempt inputs were verified unchanged across that actual run and all ten pinned worktrees were tracked-clean. The original inputs, runner, specification, receipt and raw logs were preserved before the producer was minimally repaired. The same exact 899-byte public header is retained. A subsequent 26-input run was separately submitted; no success from it is asserted here. This phase-one packet contains neither N02 canonical proof sources nor their raw native evidence; the first-attempt input table below is explicitly historical, not a claim that the repaired working source has its old hash.

## Exact interface

The following fenced text is exactly `interfaces/N02Segment.lean.txt`: 957 UTF-8 bytes, Git blob `3d192345da4d8c007f3cb8593d4a6af44b017d72`, SHA-256 `f041068565f194c9545458ba96c45842400b392cd2a71bfdd7fef68769c6fda9`.

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

example {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4) (x y : E)
    (hφ : ∀ z ∈ segment ℝ x y, ∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) z)
    (hjet : ∀ z ∈ segment ℝ x y, ∀ l ∈ m.support,
      ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H) :
    let a : E → ℂ := fun z => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun z =>
      (-Complex.I * (w : ℂ) * (a z)⁻¹) • fderiv ℝ a z
    ‖κ y - κ x‖ ≤ (4 * H) * dist y x

end CriticalEmbedding.ThirdBatch10
```

## Fine dependency graph

| Node | Required input or prior node | Exact output |
| --- | --- | --- |
| S1 | Each surviving phase is ambient C² at the chosen segment point; finite sums, constants, ofRealCLM and cexp | The actual exponential a in the interface is C² at that point |
| S2 | S1; ContDiffAt.fderiv_right with 1+1≤2, and differentiableAt with 1≠0 | The actual real derivative field Da is differentiable there |
| S3 | S1, S2; exp_ne_zero, differentiable inverse, constant multiplication and scalar action | The actual normalized field κ is differentiable there |
| S4 | N02.J5 at k=1; norm_iteratedFDeriv_one; w/wavelength≤1, each Hessian bound, the net integer budget and H≥0 | The same field has derivative norm at most 4H at every segment point |
| S5 | S3, S4; convex_segment, both endpoint memberships and the existing Mathlib mean-value inequality | The exact endpoint increment bound in the interface |

S2 depends on S1; S3 depends on S1 and S2. S4 uses the already specified public N02 theorem and the original phase data. S5 combines S3 and S4. The eventual native consumer and independent replay then join the existing N02.J7 verification gate. The full fixed-library signatures and public import paths are in `reviews/carrier-segment-microdag.md`; `reviews/carrier-segment-independent.md` is the independent review of this exact header.

The normalization identity and the norm bound are not supplied as extra premises. In particular a bound on Lean's totalized fderiv does not imply differentiability. S1–S3 establish the actual required differentiability separately. Only phase values on the surviving finite support are used. The same abstract normed real space is retained without finite dimension, completeness or global C² assumptions. Empty support and coincident endpoints remain included.

## Reuse and physical interface

`Mathlib.Analysis.Calculus.MeanValue` already supplies the entire convex-set estimate. Its needed interfaces are publicly reachable through the existing N02 imports, so this consumer requires no Lake or dependency change. The pinned globalEmbedding theorem `actual_native_derivative_oscillation` is another existing derivative estimate, stated for a smooth function on a ball. Here the checked consumer uses the exact finite-order segment hypotheses and applies Mathlib directly; no new public mean-value theorem is introduced.

N02.J6b and J6c check single-point carrier jets. J6c's finite-product equality is local to its anonymous proof and is not an exported API. A later literal-product consumer must replay the finite-product regrouping, or supply equality of the same actual scalar germs in one observation model. `reviews/carrier-germ-transport.md` and its independent review identify the existing EventuallyEq interfaces that transport the full derivative fields. Germ equality between functions already written on one model does not remove a real chart transition or its higher derivatives.

For the fixed manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, especially lines 2896–2909, the geometry owner must place the entire comparison segment in the common observation buffer and supply the same sampled phase and its Hessian bound throughout that segment. Two endpoint bounds alone do not suffice. For a phase composed with a chart, H includes both D²phase[Dχ,Dχ] and Dphase·D²χ. The known quadratic-phase and chart-transition theorems, and the existing positive-order composition bound, are listed in `reviews/actual-phase-chart-costs.md`. Setting its weight to 1 gives an unweighted fixed-chart bound; a b-weighted Hessian estimate alone only gives an O(1/b) price.

Actual physical labels, same-sample identification, the segment length O(d₁h^(-ν)), material extension cost O(d₁h^(-ν)/b), determinant stability and mixed inverse budgets remain with original window #8. The nominal two-label probability calculation in `reviews/mixed-two-radial-sublevel-independent.md` is a mathematical audit using the existing B07 area estimates. It creates no new theorem, does not condition on one label's own angle, and does not assert physical guard transfer or simultaneous avoidance.

## Implementation and validation gate

Only after root and the original independent auditor fully read back this phase-one packet may the original proof agent write the one anonymous body. The original reuse agent continues fixed-API and chart-input review. The original independent auditor prepares a separate query with the exact complete polymorphic header, the actual anonymous body replayed under a temporary private name, and actual #print axioms queries. No descendants or additional team are used.

N02 and its already frozen consumers must first pass their actual native gates. The segment consumer is then checked under the existing shared lock, with complete raw output, exit status, exact inputs and ten dependency pins recorded. Explicit Lake targets, fresh independent type/axiom queries, and the default root build are distinct checks. The default root only defines Foundations.Target; it is never counted as a proof of Theorem 1. No success is recorded from a pending queue, API inspection, or a source checksum.

This packet also archives the actual root and independent readbacks of the previous J6c phase-one commit 8960d9f04f12a33aa5e9ffc72ac9252e6afcfc24. Historical MANIFEST.json applies to 0c08d07a, CARRIER_PHASE1_MANIFEST.json to 6463e385, and CARRIER_TREE_PHASE1_MANIFEST.json to 8960d9f0. Their original bytes remain unchanged. CARRIER_SEGMENT_PHASE1_MANIFEST.json records this separate phase-one increment and does not claim to describe later source work.

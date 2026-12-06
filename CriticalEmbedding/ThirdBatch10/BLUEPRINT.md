# Third batch 10: actual scalar slicing

## Scope and ownership

This is the local refinement **TB10.N01** of the existing Q02.03 support graph. Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460598164 . It neither replaces the public DAG nor claims its freeze. Only `CriticalEmbedding/ThirdBatch10/` may be changed by this window. Original Correction, Endpoint, NewBatch10 and all earlier and third-batch ownership remain in force.

The fixed manuscript is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Relevant passages are 2428–2441, 2808–2829 and 2846–2851. The first proposed arithmetic bad-set lemma was withdrawn **before registration or proof writing**, because third-batch #8 registered it first in comment 7460520651. This window instead produces the real-line measure domination that their consumer requires.

## Frozen local interface

One public declaration in `SubmersionSlicing.lean`, namespace `CriticalEmbedding.ThirdBatch10`. This is a statement specification, with no proof body or asserted axiom:

```lean
theorem map_restrict_prod_Icc_le_of_abs_deriv_ge
    {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    {f : Y × ℝ → ℝ} (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (y, u)) t|) :
    MeasureTheory.Measure.map f
        ((μ.prod MeasureTheory.volume).restrict (B ×ˢ Set.Icc lo hi)) ≤
      (μ B * (ENNReal.ofReal c)⁻¹) • MeasureTheory.volume
```

All three roles approved this exact header. The absolute lower bound is imposed on the whole closed interval for every actual base point in B. It derives genuine differentiability because the totalized derivative is zero at nondifferentiable points. There is no unproved invertibility field, inverse map, source-density conclusion, sign choice, or finite/SFinite assumption on μ. The second factor is Lebesgue measure, which is SFinite.

## Fine dependency graph

| Local node | Exact obligation | Inputs |
|---|---|---|
| N1 | Derivative nonzero gives real differentiability and continuity on Icc | hfloor, c>0; Mathlib differentiableAt_of_deriv_ne_zero |
| N2 | Each same slice is injective on the full interval | N1; exists_deriv_eq_zero on any equal-value pair |
| N3 | For measurable E, on S=Icc∩f_y⁻¹(E), prove (ofReal c)·volume S≤volume E | N2; Mathlib one-dimensional Jacobian formula with target integrand 1 |
| N4 | Deduce volume S≤(ofReal c)⁻¹·volume E | c is positive and finite; no cancellation of μ(B) or volume E |
| N5 | Bound the actual product preimage by μ(B) times that sectional bound | Existing B07 prod_measure_le_of_section_le |
| N6 | Identify map/restrict on every measurable E and obtain the inequality of measures | N5; hf; measure order/map_apply |
| N7 | Native source compile, explicit Lake target, type and transitive axiom check | Complete implementation; immutable inputs; independent review |

N1–N4 may use private helpers inside the single source. No new public structure, duplicate Fubini theorem, inverse theorem, or derivative-floor construction is planned. B06 already supplies neighborhood/compact partial-derivative floors and is reused at consumers. A future actual normalized affine input may compose the same f with (y,t)↦(b+δy,s+δt), deriving its δc floor and the δ⁻¹ marginal price; that is not part of this initial claim until its exact interface is separately checked.

## Mathematical boundaries

The theorem covers B empty, an empty/reversed or singleton interval, μ(B)=∞, and arbitrary measurable target sets including null and unbounded sets. The proof must not divide by μ(B) or target volume. A derivative bound only on disconnected source pieces does not suffice: f(t)=t² on [-2,-1]∪[1,2] has |f′|≥2, but the full preimage of [1,4] has length 2>3/2. The uniform derivative floor also cannot be replaced by qualitative nonvanishing when the function depends on a contraction scale.

The original owner still must produce the actual spectral ratio, a containing rectangle with one uniform derivative floor, and its actual normalized density. This lemma does not prove those facts or the complete event probability, and does not close Q04, the iteration producer or Theorem 1.

## Validation and integration gate

At this phase-one publication there are **zero new Lean proof sources, zero proof compilations, and zero axiom queries**. Version commands in an earlier execution environment succeeded, then that environment changed; those are not native proof receipts. The local interface is frozen for implementation only after this document is published and read back. The public graph remains unfrozen and the public entry point is unchanged.

Implementation will reuse fixed Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, and the existing manifest. A source-only target build is not Theorem 1. Record exact command, exit status, source hashes, full type and actual `#print axioms`; only standard Lean axioms are acceptable. No sorry/admit/custom axiom, shared-entry change, branch or forced update is permitted.


## Implementation and anonymous consumer checkpoint

The historical phase-one statements above describe the state at commit
`26ba8dabbf2117d6f66bd659dd1e9c6acc55caca`. Implementation then followed
that exact header and N1–N7 graph. The first explicit Lake target, the
independent complete-type/axiom query, and the separate default build
subsequently exited 0. Source hashes, exact commands, warnings, and raw
outputs are recorded in `README.md` and `verification/`.

Before implementing the optional consumer, all three roles separately
reviewed its 811-byte anonymous declaration header, SHA-256
`d4a17bb43f088a45dbf0d785fabd4bee63369989830e86133f963e26dd282a96`.
It lives in the already registered `Checks.lean` scope and adds no public
name or arithmetic/probability claim. Its four dependency steps are:

1. The actual affine map `(y,t) ↦ (b + δ • y, s + δ*t)` is continuous.
2. The positive physical derivative floor yields genuine differentiability
   of the same scalar reading, and the chain rule gives the floor `δ*c`.
3. N01 applies to that same composition and the original product-box measure.
4. Existing B07 `map_withDensity_le_of_map_le_smul` transfers this bound
   to the same measure with the actual a.e. bounded density `w`.

The source is an anonymous integration proof, not a new opaque interface.
The exact proof is replayed under a temporary private name only for the
independent axiom query. All queried axioms are standard; no actual
spectral ratio or physical sampling law is inferred from this generic
consumer. See `REMAINING_INPUTS.md` for those remaining obligations.

## TB10.N02 extension: actual integer carrier derivatives

The next complementary leaf is registered in Issue #1 comment 7461656685. It supports the existing Q03.01/Q02.04 owners without taking their physical constructions. `CARRIER_PHASE1.md` gives the exact 899-byte single public producer header, the 1225-byte two-anonymous-consumer specification, reuse exclusions, ownership, and J1–J7 dependency refinement. The same graph is extended in `subgraph.json`; no new common ledger is introduced. These specifications are reviewed but have no N02 proof bodies or native results at this phase-one checkpoint. Proof work begins after publication and complete readback.

N01 was published at 0c08d07afe618e7f0112f546e8eca9f77c6ccef5. Its sources remain unchanged. Completed publication and post-publication validation evidence is now in `verification/first-source-publication-readback.json`, the corresponding independent review, and `verification/publication-native-01.json`. The old MANIFEST is explicitly historical to the immutable N01 first packet.

## N02.J6c: the original occurrence product

Issue #1 comment 7462140899 registers one further anonymous integration check, with zero new public names. CARRIER_TREE_PHASE1.md and interfaces/N02Tree.lean.txt give its exact 992-byte statement and T1–T5 graph. It computes the net Finsupp from the original occurrences and proves a 4H bound for the original literal product, requiring regularity and wavelength bounds only on surviving labels. It directly reuses mapDomain product/sum identities and the existing N02 producer. Original physical ownership is unchanged. At this phase-one checkpoint it has no proof body or native result; implementation starts only after publication and complete readback.


## N02.J6d: controlled-segment anonymous consumer

Issue #1 comment 7462578794 adds one anonymous consumer at IntegerCarrierSegmentCheck.lean. CARRIER_SEGMENT_PHASE1.md publishes its exact 957-byte no-body interface and S1–S5 micrograph before implementation. It establishes the actual normalized carrier field's differentiability from ambient C² phases on the whole segment, then consumes N02(k=1) and Mathlib's convex mean-value bound to obtain the exact 4H·dist increment. N02.J7 remains the native gate; no public name or existing signature changes. Physical chart, sample, segment and determinant inputs remain the original owner's obligations. This phase-one increment contains no new SegmentCheck proof or J6d native result. The separately recorded initial N02 target attempt exited 1 on 2026-12-06 at 18:35:47 UTC; its unchanged inputs and raw diagnostics were preserved before repair.


## N02.J6e: actual quadratic carrier and exact width cancellation

Claim 7464028117 adds one anonymous consumer at IntegerCarrierQuadraticCheck.lean. CARRIER_QUADRATIC_PHASE1.md publishes its exact 869-byte no-body interface and Q1–Q4 micrograph before implementation. Existing P04 actual phase derivatives feed N02's single-label k=0 identity at w=d squared; the resulting normalized field is exactly affine in x and has increment at most norm H times distance. No public wrapper or physical selection is added. The original Gaussian/Schwartz release request remains pending. The body is allowed only after this phase-one packet is published and fully read back by root and the independent reviewer.


## N01.C2: actual scalar spectral-ratio slice law

Claim 7464546208 extends the original N01 graph with one anonymous consumer at SpectralRatioMeasureCheck.lean. SPECTRAL_RATIO_PHASE1.md gives the exact 878-byte no-body head and C1–C6 micrograph. B06's literal spectralRatio (u z) 4 has slope at least (1+U)^(-3) on abs u <= U; the actual slice chain rule gives the derivative floor c=alpha/(1+U)^3, and N01 gives mu(B) times (ofReal c)^(-1) as the pushforward density bound. Arbitrary transverse measures, closed-interval endpoints and degenerate intervals remain in scope. This packet has no C2 body or native result; implementation begins after root and independent full publication readback. Existing N01.N1–N7 and the separate N02 graph are unchanged.

# From a forward bundle evaluation to a smooth trivialization

**The total-space construction is verified.** The generic implementation has
three declarations that passed strict verification in `SmoothBundleTrivialization.lean`, Git blob
`086cda2ea35ea328a0d330cf3adc8254eb95e12c`. Its application to the full
stable bundle has nine in `StableBundleCancellation.lean`, final verified
Git blob `ec3c8019f3ade19241d793fdfec1d9d84ebd3677`. Round 5 checked all 24
extension axiom queries with only `propext`, `Classical.choice` and `Quot.sound`,
and the 3,222-job Lake build exited zero. These twelve whole-bundle and generic
declarations form the completion packet accompanying this plan. The T5e fiber equivalence used here
is already published in `7181940ad1f671f73dd4bacb3622b8fb40455a5b`. T7g's
separate restriction identities are outside this verified inventory.
[Generic source](SmoothBundleTrivialization.lean) · [Whole-bundle source](StableBundleCancellation.lean) · [Round 5 receipt](verification/extensions-2026-12-05/round-5/receipt.json) · [Published T5e source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/7181940ad1f671f73dd4bacb3622b8fb40455a5b/CriticalEmbedding/NewBatch10/TwoProjectedStableEquiv.lean)

The stable isomorphism in manuscript lines 162–166 supplies a smooth map on the entire stabilized bundle. To recover the trivialization of the entire remaining summand in line 173, take `H x = TangentSpace I x × U x`. On each fiber, project the given inclusion of `H x` onto the common orthogonal complement and apply the adjoint of the chosen coordinate synthesis. This produces an algebraic equivalence `D x : H x ≃ₗ[ℝ] R`. The goal is a diffeomorphism from the actual total space of `H` to `M × R` over the identity of `M`, with this prescribed action on every fiber. [Pinned manuscript, lines 162–174](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L162-L174)

## Original proposed total-space interface

Use a real model with corners `I` on the charted space `M`, a finite-dimensional real normed model fiber `F`, and a real normed target `R`. Give each `H x` its additive group, real module and topology, and give `TotalSpace F H` its topology, `FiberBundle F H` and `VectorBundle ℝ F H` structures. For the smooth-bundle version, `[ContMDiffVectorBundle k F H I]` allows use of the existing local-frame evaluation theorem. The less restrictive version below uses only the center chart in the local-frame test. The regularity parameter is `k : ℕ∞ω`, with `k = ∞` for the manuscript.

```lean
(D : (x : M) → H x ≃ₗ[ℝ] R)
(hf : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, R) k
  (fun z : Bundle.TotalSpace F H ↦ D z.proj z.2))
```

The proposed outputs are the smoothness proof for `(x,r) ↦ ⟨x,(D x).symm r⟩` and the explicit equivalence

```lean
Manifold.Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, R))
  (Bundle.TotalSpace F H) (M × R) k
```

Its forward map sends `z` to `(z.proj, D z.proj z.2)`, and its inverse sends `(x,r)` to `TotalSpace.mk' F x ((D x).symm r)`. The two identities reduce to `LinearEquiv.symm_apply_apply` and `LinearEquiv.apply_symm_apply`.

## Passing from evaluation to the inverse

1. For each `x`, `VectorBundle.continuousLinearEquivAt ℝ F H x : H x ≃L[ℝ] F` identifies a single fiber with the model. `FiberBundle.t2Space F H x` and `VectorBundle.finiteDimensional ℝ F H x` provide Hausdorffness and finite dimension. For the existing fiber topology, the same equivalence `l` supplies the propositions `l.toContinuousAddEquiv.isTopologicalAddGroup` and `l.continuousSMul`. With these local instances, define `A x := (D x).toContinuousLinearEquiv`. Its forward and reverse functions reduce to the original `D x` and `(D x).symm`. These instances describe the topology already installed on each fiber. No metric or norm on an individual `U x` enters the construction.
2. Use `Phase1.contMDiffAt_bundleHom_of_frame_evaluations` for `A` with target the trivial bundle `fun _ : M ↦ R`. At each center `i`, fix `t := trivializationAt F H i`. Testing at `v : F` amounts to composing `hf` with `x ↦ TotalSpace.mk' F x (t.symmL ℝ x v)`. For a smooth source bundle, `Phase1.contMDiffAt_inverse_frame_vector` supplies its smoothness at `i`. In the center chart alone, `Bundle.contMDiffAt_section` reduces the same claim near `i` to the constant vector `v` by `t.symmL_apply` and `t.apply_mk_symm`. The trivial target's section criterion identifies its fiber coordinate with the original evaluation. This yields the forward Hom-section hypothesis.
3. Apply **`CriticalEmbedding.Phase1.contMDiff_bundle_inverse`** in `CriticalEmbedding/Foundations/Phase1/StressMetric.lean` to `A` and that forward Hom section. Its input is a continuous linear equivalence on each fiber and one smooth forward Hom section. Its output is smoothness of `x ↦ ⟨x,(A x).symm.toContinuousLinearMap⟩` in the reverse Hom bundle. The finite-dimensional real model `F` supplies its required `CompleteSpace F` instance.
4. Compose this inverse section with `Prod.fst : M × R → M`. The input vector `(x,r) ↦ TotalSpace.mk' R x r` is smooth by `Bundle.contMDiffAt_totalSpace` for the trivial bundle and the two product projections. `ContMDiff.clm_bundle_apply` now gives smoothness of the displayed inverse total map. The forward total map is `(Bundle.contMDiff_proj H).prodMk hf`. Package these two proofs with the fiber identities into the stated `Diffeomorph`.

Mathlib's `Bundle.Trivialization.contMDiffOn_symm` applies to a specified atlas trivialization. Its `ContMDiffFiberwiseLinear.locality_aux₂` assumes smooth inverse coefficients on each input neighborhood. Phase1's `contMDiff_bundle_inverse` directly derives the needed reverse coefficients and applies to genuine varying fibers. The local charts used here can vary with the center, so no global auxiliary frame is required.

## Applying the interface after two cancellations

Write `P = ℝ × ℝ`, `V = E (2*n+1)`, `R = E (2*n-1)`, and let `e x : (H x × P) ≃ₗ[ℝ] V` be the given stable isomorphism. For the orthonormal fields `a,b` obtained from the two distinguished columns, let `Q x := twoNormalProjection (a x) (b x)` and `K x := (ℝ ∙ a x)ᗮ ⊓ (ℝ ∙ b x)ᗮ`. The T5e algebraic interface `twoProjectedStableLinearEquiv` identifies `H x` with `K x`. For B02's `c : TwoColumnCoordinates (n := n) (2*n-1) a b`, the map `S x := c.synthesis x` identifies `R` with `K x`. The laws `c.range_synthesis`, `c.analysis_synthesis` and `c.reconstruct` give its inverse as the restriction of `(S x).adjoint`.

The composite `D x` satisfies both equations on the same fiber.

```lean
D x w = (S x).adjoint (Q x (e x (w, 0)))
(D x).symm r = ((e x).symm (S x r)).1
```

For forward smoothness, insert the zero two-line coordinate by the map `j ⟨x,w⟩ = ⟨x,(w,0)⟩` into the full stable bundle. Its chart expression pairs the existing fiber coordinate with a constant zero. Compose the given **full** forward stable evaluation with `j`, then apply the smooth operator families `Q` and `x ↦ (S x).adjoint` over the total-space projection. The tangent-only smoothness hypothesis from the line-174 construction controls `e x ((v,0),t)`. The left summand here also contains an arbitrary vector of `U x`, whose forward evaluation is covered by the full hypothesis.

This design records the origin of the implemented adapter and its use of the Phase1 inverse theorem. The verified critical-dimension application takes a given full smooth stable splitting and obtains the two-column coordinates from B02 in the proof. Constructing that initial splitting for every closed manifold remains the upstream Reference.L28 obligation.

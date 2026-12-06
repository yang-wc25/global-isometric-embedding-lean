# A containing graph that preserves the entire first zero equation

**Phase-one proposal, proof-free.** Proposed path `CriticalEmbedding/ThirdBatch06/RegularContainingGraph.lean`. The sole proposed public declaration is `CriticalEmbedding.ThirdBatch06.exists_regular_containing_graph_preserving_first_zero`. At a common zero of two smooth equations, only the first derivative is assumed onto. The graph contains the full joint zero set locally, and every point of the graph satisfies the original first equation. Its parameter space is the actual derivative kernel of the original pair. This is the local operation called for at manuscript line 1520. [Manuscript, lines 1515–1522](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1515-L1522)

## Complete producer header

The complete fenced block has 1,193 UTF-8 bytes, SHA-256 `f34cbee64ae9475d8206149c1a63d33a4d79aa4d8325090f106a7a6df7cb3314`. The 948-byte suffix starting at `theorem` is byte-identical to ThirdBatch05's original handoff, Git blob `4c2395829f5adfb63e481eed07178d12ec7ccf6e`, SHA-256 `764d5da00741791f1e43b3e11c722817ddd6f3014f588bb591ad282cedb4a0ca`. Both counts include the final line feed. [Fixed R1 source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/ThirdBatch05/GEOMETRIC_HANDOFF.md#L87)

```lean
import CriticalEmbedding.Stress.KernelSurjectivity
import GlobalEmbedding.Paper.RegularLevelLocalGraph
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace CriticalEmbedding.ThirdBatch06

open Set
open scoped ContDiff

universe uE uF uG

theorem exists_regular_containing_graph_preserving_first_zero
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {f₁ : E → F} {f₂ : E → G}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U)
    {x : E} (hx : x ∈ U) (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0)
    (hsurj : Function.Surjective (fderiv ℝ f₁ x)) :
    let f := fun y : E => (f₁ y, f₂ y)
    let A := fderiv ℝ f x
    let K := A.ker
    Module.finrank ℝ K + Module.finrank ℝ A.range = Module.finrank ℝ E ∧
      ∃ (V : Set E) (W : Set K) (g : K → E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ (0 : K) ∈ W ∧
          ContDiffOn ℝ ∞ g W ∧ V ∩ f ⁻¹' {0} ⊆ g '' W ∧
            g '' W ⊆ V ∩ f₁ ⁻¹' {0}
```

## Internal proof DAG

The following five steps are local obligations of this one producer. They introduce zero intermediate public names. The proposed consumer file uses the result twice, as specified in `RegularContainingGraphConsumerPlan.md`.

| Step | Prerequisites | Result used downstream |
| --- | --- | --- |
| Derivatives | Smoothness on the open set and `x ∈ U` | For `P := fderiv ℝ f₁ x`, `Q := fderiv ℝ f₂ x`, the original `A` is the product of `P,Q`. Surjectivity of `P` gives a finite-dimensional instance on `F`. |
| Retain the first component | Derivatives; finite-dimensional range and its continuous projection | Set `T := Q.toLinearMap.domRestrict P.ker`, `D := T.range`. The actual `D` is finite dimensional. Take `π : G →L[ℝ] D` with `π d = d` on `D`. For `r y := (f₁ y, π (f₂ y))`, the second derivative component on `P.ker` equals the onto map `T.rangeRestrict`. The original held-row theorem implies `fderiv ℝ r x` is onto. |
| Original kernel and dimension | Derivatives; the projection identity on `D` | If `P z = 0` then `Q z ∈ D`, hence `π (Q z) = 0 ↔ Q z = 0`. This gives strict equality of the two submodules `(fderiv ℝ r x).ker = A.ker`. Rank-nullity for the original `A.toLinearMap` gives the dimension sum in the statement. |
| One graph | Reduced surjectivity; original kernel equality | Apply Yang's `regular_level_local_graph` to `r` with target `F × D`. Transport its entire existential datum along the kernel equality before unpacking `W,g`. The resulting map has literal domain `A.ker`, and `g '' W = V ∩ r ⁻¹' {0}`. |
| Two inclusions | That very graph | The original joint zero satisfies both reduced components, while the first component of `r` is the unmodified `f₁`. This gives `V ∩ f ⁻¹' {0} ⊆ g '' W ⊆ V ∩ f₁ ⁻¹' {0}` with the same `V,W,g`. |

Use `FiniteDimensional.of_surjective` for the first target and `Submodule.ClosedComplemented.of_finiteDimensional` for the finite-dimensional range in the second target. The only finite-dimensional assumption in the theorem is on `E`. The two target spaces need only the normed-space structure in the header; in particular, `G` may be infinite dimensional or incomplete. The zero-dimensional and zero-rank cases are covered. [Held-row theorem](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad925355140465b3f258efca84231fbf17e86b27/CriticalEmbedding/Stress/KernelSurjectivity.lean#L25-L46) · [Complemented finite-dimensional subspace](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/LocallyConvex/HahnBanach.lean#L120-L125) · [Yang graph](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean#L27-L37)

## Ownership and validation scope

ThirdBatch05 published the head as unclaimed in Issue #1 comment `7465395114` and retained its separate regular-zero subtype atlas investigation. The original Stress S02 owner retains the actual three marked cases, their rank inequalities, coordinate and incidence-space identifications, manifold-level smooth projections, second-countable extraction and the two final codimension estimates. These hypotheses do not follow from this Euclidean containing graph. For example, `f₁(s,t,u)=s` and `f₂(s,t,u)=(t,u²)` at zero give a full joint zero consisting of one point and a legitimate one-dimensional containing graph. [R1 handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7465395114) · [Original Stress scope](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415708210)

The proposed producer, reader, companion plan paths and theorem name are distinct from existing ThirdBatch06 paths and public names, including UP1. No registration or native check is part of this draft. A later ordinary explicit Lake reader target would prepare the pinned legacy imports, followed by strict checks of the exact source files and a separate default build under the coordinator's existing serial validation route. Earlier native receipts concern their own inputs.


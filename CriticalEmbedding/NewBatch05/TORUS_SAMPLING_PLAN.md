# Target-independent sampling on the physical angle torus

The proposed UT33 leaf is `CriticalEmbedding/NewBatch05/TorusSamplingWeights.lean` with one public declaration, `CriticalEmbedding.NewBatch05.exists_torusPolynomial_sampling`. It takes positive error and distance scales and a nonnegative norm bound, then chooses actual physical angles and finite real trigonometric weights. A caller can subsequently evaluate the same choices in any real normed vector space in the specified universe. This plan covers the finite scalar weights and their vector estimate. UT32's planned scalar density statement is an upstream proof dependency. No UT33 Lean source or compilation accompanies this plan. [Original candidate, §3](TORUS_APPROXIMATION_REUSE_REVIEW.md) · [UT32 dependency and exact scalar header](TORUS_POLYNOMIAL_DENSITY_PLAN.md)

## Complete proposed public type

```lean
import CriticalEmbedding.NewBatch05.TorusPolynomialDensity
import Mathlib.Topology.PartitionOfUnity

noncomputable section

universe u

open CriticalEmbedding.Installation.TerminalHaar
open scoped BigOperators

namespace CriticalEmbedding.NewBatch05

theorem exists_torusPolynomial_sampling
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (θ : AngularTorus P) (v : Fin m → E) (w : E),
        (∀ j, ‖v j‖ ≤ M) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε

end CriticalEmbedding.NewBatch05
```

For each universe level `u`, the existential witnesses precede the type `E`, both target instances, the query `θ`, the samples `v`, the reference `w` and both estimates. The scalar choices below use only `P, ε, δ, M` and their displayed hypotheses. The type of frequencies and the paired cosine/sine tables are Installation's original representation. [Physical torus and polynomial](../Installation/TerminalHaar.lean#L28)

## Cover, enumeration and exact partition interface

1. **Use the existing metric and topology.** Put `X := AngularTorus P`, definitionally `P → Real.Angle`. The original `Real.Angle` is `AddCircle (2 * Real.pi)` and derives `NormedAddCommGroup` and `Inhabited`. For `[Fintype P]`, `metricSpacePi` gives the finite-product sup metric on the actual product, with its existing topology. Install locally `let : CompactSpace Real.Angle := CriticalEmbedding.Installation.TerminalHaar.compactAngle` if needed. This existing scoped instance already incorporates the positive period fact used to obtain compactness of the additive circle. `Pi.compactSpace` gives compactness of `X`. The metric supplies `T2Space X`, hence `R1Space X`. The compact space is weakly locally compact, then `WeaklyLocallyCompactSpace.locallyCompactSpace` gives local compactness. `NormalSpace.of_compactSpace_r1Space` provides normality if another formulation needs it. The finite partition declaration below itself takes precisely T2 and locally compact instances in addition to the topology. [Angle quotient and instances](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Trigonometric/Angle.lean#L32) · [Existing compact angle](../Installation/TerminalHaar.lean#L25) · [Finite-product metric](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/MetricSpace/Basic.lean#L157) · [Compact product](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L1177) · [Compact to weakly locally compact](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/LocallyCompact.lean#L36) · [R₁ and local compactness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Basic.lean#L1196) · [Normality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Regular.lean#L592)

2. **Enumerate actual centers.** Set `U : X → Set X := fun a => Metric.ball a δ`. Supply `Metric.isOpen_ball` for every center. To cover `Set.univ`, use each `x` itself with `Metric.mem_ball_self hδ`. Invoke `(isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover U hOpen hCover`. It returns `s : Finset X` and `Set.univ ⊆ ⋃ a ∈ s, U a`. With local classical finite-set operations take `m := s.card`, `e := s.equivFin : ↥s ≃ Fin m`, and `τ j := (e.symm j).val`. For any `x`, unpack its old membership by `Set.mem_iUnion₂.mp` as `⟨a, ha, hxa⟩`. Use `Set.mem_iUnion.mpr ⟨e ⟨a,ha⟩, …⟩` in the reindexed cover and `e.symm_apply_apply` to recover exactly the center `a`. This constructs the required `Fin m` cover from the actual compact set. [Exact subcover theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L208) · [Enumeration with exactly the finset's cardinal](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/EquivFin.lean#L320)

3. **Choose the weights.** In `exists_continuous_sum_one_of_isOpen_isCompact`, set `X := X`, `n := m`, `t := Set.univ`, `s := fun j => Metric.ball (τ j) δ`. The three explicit arguments, in order, are `∀ j : Fin m, IsOpen (s j)`, `IsCompact t`, and `t ⊆ ⋃ j, s j`. Its result is a function `ρ : Fin m → C(X, ℝ)` together with the four ordered conclusions below.
   - `∀ j, tsupport (ρ j) ⊆ s j`;
   - `Set.EqOn (∑ j, ρ j) 1 t`;
   - `∀ j θ, ρ j θ ∈ Set.Icc (0 : ℝ) 1`;
   - `∀ j, HasCompactSupport (ρ j)`.

   For a query `θ` the pointwise identity is `∑ j, ρ j θ = 1`. Evaluate the second conclusion at `Set.mem_univ θ` and use the same `Finset.sum_apply`, `Pi.one_apply` simplification as the pinned Riesz–Markov consumer. Get `0 ≤ ρ j θ` from the lower Icc bound. If `ρ j θ ≠ 0`, then `θ ∈ Function.support (ρ j)` by the definition of support, so `subset_tsupport (ρ j)` puts it in `tsupport (ρ j)`. The first conclusion puts `θ` in the actual ball. Use `Metric.mem_ball'.mp` to obtain exactly `dist (τ j) θ < δ` in the orientation required by the public hypothesis. [Finite partition signature](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/PartitionOfUnity.lean#L650) · [Pinned pointwise-sum use](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Basic.lean#L183) · [Support inclusion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Support.lean#L52) · [Ball membership, both orientations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L372)

## Scalar choices and quantitative estimate

4. **Approximate the original real weights.** In ℝ put `r := (m : ℝ)`, `D := (r + 1) * (M + 1)`, and `η := ε / (4 * (r + 1) * (M + 1))`. The natural-number cast and `hM` give `0 ≤ r`, `0 < r+1` and `0 < M+1`; consequently `0 < D` and `0 < η`. Apply UT32's planned `exists_torusPolynomial_uniform_approximation (ρ j) η hη` to each `j : Fin m`. By choice take a single `p` and `hp : ∀ j θ, |torusPolynomial (p j) θ - ρ j θ| < η`. Supply `⟨m, τ, p, …⟩` before introducing the quantified vector target or any evaluation data. [UT32's exact tolerance and absolute-value orientation](TORUS_POLYNOMIAL_DENSITY_PLAN.md)

5. **Bound the error of the continuous partition.** Now fix `E, θ, v, w` and the two displayed bounds. Write `a j := ρ j θ` and `A := ∑ j, a j • v j`. By `(∑ j, a j) = 1`, `Finset.sum_smul`, `one_smul`, `smul_sub`, and `Finset.sum_sub_distrib`, one has `A - w = ∑ j, a j • (v j - w)`. For each `j` prove `‖a j • (v j - w)‖ ≤ a j * (ε/2)`. When `a j = 0` both sides vanish. Otherwise step 3 supplies the strict distance for the variation hypothesis; then use `norm_smul`, `Real.norm_eq_abs`, `abs_of_nonneg` and multiplication by the nonnegative `a j`. Apply `norm_sum_le Finset.univ _` and `Finset.sum_le_sum`. The upper sum equals `(∑ j, a j) * (ε/2) = ε/2` by `Finset.sum_mul`. For a convex-ball proof, `convex_closedBall w (ε/2)` and `Convex.sum_mem` require membership of **every** vector in the summation finset. The hypothesis supplies it only at nonzero weights, so that route first filters to active indices (or uses `Convex.finsum_mem` with its explicit nonzero-weight condition). The pointwise norm proof avoids this filtering. [Finite scalar action](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/BigOperators.lean#L37) · [Finite triangle inequality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/Basic.lean#L799) · [Convex sum and active-weight version](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Convex/Combination.lean#L214) · [Closed-ball convexity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Convex.lean#L70)

6. **Bound the replacement error.** Put `b j := torusPolynomial (p j) θ` and `B := ∑ j, b j • v j`. The identity `B - A = ∑ j, (b j - a j) • v j` follows from `sub_smul` and `Finset.sum_sub_distrib`. Each summand satisfies
   \[
     \|(b_j-a_j)\,v_j\| = |b_j-a_j|\,\|v_j\| \leq \eta\,M.
   \]
   Use `(hp j θ).le` and `norm_nonneg (v j)` for the first product bound, then `‖v j‖ ≤ M` and `hη.le` for the second. Apply `norm_sum_le` and the finite constant-sum equality on `Fin m` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`) to obtain `‖B - A‖ ≤ r * η * M`.

7. **Close the arithmetic without division by a sample count or norm.** Monotonicity of multiplication of nonnegative reals gives `r*M ≤ (r+1)*(M+1) = D`. Since `0 < D`, `(div_le_one₀ hD).2` gives `(r*M)/D ≤ 1`. Field arithmetic, cancelling only the positive denominators `4`, `r+1`, `M+1`, gives the identity
   \[
      r\eta M=\frac{r M}{D}\,\frac{\varepsilon}{4}.
   \]
   Multiply the bound by `ε/4 ≥ 0` to get `r * η * M ≤ ε/4`. Finally `B-w=(B-A)+(A-w)`, so the triangle inequality gives `‖B-w‖ ≤ ε/4 + ε/2 < ε`, using `hε`. This derivation allows the approximating trigonometric weights to have either sign and does all normalization with the initial partition. [Positive-denominator division comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L1159)

## Boundary cases and downstream use

For empty `P`, `AngularTorus P` is the singleton function space, so the cover, enumeration, partition and UT32 approximation still apply. The proof can use the same construction for every finite `P`. The denominators remain positive at `m=0`; no inverse of `m` is taken. A cover of the actual torus, which always has its zero element, in fact contains a center. No such nonemptiness proof or extra premise is needed for the estimate. At `M=0` the replacement error vanishes and the bound on the sample differences still treats the query value `w`. The target may be the zero space or an incomplete real normed space. The result establishes a norm bound in one chosen target and at one query angle after all scalar weights have been selected. Applying it in a prescribed fiber norm requires the caller's two displayed sample and variation bounds in that same norm. Construction of the physical rows and their uniform estimates remains with the original geometric work. [Manuscript approximation and attribution](TORUS_APPROXIMATION_REUSE_REVIEW.md)

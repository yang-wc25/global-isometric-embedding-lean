# The normalized integral of a continuous-center envelope

TeX 2987–2992 integrates over spatial centers with the chart density
`d⁻ⁿ dz`. This proposed source, `ContinuousCenterEnvelope.lean`, would
compute the exact mass of the polynomial majorant for this chart integral
and consume an almost-everywhere pointwise bound on an actual integrand.
The parent will check the live claims before registering implementation.

## Frozen proposal

```lean
open MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.NewBatch08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem packetWeight_normalized_center_integral
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : 0 < d)
    (x : E) (K : ℕ) (hK : Module.finrank ℝ E < K) :
    Integrable (fun p : E => (packetWeight d x p ^ K)⁻¹) μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ *
        (∫ p : E, (packetWeight d x p ^ K)⁻¹ ∂μ) =
          ∫ y : E, ((1 + ‖y‖) ^ K)⁻¹ ∂μ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem normalized_center_integral_norm_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : 0 < d)
    (x : E) (K : ℕ) (hK : Module.finrank ℝ E < K)
    (F : E → V) (hF : AEStronglyMeasurable F μ) {B : ℝ}
    (hB : ∀ᵐ p ∂μ, packetWeight d x p ^ K * ‖F p‖ ≤ B) :
    Integrable F μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ * ‖∫ p : E, F p ∂μ‖ ≤
        B * (∫ y : E, ((1 + ‖y‖) ^ K)⁻¹ ∂μ)

end CriticalEmbedding.NewBatch08
```

The Haar normalization is arbitrary and identical on both sides. In the
Euclidean chart take its ordinary Lebesgue volume. The constant on the
right depends on this normalization, E and K. The observer x and the
positive width d have disappeared. Nonnegativity of B need not be a
separate hypothesis: division of the given almost-everywhere estimate by
a strictly positive packet weight already bounds the norm by the proposed
majorant almost everywhere. Positive powers of d make the external factor
nonnegative independently of B. The complete real normed target gives the
actual Banach-valued Bochner integral.

When `Module.finrank ℝ E = 0`, the domain is a singleton and the
normalizing factor is `(d^0)⁻¹ = 1`. The reference mass equals the Haar
mass of that singleton, which need not have been normalized to one.
The uniform hypothesis `K > finrank ℝ E` includes every positive K in
this case and makes no claim that the threshold is necessary in dimension
zero.

## Existing primitives and proof

1. Set `g(y) = ((1+‖y‖)^K)⁻¹`. Mathlib
   `Analysis/SpecialFunctions/JapaneseBracket.lean:135`,
   `integrable_one_add_norm (μ := μ)`, supplies its integrability with
   real exponent `K`. Use `Real.rpow_neg` and `Real.rpow_natCast` to
   identify the displayed natural-power inverse. Finite dimensionality
   is an input to that theorem.
2. The equality `(packetWeight d x p ^ K)⁻¹ = g (d⁻¹ • (p-x))` follows
   from `norm_sub_rev`, `norm_smul`, `Real.norm_eq_abs` and `hd`.
   Mathlib `MeasureTheory/Measure/Haar/NormedSpace.lean`,
   `Integrable.comp_smul`, and `MeasureTheory/Group/Integral.lean`,
   `Integrable.comp_sub_right`, give integrability after dilation and
   translation.
3. **Reuse the pinned export's existing normalized Haar identity.**
   `GlobalEmbedding.Offline.scaledMomentKernel_integral` in
   `GlobalEmbedding/Offline/MomentKernel.lean:121` is valid for arbitrary
   scalar g and positive d. Its definition has exactly the factor
   `(d ^ Module.finrank ℝ E)⁻¹`. Move that scalar inside with
   `integral_const_mul`. Translate `p-x` by
   `MeasureTheory.integral_sub_right_eq_self`, then apply the existing
   normalized identity. Its proof already uses
   `Measure.integral_comp_inv_smul_of_nonneg`, including dimension zero.
4. For the second conclusion write `w(p) = (packetWeight d x p^K)⁻¹`.
   Divide the hypothesis by the strictly positive power to obtain
   `‖F(p)‖ ≤ B*w(p)` almost everywhere. `Integrable.const_mul` and
   `Integrable.mono'` (Mathlib `MeasureTheory/Function/L1Space/Integrable.lean:104`)
   prove absolute integrability. `norm_integral_le_of_norm_le`
   (Mathlib `MeasureTheory/Integral/Bochner/Basic.lean:985`) bounds the
   actual vector integral by the scalar majorant's integral. The first
   theorem now gives the precise stated price.

The interval-specific change-of-variable identities, a new Haar formula,
and any second general integration theory are unnecessary. The existing
JapaneseBracket, Haar.NormedSpace and MomentKernel objects are present at
the project pins; no external cache request was identified in the audit.

## Dependency boundary

The original Correction Q03.02 owns Taylor expansion of the complete mean
and its remainder. Q03.05 owns the comparison of the sampled and continuous
means by angular exactness and spatial Poisson/quadrature estimates. The
two proposed statements contain no angular law, Taylor expansion, cubature,
metric reconstruction, or comparison between two means. The W9 grid
counts and the earlier finite diagonal concern discrete center populations.

A W6h or W6k pointwise estimate can supply `hB` for a center-dependent
integrand after its measurability and uniform prices have been provided.
A measurable center restriction can be presented by an indicator in F.
The result estimates the integral of the supplied field. If F is an
observer jet, differentiation of the integrated field requires a separate
local domination and differentiation theorem. Neither proposed theorem
exchanges an observer derivative with an integral. This is one spatial-center
integration. Performing the paper's angular integration and summing over
windows would require corresponding measurable dependence, absolute
integrability and a uniform B; a Fubini exchange is a separate step.

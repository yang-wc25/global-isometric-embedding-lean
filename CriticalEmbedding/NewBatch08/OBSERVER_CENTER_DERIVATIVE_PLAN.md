# First observer derivative of the normalized spatial-center integral

The proposed source is `ObserverCenterDerivative.lean`, with one public
theorem. The integrand depends on the observer y and center p. The actual
observer derivative is obtained from the same field F before integration.
All integrals use a single additive Haar measure μ in one finite-dimensional
real coordinate space. The spatial density is the one in TeX 2987–2992.

```lean
open MeasureTheory

namespace CriticalEmbedding.NewBatch08

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalized_center_integral_hasFDerivAt_of_packet_bounds [CompleteSpace V]
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : 0 < d)
    (x₀ : E) (K : ℕ) (hK : Module.finrank ℝ E < K)
    {O : Set E} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (F : E → E → V) {A B : ℝ}
    (hFmeas : ∀ y ∈ O ∩ Metric.ball x₀ d, AEStronglyMeasurable (F y) μ)
    (hDmeas : AEStronglyMeasurable
      (fun p => fderiv ℝ (fun y => F y p) x₀) μ)
    (hA : ∀ᵐ p ∂μ, packetWeight d x₀ p ^ K * ‖F x₀ p‖ ≤ A)
    (hDB : ∀ᵐ p ∂μ, ∀ y ∈ O ∩ Metric.ball x₀ d,
      DifferentiableAt ℝ (fun z => F z p) y ∧
      packetWeight d y p ^ K * (d * ‖fderiv ℝ (fun z => F z p) y‖) ≤ B) :
    let D : E → E →L[ℝ] V := fun p => fderiv ℝ (fun y => F y p) x₀
    let c : ℝ := (d ^ Module.finrank ℝ E)⁻¹
    let M : E → V := fun y => c • (∫ p : E, F y p ∂μ)
    Integrable D μ ∧ HasFDerivAt M (c • (∫ p : E, D p ∂μ)) x₀ ∧
      d * ‖fderiv ℝ M x₀‖ ≤ B * (∫ t : E, ((1 + ‖t‖)^K)⁻¹ ∂μ)

end CriticalEmbedding.NewBatch08
```

The neighborhood `U = O ∩ Metric.ball x₀ d` is open and contains x₀.
There is one exceptional set of centers for the derivative and derivative
bound on **all** of U. Measurability of `F y` is required for each y there;
strong measurability of the derivative as a function of p is needed only
at x₀. The zero-order envelope concerns the base observation x₀. There is
no assumption on the integral's derivative or its price. The explicit
complete target makes both the integral of F and the operator-valued
integral actual Banach-valued Bochner integrals.

## Proof and reuse

1. At x₀, apply `normalized_center_integral_norm_le` to F(x₀,·) with
   hA to obtain its integrability. Restrict the common differentiation
   event hDB to x₀. Division by d gives the raw price `B/d` on the norm
   of the actual derivative D. The same normalized-center theorem at
   codomain `E →L[ℝ] V` gives integrability of D and the bound
   `c * ‖∫ D‖ ≤ (B/d) * C`, where C is the displayed reference mass.
2. For y in U, `packetWeight d y x₀ ≤ 2` follows from `dist y x₀ < d`.
   Use the already proved `packetWeight_triangle hd x₀ y p` to get
   `W(x₀,p) ≤ 2 W(y,p)`. Raise to K and multiply by the nonnegative
   scaled derivative norm. On the common event in hDB this gives
   `‖D(y,p)‖ ≤ ((2^K * B)/d) * (W(x₀,p)^K)⁻¹` for every y in U.
   `packetWeight_normalized_center_integral` and `Integrable.const_mul`
   give integrability of this single dominating function of p.
3. Apply Mathlib `Mathlib/Analysis/Calculus/ParametricIntegral.lean:206`,
   `hasFDerivAt_integral_of_dominated_of_fderiv_le`, with this U, this
   dominator, and the actual derivatives
   `fun y p => fderiv ℝ (fun z => F z p) y`. It already proves the valid
   interchange of one observer derivative with the spatial integral.
   `HasFDerivAt.const_smul` (`FDeriv/Add.lean:65`) supplies the unchanged
   normalization c. Its `.fderiv` equality and the endpoint bound in
   step 1 give `d * ‖fderiv ℝ M x₀‖ ≤ B*C`. The factor `2^K` paid for
   local uniform domination occurs only in step 2.

## Existing higher-order interfaces and scope

Mathlib's general first-order dominated-integral lemma is the direct
input. The interval variants in `ParametricIntervalIntegral` integrate
over a real interval. The pinned export's
`GlobalEmbedding.Paper.contDiffOn_compact_parameter_integral` in
`MatrixSmoothCompactParameterIntegral.lean:28` proves higher regularity
for a jointly smooth integrand on the fixed compact period `[0,1]`.
The imported Sphere Eversion theorem `contDiff_parametric_integral_of_contDiff`
also integrates over compact real intervals. The original
`Installation.CompactIntegralJets.integral_hasFDerivAt` and
`integral_material_jet_bound` use the interval parameter. The pinned
`GlobalEmbedding.Offline.contDiffOn_compactIntegral` and
`hasFDerivAt_compactIntegral` allow finite-dimensional centers but
require a common compact set outside which the joint family vanishes.
`CollarGaussianEntireExtension` and `MatrixAngleMomentCalculus` use
particular Gaussian and matrix integrands. None of these gives the proposed noncompact center endpoint
from moving packet weights at one spatial observation.

Original Correction Q03.02 includes the full physical Hermitian mean, its
Taylor coefficients and remainder. Original Q03.05 compares sampled and
continuous means. Here F is a supplied integrand with explicit local data
and one spatial-center integral. Physical identification, parameter and
angular regularity, summing windows, transport, quadrature, Fubini and
higher observer derivatives are separate steps. No implementation begins
before the parent's claim review.

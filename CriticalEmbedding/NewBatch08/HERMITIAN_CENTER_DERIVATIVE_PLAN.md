# First derivative of the actual half-Hermitian center-cutoff mean

The proposed source is `HermitianCenterDerivative.lean` with one public
theorem. For fixed center p, the two Schwartz slots are evaluated at the
observer y. One measurable center set S and one scalar cutoff χ are kept
fixed as y varies. The actual field in the center integral contains the
half-Hermitian contraction and its scalar outer-cutoff defect.

```lean
open MeasureTheory
open scoped SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem halfHermitianKernel_centerIntegral_cutoff_hasFDerivAt
    (μ : Measure E) [μ.IsAddHaarMeasure] {O S : Set E}
    (hO : IsOpen O) (hS : MeasurableSet S) (x₀ : E) (hx₀ : x₀ ∈ O)
    {d ell R A Af Ag : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (hAf₀ : 0 ≤ Af) (hAg₀ : 0 ≤ Ag)
    (χ : E → ℝ) (f g : E → 𝓢(E, EuclideanSpace ℂ ι))
    (K N : ℕ) (hK : Module.finrank ℝ E < K) (hχ : ContDiffOn ℝ 1 χ O)
    (hsite : ∀ᵐ p ∂μ.restrict S,
      Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R) ∧
      schwartzPacketPrice (K+N) 1 (f p) ≤ Af ∧
      schwartzPacketPrice 0 1 (g p) ≤ Ag ∧
      ∀ y ∈ O ∩ Metric.ball x₀ d, y ∉ Metric.ball p R → ∀ i ≤ 1,
        ell^i * ‖iteratedFDeriv ℝ i (fun z => χ z - 1) y‖ ≤ A) :
    let L : E → E → ℝ := fun y p => (χ y - 1) * ((1/2 : ℝ) *
      hermitianReal (centeredProfile d p (f p) y) (centeredProfile d p (g p) y))
    (∀ y ∈ O ∩ Metric.ball x₀ d, AEStronglyMeasurable (L y) (μ.restrict S)) →
    AEStronglyMeasurable (fun p => fderiv ℝ (fun z => L z p) x₀) (μ.restrict S) →
    let D : E → E →L[ℝ] ℝ := fun p => fderiv ℝ (fun z => L z p) x₀
    let c : ℝ := (d ^ Module.finrank ℝ E)⁻¹
    let M : E → ℝ := fun y => c * (∫ p in S, L y p ∂μ)
    IntegrableOn D S μ ∧ HasFDerivAt M (c • (∫ p in S, D p ∂μ)) x₀ ∧
      d * ‖fderiv ℝ M x₀‖ ≤
        ((d/R)^N * ((2:ℝ)^1 * A * (((2:ℝ)^1 * (Af*Ag)) / 2))) *
          (∫ t : E, ((1 + ‖t‖)^K)⁻¹ ∂μ)

end CriticalEmbedding.NewBatch08
```

The restricted-measure site event has a single exceptional null set
independent of y. The only raw prices are the two given Schwartz profile
seminorms and the cutoff's exterior scalar grades 0 and 1. The two
measurability arrows refer to the displayed L and its actual observer
derivative. The support and families may be merely measurable in the center.
Neither differentiability prices nor continuity in p are implicit assumptions.

| Node | Existing input | Construction |
| --- | --- | --- |
| Observer regularity | `centeredProfile_contDiff`, `hermitianReal_eq_inner`, `hχ` | For every fixed p, the product y ↦ L(y,p) is C¹ on O. The same χ is used at every center. |
| Two pointwise grades | W6h `halfHermitianKernel_cutoff_defect_jet_le` with J=1 and j=0,1 | Base value and normalized first derivative share the displayed price. `norm_iteratedFDeriv_zero` and `norm_iteratedFDeriv_one` give the norm of the value and the norm of the actual fderiv. Each of the two profile ceilings is on the same site event. |
| Fixed S | `ae_restrict_iff'`, `aestronglyMeasurable_indicator_iff`, `integrable_indicator_iff`, `integral_indicator` for measurable S | Apply the full-Haar theorem to `fun y => S.indicator (L y)`. At any fixed p in S, the whole observer function equals that of L; outside S it is identically zero. Thus its actual derivative is exactly `S.indicator` of the true derivative, with no moving-set term. |
| Actual derivative | `normalized_center_integral_hasFDerivAt_of_packet_bounds` | Use the common center event for every y in the observation neighborhood. Express the resulting integral with the same S and c. Its endpoint price keeps the 1/2 and the factor `(d/R)^N`; the local comparison factor `2^K` stays internal. |

The earlier `halfHermitianKernel_centerIntegral_cutoff_jet_le` integrates a
fixed observer jet. It does not identify the derivative of the mean. The
new single endpoint uses the separate generic derivative-interchange proof
and W6h, without a new parametric-integral proof. With grade one, both
product constants are displayed as `2^1` to retain the exact half from the
Hermitian component. The site set, observer cutoff, slots, integration
measure, and width stay identical in the value, derivative and estimate.

This concerns one chart's real kernel component and spatial-center
integration. It does not identify f and g with the complete physical
velocities, transport a tensor, integrate over angles, sum charts, or
perform the original Q03.02 Taylor expansion or Q03.05 quadrature.

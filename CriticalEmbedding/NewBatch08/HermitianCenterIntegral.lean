import CriticalEmbedding.NewBatch08.ContinuousCenterEnvelope
import CriticalEmbedding.NewBatch08.HermitianKernelCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One center integral of the actual outer-cutoff kernel jet

The fixed observation cutoff is shared by every selected center. The two
actual profile prices give absolute integrability of its half-Hermitian
defect and a normalized integral bound. This estimates the integral of a
fixed observer jet; exchanging observer differentiation and integration
requires a separate local domination argument.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The same fixed outer cutoff has a normalized, absolutely integrable
center defect, with the actual half-Hermitian and derivative-scale factors. -/
theorem halfHermitianKernel_centerIntegral_cutoff_jet_le
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {O S : Set E} (hO : IsOpen O) (hS : MeasurableSet S)
    {x : E} (hx : x ∈ O) {d ell R A Af Ag : ℝ}
    (hd : 0 < d) (hdell : d ≤ ell) (hR : 0 < R)
    (hA₀ : 0 ≤ A) (hAf₀ : 0 ≤ Af) (hAg₀ : 0 ≤ Ag)
    (χ : E → ℝ) (f g : E → 𝓢(E, EuclideanSpace ℂ ι))
    (K N J j : ℕ) (hK : Module.finrank ℝ E < K) (hj : j ≤ J)
    (hχ : ContDiffOn ℝ J χ O)
    (hone : ∀ p ∈ S, Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : ∀ p ∈ S, x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (hf : ∀ p ∈ S, schwartzPacketPrice (K+N) J (f p) ≤ Af)
    (hg : ∀ p ∈ S, schwartzPacketPrice 0 J (g p) ≤ Ag)
    (hQ : AEStronglyMeasurable
      (fun p => iteratedFDeriv ℝ j
        (fun y => (χ y - 1) * ((1/2 : ℝ) *
          hermitianReal (centeredProfile d p (f p) y)
            (centeredProfile d p (g p) y))) x) (μ.restrict S)) :
    let Q := fun p => iteratedFDeriv ℝ j
      (fun y => (χ y - 1) * ((1/2 : ℝ) *
        hermitianReal (centeredProfile d p (f p) y)
          (centeredProfile d p (g p) y))) x
    IntegrableOn Q S μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ * (d^j * ‖∫ p in S, Q p ∂μ‖) ≤
        ((d/R)^N * (2^J * A * ((2^J * (Af*Ag))/2))) *
          (∫ y : E, ((1 + ‖y‖)^K)⁻¹ ∂μ) := by
  classical
  let Q := fun p => iteratedFDeriv ℝ j
    (fun y => (χ y - 1) * ((1/2 : ℝ) *
      hermitianReal (centeredProfile d p (f p) y)
        (centeredProfile d p (g p) y))) x
  let C : ℝ := (d/R)^N * (2^J * A * ((2^J * (Af*Ag))/2))
  change IntegrableOn Q S μ ∧
    (d ^ Module.finrank ℝ E)⁻¹ * (d^j * ‖∫ p in S, Q p ∂μ‖) ≤
      C * (∫ y : E, ((1 + ‖y‖)^K)⁻¹ ∂μ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hprice (m i : ℕ) (v : 𝓢(E, EuclideanSpace ℂ ι)) :
      0 ≤ schwartzPacketPrice m i v := by
    unfold schwartzPacketPrice
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  have hpoint (p : E) (hp : p ∈ S) :
      packetWeight d x p ^ K * (d^j * ‖Q p‖) ≤ C := by
    have h := halfHermitianKernel_cutoff_defect_jet_le hO hx hd hdell hR hA₀
      p χ (f p) (g p) K N J hχ (hone p hp) (hA p hp) j hj
    change packetWeight d x p ^ K * (d^j * ‖Q p‖) ≤ _ at h
    apply h.trans
    dsimp [C]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hd.le hR.le) N)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^J) hA₀)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 : ℝ)^J)
    exact mul_le_mul (hf p hp) (hg p hp) (hprice 0 J (g p)) hAf₀
  have hmeas : AEStronglyMeasurable (S.indicator Q) μ :=
    (aestronglyMeasurable_indicator_iff hS).mpr hQ
  have henvelope (p : E) :
      packetWeight d x p ^ K * ‖S.indicator Q p‖ ≤ C / d^j := by
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      apply (le_div_iff₀ (pow_pos hd j)).mpr
      calc
        (packetWeight d x p ^ K * ‖Q p‖) * d^j =
            packetWeight d x p ^ K * (d^j * ‖Q p‖) := by ring
        _ ≤ C := hpoint p hp
    · rw [Set.indicator_of_notMem hp, norm_zero, mul_zero]
      exact div_nonneg hC (pow_nonneg hd.le j)
  obtain ⟨hint, hbound⟩ := normalized_center_integral_norm_le μ hd x K hK
    (S.indicator Q) hmeas (Filter.Eventually.of_forall henvelope)
  refine ⟨(integrable_indicator_iff hS).mp hint, ?_⟩
  rw [integral_indicator hS] at hbound
  calc
    (d ^ Module.finrank ℝ E)⁻¹ * (d^j * ‖∫ p in S, Q p ∂μ‖) =
        d^j * ((d ^ Module.finrank ℝ E)⁻¹ * ‖∫ p in S, Q p ∂μ‖) := by ring
    _ ≤ d^j * ((C/d^j) * (∫ y : E, ((1 + ‖y‖)^K)⁻¹ ∂μ)) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hd.le j)
    _ = ((C/d^j) * d^j) * (∫ y : E, ((1 + ‖y‖)^K)⁻¹ ∂μ) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (pow_pos hd j).ne']

#print axioms halfHermitianKernel_centerIntegral_cutoff_jet_le

end CriticalEmbedding.NewBatch08

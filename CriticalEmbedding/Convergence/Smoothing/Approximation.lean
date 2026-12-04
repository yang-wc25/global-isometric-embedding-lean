import CriticalEmbedding.Convergence.Smoothing.MomentCancellation
import CriticalEmbedding.Convergence.Smoothing.ConvolutionBounds

/-!
Actual differentiated smoothing errors for the same signed kernel.
The derivative remainder bound is produced by Taylor's theorem, and the
source derivative order is the exact sum of the observation and Taylor
orders. TeX 3541–3556; the chart partition and tensor transport are separate.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Apply the actual Taylor remainder to the already differentiated source.
The same local integral computes the derivative of the original smoother. -/
theorem nativeConvolution_jet_error_le {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (hmass : (∫ y, K y ∂μ) = 1)
    (r n j : ℕ) (hnr : n ≤ r)
    (hmoment : ∀ k : ℕ, 0 < k → k ≤ r →
      ∀ P : E → ℝ, Continuous P →
        (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x ∂μ) = 0)
    {b : ℝ} (hb : 0 < b) {f : E → F} {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, ∀ t ∈ Icc (0 : ℝ) 1,
      x - t • (b • y) ∈ V) {x : E} (hx : x ∈ U) (B : ℝ)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (n + 1 + j) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x - iteratedFDeriv ℝ j f x‖ ≤
      (B * b ^ (n + 1) / (n.factorial : ℝ)) *
        ∫ y, |K y| * ‖y‖ ^ (n + 1) ∂μ := by
  have hsamples : ∀ z ∈ U, ∀ y ∈ tsupport K, z - b • y ∈ V := by
    intro z hz y hy
    simpa only [one_smul] using hbuffer z hz y hy 1 (by simp)
  rw [nativeConvolution_eq_signedSmoothing μ K hb f,
    signedSmoothing_iteratedFDeriv_source_on μ hK hc hU hV hf b hsamples j hx]
  have h := kernel_smoothing_error_le μ hK.continuous hc hmass r n hnr hmoment
    (u := iteratedFDeriv ℝ j f) x b B
    (by
      intro y hy t ht
      have hjet : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j f) (x - t • (b • y)) :=
        (hf.contDiffAt (hV.mem_nhds (hbuffer x hx y hy t ht))).iteratedFDeriv_right
          (by simp)
      exact hjet.of_le (by simp))
    (by
      intro y hy t ht
      rw [norm_iteratedFDeriv_iteratedFDeriv]
      exact hB _ (hbuffer x hx y (subset_tsupport K hy) t ht))
  simpa only [signedSmoothing, abs_of_pos hb] using h

/-- Unit support and the same absolute-integral budget give a uniform
constant for the differentiated remainder. The only source norm is of order
`n + 1 + j`, exactly the order supplied to Taylor's theorem. -/
theorem nativeConvolution_jet_error_le_L1 {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (hmass : (∫ y, K y ∂μ) = 1)
    (hball : tsupport K ⊆ Metric.ball (0 : E) 1)
    (r n j : ℕ) (hnr : n ≤ r)
    (hmoment : ∀ k : ℕ, 0 < k → k ≤ r →
      ∀ P : E → ℝ, Continuous P →
        (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x ∂μ) = 0)
    {b : ℝ} (hb : 0 < b) {f : E → F} {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, ∀ t ∈ Icc (0 : ℝ) 1,
      x - t • (b • y) ∈ V) {x : E} (hx : x ∈ U) {B L : ℝ}
    (hB0 : 0 ≤ B) (hL : (∫ y, |K y| ∂μ) ≤ L)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (n + 1 + j) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x - iteratedFDeriv ℝ j f x‖ ≤
      (B * b ^ (n + 1) / (n.factorial : ℝ)) * L := by
  apply (nativeConvolution_jet_error_le μ hK hc hmass r n j hnr hmoment
    hb hU hV hf hbuffer hx B hB).trans
  exact mul_le_mul_of_nonneg_left ((kernel_radial_moment_le μ hK.continuous hc hball _).trans hL)
    (by positivity)

/-- The top derivative of a low-order approximation uses a direct bound,
as the manuscript explicitly does when the Taylor exponent is zero. -/
theorem nativeConvolution_jet_error_direct {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    {f : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V)
    (j : ℕ) {x : E} (hx : x ∈ U) (hxV : x ∈ V) (B : ℝ)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ j f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x - iteratedFDeriv ℝ j f x‖ ≤
      ((∫ y, |K y| ∂μ) + 1) * B := by
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x‖ +
        ‖iteratedFDeriv ℝ j f x‖ := norm_sub_le _ _
    _ ≤ (∫ y, |K y| ∂μ) * B + B :=
      add_le_add (nativeConvolution_iteratedFDeriv_le μ hK hc hb hU hV hf hbuffer j hx B hB)
        (hB x hxV)
    _ = _ := by ring

#print axioms nativeConvolution_jet_error_le
#print axioms nativeConvolution_jet_error_le_L1
#print axioms nativeConvolution_jet_error_direct

end CriticalEmbedding.Convergence.Smoothing

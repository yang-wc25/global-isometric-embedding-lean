import CriticalEmbedding.Convergence.Smoothing.UnifiedEstimates

/-!
Removing the genuine outer cutoff inside its plateau.

The identity is first proved for the actual integrals and then for their
entire germs, so observation derivatives never see an artificial cutoff
error. This is the last sentence of TeX 3556, before partition derivatives.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The outer cutoff disappears from the actual convolution at a buffered
point. This identity does not need any regularity outside that buffer. -/
theorem nativeConvolution_cutoff_eq (K : E → ℝ) {b : ℝ} (hb : 0 < b)
    (θ : E → ℝ) (f : E → F) {V : Set E}
    (hθ : ∀ z ∈ V, θ z = 1) (x : E)
    (hbuffer : ∀ y ∈ tsupport K, x - b • y ∈ V) :
    nativeConvolution μ K b (fun z => θ z • f z) x = nativeConvolution μ K b f x := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb,
    nativeConvolution_eq_signedSmoothing μ K hb]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : K y = 0
  · simp [hy]
  · rw [hθ _ (hbuffer y (subset_tsupport K hy)), one_smul]

/-- The same equality holds on an open neighborhood. It therefore identifies
all observation jets of the actual compact extension with the unmodified
local source convolution. -/
theorem nativeConvolution_cutoff_jet_eq (K : E → ℝ) {b : ℝ} (hb : 0 < b)
    (θ : E → ℝ) (f : E → F) {U V : Set E} (hU : IsOpen U)
    (hθ : ∀ z ∈ V, θ z = 1)
    (hbuffer : ∀ z ∈ U, ∀ y ∈ tsupport K, z - b • y ∈ V)
    (j : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ j (nativeConvolution μ K b (fun z => θ z • f z)) x =
      iteratedFDeriv ℝ j (nativeConvolution μ K b f) x := by
  have heq : nativeConvolution μ K b (fun z => θ z • f z) =ᶠ[𝓝 x]
      nativeConvolution μ K b f := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact nativeConvolution_cutoff_eq μ K hb θ f hθ z (hbuffer z hz)
  exact (heq.iteratedFDeriv ℝ j).eq_of_nhds

variable [CompleteSpace F]

/-- The Taylor estimate now applies to the actual outer-cutoff input used
by chart smoothing, while the source bound concerns the unmodified tensor
components only. -/
theorem buffered_tensor_error (d M i : ℕ) (hi : i ≤ M) {b : ℝ} (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hθ : ∀ z ∈ V, θ z = 1) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ M f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ i
        (nativeConvolution volume (smoothingKernel d M) b (fun z => θ z • f z)) x -
      iteratedFDeriv ℝ i f x‖ ≤ 3 * B * b ^ (M - i) := by
  rw [nativeConvolution_cutoff_jet_eq volume _ hb θ f hU hθ
    (by
      intro z hz y hy
      simpa only [one_smul] using hbuffer z hz y hy 1 (by simp)) i hx]
  exact smoothingKernel_tensor_error d M i hi hb hU hV hUV hf hbuffer hx hB0 hB

/-- The actual displacement convolution retains its M+2-i power after
removing the cutoff on the entire sampled neighborhood. -/
theorem buffered_displacement_error (d M i : ℕ) (hi : i ≤ M) {b : ℝ} (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hθ : ∀ z ∈ V, θ z = 1)
    (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (M + 3) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ (i + 1)
        (nativeConvolution volume (smoothingKernel d M) b (fun z => θ z • f z)) x -
      iteratedFDeriv ℝ (i + 1) f x‖ ≤ 2 * B * b ^ (M + 2 - i) := by
  rw [nativeConvolution_cutoff_jet_eq volume _ hb θ f hU hθ
    (by
      intro z hz y hy
      simpa only [one_smul] using hbuffer z hz y hy 1 (by simp)) (i+1) hx]
  exact smoothingKernel_displacement_error d M i hi hb hU hV hf hbuffer hx hB0 hB

#print axioms nativeConvolution_cutoff_eq
#print axioms nativeConvolution_cutoff_jet_eq
#print axioms buffered_tensor_error
#print axioms buffered_displacement_error

end CriticalEmbedding.Convergence.Smoothing

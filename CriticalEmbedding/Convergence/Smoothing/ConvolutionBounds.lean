import CriticalEmbedding.Convergence.Smoothing.KernelScaling
import GlobalEmbedding.Offline.LocalKernelGain

/-! The actual convolution of the signed kernel in TeX 3440–3455.
The output domain may be smaller than the domain of the source estimate. -/

noncomputable section
open GlobalEmbedding.Offline MeasureTheory Set Filter
open scoped BigOperators ContDiff Convolution Topology

namespace CriticalEmbedding.Convergence.Smoothing

universe u

/-- TeX 3664–3670. In physical coordinates the actual displacement is obtained
from the native displacement V by the fixed target factor s*μ and inverse
dilation of the source. This is the exact derivative cost in one affine chart. -/
theorem physicalIncrement_jet_norm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : ℕ) (V : X → Y) (hV : ContDiff ℝ j V)
    (center x : X) {s μ : ℝ} (hs : 0 < s) (hμ : 0 ≤ μ) :
    ‖iteratedFDeriv ℝ j (fun z => (s * μ) • V (s⁻¹ • (z - center))) x‖ =
      (s * μ * (s⁻¹)^j) * ‖iteratedFDeriv ℝ j V (s⁻¹ • (x - center))‖ := by
  let W := fun z : X => (s * μ) • V (s⁻¹ • z)
  have hcomp : ContDiff ℝ j (fun z : X => V (s⁻¹ • z)) :=
    hV.comp (contDiff_const.smul contDiff_id)
  change ‖iteratedFDeriv ℝ j (fun z => W (z - center)) x‖ = _
  rw [iteratedFDeriv_comp_sub]
  dsimp only [W]
  rw [iteratedFDeriv_const_smul_apply' hcomp.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hV]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le hμ),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) j), mul_assoc]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Native-coordinate convolution with the normalized kernel at positive width. -/
def nativeConvolution (K : E → ℝ) (b : ℝ) (f : E → F) : E → F :=
  scaledMomentKernel b K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f

theorem nativeConvolution_eq_signedSmoothing (K : E → ℝ) {b : ℝ} (hb : 0 < b)
    (f : E → F) : nativeConvolution μ K b f = signedSmoothing μ K b f := by
  funext x
  exact convolution_scaledMomentKernel_eq_signedSmoothing μ K f hb x

/-- Recentring a physical chart and dilating its source by s changes the native
width b to the physical width s*b. The fixed target normalization is carried
through exactly once. This identity is in one vector chart with its fixed
trivialization, for the same source function and template on both sides. -/
theorem nativeConvolution_affine_transport (K : E → ℝ) (f : E → F) (center x : E)
    (a : ℝ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    nativeConvolution μ K b (fun y => a • f (center + s • y)) x =
      a • nativeConvolution μ K (s * b) f (center + s • x) := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb,
    nativeConvolution_eq_signedSmoothing μ K (mul_pos hs hb)]
  unfold signedSmoothing
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with y
  have harg : center + s • (x - b • y) = (center + s • x) - (s * b) • y := by
    rw [smul_sub, smul_smul, add_sub_assoc]
  rw [harg, smul_comm (K y) a]

omit [FiniteDimensional ℝ E] in
/-- The Bochner integrand in the fixed-template coordinates is integrable whenever
the sampled points lie in the domain of continuity of the source. -/
theorem sampled_integrable {K : E → ℝ} (hK : Continuous K) (hc : HasCompactSupport K)
    {f : E → F} {V : Set E} (hV : IsOpen V) (hf : ContinuousOn f V)
    (b : ℝ) (x : E) (hbuffer : ∀ y ∈ tsupport K, x - b • y ∈ V) :
    Integrable (fun y => K y • f (x - b • y)) μ := by
  have hcont : Continuous (fun y => K y • f (x - b • y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport K
    · have hs : ContinuousAt (fun t : E => x - b • t) y :=
        (continuous_const.sub (continuous_const.smul continuous_id)).continuousAt
      have hg : ContinuousAt f (x - b • y) := hf.continuousAt (hV.mem_nhds (hbuffer y hy))
      exact hK.continuousAt.smul (hg.comp (f := fun t : E => x - b • t) hs)
    · have hz : (fun t : E => K t • f (x - b • t)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with t ht
        change K t = 0 at ht
        simp [ht]
      exact continuousAt_const.congr_of_eventuallyEq hz
  exact hcont.integrable_of_hasCompactSupport
    (show HasCompactSupport (K • (fun y => f (x - b • y))) from hc.smul_right)

omit [FiniteDimensional ℝ E] in
/-- A source bound on the sampled part of one chart controls the actual value.
The proof integrates the absolute kernel against the bound. -/
theorem sampled_integral_norm_le {K : E → ℝ} (hK : Continuous K) (hc : HasCompactSupport K)
    {u : E → F} (b : ℝ) (x : E) (B : ℝ)
    (hB : ∀ y ∈ tsupport K, ‖u (x - b • y)‖ ≤ B) :
    ‖∫ y, K y • u (x - b • y) ∂μ‖ ≤ (∫ y, |K y| ∂μ) * B := by
  have hi : Integrable (fun y => |K y| * B) μ :=
    (hK.integrable_of_hasCompactSupport hc).norm.mul_const B
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [] with y
  by_cases hy : K y = 0
  · simp [hy]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB y (subset_tsupport K hy)) (abs_nonneg _)

theorem nativeConvolution_value_le {K : E → ℝ} (hK : Continuous K) (hc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) {f : E → F} (x : E) (B : ℝ)
    (hB : ∀ y ∈ tsupport K, ‖f (x - b • y)‖ ≤ B) :
    ‖nativeConvolution μ K b f x‖ ≤ (∫ y, |K y| ∂μ) * B := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb f]
  exact sampled_integral_norm_le μ hK hc b x B hB

/-- Source smoothness on a buffer gives smoothness of the actual output on the inner chart. -/
theorem nativeConvolution_contDiffOn {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) {f : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V) :
    ContDiffOn ℝ ∞ (nativeConvolution μ K b f) U := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb f]
  exact signedSmoothing_contDiffOn μ hK hc hU hV hf b hbuffer

variable [CompleteSpace F]

/-- At any derivative order the observation derivatives can all be placed on
the buffered input. No derivative of the kernel appears in the constant. -/
theorem nativeConvolution_iteratedFDeriv_le {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    {f : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V)
    (j : ℕ) {x : E} (hx : x ∈ U) (B : ℝ)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ j f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x‖ ≤ (∫ y, |K y| ∂μ) * B := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb f,
    signedSmoothing_iteratedFDeriv_source_on μ hK hc hU hV hf b hbuffer j hx]
  exact sampled_integral_norm_le μ hK.continuous hc b x B
    (fun y hy => hB _ (hbuffer x hx y hy))

/-- A uniform bound on all observed derivatives through order k, in particular k=3.
The assumptions bound derivatives of the input and the absolute integral of the chosen kernel. -/
theorem nativeConvolution_low_jet_le {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    {f : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V)
    (k : ℕ) {B L : ℝ} (hB0 : 0 ≤ B) (hL : (∫ y, |K y| ∂μ) ≤ L)
    (hB : ∀ j ≤ k, ∀ z ∈ V, ‖iteratedFDeriv ℝ j f z‖ ≤ B) :
    ∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) x‖ ≤ L * B := by
  intro j hj x hx
  exact (nativeConvolution_iteratedFDeriv_le μ hK hc hb hU hV hf hbuffer j hx B (hB j hj)).trans
    (mul_le_mul_of_nonneg_right hL hB0)

/-- TeX 3450–3455: keep the base derivatives on the source and put only the
additional derivatives on the scaled kernel. Choosing base 3 or 0 gives
the two displayed orders of the manuscript for localized Euclidean inputs. -/
theorem nativeConvolution_shifted_gain {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    {f : E → F} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V)
    (base j : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ base f z‖ ≤ B) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ (j + base) (nativeConvolution μ K b f) x‖ ≤
      B * (b⁻¹)^j * ∫ y, ‖iteratedFDeriv ℝ j K y‖ ∂μ := by
  rw [nativeConvolution_eq_signedSmoothing μ K hb f]
  exact signedSmoothing_local_shifted_gain μ hK hc hU hV hf hb hbuffer base j B hB0 hB hx

/-- At each elected moment order, choose one kernel and hence its full list of
derivative-integral constants before choosing a width, a source or a chart.
Its C³ bound is at most 2. For either a tensor component (base=0) or a position
component (base=3), each additional derivative costs one inverse width. -/
theorem exists_uniform_C3_convolution_kernel (d M : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧ tsupport K ⊆ Metric.ball 0 1 ∧
      (∫ y, |K y|) ≤ 1 + ((1 : ℝ) / 2) ^ M ∧
      (∀ j : ℕ, Integrable (fun y => ‖iteratedFDeriv ℝ j K y‖)) ∧
      (∀ b : ℝ, 0 < b →
        (∫ y, scaledMomentKernel b K y) = 1 ∧
        (∀ α : Fin d → ℕ, 0 < ∑ i, α i → (∑ i, α i) ≤ M + 2 →
          (∫ y, coordinateMonomial α y * scaledMomentKernel b K y) = 0)) ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
      ∀ (b : ℝ), 0 < b → ∀ (f : EuclideanSpace ℝ (Fin d) → G)
        (U V : Set (EuclideanSpace ℝ (Fin d))), IsOpen U → IsOpen V →
        ContDiffOn ℝ ∞ f V → (∀ x ∈ U, ∀ y ∈ tsupport K, x - b • y ∈ V) →
        (∀ B : ℝ, 0 ≤ B → (∀ j ≤ 3, ∀ z ∈ V, ‖iteratedFDeriv ℝ j f z‖ ≤ B) →
          ∀ j ≤ 3, ∀ x ∈ U,
            ‖iteratedFDeriv ℝ j (nativeConvolution volume K b f) x‖ ≤ 2 * B) ∧
        (∀ (base j : ℕ) (B : ℝ), 0 ≤ B → (∀ z ∈ V, ‖iteratedFDeriv ℝ base f z‖ ≤ B) →
          ∀ x ∈ U, ‖iteratedFDeriv ℝ (j + base) (nativeConvolution volume K b f) x‖ ≤
            B * (b⁻¹)^j * ∫ y, ‖iteratedFDeriv ℝ j K y‖) := by
  obtain ⟨K, hs, hc, hball, hcost, hscale⟩ := exists_kernel_for_all_widths d M
  have hint (j : ℕ) : Integrable (fun y => ‖iteratedFDeriv ℝ j K y‖) := by
    have hj : Continuous (iteratedFDeriv ℝ j K) := ContDiff.continuous_iteratedFDeriv (by simp) hs
    exact (hj.integrable_of_hasCompactSupport (hc.iteratedFDeriv j)).norm
  refine ⟨K, hs, hc, hball, hcost, hint, fun b hb => ⟨(hscale b hb).2.1, (hscale b hb).2.2.2⟩, ?_⟩
  intro G _ _ _ b hb f U V hU hV hf hbuffer
  constructor
  · intro B hB0 hB
    have hpow : ((1 : ℝ) / 2) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcost' : (∫ y, |K y|) ≤ 2 := by linarith
    exact nativeConvolution_low_jet_le volume hs hc hb hU hV hf hbuffer 3 hB0 hcost' hB
  · intro base j B hB0 hB x hx
    exact nativeConvolution_shifted_gain volume hs hc hb hU hV hf hbuffer base j hB0 hB hx

#print axioms physicalIncrement_jet_norm
#print axioms nativeConvolution_eq_signedSmoothing
#print axioms sampled_integral_norm_le
#print axioms nativeConvolution_affine_transport
#print axioms sampled_integrable
#print axioms nativeConvolution_contDiffOn
#print axioms nativeConvolution_value_le
#print axioms nativeConvolution_iteratedFDeriv_le
#print axioms nativeConvolution_low_jet_le
#print axioms nativeConvolution_shifted_gain
#print axioms exists_uniform_C3_convolution_kernel

end CriticalEmbedding.Convergence.Smoothing
end

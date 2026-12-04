import CriticalEmbedding.Convergence.Smoothing.ChartApproximationBounds
import CriticalEmbedding.Convergence.Smoothing.ChartTensorBounds

/-! Higher derivatives of one actual ambient displacement smoothed by a finite
native chart partition, from the unmodified displacement's first three jets. -/

noncomputable section
open Set Function MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open scoped Topology ContDiff Convolution BigOperators
namespace CriticalEmbedding.Convergence.Smoothing

variable {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- All lower terms in a composition or Leibniz expansion can be priced at
the elected derivative gain. Split order j into min(j,base) derivatives on
the actual source and the remaining derivatives on the one kernel. -/
theorem nativeConvolution_all_jet_gain (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hbuf : ∀ w ∈ U, ∀ y ∈ tsupport K, w-b•y ∈ V)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f V) (base extra : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hsource : ∀ a ≤ base, ∀ w ∈ V, ‖iteratedFDeriv ℝ a f w‖ ≤ B)
    (j : ℕ) (hj : j ≤ base + extra) {z : E} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b f) z‖ ≤
      B * (b⁻¹)^extra * kernelJetBudget μ K extra := by
  let r := min j base
  let q := j - r
  have hsum : q + r = j := by dsimp [q, r]; omega
  have hq : q ≤ extra := by dsimp [q, r]; omega
  have h := nativeConvolution_shifted_gain μ hK hc hb hU hV hf hbuf r q hB
    (hsource r (Nat.min_le_right _ _)) hz
  rw [hsum] at h
  apply h.trans
  have hbudget : (∫ y, ‖iteratedFDeriv ℝ q K y‖ ∂μ) ≤ kernelJetBudget μ K extra :=
    Finset.single_le_sum (f := fun k => ∫ y, ‖iteratedFDeriv ℝ k K y‖ ∂μ)
      (fun k _ => integral_nonneg (fun _ => norm_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hb).2 hb1) hq) hB)
    hbudget (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _))

variable [TopologicalSpace M] [ChartedSpace E M]

/-- TeX 3452. The (3+k)-th chart derivative of the global operator costs
exactly k inverse widths. The multiplicity, partition and transition bounds
are fixed before the template, width, and original displacement. -/
theorem chartSmoothing_displacement_high_gain
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ d.target)
    (k O : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hO : (π.fintsupport (d.symm z)).card ≤ O)
    (hp : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ 3+k, ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (ht : ∀ i ∈ π.fintsupport (d.symm z), ∀ a, 1 ≤ a → a ≤ 3+k →
      ‖iteratedFDeriv ℝ a ((e i) ∘ d.symm) z‖ ≤ J^a)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ π.fintsupport (d.symm z), e i (d.symm z) ∈ U i)
    (hone : ∀ i ∈ π.fintsupport (d.symm z), EqOn (θ i) (fun _ => 1) (V i))
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbuf : ∀ i ∈ π.fintsupport (d.symm z), ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u)
    {B : ℝ} (hB : 0 ≤ B) (hsource : ∀ i ∈ π.fintsupport (d.symm z),
      ∀ j ≤ 3, ∀ w ∈ V i, ‖iteratedFDeriv ℝ j (u ∘ (e i).symm) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ (3+k) ((chartSmoothing μ (scaledMomentKernel b K) π e θ u) ∘ d.symm) z‖ ≤
      (atlasJetCost O P J (3+k) * kernelJetBudget μ K k) * (B * (b⁻¹)^k) := by
  let n := 3+k
  let C := B * (b⁻¹)^k * kernelJetBudget μ K k
  have hK0 : 0 ≤ kernelJetBudget μ K k :=
    Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => norm_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _)) hK0
  have h := chartSmoothing_observed_jet_le μ ((scaledMomentKernel_contDiff hK b).continuous.locallyIntegrable)
    π e he hπ θ hθ hc hs u hu d hd hz n hp ht (C := C) (by
      intro i hi j hj
      apply nativeConvolution_all_jet_gain μ hK hKc hb hb1 (hU i) (hV i) (hbuf i hi)
        (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu).contDiffOn 3 k hB _ j hj (hmem i hi)
      intro a ha w hw
      have germ : cutoffCoordinateInput (e i) (θ i) u =ᶠ[𝓝 w] u ∘ (e i).symm := by
        filter_upwards [(hV i).mem_nhds hw] with t ht'
        simp only [cutoffCoordinateInput, hone i hi ht', one_smul, comp_apply]
      rw [(germ.iteratedFDeriv ℝ a).eq_of_nhds]
      exact hsource i hi a ha w hw)
  let price := ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P * ((n-a).factorial * J^(n-a))
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hsplit : (∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
      ((n-a).factorial * C * J^(n-a))) = price * C := by
    dsimp only [price]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit] at h
  apply h.trans
  calc
    _ ≤ (O : ℝ) * (price * C) := mul_le_mul_of_nonneg_right
      (show ((π.fintsupport (d.symm z)).card : ℝ) ≤ (O : ℝ) by exact_mod_cast hO) (mul_nonneg hprice hC)
    _ = _ := by change _ = ((O : ℝ) * price * kernelJetBudget μ K k) * (B * (b⁻¹)^k); dsimp only [C]; ring

#print axioms nativeConvolution_all_jet_gain
#print axioms chartSmoothing_displacement_high_gain

end CriticalEmbedding.Convergence.Smoothing
end

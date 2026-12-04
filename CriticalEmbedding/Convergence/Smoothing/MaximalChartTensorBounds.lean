import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.ChartTensorLowBounds

/-! Quantitative smoothing in an arbitrary prescribed smooth atlas. The same
finite partition and the same two tangent Jacobians are used for all orders. -/

noncomputable section
open MeasureTheory Function Set Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence.Smoothing

local instance (priority := 2100) maximalChartTensorBoundsSeminormedGroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem maximalTransition_contDiffOn {e d : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ ((e : M → E) ∘ d.symm) (d.target ∩ d.symm ⁻¹' e.source) := by
  intro w hw
  exact (((contMDiffAt_of_mem_maximalAtlas he hw.2).comp w
    (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt

/-- Derivatives of one finite weighted family on the distinct open domains of its terms. -/
theorem weighted_sum_local_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : Finset ι) (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) {z : E}
    (hz : ∀ i ∈ I, z ∈ U i) (p : ι → E → ℝ) (f : ι → E → G)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) (U i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => ∑ i ∈ I, p i w • f i w) z‖ ≤
      ∑ i ∈ I, ∑ a ∈ Finset.range (n+1),
        (n.choose a : ℝ) * ‖iteratedFDeriv ℝ a (p i) z‖ * ‖iteratedFDeriv ℝ (n-a) (f i) z‖ := by
  have hloc i (hi : i ∈ I) : ContDiffAt ℝ n (fun w => p i w • f i w) z :=
    (((hp i).smul (hf i)).contDiffAt ((hU i).mem_nhds (hz i hi))).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply hloc]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  simpa only [iteratedFDerivWithin_of_isOpen _ (hU i) (hz i hi)] using
    norm_iteratedFDerivWithin_smul_le (hp i) (hf i) (hU i).uniqueDiffOn (hz i hi) (n := n) (by simp)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Assembly for the actual model convolutions before selecting a low- or
high-order estimate for their raw coefficients. The fixed chart data and
its differential bounds precede kernel, width, and tensor. -/
theorem maximalChartTensorSmoothing_jet_le_of_model [Fintype ι]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ d.target)
    (n O : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hO : (part.fintsupport (d.symm z)).card ≤ O)
    (hp : ∀ i ∈ part.fintsupport (d.symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ d.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ J^k)
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hraw : ∀ i ∈ part.fintsupport (d.symm z), ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k (nativeConvolution μ K b (maximalTensorInput (e i) (θ i) D))
        (e i (d.symm z))‖ ≤ R * L) :
    ‖iteratedFDeriv ℝ n (maximalTensorCoordinates d
      (maximalChartTensorSmoothing μ (scaledMomentKernel b K) part e θ D)) z‖ ≤
      tensorAtlasGainCost n O P J L * R := by
  let I := part.fintsupport (d.symm z)
  let W (i : ι) := d.target ∩ d.symm ⁻¹' (e i).source
  let p (i : ι) := (part i) ∘ d.symm
  let T (i : ι) := (e i) ∘ d.symm
  let g (i : ι) := nativeConvolution μ K b (maximalTensorInput (e i) (θ i) D)
  let A (i : ι) := g i ∘ T i
  let f (i : ι) (w : E) := (A i w).bilinearComp (fderiv ℝ (T i) w) (fderiv ℝ (T i) w)
  have hW i : IsOpen (W i) := d.isOpen_inter_preimage_symm (e i).open_source
  have hmem i (hi : i ∈ I) : z ∈ W i := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hT i : ContDiffOn ℝ ∞ (T i) (W i) := maximalTransition_contDiffOn (he i) hd
  have hjac i : ContDiffOn ℝ ∞ (fderiv ℝ (T i)) (W i) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (hW i)).mp (hT i)).2
  have hg i : ContDiffOn ℝ ∞ (g i) univ := nativeConvolution_contDiffOn μ hK hc hb isOpen_univ isOpen_univ
    (maximalTensorInput_contDiff (he i) (hθ i) (hs i) hD).contDiffOn (fun _ _ _ _ => mem_univ _)
  have hA i : ContDiffOn ℝ ∞ (A i) (W i) := (hg i).comp (hT i) (mapsTo_univ _ _)
  have hpartSmooth i : ContDiffOn ℝ ∞ (p i) (W i) := by
    intro w hw
    exact (((part i).contMDiff.contMDiffAt.comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt
  have hf i : ContDiffOn ℝ ∞ (f i) (W i) := chartForm_pullback_contDiffOn (hA i) (hjac i)
  have germ := maximalChartTensorSmoothing_observed_activeSum part e he hpart θ d hd μ (scaledMomentKernel b K) D hz
  rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
  apply (weighted_sum_local_bound (G := ChartForm E) I W hW hmem p f hpartSmooth hf n).trans
  apply LE.le.trans _ (tensorAtlasSum_le I n O hO R P J L hR hP hJ hL p A T z hp ?_ ht)
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [f, tensorTransportJetCost, norm_iteratedFDeriv_fderiv] using
      bilinearPullback_jet_le (hW i) (hmem i hi) (hA i) (hjac i) (n-a)
  · intro i hi j hj
    have ho k (hk : k ≤ j) : ‖iteratedFDerivWithin ℝ k (g i) univ (T i z)‖ ≤ R * L := by
      rw [iteratedFDerivWithin_univ]
      exact hraw i hi k (hk.trans hj)
    rw [← iteratedFDerivWithin_of_isOpen j (hW i) (hmem i hi)]
    apply (norm_iteratedFDerivWithin_comp_le (hg i) (hT i) (by simp) uniqueDiffOn_univ (hW i).uniqueDiffOn
      (mapsTo_univ _ _) (hmem i hi) ho (fun k hk hk' => by
        rw [iteratedFDerivWithin_of_isOpen k (hW i) (hmem i hi)]
        exact ht i hi k hk (by omega))).trans_eq
    ring

/-- TeX 3446–3451. In each sampled plateau the raw coefficients are the
original tensor in the supplied chart. The common price through order three
uses the kernel's absolute integral alone. -/
theorem maximalChartTensorSmoothing_native_C3_le [Fintype ι]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ d.target)
    (O : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hO : (part.fintsupport (d.symm z)).card ≤ O)
    (hp : ∀ i ∈ part.fintsupport (d.symm z), ∀ a ≤ 3, ‖iteratedFDeriv ℝ a ((part i) ∘ d.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ 4 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ J^k)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ part.fintsupport (d.symm z), e i (d.symm z) ∈ U i)
    (hone : ∀ i ∈ part.fintsupport (d.symm z), EqOn (θ i) (fun _ => 1) (V i))
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hL : (∫ y, |K y| ∂μ) ≤ 2) {b : ℝ} (hb : 0 < b)
    (hbuf : ∀ i ∈ part.fintsupport (d.symm z), ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i) (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {B : ℝ} (hB : 0 ≤ B) (hsource : ∀ i ∈ part.fintsupport (d.symm z), ∀ k ≤ 3, ∀ w ∈ V i,
      ‖iteratedFDeriv ℝ k (maximalTensorCoordinates (e i) D) w‖ ≤ B) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (maximalTensorCoordinates d
      (maximalChartTensorSmoothing μ (scaledMomentKernel b K) part e θ D)) z‖ ≤ tensorAtlasC3Cost O P J * B := by
  have hprice : tensorAtlasGainCost n O P J 2 ≤ tensorAtlasC3Cost O P J :=
    Finset.single_le_sum (f := fun a => tensorAtlasGainCost a O P J 2)
      (fun a _ => tensorAtlasGainCost_nonneg a O hP hJ (by norm_num)) (Finset.mem_range.mpr (by omega))
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right hprice hB)
  apply maximalChartTensorSmoothing_jet_le_of_model part e he hpart θ hθ hs d hd hz n O hP hJ hO
    (fun i hi a ha => hp i hi a (ha.trans hn)) (fun i hi k hk hk' => ht i hi k hk (by omega))
    μ hK hc hb D hD hB (by norm_num)
  intro i hi k hk
  have hl j (hj : j ≤ 3) w (hw : w ∈ V i) :
      ‖iteratedFDeriv ℝ j (maximalTensorInput (e i) (θ i) D) w‖ ≤ B := by
    have hsame : maximalTensorInput (e i) (θ i) D =ᶠ[𝓝 w] maximalTensorCoordinates (e i) D := by
      filter_upwards [(hV i).mem_nhds hw] with v hv
      ext a c
      simp only [maximalTensorInput, hone i hi hv, smul_apply, smul_eq_mul, one_mul]
    rw [(hsame.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hsource i hi j hj w hw
  simpa only [mul_comm B 2] using nativeConvolution_low_jet_le μ hK hc hb (hU i) (hV i)
    (maximalTensorInput_contDiff (he i) (hθ i) (hs i) hD).contDiffOn (hbuf i hi) 3 hB hL hl
    k (hk.trans hn) _ (hmem i hi)

private theorem cutoff_value_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a B : ℝ} {v : G} (ha : |a| ≤ 1) (hv : ‖v‖ ≤ B) : ‖a • v‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg v)).trans (by simpa using hv)

/-- TeX 3455 at arbitrary order. Transfer the derivatives to the single
scaled kernel, and bound the original tensor only in order zero. Each tangent
slot is transported by the actual transition of the supplied finite atlas. -/
theorem maximalChartTensorSmoothing_high_gain [Fintype ι]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (hθ1 : ∀ i w, |θ i w| ≤ 1) (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) (n O : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport (d.symm z)).card ≤ O)
    (hp : ∀ i ∈ part.fintsupport (d.symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ d.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ J^k)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ part.fintsupport (d.symm z), e i (d.symm z) ∈ U i)
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hbuf : ∀ i ∈ part.fintsupport (d.symm z), ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i)
    (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {B : ℝ} (hB : 0 ≤ B) (hsource : ∀ i ∈ part.fintsupport (d.symm z), ∀ w ∈ V i, ‖maximalTensorCoordinates (e i) D w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (maximalTensorCoordinates d
      (maximalChartTensorSmoothing μ (scaledMomentKernel b K) part e θ D)) z‖ ≤
      tensorAtlasGainCost n O P J (kernelJetBudget μ K n) * (B * (b⁻¹)^n) := by
  have hR : 0 ≤ B * (b⁻¹)^n := mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _)
  have hbudget : 0 ≤ kernelJetBudget μ K n := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
  apply maximalChartTensorSmoothing_jet_le_of_model part e he hpart θ hθ hs d hd hz n O hP hJ hO hp ht
    μ hK hc hb D hD hR hbudget
  intro i hi j hj
  have hh := nativeConvolution_shifted_gain μ hK hc hb (hU i) (hV i)
    (maximalTensorInput_contDiff (he i) (hθ i) (hs i) hD).contDiffOn (hbuf i hi) 0 j hB (by
      intro w hw
      rw [norm_iteratedFDeriv_zero]
      exact cutoff_value_bound (G := ChartForm E) (hθ1 i w) (hsource i hi w hw)) (hmem i hi)
  simp only [Nat.add_zero] at hh
  apply hh.trans
  have hold : (∫ y, ‖iteratedFDeriv ℝ j K y‖ ∂μ) ≤ kernelJetBudget μ K n :=
    Finset.single_le_sum (f := fun k => ∫ y, ‖iteratedFDeriv ℝ k K y‖ ∂μ)
      (fun k _ => integral_nonneg (fun _ => norm_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hb).2 hb1) hj) hB)
    hold (integral_nonneg fun _ => norm_nonneg _) hR

#print axioms weighted_sum_local_bound
#print axioms maximalTransition_contDiffOn
#print axioms maximalChartTensorSmoothing_jet_le_of_model
#print axioms maximalChartTensorSmoothing_native_C3_le
#print axioms maximalChartTensorSmoothing_high_gain

end CriticalEmbedding.Convergence.Smoothing
end

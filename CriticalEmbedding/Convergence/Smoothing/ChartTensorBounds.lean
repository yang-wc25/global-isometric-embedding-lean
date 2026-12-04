import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.ChartBounds

/-! Quantitative transport of actual covariant two-tensors between tangent
frames. A single Jacobian acts once in each slot. -/

noncomputable section
open MeasureTheory Function Set Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_bilinearComp_same_le (B : ChartForm E) (J : E →L[ℝ] E) :
    ‖B.bilinearComp J J‖ ≤ ‖B‖ * ‖J‖ ^ 2 := by
  rw [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.opNorm_flip]
  calc
    _ ≤ ‖(B.comp J).flip‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖B‖ * ‖J‖) * ‖J‖ := by
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le B J) (norm_nonneg _)
    _ = _ := by ring

private theorem isometry_comp_smooth {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : G ≃ₗᵢ[ℝ] H) {f : E → G} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L ∘ f) U := L.contDiff.comp_contDiffOn hf

private theorem compose_jet_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (q : E → E →L[ℝ] G) (J : E → E →L[ℝ] E)
    (hq : ContDiffOn ℝ ∞ q U) (hJ : ContDiffOn ℝ ∞ J U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun w => (q w).comp (J w)) z‖ ≤
      ∑ a ∈ Finset.range (k+1), (k.choose a : ℝ) * ‖iteratedFDeriv ℝ a q z‖ *
        ‖iteratedFDeriv ℝ (k-a) J z‖ := by
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hz, ContinuousLinearMap.compL_apply] using
    (ContinuousLinearMap.compL ℝ E E G).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hq hJ hU.uniqueDiffOn hz (n := k) (by simp) (ContinuousLinearMap.norm_compL_le ℝ E E G)

private theorem isometry_jet_norm {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : G ≃ₗᵢ[ℝ] H) (f : E → G) (z : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (L ∘ f) z‖ = ‖iteratedFDeriv ℝ n f z‖ :=
  L.norm_iteratedFDeriv_comp_left f z n

set_option maxHeartbeats 260000 in
/-- The two actual Jacobian arguments of a covariant form contribute separate
Leibniz sums at every finite order. The inner indexed factor differentiates the
first slot, the outer factor the second. -/
theorem bilinearPullback_jet_le {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    {A : E → ChartForm E} {J : E → E →L[ℝ] E}
    (hA : ContDiffOn ℝ ∞ A U) (hJ : ContDiffOn ℝ ∞ J U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => (A w).bilinearComp (J w) (J w)) z‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        (∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k A z‖ *
          ‖iteratedFDeriv ℝ (i-k) J z‖) * ‖iteratedFDeriv ℝ (n-i) J z‖ := by
  let flip : ChartForm E ≃ₗᵢ[ℝ] ChartForm E := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  let p : E → ChartForm E := fun w => (A w).comp (J w)
  have hp : ContDiffOn ℝ ∞ p U := hA.clm_comp hJ
  have hflip : ContDiffOn ℝ ∞ (flip ∘ p) U :=
    isometry_comp_smooth (G := ChartForm E) (H := ChartForm E) flip hp
  change ‖iteratedFDeriv ℝ n (flip ∘ (fun w => ((flip ∘ p) w).comp (J w))) z‖ ≤ _
  apply (isometry_jet_norm (G := ChartForm E) (H := ChartForm E) flip
    (fun w => ((flip ∘ p) w).comp (J w)) z n).le.trans
  apply (compose_jet_bound (G := E →L[ℝ] ℝ) hU hz (flip ∘ p) J hflip hJ n).trans
  apply Finset.sum_le_sum
  intro i _
  have bound := (isometry_jet_norm (G := ChartForm E) (H := ChartForm E) flip p z i).le.trans
    (compose_jet_bound (G := E →L[ℝ] ℝ) hU hz A J hA hJ i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity))
    (norm_nonneg _)

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem formToChart_weighted_sum [Fintype ι] {d x : M} (hd : x ∈ (chartAt E d).source)
    (p : ι → ℝ) (T : ι → TangentForm E x) :
    formToChart E d x (∑ i, p i • T i) = ∑ i, p i • formToChart E d x (T i) := by
  ext v w
  simp only [formToChart_apply E hd, sum_apply, smul_apply]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem finite_partition_norm_le [Fintype ι] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (v : ι → G) (x : M) (R : ℝ) (hv : ∀ i, part i x ≠ 0 → ‖v i‖ ≤ R) :
    ‖∑ i, part i x • v i‖ ≤ R := by
  have h := part.finsum_smul_mem_convex (x := x) (t := Metric.closedBall (0 : G) R)
    (g := fun i _ => v i) (mem_univ x)
    (fun i hi => by simpa only [Metric.mem_closedBall, dist_zero_right] using hv i hi)
    (convex_closedBall (0 : G) R)
  simpa only [finsum_eq_sum_of_fintype, Metric.mem_closedBall, dist_zero_right] using h

private theorem norm_cutoff_value_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℝ) (v : G) (B : ℝ) (ha : |a| ≤ 1) (hv : ‖v‖ ≤ B) : ‖a • v‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg v)).trans (by simpa only [one_mul] using hv)

set_option backward.isDefEq.respectTransparency false in
/-- The observed operator norm of the actual assembled tensor. Only nonzero
partition weights enter the assumptions. The source bound concerns the true
tensor in its input coordinates at samples of the single kernel. -/
theorem chartTensorSmoothing_norm_le [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK : Continuous K) (hc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) {L B J : ℝ} (hB0 : 0 ≤ B)
    (hL : (∫ y, |K y| ∂μ) ≤ L)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (c : ι → M) (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hθ : ∀ i y, |θ i y| ≤ 1)
    (D : (x : M) → TangentForm E x) (d x : M) (hd : x ∈ (chartAt E d).source)
    (hJ : ∀ i, part i x ≠ 0 →
      ‖fderiv ℝ ((chartAt E (c i)) ∘ (chartAt E d).symm) (chartAt E d x)‖ ≤ J)
    (hD : ∀ i, part i x ≠ 0 → ∀ y ∈ tsupport K,
      let p := (chartAt E (c i)).symm (chartAt E (c i) x - b • y)
      ‖formToChart E (c i) p (D p)‖ ≤ B) :
    ‖formToChart E d x (chartTensorSmoothing E μ (scaledMomentKernel b K) part c θ D x)‖ ≤
      (L * B) * J ^ 2 := by
  rw [chartTensorSmoothing, formToChart_weighted_sum hd]
  apply finite_partition_norm_le (G := ChartForm E) part (fun i =>
    formToChart E d x (chartTensorTerm E μ (scaledMomentKernel b K) (c i) (θ i) D x)) x (L*B*J^2)
  intro i hi
  have hsrc := hpart i (subset_tsupport (part i) hi)
  let t := chartAt E (c i) x
  let Jx := fderiv ℝ ((chartAt E (c i)) ∘ (chartAt E d).symm) (chartAt E d x)
  let f := tensorCoordinateInput E (c i) (θ i) D
  have hnorm := nativeConvolution_value_le μ hK hc hb (f := f) t B (by
    intro y hy
    change ‖θ i (t-b•y) • formToChart E (c i) _ (D _)‖ ≤ B
    exact norm_cutoff_value_le (G := ChartForm E) _ _ B (hθ _ _) (hD i hi y hy))
  change ‖formToChart E d x (formFromChart E (c i) x (nativeConvolution μ K b f t))‖ ≤ _
  rw [formToChart_fromOtherChart E hsrc hd]
  apply (norm_bilinearComp_same_le _ Jx).trans
  exact mul_le_mul (hnorm.trans (mul_le_mul_of_nonneg_right hL hB0))
    (pow_le_pow_left₀ (norm_nonneg _) (hJ i hi) 2) (sq_nonneg _)
    (mul_nonneg ((integral_nonneg fun _ => abs_nonneg _).trans hL) hB0)

/-- A section viewed in one fixed tangent chart and at its own inverse base point. -/
def observedTensor (d : M) (D : (x : M) → TangentForm E x) (z : E) : ChartForm E :=
  formToChart E d ((chartAt E d).symm z) (D ((chartAt E d).symm z))

/-- The actual observed chart piece agrees on an open germ with the
two-slot pullback of its native convolution along the coordinate change. -/
theorem observedTensor_chartTensorTerm_germ [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (b : ℝ) (c d : M) (θ : E → ℝ) (D : (x : M) → TangentForm E x)
    {z : E} (hz : z ∈ (chartAt E d).target)
    (hc : (chartAt E d).symm z ∈ (chartAt E c).source) :
    let T := (chartAt E c) ∘ (chartAt E d).symm
    let A := nativeConvolution μ K b (tensorCoordinateInput E c θ D) ∘ T
    observedTensor d (chartTensorTerm E μ (scaledMomentKernel b K) c θ D) =ᶠ[𝓝 z]
      fun w => (A w).bilinearComp (fderiv ℝ T w) (fderiv ℝ T w) := by
  dsimp only
  let U := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E c).source
  have hU : IsOpen U := (chartAt E d).isOpen_inter_preimage_symm (chartAt E c).open_source
  filter_upwards [hU.mem_nhds (show z ∈ U from ⟨hz,hc⟩)] with w hw
  have hh := formToChart_fromOtherChart E hw.2 ((chartAt E d).map_target hw.1)
    (nativeConvolution μ K b (tensorCoordinateInput E c θ D) (chartAt E c ((chartAt E d).symm w)))
  rw [(chartAt E d).right_inv hw.1] at hh
  exact hh

/-- For an actual smoothed tensor piece and its observed components, each
slot costs one derivative of the actual transition. This is the finite-order
transport factor for TeX 3455. -/
theorem chartTensorTerm_observed_jet_le [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {b : ℝ} (hb : 0 < b) (c d : M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ (chartAt E c).target)
    (D : (x : M) → TangentForm E x) (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {z : E} (hz : z ∈ (chartAt E d).target) (hc : (chartAt E d).symm z ∈ (chartAt E c).source)
    (n : ℕ) :
    let T := (chartAt E c) ∘ (chartAt E d).symm
    let A := nativeConvolution μ K b (tensorCoordinateInput E c θ D) ∘ T
    ‖iteratedFDeriv ℝ n (observedTensor d (chartTensorTerm E μ (scaledMomentKernel b K) c θ D)) z‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        (∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k A z‖ *
          ‖iteratedFDeriv ℝ (i-k+1) T z‖) * ‖iteratedFDeriv ℝ (n-i+1) T z‖ := by
  let T := (chartAt E c) ∘ (chartAt E d).symm
  let U := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E c).source
  have hU : IsOpen U := (chartAt E d).isOpen_inter_preimage_symm (chartAt E c).open_source
  have hzU : z ∈ U := ⟨hz,hc⟩
  have hT : ContDiffOn ℝ ∞ T U := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt
  have hJ := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hT |>.2
  have hA := (nativeConvolution_contDiffOn μ hK hKc hb isOpen_univ isOpen_univ
    (tensorCoordinateInput_contDiff E c hθ hs hD).contDiffOn
    (fun _ _ _ _ => mem_univ _)).comp hT (mapsTo_univ _ _)
  have h := bilinearPullback_jet_le hU hzU hA hJ n
  rw [((observedTensor_chartTensorTerm_germ μ K b c d θ D hz hc).iteratedFDeriv ℝ n).eq_of_nhds]
  simpa only [norm_iteratedFDeriv_fderiv] using h

/-- Before transition, each derivative is placed on the single scaled kernel.
The only tensor size on the right is the order-zero norm of the original
tensor section in its input frame, in the actual sampled buffer. -/
theorem tensorCoordinateConvolution_gain [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b) (c : M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ (chartAt E c).target)
    (hθ1 : ∀ w, |θ w| ≤ 1) (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hbuffer : ∀ z ∈ U, ∀ y ∈ tsupport K, z-b•y ∈ V)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hsource : ∀ w ∈ V, ‖formToChart E c ((chartAt E c).symm w) (D ((chartAt E c).symm w))‖ ≤ B)
    (j : ℕ) {z : E} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b (tensorCoordinateInput E c θ D)) z‖ ≤
      B * (b⁻¹)^j * ∫ y, ‖iteratedFDeriv ℝ j K y‖ ∂μ := by
  have hm := nativeConvolution_shifted_gain μ hK hc hb hU hV
    (tensorCoordinateInput_contDiff E c hθ hs hD).contDiffOn hbuffer 0 j hB0 (by
      intro w hw
      rw [norm_iteratedFDeriv_zero]
      exact norm_cutoff_value_le (G := ChartForm E) _ _ B (hθ1 w) (hsource w hw)) hz
  simpa only [Nat.add_zero] using hm

theorem observedTensor_contDiffOn (d : M) (S : (x : M) → TangentForm E x) {V : Set M}
    (hV : IsOpen V) (hS : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (S x)) V) :
    ContDiffOn ℝ ∞ (observedTensor d S) ((chartAt E d).target ∩ (chartAt E d).symm ⁻¹' V) := by
  intro z hz
  have hd := (chartAt E d).map_target hz.1
  have hbase : (chartAt E d).symm z ∈ (formTriv E d).baseSet := ⟨hd,hd,mem_univ _⟩
  have hcoord := ((formTriv E d).contMDiffAt_section_iff (IB := 𝓘(ℝ,E)) (s := S) hbase).mp
    ((hS _ hz.2).contMDiffAt (hV.mem_nhds hz.2))
  exact ((hcoord.comp z (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas d) hz.1)).contDiffAt).contDiffWithinAt

/-- In the observer's chart the actual assembled tensor is locally a sum
over the fixed set of partition supports through its center. -/
theorem observedTensor_activeSum [Fintype ι] [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (c : ι → M) (θ : ι → E → ℝ) (D : (x : M) → TangentForm E x) (d : M)
    {z : E} (hz : z ∈ (chartAt E d).target) :
    observedTensor d (chartTensorSmoothing E μ K part c θ D) =ᶠ[𝓝 z] fun w =>
      ∑ i ∈ part.fintsupport ((chartAt E d).symm z),
        part i ((chartAt E d).symm w) • observedTensor d (chartTensorTerm E μ K (c i) (θ i) D) w := by
  classical
  have h := (part.eventually_finsupport_subset ((chartAt E d).symm z)).filter_mono
    (show Filter.map ((chartAt E d).symm : E → M) (𝓝 z) ≤ 𝓝 ((chartAt E d).symm z) from
      (chartAt E d).continuousAt_symm hz)
  filter_upwards [h, (chartAt E d).open_target.mem_nhds hz] with w hw htarget
  rw [observedTensor, chartTensorSmoothing, formToChart_weighted_sum ((chartAt E d).map_target htarget)]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have hzero : part i ((chartAt E d).symm w) = 0 := by
    by_contra hne
    exact hi (hw ((part.mem_finsupport _).2 hne))
  rw [hzero]
  ext v w
  simp only [smul_apply, zero_apply, smul_eq_mul, zero_mul]

/-- Transport cost of one coefficient jet. At positive order the transition
bounds extend one derivative past the observation order in each tangent slot. -/
def tensorTransportJetCost (A : E → ChartForm E) (T : E → E) (j : ℕ) (z : E) : ℝ :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
    (∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k A z‖ *
      ‖iteratedFDeriv ℝ (i-k+1) T z‖) * ‖iteratedFDeriv ℝ (j-i+1) T z‖

private theorem local_weighted_jet_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E → ℝ} {f : E → G} {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (hp : ContDiffOn ℝ ∞ p U) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => p w • f w) z‖ ≤ ∑ a ∈ Finset.range (n+1),
      (n.choose a : ℝ) * ‖iteratedFDeriv ℝ a p z‖ * ‖iteratedFDeriv ℝ (n-a) f z‖ := by
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hz] using
    norm_iteratedFDerivWithin_smul_le hp hf hU.uniqueDiffOn hz (n := n) (by simp)

private theorem active_partition_jet_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : Finset ι) (U : ι → Set E) {z : E} (F : E → G) (p : ι → E → ℝ) (f : ι → E → G)
    (hU : ∀ i, IsOpen (U i)) (hz : ∀ i ∈ I, z ∈ U i)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) (U i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hgerm : F =ᶠ[𝓝 z] fun w => ∑ i ∈ I, p i w • f i w) (n : ℕ) :
    ‖iteratedFDeriv ℝ n F z‖ ≤ ∑ i ∈ I, ∑ a ∈ Finset.range (n+1),
      (n.choose a : ℝ) * ‖iteratedFDeriv ℝ a (p i) z‖ * ‖iteratedFDeriv ℝ (n-a) (f i) z‖ := by
  have hlocal i (hi : i ∈ I) : ContDiffAt ℝ n (fun w => p i w • f i w) z :=
    (((hp i).smul (hf i)).contDiffAt ((hU i).mem_nhds (hz i hi))).of_le (by simp)
  rw [(hgerm.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_sum_apply hlocal]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi =>
    local_weighted_jet_bound (G := G) (hU i) (hz i hi) (hp i) (hf i) n))

/-- The full finite atlas sum, with one partition factor and two actual
tangent-Jacobian factors per active component. -/
theorem chartTensorSmoothing_observed_jet_le [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    (D : (x : M) → TangentForm E x) (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    (d : M) {z : E} (hz : z ∈ (chartAt E d).target) (n : ℕ) :
    let T (i : ι) := (chartAt E (c i)) ∘ (chartAt E d).symm
    let A (i : ι) := nativeConvolution μ K b (tensorCoordinateInput E (c i) (θ i) D) ∘ T i
    ‖iteratedFDeriv ℝ n (observedTensor d (chartTensorSmoothing E μ (scaledMomentKernel b K) part c θ D)) z‖ ≤
      ∑ i ∈ part.fintsupport ((chartAt E d).symm z), ∑ a ∈ Finset.range (n+1),
        (n.choose a : ℝ) * ‖iteratedFDeriv ℝ a ((part i) ∘ (chartAt E d).symm) z‖ *
        tensorTransportJetCost (A i) (T i) (n-a) z := by
  classical
  let I := part.fintsupport ((chartAt E d).symm z)
  let U (i : ι) := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E (c i)).source
  let f (i : ι) := observedTensor d (chartTensorTerm E μ (scaledMomentKernel b K) (c i) (θ i) D)
  let p (i : ι) := (part i) ∘ (chartAt E d).symm
  have hU i : IsOpen (U i) := (chartAt E d).isOpen_inter_preimage_symm (chartAt E (c i)).open_source
  have hmem i (hi : i ∈ I) : z ∈ U i := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hp i : ContDiffOn ℝ ∞ (p i) (U i) := by
    intro w hw
    exact (((part i).contMDiff.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt
  have hf i : ContDiffOn ℝ ∞ (f i) (U i) := observedTensor_contDiffOn _ _ (chartAt E (c i)).open_source
    (chartTensorTerm_contMDiffOn E μ ((scaledMomentKernel_contDiff hK b).continuous.locallyIntegrable)
      (c i) (hθ i) (hc i) (hs i) hD)
  have hgerm := observedTensor_activeSum μ (scaledMomentKernel b K) part c θ D d hz
  apply (active_partition_jet_bound (G := ChartForm E) I U _ p f hU hmem hp hf hgerm n).trans
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact chartTensorTerm_observed_jet_le μ hK hKc hb (c i) d (hθ i) (hs i) D hD hz (hmem i hi).2 (n-a)

/-- A single finite kernel price covers all differentiated coefficients
through the elected order. Each summand uses the same template. -/
def kernelJetBudget [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ∫ y, ‖iteratedFDeriv ℝ j K y‖ ∂μ

/-- Derivatives of the actual native tensor convolution composed with any
smooth observation transition are paid using only the original tensor's
order-zero norm in the source frame. -/
theorem tensorObservedCoefficient_gain [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (c : M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ (chartAt E c).target)
    (hθ1 : ∀ w, |θ w| ≤ 1) (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {U V W : Set E} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hbuffer : ∀ w ∈ U, ∀ y ∈ tsupport K, w-b•y ∈ V)
    {B J : ℝ} (hB0 : 0 ≤ B)
    (hsource : ∀ w ∈ V, ‖formToChart E c ((chartAt E c).symm w) (D ((chartAt E c).symm w))‖ ≤ B)
    (T : E → E) (hT : ContDiffOn ℝ ∞ T W) {z : E} (hz : z ∈ W) (htz : T z ∈ U)
    (n j : ℕ) (hj : j ≤ n) (htrans : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i T z‖ ≤ J ^ i) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b (tensorCoordinateInput E c θ D) ∘ T) z‖ ≤
      (j.factorial : ℝ) * (B * (b⁻¹)^n * kernelJetBudget μ K n) * J^j := by
  let g := nativeConvolution μ K b (tensorCoordinateInput E c θ D)
  have hg : ContDiffOn ℝ ∞ g univ := nativeConvolution_contDiffOn μ hK hc hb isOpen_univ isOpen_univ
    (tensorCoordinateInput_contDiff E c hθ hs hD).contDiffOn (fun _ _ _ _ => mem_univ _)
  have ho (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g univ (T z)‖ ≤
      B * (b⁻¹)^n * kernelJetBudget μ K n := by
    rw [iteratedFDerivWithin_univ]
    apply (tensorCoordinateConvolution_gain μ hK hc hb c hθ hs hθ1 D hD hU hV hbuffer hB0
      hsource i htz).trans
    have hh : (∫ y, ‖iteratedFDeriv ℝ i K y‖ ∂μ) ≤ kernelJetBudget μ K n := by
      unfold kernelJetBudget
      exact Finset.single_le_sum (f := fun k => ∫ y, ‖iteratedFDeriv ℝ k K y‖ ∂μ)
        (fun k _ => integral_nonneg (fun _ => norm_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hj)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hb).2 hb1) (hi.trans hj)) hB0) hh
      (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hB0 (pow_nonneg (inv_nonneg.mpr hb.le) _))
  rw [← iteratedFDerivWithin_of_isOpen j hW hz]
  exact norm_iteratedFDerivWithin_comp_le hg hT (by simp) uniqueDiffOn_univ hW.uniqueDiffOn
    (mapsTo_univ _ _) hz ho (fun i hi hj' => by
      rw [iteratedFDerivWithin_of_isOpen i hW hz]
      exact htrans i hi hj')

/-- Leibniz's numerical bound for two ordered jet budgets. -/
def productJetCost (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * p i * q (n-i)

private theorem productJetCost_mono {p q P Q : ℕ → ℝ} (n : ℕ)
    (hp : ∀ i ≤ n, p i ≤ P i) (hq : ∀ i ≤ n, q i ≤ Q i)
    (hq0 : ∀ i ≤ n, 0 ≤ q i) (hP0 : ∀ i ≤ n, 0 ≤ P i) :
    productJetCost p q n ≤ productJetCost P Q n := by
  apply Finset.sum_le_sum
  intro i hi
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hp i hin) (by positivity)) (hq _ (Nat.sub_le n i))
    (hq0 _ (Nat.sub_le n i)) (mul_nonneg (by positivity) (hP0 i hin))

private theorem productJetCost_mul_left (p q : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    productJetCost (fun i => r * p i) q n = r * productJetCost p q n := by
  simp only [productJetCost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem productJetCost_mul_right (p q : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    productJetCost p (fun i => r * q i) n = r * productJetCost p q n := by
  simp only [productJetCost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem productJetCost_nonneg {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (n : ℕ) :
    0 ≤ productJetCost p q n :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hp i)) (hq _))

/-- Numerical bound for the two distinct Jacobian factors after pulling out
the source size and the common width power. -/
private theorem tensorTransportJetCost_bound (A : E → ChartForm E) (T : E → E) (n : ℕ) (z : E)
    (R : ℝ) (hR : 0 ≤ R) (C H : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (hH : ∀ i, 0 ≤ H i)
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i A z‖ ≤ R * C i)
    (hT : ∀ i ≤ n, ‖iteratedFDeriv ℝ (i+1) T z‖ ≤ H i) :
    tensorTransportJetCost A T n z ≤ R * productJetCost (productJetCost C H) H n := by
  let a (i : ℕ) := ‖iteratedFDeriv ℝ i A z‖
  let t (i : ℕ) := ‖iteratedFDeriv ℝ (i+1) T z‖
  have inner (j : ℕ) (hj : j ≤ n) : productJetCost a t j ≤ R * productJetCost C H j := by
    rw [← productJetCost_mul_left]
    exact productJetCost_mono j (fun i hi => hA i (hi.trans hj)) (fun i hi => hT i (hi.trans hj))
      (fun _ _ => norm_nonneg _) (fun i _ => mul_nonneg hR (hC i))
  change productJetCost (productJetCost a t) t n ≤ _
  rw [← productJetCost_mul_left]
  exact productJetCost_mono n inner hT (fun _ _ => norm_nonneg _)
    (fun i _ => mul_nonneg hR (productJetCost_nonneg hC hH i))

/-- Finite native-atlas cost of a covariant two-tensor. Its arguments are
the elected observation order, overlap, partition and transition budgets,
and the single template's derivative-integral budget. -/
def tensorAtlasGainCost (n O : ℕ) (P J K : ℝ) : ℝ :=
  let a (i : ℕ) := (i.factorial : ℝ) * K * J^i
  let h (i : ℕ) := J^(i+1)
  (O : ℝ) * productJetCost (fun _ => P) (productJetCost (productJetCost a h) h) n

private theorem tensorTransportJetCost_nonneg (A : E → ChartForm E) (T : E → E) (n : ℕ) (z : E) :
    0 ≤ tensorTransportJetCost A T n z := by
  unfold tensorTransportJetCost
  positivity

set_option maxHeartbeats 520000 in
/-- Convert the exact local partition and two-slot formula into a single
overlap constant. This step is shared by the low source-jet estimate and
the finite-order kernel-derivative estimate. -/
theorem tensorAtlasSum_le (I : Finset ι) (n O : ℕ) (hO : I.card ≤ O)
    (R P J K : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (p : ι → E → ℝ) (A : ι → E → ChartForm E) (T : ι → E → E) (z : E)
    (hp : ∀ i ∈ I, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (p i) z‖ ≤ P)
    (hA : ∀ i ∈ I, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (A i) z‖ ≤ R * ((k.factorial : ℝ) * K * J^k))
    (hT : ∀ i ∈ I, ∀ k, 1 ≤ k → k ≤ n+1 → ‖iteratedFDeriv ℝ k (T i) z‖ ≤ J^k) :
    ∑ i ∈ I, ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k (p i) z‖ *
      tensorTransportJetCost (A i) (T i) (n-k) z ≤ tensorAtlasGainCost n O P J K * R := by
  let C (j : ℕ) := (j.factorial : ℝ) * K * J^j
  let H (j : ℕ) := J^(j+1)
  let outer := productJetCost (fun _ => P) (productJetCost (productJetCost C H) H) n
  have hC0 j : 0 ≤ C j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (pow_nonneg hJ _)
  have hH0 j : 0 ≤ H j := pow_nonneg hJ _
  have hcost0 j : 0 ≤ productJetCost (productJetCost C H) H j :=
    productJetCost_nonneg (productJetCost_nonneg hC0 hH0) hH0 j
  have houter : 0 ≤ outer := productJetCost_nonneg (fun _ => hP) hcost0 n
  calc
    _ ≤ ∑ _i ∈ I, R * outer := by
      apply Finset.sum_le_sum
      intro i hi
      have hpiece j (hj : j ≤ n) : tensorTransportJetCost (A i) (T i) j z ≤
          R * productJetCost (productJetCost C H) H j :=
        tensorTransportJetCost_bound (A i) (T i) j z R hR C H hC0 hH0
          (fun k hk => hA i hi k (hk.trans hj)) (fun k hk => hT i hi (k+1) (by omega) (by omega))
      change productJetCost (fun k => ‖iteratedFDeriv ℝ k (p i) z‖)
        (fun j => tensorTransportJetCost (A i) (T i) j z) n ≤ R * outer
      rw [show R * outer = productJetCost (fun _ => P) (fun j => R * productJetCost
        (productJetCost C H) H j) n from (productJetCost_mul_right _ _ n R).symm]
      apply productJetCost_mono n (hp i hi) hpiece _ (fun _ _ => hP)
      intro j _
      exact tensorTransportJetCost_nonneg (A i) (T i) j z
    _ = (I.card : ℝ) * (R * outer) := by simp
    _ ≤ (O : ℝ) * (R * outer) := mul_le_mul_of_nonneg_right (by exact_mod_cast hO) (mul_nonneg hR houter)
    _ = _ := by change _ = ((O : ℝ) * outer) * R; ring

theorem tensorAtlasGainCost_nonneg (n O : ℕ) {P J K : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    0 ≤ tensorAtlasGainCost n O P J K := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply productJetCost_nonneg (fun _ => hP)
  apply productJetCost_nonneg _ (fun _ => pow_nonneg hJ _)
  exact productJetCost_nonneg (fun _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (pow_nonneg hJ _))
    (fun _ => pow_nonneg hJ _)

set_option maxHeartbeats 350000 in
/-- TeX 3455 for the assembled tensor in an observation chart. The only
input tensor size B is at order zero. Its common cost is B b⁻ⁿ; the remaining
constant depends on the elected atlas bounds and the chosen kernel, all of
which may be fixed before the width. -/
theorem chartTensorSmoothing_high_gain [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target) (hθ1 : ∀ i w, |θ i w| ≤ 1)
    (D : (x : M) → TangentForm E x) (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    (d : M) {z : E} (hz : z ∈ (chartAt E d).target) (n O : ℕ) {B P J : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J) (hO : (part.fintsupport ((chartAt E d).symm z)).card ≤ O)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), chartAt E (c i) ((chartAt E d).symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i)
    (hsource : ∀ i, ∀ w ∈ V i, let p := (chartAt E (c i)).symm w
      ‖formToChart E (c i) p (D p)‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), ∀ a ≤ n,
      ‖iteratedFDeriv ℝ a ((part i) ∘ (chartAt E d).symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((chartAt E (c i)) ∘ (chartAt E d).symm) z‖ ≤ J^k) :
    ‖iteratedFDeriv ℝ n (observedTensor d (chartTensorSmoothing E μ (scaledMomentKernel b K) part c θ D)) z‖ ≤
      tensorAtlasGainCost n O P J (kernelJetBudget μ K n) * (B * (b⁻¹)^n) := by
  let I := part.fintsupport ((chartAt E d).symm z)
  let T (i : ι) := (chartAt E (c i)) ∘ (chartAt E d).symm
  let A (i : ι) := nativeConvolution μ K b (tensorCoordinateInput E (c i) (θ i) D) ∘ T i
  let R := B * (b⁻¹)^n
  have hR : 0 ≤ R := mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _)
  have hK0 : 0 ≤ kernelJetBudget μ K n := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
  apply (chartTensorSmoothing_observed_jet_le μ hK hKc hb part c hpart θ hθ hc hs D hD d hz n).trans
  apply tensorAtlasSum_le I n O hO R P J (kernelJetBudget μ K n) hR hP hJ hK0
    (fun i => (part i) ∘ (chartAt E d).symm) A T z hp _ ht
  intro i hi j hj
  let W := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E (c i)).source
  have hW : IsOpen W := (chartAt E d).isOpen_inter_preimage_symm (chartAt E (c i)).open_source
  have hzW : z ∈ W := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hT : ContDiffOn ℝ ∞ (T i) W := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (c i)) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt
  apply (tensorObservedCoefficient_gain μ hK hKc hb hb1 (c i) (hθ i) (hs i) (hθ1 i) D hD
    (hU i) (hV i) hW (hbuf i) hB (hsource i) (T i) hT hzW (hmem i hi) n j hj
    (fun k hk hk' => ht i hi k hk (by omega))).trans_eq
  dsimp [R]
  ring

#print axioms chartTensorSmoothing_high_gain
#print axioms tensorObservedCoefficient_gain
#print axioms observedTensor_activeSum
#print axioms chartTensorSmoothing_observed_jet_le
#print axioms tensorCoordinateConvolution_gain
#print axioms observedTensor_chartTensorTerm_germ
#print axioms chartTensorTerm_observed_jet_le
#print axioms bilinearPullback_jet_le
#print axioms norm_bilinearComp_same_le
#print axioms chartTensorSmoothing_norm_le

end CriticalEmbedding.Convergence.Smoothing

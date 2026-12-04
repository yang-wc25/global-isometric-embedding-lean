import CriticalEmbedding.Convergence.Smoothing.ChartTensorLowBounds
import CriticalEmbedding.Convergence.Smoothing.BufferedApproximation
import CriticalEmbedding.Convergence.Smoothing.ChartTensorFrames
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation
import CriticalEmbedding.Convergence.ErrorTransferJets

/-! The tensor Taylor error after localization, TeX 3541–3556. The same unsmoothed
section is subtracted before the partition and the two chart Jacobians are differentiated. -/

noncomputable section
open Manifold Bundle IsManifold Set Function Filter MeasureTheory GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

-- The model coefficient space carries the ordinary iterated operator norm.
-- Spell out this definitional instance to avoid searching through bundle instances.
local instance (priority := 2100) chartFormSeminormedGroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

section Atlas

variable {E N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]

/-- The actual unsmoothed section obeys the very same covariant change of frame. -/
theorem observedTensor_transition_germ (D : (x : N) → TangentForm E x) (c d : N)
    {z : E} (hz : z ∈ (chartAt E d).target) (hc : (chartAt E d).symm z ∈ (chartAt E c).source) :
    let T := (chartAt E c) ∘ (chartAt E d).symm
    observedTensor d D =ᶠ[𝓝 z] fun w =>
      (observedTensor c D (T w)).bilinearComp (fderiv ℝ T w) (fderiv ℝ T w) := by
  let W := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E c).source
  have hW : IsOpen W := (chartAt E d).isOpen_inter_preimage_symm (chartAt E c).open_source
  filter_upwards [hW.mem_nhds (show z ∈ W from ⟨hz,hc⟩)] with w hw
  let x := (chartAt E d).symm w
  have hc' : x ∈ (chartAt E c).source := hw.2
  have hd' : x ∈ (chartAt E d).source := (chartAt E d).map_target hw.1
  have hbase : x ∈ (formTriv E c).baseSet := ⟨hc',hc',mem_univ _⟩
  have back : formFromChart E c x (formToChart E c x (D x)) = D x :=
    (formTriv E c).symm_apply_apply_mk hbase (D x)
  have h := formToChart_fromOtherChart E hc' hd' (formToChart E c x (D x))
  rw [back] at h
  dsimp only [x] at h
  rw [(chartAt E d).right_inv hw.1] at h
  dsimp only [Function.comp_apply, observedTensor]
  rw [(chartAt E c).left_inv hw.2]
  exact h

/-- The true difference for a single chart piece is the transported native
convolution error, including the transition Jacobian in both tensor slots. -/
theorem observedTensor_piece_discrepancy_germ [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (b : ℝ) (c d : N) (θ : E → ℝ) (D : (x : N) → TangentForm E x)
    {z : E} (hz : z ∈ (chartAt E d).target) (hc : (chartAt E d).symm z ∈ (chartAt E c).source) :
    let T := (chartAt E c) ∘ (chartAt E d).symm
    let A := (nativeConvolution μ K b (tensorCoordinateInput E c θ D) - observedTensor c D) ∘ T
    observedTensor d (chartTensorTerm E μ (scaledMomentKernel b K) c θ D) - observedTensor d D =ᶠ[𝓝 z]
      fun w => (A w).bilinearComp (fderiv ℝ T w) (fderiv ℝ T w) := by
  filter_upwards [observedTensor_chartTensorTerm_germ μ K b c d θ D hz hc,
    observedTensor_transition_germ D c d hz hc] with w h1 h2
  ext v u
  simp only [Pi.sub_apply, Function.comp_apply, h1, h2, sub_apply,
    ContinuousLinearMap.bilinearComp_apply]

private theorem weighted_sum_subtract {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : Finset ι) (p : ι → ℝ) (f : ι → G) (q : G) (h : ∑ i ∈ I, p i = 1) :
    (∑ i ∈ I, p i • f i) - q = ∑ i ∈ I, p i • (f i - q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h, one_smul]

/-- On the observer germ, subtract the partition reconstruction of the original
tensor from the actual assembled tensor. The observed directions stay fixed. -/
theorem observedTensor_discrepancy_active_germ [Fintype ι] [MeasurableSpace E] (μ : Measure E)
    (K : E → ℝ) (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) N univ)
    (c : ι → N) (θ : ι → E → ℝ) (D : (x : N) → TangentForm E x) (d : N)
    {z : E} (hz : z ∈ (chartAt E d).target) :
    observedTensor d (chartTensorSmoothing E μ K part c θ D) - observedTensor d D =ᶠ[𝓝 z]
      fun w => ∑ i ∈ part.fintsupport ((chartAt E d).symm z), part i ((chartAt E d).symm w) •
        (observedTensor d (chartTensorTerm E μ K (c i) (θ i) D) w - observedTensor d D w) := by
  classical
  have hset := (part.eventually_finsupport_subset ((chartAt E d).symm z)).filter_mono
    (show Filter.map ((chartAt E d).symm : E → N) (𝓝 z) ≤ 𝓝 ((chartAt E d).symm z) from
      (chartAt E d).continuousAt_symm hz)
  filter_upwards [observedTensor_activeSum μ K part c θ D d hz, hset] with w hsum hw
  dsimp only [Pi.sub_apply]
  rw [hsum]
  have hpart := part.sum_finsupport' ((chartAt E d).symm w) (mem_univ _) hw
  exact weighted_sum_subtract (G := ChartForm E) _ _ _ _ hpart

private theorem observedTensor_smooth_on_target (d : N) (D : (x : N) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContDiffOn ℝ ∞ (observedTensor d D) (chartAt E d).target := by
  simpa only [preimage_univ, inter_univ] using observedTensor_contDiffOn d D isOpen_univ hD.contMDiffOn

private theorem smooth_tensor_transition (c d : N) :
    ContDiffOn ℝ ∞ ((chartAt E c) ∘ (chartAt E d).symm)
      ((chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E c).source) := by
  intro w hw
  exact (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) hw.2).comp w
    (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt

private theorem smooth_weighted_tensor_term {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E → ℝ} {f : E → G} {W : Set E} (hp : ContDiffOn ℝ ∞ p W) (hf : ContDiffOn ℝ ∞ f W)
    {z : E} (hz : W ∈ 𝓝 z) (n : ℕ) :
    ContDiffAt ℝ n (fun w => p w • f w) z := ((hp.smul hf).contDiffAt hz).of_le (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate error in the full covariant tensor is controlled by the
partition jets, the native discrepancy composed with the actual transition,
and the two copies of its Jacobian. -/
theorem observedTensor_discrepancy_jet_le [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) N univ) (c : ι → N)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    (D : (x : N) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞ (fun x => TotalSpace.mk' (ChartForm E) x (D x)))
    (d : N) {z : E} (hz : z ∈ (chartAt E d).target) (n : ℕ) :
    let T (i : ι) := (chartAt E (c i)) ∘ (chartAt E d).symm
    let A (i : ι) := (nativeConvolution μ K b (tensorCoordinateInput E (c i) (θ i) D) -
      observedTensor (c i) D) ∘ T i
    ‖iteratedFDeriv ℝ n
      (observedTensor d (chartTensorSmoothing E μ (scaledMomentKernel b K) part c θ D) -
        observedTensor d D) z‖ ≤
      ∑ i ∈ part.fintsupport ((chartAt E d).symm z), ∑ k ∈ Finset.range (n+1),
        (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k ((part i) ∘ (chartAt E d).symm) z‖ *
        tensorTransportJetCost (A i) (T i) (n-k) z := by
  classical
  let I := part.fintsupport ((chartAt E d).symm z)
  let T (i : ι) := (chartAt E (c i)) ∘ (chartAt E d).symm
  let W (i : ι) := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E (c i)).source
  let p (i : ι) := (part i) ∘ (chartAt E d).symm
  let conv (i : ι) := nativeConvolution μ K b (tensorCoordinateInput E (c i) (θ i) D)
  let A (i : ι) := (conv i - observedTensor (c i) D) ∘ T i
  let f (i : ι) := observedTensor d (chartTensorTerm E μ (scaledMomentKernel b K) (c i) (θ i) D) -
    observedTensor d D
  have hopen i : IsOpen (W i) := (chartAt E d).isOpen_inter_preimage_symm (chartAt E (c i)).open_source
  have hmem i (hi : i ∈ I) : z ∈ W i := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hp i : ContDiffOn ℝ ∞ (p i) (W i) := by
    intro w hw
    exact (((part i).contMDiff.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt
  have hf i : ContDiffOn ℝ ∞ (f i) (W i) :=
    (observedTensor_contDiffOn _ _ (chartAt E (c i)).open_source
      (chartTensorTerm_contMDiffOn E μ ((scaledMomentKernel_contDiff hK b).continuous.locallyIntegrable)
        (c i) (hθ i) (hc i) (hs i) hD)).sub ((observedTensor_smooth_on_target d D hD).mono inter_subset_left)
  have hsmooth i (hi : i ∈ I) : ContDiffAt ℝ n (fun w => p i w • f i w) z :=
    smooth_weighted_tensor_term (G := ChartForm E) (hp i) (hf i) ((hopen i).mem_nhds (hmem i hi)) n
  have hgerm := observedTensor_discrepancy_active_germ μ (scaledMomentKernel b K) part c θ D d hz
  dsimp only
  rw [(hgerm.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (fun w => ∑ i ∈ I, p i w • f i w) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hsmooth]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hiU := hmem i hi
  have hprod := norm_iteratedFDerivWithin_smul_le (hp i) (hf i) (hopen i).uniqueDiffOn hiU
    (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ (hopen i) hiU] at hprod
  apply hprod.trans
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hT := smooth_tensor_transition (E := E) (c i) d
  have hJ := (contDiffOn_infty_iff_fderiv_of_isOpen (hopen i)).mp hT |>.2
  have hconv : ContDiffOn ℝ ∞ (conv i) univ := nativeConvolution_contDiffOn μ hK hKc hb isOpen_univ
    isOpen_univ (tensorCoordinateInput_contDiff E (c i) (hθ i) (hs i) hD).contDiffOn
    (fun _ _ _ _ => mem_univ _)
  have hA : ContDiffOn ℝ ∞ (A i) (W i) :=
    ((hconv.mono (subset_univ _)).sub (observedTensor_smooth_on_target (c i) D hD)).comp
      hT (fun _ h => (chartAt E (c i)).map_source h.2)
  have hpiece := (observedTensor_piece_discrepancy_germ μ K b (c i) d (θ i) D hz hiU.2).iteratedFDeriv ℝ (n-k)
  change ‖iteratedFDeriv ℝ (n-k) (f i) z‖ ≤ _
  apply (congrArg (‖·‖) hpiece.eq_of_nhds).le.trans
  simpa only [tensorTransportJetCost, norm_iteratedFDeriv_fderiv] using
    bilinearPullback_jet_le (hopen i) hiU hA hJ (n-k)

end Atlas

section Canonical

variable {d : ℕ} {N ι : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N] [Fintype ι]
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- TeX 3543–3548 for the actual partitioned tensor smoother. The price is the
local overlap and finite partition/transition jets at the observer. The only
tensor input is its Mth source-frame jet on the sampling buffer. -/
theorem chartTensorSmoothing_moment_error (M n : ℕ) (hn : n ≤ M) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (c : ι → N)
    (hpart : part.IsSubordinate (fun i => (chartAt X (c i)).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt X (c i)).target)
    (D : (x : N) → TangentForm X x)
    (hD : ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ChartForm X)) ∞ (fun x => TotalSpace.mk' (ChartForm X) x (D x)))
    (ob : N) {z : X} (hz : z ∈ (chartAt X ob).target) (O : ℕ) {B P J : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport ((chartAt X ob).symm z)).card ≤ O)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUV : ∀ i, U i ⊆ V i) (hVchart : ∀ i, V i ⊆ (chartAt X (c i)).target)
    (hmem : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), chartAt X (c i) ((chartAt X ob).symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport (smoothingKernel d M), ∀ t ∈ Icc (0:ℝ) 1, w-t•(b•y) ∈ V i)
    (hone : ∀ i, EqOn (θ i) (fun _ => 1) (V i))
    (hsource : ∀ i, ∀ w ∈ V i, ‖iteratedFDeriv ℝ M (observedTensor (c i) D) w‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ (chartAt X ob).symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((chartAt X (c i)) ∘ (chartAt X ob).symm) z‖ ≤ J^k) :
    ‖iteratedFDeriv ℝ n (observedTensor ob (chartTensorSmoothing X volume
        (scaledMomentKernel b (smoothingKernel d M)) part c θ D) - observedTensor ob D) z‖ ≤
      tensorAtlasGainCost n O P J 3 * (B * b^(M-n)) := by
  let K := smoothingKernel d M
  let I := part.fintsupport ((chartAt X ob).symm z)
  let T (i : ι) := (chartAt X (c i)) ∘ (chartAt X ob).symm
  let conv (i : ι) := nativeConvolution volume K b (tensorCoordinateInput X (c i) (θ i) D)
  let A (i : ι) := (conv i - observedTensor (c i) D) ∘ T i
  let R := B * b^(M-n)
  have hR : 0 ≤ R := mul_nonneg hB (pow_nonneg hb.le _)
  have hspec := smoothingKernel_spec d M
  apply (observedTensor_discrepancy_jet_le volume hspec.1 hspec.2.1 hb part c hpart θ hθ hc hs D hD ob hz n).trans
  apply tensorAtlasSum_le I n O hO R P J 3 hR hP hJ (by norm_num)
    (fun i => (part i) ∘ (chartAt X ob).symm) A T z hp _ ht
  intro i hi k hk
  let W := (chartAt X ob).target ∩ (chartAt X ob).symm ⁻¹' (chartAt X (c i)).source
  have hW : IsOpen W := (chartAt X ob).isOpen_inter_preimage_symm (chartAt X (c i)).open_source
  have hw : z ∈ W := ⟨hz,hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hT := smooth_tensor_transition (E := X) (c i) ob
  have htarget := (chartAt X (c i)).open_target
  have hraw := observedTensor_smooth_on_target (c i) D hD
  have hconv : ContDiffOn ℝ ∞ (conv i) univ := nativeConvolution_contDiffOn volume hspec.1 hspec.2.1 hb
    isOpen_univ isOpen_univ (tensorCoordinateInput_contDiff X (c i) (hθ i) (hs i) hD).contDiffOn
    (fun _ _ _ _ => mem_univ _)
  have both := (hconv.mono (subset_univ _)).sub hraw
  have hm : MapsTo (T i) W (chartAt X (c i)).target := fun _ h => (chartAt X (c i)).map_source h.2
  have hfit : ∀ l ≤ k, ‖iteratedFDerivWithin ℝ l (conv i - observedTensor (c i) D)
      (chartAt X (c i)).target (T i z)‖ ≤ 3 * R := by
    intro l hl
    rw [iteratedFDerivWithin_of_isOpen l htarget (hm hw),
      iteratedFDeriv_sub_apply (((contDiffOn_univ.mp hconv).contDiffAt).of_le (by simp))
        ((hraw.contDiffAt (htarget.mem_nhds (hm hw))).of_le (by simp))]
    apply (buffered_tensor_error d M l (hl.trans (hk.trans hn)) hb (θ i) (hU i) (hV i) (hUV i)
      (hone i) (hraw.mono (hVchart i)) (hbuf i) (hmem i hi) hB (hsource i)).trans
    have hpowers : b^(M-l) ≤ b^(M-n) := pow_le_pow_of_le_one hb.le hb1 (by omega)
    dsimp [R]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpowers (by positivity)
  have hcjet := norm_iteratedFDerivWithin_comp_le (n := k) both hT (by simp) htarget.uniqueDiffOn
    hW.uniqueDiffOn hm hw hfit (fun a ha hak => by
      rw [iteratedFDerivWithin_of_isOpen a hW hw]
      exact ht i hi a ha (by omega))
  change ‖iteratedFDerivWithin ℝ k (A i) W z‖ ≤ _ at hcjet
  rw [iteratedFDerivWithin_of_isOpen k hW hw] at hcjet
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hcjet

/-- Exact conversion from an Mth source jet priced by u⁻ᴹ to the observed
weighted jet. The outgoing width v appears only in the ratio v/u. -/
theorem tensor_moment_width_identity (M n : ℕ) (hn : n ≤ M) {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) (v ε C B : ℝ) :
    v^n * (C * ((B/u^M) * (u*h^ε)^(M-n))) =
      C * B * (v/u)^n * h^(ε * ((M-n : ℕ) : ℝ)) := by
  have hden : u^M = u^n * u^(M-n) := by rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hden, mul_pow, ← Real.rpow_natCast (h^ε) (M-n), ← Real.rpow_mul hh.le, div_pow]
  field_simp

/-- Fixed coordinate slots of the signed tensor discrepancy in the actual
L03 observer. The opposite sign comes from D−S in the metric transfer. -/
theorem chartBilin_discrepancy_jet_le (ob : N)
    (D S : (x : N) → TangentForm X x) {z : X} (hz : z ∈ (chartAt X ob).target)
    (n : ℕ) (hjet : ContDiffAt ℝ n (observedTensor ob S - observedTensor ob D) z)
    (v w : X) :
    ‖iteratedFDeriv ℝ n (chartBilinCoefficient (chartAt X ob)
      (fun p => (D p).toLinearMap₁₂ - (S p).toLinearMap₁₂) v w) z‖ ≤
      ‖iteratedFDeriv ℝ n (observedTensor ob S - observedTensor ob D) z‖ * ‖v‖ * ‖w‖ := by
  let Q := observedTensor ob S - observedTensor ob D
  have heq : chartBilinCoefficient (chartAt X ob)
      (fun p => (D p).toLinearMap₁₂ - (S p).toLinearMap₁₂) v w =ᶠ[𝓝 z]
      -(fun t => (Q t) v w) := by
    filter_upwards [(chartAt X ob).open_target.mem_nhds hz] with t ht
    change maximalTensorCoordinates (chartAt X ob) D t v w -
      maximalTensorCoordinates (chartAt X ob) S t v w =
      -((observedTensor ob S t) v w - (observedTensor ob D t) v w)
    rw [maximalTensorCoordinates_chartAt ob ht D, maximalTensorCoordinates_chartAt ob ht S]
    exact (neg_sub _ _).symm
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
  exact bilinear_coefficient_jet_norm_le hjet v w

/-- The full original-tensor error and its actual fixed-slot readings in the
observation chart, at the paper’s incoming and outgoing widths. -/
theorem chartTensorSmoothing_weighted_mom1 (M n : ℕ) (hn : n ≤ M) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (u v h ε : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 < h) (hbwidth : b = u * h^ε)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (c : ι → N)
    (hpart : part.IsSubordinate (fun i => (chartAt X (c i)).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt X (c i)).target)
    (D : (x : N) → TangentForm X x)
    (hD : ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ChartForm X)) ∞ (fun x => TotalSpace.mk' (ChartForm X) x (D x)))
    (ob : N) {z : X} (hz : z ∈ (chartAt X ob).target) (O : ℕ) {B P J : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport ((chartAt X ob).symm z)).card ≤ O)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUV : ∀ i, U i ⊆ V i) (hVchart : ∀ i, V i ⊆ (chartAt X (c i)).target)
    (hmem : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), chartAt X (c i) ((chartAt X ob).symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport (smoothingKernel d M), ∀ t ∈ Icc (0:ℝ) 1, w-t•(b•y) ∈ V i)
    (hone : ∀ i, EqOn (θ i) (fun _ => 1) (V i))
    (hsource : ∀ i, ∀ w ∈ V i, u^M * ‖iteratedFDeriv ℝ M (observedTensor (c i) D) w‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ (chartAt X ob).symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport ((chartAt X ob).symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((chartAt X (c i)) ∘ (chartAt X ob).symm) z‖ ≤ J^k) :
    let S := chartTensorSmoothing X volume (scaledMomentKernel b (smoothingKernel d M)) part c θ D
    let C := tensorAtlasGainCost n O P J 3 * B * (v/u)^n * h^(ε * ((M-n:ℕ):ℝ))
    v^n * ‖iteratedFDeriv ℝ n (observedTensor ob S - observedTensor ob D) z‖ ≤ C ∧
    ∀ p q : X, v^n * ‖iteratedFDeriv ℝ n (chartBilinCoefficient (chartAt X ob)
      (fun x => (D x).toLinearMap₁₂ - (S x).toLinearMap₁₂) p q) z‖ ≤ C * ‖p‖ * ‖q‖ := by
  let S := chartTensorSmoothing X volume (scaledMomentKernel b (smoothingKernel d M)) part c θ D
  have hraw i w (hw : w ∈ V i) : ‖iteratedFDeriv ℝ M (observedTensor (c i) D) w‖ ≤ B/u^M :=
    (le_div_iff₀ (pow_pos hu M)).mpr (by simpa only [mul_comm (u^M)] using hsource i w hw)
  have her := chartTensorSmoothing_moment_error M n hn hb hb1 part c hpart θ hθ hc hs D hD ob hz O
    (B := B/u^M) (div_nonneg hB (pow_nonneg hu.le _)) hP hJ hO U V hU hV hUV hVchart hmem hbuf
    hone hraw hp ht
  have hprice : v^n * (tensorAtlasGainCost n O P J 3 * ((B/u^M) * b^(M-n))) =
      tensorAtlasGainCost n O P J 3 * B * (v/u)^n * h^(ε * ((M-n:ℕ):ℝ)) := by
    rw [hbwidth]
    exact tensor_moment_width_identity M n hn hu hh v ε _ B
  have hfull := (mul_le_mul_of_nonneg_left her (pow_nonneg hv n)).trans_eq hprice
  refine ⟨hfull, ?_⟩
  intro p q
  have hK := (scaledMomentKernel_contDiff (smoothingKernel_spec d M).1 b).continuous.locallyIntegrable
    (μ := (volume : Measure X))
  have hS := chartTensorSmoothing_contMDiff X volume hK part c hpart hθ hc hs hD
  have hd := ((observedTensor_smooth_on_target ob S hS).sub
    (observedTensor_smooth_on_target ob D hD)).contDiffAt ((chartAt X ob).open_target.mem_nhds hz)
  have hco := chartBilin_discrepancy_jet_le ob D S hz n (hd.of_le (by simp)) p q
  apply (mul_le_mul_of_nonneg_left hco (pow_nonneg hv n)).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfull (norm_nonneg _)) (norm_nonneg _)

end Canonical

#print axioms chartFormSeminormedGroup
#print axioms observedTensor_transition_germ
#print axioms observedTensor_piece_discrepancy_germ
#print axioms observedTensor_discrepancy_active_germ
#print axioms observedTensor_discrepancy_jet_le
#print axioms chartTensorSmoothing_moment_error
#print axioms tensor_moment_width_identity
#print axioms chartBilin_discrepancy_jet_le
#print axioms chartTensorSmoothing_weighted_mom1
#print axioms weighted_sum_subtract
#print axioms smooth_tensor_transition
#print axioms smooth_weighted_tensor_term
#print axioms observedTensor_smooth_on_target

end CriticalEmbedding.Convergence.Smoothing

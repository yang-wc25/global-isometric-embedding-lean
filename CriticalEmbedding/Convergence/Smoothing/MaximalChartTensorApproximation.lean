import CriticalEmbedding.Convergence.Smoothing.ChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds

/-! Taylor approximation for the actual covariant tensor smoother prescribed by an
arbitrary finite family of smooth charts, as measured in any smooth observation chart. -/

noncomputable section
open Manifold Bundle IsManifold Set Function Filter MeasureTheory GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

local instance (priority := 2100) maximalApproxFormNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

section Germ

variable {X N ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace N] [ChartedSpace X N]

private theorem maximal_partition_subtract {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : Finset ι) (p : ι → ℝ) (f : ι → G) (q : G) (h : ∑ i ∈ I, p i = 1) :
    (∑ i ∈ I, p i • f i) - q = ∑ i ∈ I, p i • (f i - q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h, one_smul]


/-- Express the original tensor in the input chart and pull back both slots
with the same transition derivative as the chart convolution. -/
theorem maximalTensorCoordinates_transition {e d : OpenPartialHomeomorph N X}
    (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ N) (hd : d ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (D : (x : N) → TangentForm X x) {z : X} (hz : z ∈ d.target) (hc : d.symm z ∈ e.source) :
    maximalTensorCoordinates d D z =
      (maximalTensorCoordinates e D (e (d.symm z))).bilinearComp
        (fderiv ℝ ((e : N → X) ∘ d.symm) z) (fderiv ℝ ((e : N → X) ∘ d.symm) z) := by
  calc
    _ = maximalTensorCoordinates d (maximalTensorReconstruct e (maximalTensorCoordinates e D)) z := by
      ext v w
      exact congrArg (fun B : TangentForm X (d.symm z) =>
        B (backwardChartFrame d z v) (backwardChartFrame d z w))
        (maximalTensorReconstruct_coordinates_self he D hc).symm
    _ = _ := maximalTensorCoordinates_reconstruct he hd hz hc (maximalTensorCoordinates e D)

/-- Reconstruct the same unsmoothed section on an observer neighborhood, then
subtract inside the finite sum before differentiating the partition. -/
theorem maximalTensor_discrepancy_activeSum [Fintype ι] [MeasurableSpace X]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (e : ι → OpenPartialHomeomorph N X)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) (d : OpenPartialHomeomorph N X) (hd : d ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (μ : Measure X) (K : X → ℝ) (b : ℝ) (D : (x : N) → TangentForm X x) {z : X} (hz : z ∈ d.target) :
    let T (i : ι) := (e i) ∘ d.symm
    let A (i : ι) := (nativeConvolution μ K b (maximalTensorInput (e i) (θ i) D) -
      maximalTensorCoordinates (e i) D) ∘ T i
    maximalTensorCoordinates d (maximalChartTensorSmoothing μ (scaledMomentKernel b K) part e θ D) -
      maximalTensorCoordinates d D =ᶠ[𝓝 z] fun w => ∑ i ∈ part.fintsupport (d.symm z), part i (d.symm w) •
        (A i w).bilinearComp (fderiv ℝ (T i) w) (fderiv ℝ (T i) w) := by
  classical
  let I := part.fintsupport (d.symm z)
  let T (i : ι) := (e i) ∘ d.symm
  let B (i : ι) := nativeConvolution μ K b (maximalTensorInput (e i) (θ i) D)
  have hset := (part.eventually_finsupport_subset (d.symm z)).filter_mono
    (show map (d.symm : X → N) (𝓝 z) ≤ 𝓝 (d.symm z) from d.continuousAt_symm hz)
  filter_upwards [maximalChartTensorSmoothing_observed_activeSum part e he hpart θ d hd μ
    (scaledMomentKernel b K) D hz, hset, d.open_target.mem_nhds hz] with w hsum hsub hw
  have hp := part.sum_finsupport' (d.symm w) (mem_univ _) hsub
  change _ - maximalTensorCoordinates d D w = _
  rw [hsum]
  calc
    _ = ∑ i ∈ I, part i (d.symm w) •
        ((B i (T i w)).bilinearComp (fderiv ℝ (T i) w) (fderiv ℝ (T i) w) -
         maximalTensorCoordinates d D w) := by
      exact maximal_partition_subtract (G := ChartForm X) _ _ _ _ hp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : part i (d.symm w) = 0
      · simp only [hi, zero_smul]
      · have hs := maximalTensorCoordinates_transition (he i) hd D hw (hpart i (subset_tsupport _ hi))
        rw [hs]
        apply congrArg (part i (d.symm w) • ·)
        ext v t
        rfl

end Germ

section Canonical

variable {d : ℕ} {N ι : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N] [Fintype ι]
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- TeX 3543–3548 on an arbitrary observer. The bound uses the Mth source
jet alone, including at the endpoint n = M, and the number of active pieces. -/
theorem maximalChartTensorSmoothing_moment_error (M n : ℕ) (hn : n ≤ M) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (e : ι → OpenPartialHomeomorph N X)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (D : (x : N) → TangentForm X x)
    (hD : ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ChartForm X)) ∞ (fun x => TotalSpace.mk' (ChartForm X) x (D x)))
    (ob : OpenPartialHomeomorph N X) (hob : ob ∈ maximalAtlas 𝓘(ℝ,X) ∞ N) {z : X} (hz : z ∈ ob.target) (O : ℕ) {B P J : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport (ob.symm z)).card ≤ O)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUV : ∀ i, U i ⊆ V i) (hVchart : ∀ i, V i ⊆ (e i).target)
    (hmem : ∀ i ∈ part.fintsupport (ob.symm z), e i (ob.symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport (smoothingKernel d M), ∀ t ∈ Icc (0:ℝ) 1, w-t•(b•y) ∈ V i)
    (hone : ∀ i, EqOn (θ i) (fun _ => 1) (V i))
    (hsource : ∀ i, ∀ w ∈ V i, ‖iteratedFDeriv ℝ M (maximalTensorCoordinates (e i) D) w‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport (ob.symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ ob.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (ob.symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) z‖ ≤ J^k) :
    ‖iteratedFDeriv ℝ n (maximalTensorCoordinates ob (maximalChartTensorSmoothing volume
        (scaledMomentKernel b (smoothingKernel d M)) part e θ D) - maximalTensorCoordinates ob D) z‖ ≤
      tensorAtlasGainCost n O P J 3 * (B * b^(M-n)) := by
  let K := smoothingKernel d M
  let I := part.fintsupport (ob.symm z)
  let W (i : ι) := ob.target ∩ ob.symm ⁻¹' (e i).source
  let p (i : ι) := (part i) ∘ ob.symm
  let T (i : ι) := (e i) ∘ ob.symm
  let conv (i : ι) := nativeConvolution volume K b (maximalTensorInput (e i) (θ i) D)
  let Q (i : ι) := conv i - maximalTensorCoordinates (e i) D
  let A (i : ι) := Q i ∘ T i
  let f (i : ι) (w : X) := (A i w).bilinearComp (fderiv ℝ (T i) w) (fderiv ℝ (T i) w)
  let R := B*b^(M-n)
  have hR : 0 ≤ R := mul_nonneg hB (pow_nonneg hb.le _)
  have hspec := smoothingKernel_spec d M
  have hW i : IsOpen (W i) := ob.isOpen_inter_preimage_symm (e i).open_source
  have hw i (hi : i ∈ I) : z ∈ W i := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hT i : ContDiffOn ℝ ∞ (T i) (W i) := maximalTransition_contDiffOn (he i) hob
  have hjac i : ContDiffOn ℝ ∞ (fderiv ℝ (T i)) (W i) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (hW i)).mp (hT i)).2
  have hconv i : ContDiffOn ℝ ∞ (conv i) univ := nativeConvolution_contDiffOn volume hspec.1 hspec.2.1 hb
    isOpen_univ isOpen_univ (maximalTensorInput_contDiff (he i) (hθ i) (hs i) hD).contDiffOn
    (fun _ _ _ _ => mem_univ _)
  have hcoords i := maximalTensorCoordinates_contDiffOn (he i) hD
  have both i : ContDiffOn ℝ ∞ (Q i) (e i).target := ((hconv i).mono (subset_univ _)).sub (hcoords i)
  have hm i : MapsTo (T i) (W i) (e i).target := fun _ h => (e i).map_source h.2
  have hA i : ContDiffOn ℝ ∞ (A i) (W i) := (both i).comp (hT i) (hm i)
  have hpSmooth i : ContDiffOn ℝ ∞ (p i) (W i) := by
    intro w hw'
    exact (((part i).contMDiff.contMDiffAt.comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hob hw'.1)).contDiffAt).contDiffWithinAt
  have hf i : ContDiffOn ℝ ∞ (f i) (W i) := chartForm_pullback_contDiffOn (hA i) (hjac i)
  have germ := maximalTensor_discrepancy_activeSum part e he hpart θ ob hob volume K b D hz
  rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
  apply (weighted_sum_local_bound (G := ChartForm X) I W hW hw p f hpSmooth hf n).trans
  apply LE.le.trans _ (tensorAtlasSum_le I n O hO R P J 3 hR hP hJ (by norm_num) p A T z hp ?_ ht)
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [f, tensorTransportJetCost, norm_iteratedFDeriv_fderiv] using
      bilinearPullback_jet_le (hW i) (hw i hi) (hA i) (hjac i) (n-a)
  · intro i hi k hk
    have htarget := (e i).open_target
    have htz := hm i (hw i hi)
    have hfit : ∀ l ≤ k, ‖iteratedFDerivWithin ℝ l (Q i) (e i).target (T i z)‖ ≤ 3 * R := by
      intro l hl
      rw [iteratedFDerivWithin_of_isOpen l htarget htz]
      change ‖iteratedFDeriv ℝ l (conv i - maximalTensorCoordinates (e i) D) (T i z)‖ ≤ _
      rw [iteratedFDeriv_sub_apply (((contDiffOn_univ.mp (hconv i)).contDiffAt).of_le (by simp))
        (((hcoords i).contDiffAt (htarget.mem_nhds htz)).of_le (by simp))]
      apply (buffered_tensor_error d M l (hl.trans (hk.trans hn)) hb (θ i) (hU i) (hV i) (hUV i)
        (hone i) ((hcoords i).mono (hVchart i)) (hbuf i) (hmem i hi) hB (hsource i)).trans
      have hpowers : b^(M-l) ≤ b^(M-n) := pow_le_pow_of_le_one hb.le hb1 (by omega)
      dsimp [R]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpowers (by positivity)
    have hcjet := norm_iteratedFDerivWithin_comp_le (n := k) (both i) (hT i) (by simp)
      htarget.uniqueDiffOn (hW i).uniqueDiffOn (hm i) (hw i hi) hfit (fun a ha hak => by
        rw [iteratedFDerivWithin_of_isOpen a (hW i) (hw i hi)]
        exact ht i hi a ha (by omega))
    change ‖iteratedFDerivWithin ℝ k (A i) (W i) z‖ ≤ _ at hcjet
    rw [iteratedFDerivWithin_of_isOpen k (hW i) (hw i hi)] at hcjet
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hcjet

omit [IsManifold 𝓘(ℝ,X) ∞ N] in
/-- Evaluate the opposite-signed physical discrepancy on the two fixed
directions of precisely the observer used for the full tensor norm. -/
theorem maximalChartBilin_discrepancy_jet_le (ob : OpenPartialHomeomorph N X)
    (D S : (x : N) → TangentForm X x) {z : X} (n : ℕ)
    (hjet : ContDiffAt ℝ n (maximalTensorCoordinates ob S - maximalTensorCoordinates ob D) z)
    (v w : X) :
    ‖iteratedFDeriv ℝ n (chartBilinCoefficient ob
      (fun p => (D p).toLinearMap₁₂ - (S p).toLinearMap₁₂) v w) z‖ ≤
      ‖iteratedFDeriv ℝ n (maximalTensorCoordinates ob S - maximalTensorCoordinates ob D) z‖ *
        ‖v‖ * ‖w‖ := by
  let Q := maximalTensorCoordinates ob S - maximalTensorCoordinates ob D
  have heq : chartBilinCoefficient ob
      (fun p => (D p).toLinearMap₁₂ - (S p).toLinearMap₁₂) v w =
      -(fun t => (Q t) v w) := by
    funext t
    exact (neg_sub _ _).symm
  rw [heq, iteratedFDeriv_neg_apply, norm_neg]
  exact bilinear_coefficient_jet_norm_le hjet v w

/-- The actual input chart family and observer may be chosen independently.
The outgoing grade is evaluated in the full covariant norm and on both
fixed observation directions used in the metric error transfer. -/
theorem maximalChartTensorSmoothing_weighted_mom1 (M n : ℕ) (hn : n ≤ M) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (u v h ε : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 < h) (hbwidth : b = u * h^ε)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) N univ) (e : ι → OpenPartialHomeomorph N X)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,X) ∞ N)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (D : (x : N) → TangentForm X x)
    (hD : ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,ChartForm X)) ∞ (fun x => TotalSpace.mk' (ChartForm X) x (D x)))
    (ob : OpenPartialHomeomorph N X) (hob : ob ∈ maximalAtlas 𝓘(ℝ,X) ∞ N) {z : X} (hz : z ∈ ob.target) (O : ℕ) {B P J : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport (ob.symm z)).card ≤ O)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUV : ∀ i, U i ⊆ V i) (hVchart : ∀ i, V i ⊆ (e i).target)
    (hmem : ∀ i ∈ part.fintsupport (ob.symm z), e i (ob.symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport (smoothingKernel d M), ∀ t ∈ Icc (0:ℝ) 1, w-t•(b•y) ∈ V i)
    (hone : ∀ i, EqOn (θ i) (fun _ => 1) (V i))
    (hsource : ∀ i, ∀ w ∈ V i, u^M * ‖iteratedFDeriv ℝ M (maximalTensorCoordinates (e i) D) w‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport (ob.symm z), ∀ a ≤ n, ‖iteratedFDeriv ℝ a ((part i) ∘ ob.symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport (ob.symm z), ∀ k, 1 ≤ k → k ≤ n+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) z‖ ≤ J^k) :
    let S := maximalChartTensorSmoothing volume (scaledMomentKernel b (smoothingKernel d M)) part e θ D
    let C := tensorAtlasGainCost n O P J 3 * B * (v/u)^n * h^(ε * ((M-n:ℕ):ℝ))
    v^n * ‖iteratedFDeriv ℝ n (maximalTensorCoordinates ob S - maximalTensorCoordinates ob D) z‖ ≤ C ∧
    ∀ p q : X, v^n * ‖iteratedFDeriv ℝ n (chartBilinCoefficient ob
      (fun x => (D x).toLinearMap₁₂ - (S x).toLinearMap₁₂) p q) z‖ ≤ C * ‖p‖ * ‖q‖ := by
  let S := maximalChartTensorSmoothing volume (scaledMomentKernel b (smoothingKernel d M)) part e θ D
  have hraw i w (hw : w ∈ V i) : ‖iteratedFDeriv ℝ M (maximalTensorCoordinates (e i) D) w‖ ≤ B/u^M :=
    (le_div_iff₀ (pow_pos hu M)).mpr (by simpa only [mul_comm (u^M)] using hsource i w hw)
  have her := maximalChartTensorSmoothing_moment_error M n hn hb hb1 part e he hpart θ hθ hs D hD ob hob hz O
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
  have hS := maximalChartTensorSmoothing_contMDiff volume hK part e he hpart hθ hc hs hD
  have hd := ((maximalTensorCoordinates_contDiffOn hob hS).sub
    (maximalTensorCoordinates_contDiffOn hob hD)).contDiffAt (ob.open_target.mem_nhds hz)
  have hco := maximalChartBilin_discrepancy_jet_le ob D S n (hd.of_le (by simp)) p q
  apply (mul_le_mul_of_nonneg_left hco (pow_nonneg hv n)).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfull (norm_nonneg _)) (norm_nonneg _)

end Canonical

#print axioms maximalApproxFormNorm
#print axioms maximal_partition_subtract
#print axioms maximalTensorCoordinates_transition
#print axioms maximalTensor_discrepancy_activeSum
#print axioms maximalChartTensorSmoothing_moment_error
#print axioms maximalChartBilin_discrepancy_jet_le
#print axioms maximalChartTensorSmoothing_weighted_mom1

end CriticalEmbedding.Convergence.Smoothing

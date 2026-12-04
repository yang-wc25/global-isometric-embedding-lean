import CriticalEmbedding.Convergence.Smoothing.ChartTensorBounds

/-! Low-order control for covariant tensors using only the common absolute
integral of the chosen kernel and the original field's first three chart
jets. The observation frame contributes transition derivatives through four. -/

noncomputable section
open MeasureTheory Function Set Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Transfer low derivatives of the genuine, unmodified chart input through
the plateau, the single convolution, and the observation transition. -/
theorem tensorObservedCoefficient_low_jet_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    (hL : (∫ y, |K y| ∂μ) ≤ 2) (c : M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hs : tsupport θ ⊆ (chartAt E c).target)
    (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    {U V W : Set E} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hbuffer : ∀ w ∈ U, ∀ y ∈ tsupport K, w-b•y ∈ V) (hone : EqOn θ (fun _ => 1) V)
    {B J : ℝ} (hB : 0 ≤ B) (hsource : ∀ k ≤ 3, ∀ w ∈ V,
      ‖iteratedFDeriv ℝ k (observedTensor c D) w‖ ≤ B)
    (T : E → E) (hT : ContDiffOn ℝ ∞ T W) {z : E} (hz : z ∈ W) (htz : T z ∈ U)
    (j : ℕ) (hj : j ≤ 3) (htrans : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i T z‖ ≤ J ^ i) :
    ‖iteratedFDeriv ℝ j (nativeConvolution μ K b (tensorCoordinateInput E c θ D) ∘ T) z‖ ≤
      (j.factorial : ℝ) * (2 * B) * J^j := by
  let g := nativeConvolution μ K b (tensorCoordinateInput E c θ D)
  have hg : ContDiffOn ℝ ∞ g univ := nativeConvolution_contDiffOn μ hK hc hb isOpen_univ isOpen_univ
    (tensorCoordinateInput_contDiff E c hθ hs hD).contDiffOn (fun _ _ _ _ => mem_univ _)
  have hinput k (hk : k ≤ 3) w (hw : w ∈ V) :
      ‖iteratedFDeriv ℝ k (tensorCoordinateInput E c θ D) w‖ ≤ B := by
    have hsame : tensorCoordinateInput E c θ D =ᶠ[𝓝 w] observedTensor c D := by
      filter_upwards [hV.mem_nhds hw] with v hv
      change θ v • _ = _
      rw [hone hv]
      exact one_smul ℝ _
    rw [(hsame.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hsource k hk w hw
  have ho (k : ℕ) (hk : k ≤ j) : ‖iteratedFDerivWithin ℝ k g univ (T z)‖ ≤ 2*B := by
    rw [iteratedFDerivWithin_univ]
    exact nativeConvolution_low_jet_le μ hK hc hb hU hV
      (tensorCoordinateInput_contDiff E c hθ hs hD).contDiffOn hbuffer 3 hB hL hinput
      k (hk.trans hj) _ htz
  rw [← iteratedFDerivWithin_of_isOpen j hW hz]
  exact norm_iteratedFDerivWithin_comp_le hg hT (by simp) uniqueDiffOn_univ hW.uniqueDiffOn
    (mapsTo_univ _ _) hz ho (fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen i hW hz]
      exact htrans i hi hi')

/-- A single constant for all four observation orders. The order-dependent
absolute integrals of kernel derivatives do not occur. -/
def tensorAtlasC3Cost (O : ℕ) (P J : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 4, tensorAtlasGainCost n O P J 2

/-- TeX 3446–3451 for the finite partition-weighted smoother on the genuine
covariant two-tensor bundle, using the same kernel at every active chart. -/
theorem chartTensorSmoothing_native_C3_le [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) {b : ℝ} (hb : 0 < b)
    (hL : (∫ y, |K y| ∂μ) ≤ 2) (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => Bundle.TotalSpace.mk' (ChartForm E) x (D x)))
    (d : M) {z : E} (hz : z ∈ (chartAt E d).target) (n : ℕ) (hn : n ≤ 3) (O : ℕ)
    {B P J : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hO : (part.fintsupport ((chartAt E d).symm z)).card ≤ O)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), chartAt E (c i) ((chartAt E d).symm z) ∈ U i)
    (hbuf : ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i)
    (hone : ∀ i, EqOn (θ i) (fun _ => 1) (V i))
    (hsource : ∀ i, ∀ k ≤ 3, ∀ w ∈ V i, ‖iteratedFDeriv ℝ k (observedTensor (c i) D) w‖ ≤ B)
    (hp : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), ∀ a ≤ 3,
      ‖iteratedFDeriv ℝ a ((part i) ∘ (chartAt E d).symm) z‖ ≤ P)
    (ht : ∀ i ∈ part.fintsupport ((chartAt E d).symm z), ∀ k, 1 ≤ k → k ≤ 4 →
      ‖iteratedFDeriv ℝ k ((chartAt E (c i)) ∘ (chartAt E d).symm) z‖ ≤ J^k) :
    ‖iteratedFDeriv ℝ n (observedTensor d (chartTensorSmoothing E μ (scaledMomentKernel b K) part c θ D)) z‖ ≤
      tensorAtlasC3Cost O P J * B := by
  let I := part.fintsupport ((chartAt E d).symm z)
  let T (i : ι) := (chartAt E (c i)) ∘ (chartAt E d).symm
  let A (i : ι) := nativeConvolution μ K b (tensorCoordinateInput E (c i) (θ i) D) ∘ T i
  have hprice : tensorAtlasGainCost n O P J 2 ≤ tensorAtlasC3Cost O P J := by
    unfold tensorAtlasC3Cost
    exact Finset.single_le_sum (f := fun a => tensorAtlasGainCost a O P J 2)
      (fun a _ => tensorAtlasGainCost_nonneg a O hP hJ (by positivity)) (Finset.mem_range.mpr (by omega))
  apply (chartTensorSmoothing_observed_jet_le μ hK hKc hb part c hpart θ hθ hc hs D hD d hz n).trans
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right hprice hB)
  apply tensorAtlasSum_le I n O hO B P J 2 hB hP hJ (by norm_num)
    (fun i => (part i) ∘ (chartAt E d).symm) A T z (fun i hi k hk => hp i hi k (hk.trans hn)) _
    (fun i hi k hk hk' => ht i hi k hk (by omega))
  intro i hi j hj
  let W := (chartAt E d).target ∩ (chartAt E d).symm ⁻¹' (chartAt E (c i)).source
  have hW : IsOpen W := (chartAt E d).isOpen_inter_preimage_symm (chartAt E (c i)).open_source
  have hzW : z ∈ W := ⟨hz, hpart i ((part.mem_fintsupport_iff _ i).mp hi)⟩
  have hT : ContDiffOn ℝ ∞ (T i) W := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (c i)) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) d) hw.1)).contDiffAt).contDiffWithinAt
  apply (tensorObservedCoefficient_low_jet_le μ hK hKc hb hL (c i) (hθ i) (hs i) D hD
    (hU i) (hV i) hW (hbuf i) (hone i) hB (hsource i) (T i) hT hzW (hmem i hi) j (hj.trans hn)
    (fun k hk hk' => ht i hi k hk (by omega))).trans_eq
  ring

#print axioms tensorObservedCoefficient_low_jet_le
#print axioms chartTensorSmoothing_native_C3_le

end CriticalEmbedding.Convergence.Smoothing

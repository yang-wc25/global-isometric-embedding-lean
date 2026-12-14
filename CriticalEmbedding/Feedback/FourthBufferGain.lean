import CriticalEmbedding.Convergence.ManifoldScalarSmoothing

/-!
# Buying the fourth derivative on the entire physical buffer

The incoming position is measured in each original chart through order
four. Keeping that fourth derivative on the source leaves a width after
the Hessian is differentiated and weighted. The kernel and chart prices
are finite and independent of the subsequently selected state.
-/

noncomputable section
open Set Function Metric MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators Convolution

namespace CriticalEmbedding.Convergence.Smoothing

section Source

variable {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Preserve the chosen source order in every term of the observed
partition sum, including lower derivatives on chart changes. -/
private theorem chartSmoothing_source_order_gain
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ d.target)
    (base k O : ℕ) {P J : ℝ} (hP : 0 ≤ P) (hJ : 0 ≤ J) (hO : (π.fintsupport (d.symm z)).card ≤ O)
    (hp : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ base+k, ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (ht : ∀ i ∈ π.fintsupport (d.symm z), ∀ a, 1 ≤ a → a ≤ base+k →
      ‖iteratedFDeriv ℝ a ((e i) ∘ d.symm) z‖ ≤ J^a)
    (U V : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hmem : ∀ i ∈ π.fintsupport (d.symm z), e i (d.symm z) ∈ U i)
    (hone : ∀ i ∈ π.fintsupport (d.symm z), EqOn (θ i) (fun _ => 1) (V i))
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbuf : ∀ i ∈ π.fintsupport (d.symm z), ∀ w ∈ U i, ∀ y ∈ tsupport K, w-b•y ∈ V i)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u)
    {B : ℝ} (hB : 0 ≤ B) (hsource : ∀ i ∈ π.fintsupport (d.symm z),
      ∀ j ≤ base, ∀ w ∈ V i, ‖iteratedFDeriv ℝ j (u ∘ (e i).symm) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ (base+k) ((chartSmoothing μ (scaledMomentKernel b K) π e θ u) ∘ d.symm) z‖ ≤
      (atlasJetCost O P J (base+k) * kernelJetBudget μ K k) * (B * (b⁻¹)^k) := by
  let n := base+k
  let C := B * (b⁻¹)^k * kernelJetBudget μ K k
  have hK0 : 0 ≤ kernelJetBudget μ K k :=
    Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => norm_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hb.le) _)) hK0
  have h := chartSmoothing_observed_jet_le μ ((scaledMomentKernel_contDiff hK b).continuous.locallyIntegrable)
    π e he hπ θ hθ hc hs u hu d hd hz n hp ht (C := C) (by
      intro i hi j hj
      apply nativeConvolution_all_jet_gain μ hK hKc hb hb1 (hU i) (hV i) (hbuf i hi)
        (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu).contDiffOn base k hB _ j hj (hmem i hi)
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

end Source

namespace BufferedScalarAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

/-- One actual native window, including the complete translated kernel
support, suffices for the chosen source order. -/
theorem exists_smoothMap_source_gain (A : BufferedScalarAtlas ι n M) (base k : ℕ) :
    ∃ P T : ℝ, 0 ≤ P ∧ 1 ≤ T ∧ ∀ (c : ι → Model) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (m : ℕ) (b : ℝ), 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (u : M → V), ContMDiff IM 𝓘(ℝ,V) ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ i, ∀ j ≤ base, ∀ w ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
        ‖iteratedFDeriv ℝ j (u ∘ (A.nativeCharts c s i).symm) w‖ ≤ B) →
      ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l),
        ‖iteratedFDeriv ℝ (base+k) (A.smoothMap c s m b u ∘ (A.nativeCharts c s l).symm) z‖ ≤
          (atlasJetCost (Fintype.card ι) P T (base+k) * kernelJetBudget volume (smoothingKernel n m) k) *
            (B * (b⁻¹)^k) := by
  obtain ⟨P,T,hP,hT,hprice⟩ := A.exists_native_observation_prices (base+k)
  refine ⟨P,T,hP,hT,?_⟩
  intro c s hs m b hb hb1 hbτ u hu B hB hsource l z hz
  let e := A.nativeCharts c s
  let θ := A.nativeCutoffs c s
  have hk := smoothingKernel_spec n m
  have htarget := nativeOuterCutoff_support_in_chart (A.supportCutoff l) (c l) s hz
  have hactive := hprice c s hs l z hz
  obtain ⟨hU,hV,_,_,hone,hmem,_,hseg⟩ := atlasTaylorWindow_spec A.part e θ A.radius_pos
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _)
    (fun i x hx => nativeOuterCutoff_plateau (A.chart i) (A.cutoff i) (c i) s hs x (A.plateau i x hx))
  apply chartSmoothing_source_order_gain A.part e
    (fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _) A.subordinate θ
    (fun i => nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _)
    (fun i => nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _)
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _)
    (e l) (nativeChart_mem_maximalAtlas (A.smoothChart l) _ _) htarget base k (Fintype.card ι)
    hP (zero_le_one.trans hT) (Finset.card_le_univ _)
    (fun i hi => (hactive i hi).1) (fun i hi => (hactive i hi).2)
    _ _ hU hV (fun i hi => hmem i _ ((A.part.mem_fintsupport_iff _ i).mp hi))
    (fun i _ => hone i) volume hk.1 hk.2.1 hb hb1 ?_ u hu hB (fun i _ => hsource i)
  intro i _ w hw y hy
  simpa only [one_smul] using hseg (smoothingKernel n m) hk.2.2.1 b hb hbτ i w hw y hy 1
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

private theorem kernel_cost_on_range (fee : ℕ → ℝ) {j J : ℕ} (hj : j ≤ J) :
    fee j ≤ ∑ k : Fin (J+1), max 0 (fee k.val) := by
  let index : Fin (J+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (le_max_right 0 (fee j)).trans (Finset.single_le_sum
    (f := fun k : Fin (J+1) ↦ max 0 (fee k.val)) (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ index))

private theorem width_saved {k j : ℕ} {b B fee K V₀ : ℝ}
    (hb : 0 < b) (positive : 0 ≤ B) (split : k-1 = j+1)
    (low : fee ≤ K) (high : V₀ ≤ fee*(B*(b⁻¹)^j)) :
    b^(k-1)*V₀ ≤ b*K*B := by
  have cancel : b^j*(b⁻¹)^j = 1 := by rw [← mul_pow,mul_inv_cancel₀ hb.ne',one_pow]
  calc
    _ ≤ b^(k-1)*(fee*(B*(b⁻¹)^j)) := mul_le_mul_of_nonneg_left high (pow_nonneg hb.le _)
    _ = (b^j*(b⁻¹)^j)*(b*fee*B) := by rw [split,pow_succ]; ring
    _ = b*fee*B := by rw [cancel,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low hb.le) positive

/-- A single price for *all* weighted high Hessian derivatives of the
smoothed physical displacement. The residual factor b multiplies the
kernel price even at the full smoothing width. -/
theorem exists_fourth_buffer_price (A : BufferedScalarAtlas ι n M) (m J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ι → Model) (s : {r : ℝ // 0 < r}), (s:ℝ) ≤ 1 →
      ∀ b : ℝ, 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (W : M → V), ContMDiff IM 𝓘(ℝ,V) ∞ W → ∀ B : ℝ, 0 ≤ B →
      (∀ i, ∀ j ≤ 4, ∀ z ∈ tsupport (A.nativeCutoffs c s i),
        ‖iteratedFDeriv ℝ j (W ∘ (A.nativeCharts c s i).symm) z‖ ≤ B) →
      ∀ i, ∀ z ∈ tsupport (A.nativeCutoffs c s i), ∀ k, 2 ≤ k → k ≤ J →
        b^(k-1)*‖iteratedFDeriv ℝ (k+2)
          (A.smoothMap c s m b W ∘ (A.nativeCharts c s i).symm) z‖ ≤ b*K*B := by
  classical
  choose P T hP hT read using fun j : ℕ ↦ A.exists_smoothMap_source_gain (V:=V) 4 j
  let fee := fun j : ℕ ↦ atlasJetCost (Fintype.card ι) (P j) (T j) (4+j) *
    kernelJetBudget volume (smoothingKernel n m) j
  refine ⟨∑ j : Fin (J+1), max 0 (fee j.val),Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _),?_⟩
  intro c s hs b hb one room W smooth B positive source i z hz k lower upper
  have jet := read (k-2) c s hs m b hb one room W smooth B positive
    (fun l j hj w hw ↦ source l j hj w (A.native_window_subset_cutoff c s hs l (subset_closure hw)))
    i z hz
  rw [show 4+(k-2)=k+2 by omega] at jet
  refine width_saved (j:=k-2) (fee:=fee (k-2)) hb positive (by omega)
    (kernel_cost_on_range fee (by omega)) ?_
  dsimp only [fee]
  rw [show 4+(k-2)=k+2 by omega]
  exact jet

#print axioms exists_smoothMap_source_gain
#print axioms exists_fourth_buffer_price

end BufferedScalarAtlas
end CriticalEmbedding.Convergence.Smoothing
end

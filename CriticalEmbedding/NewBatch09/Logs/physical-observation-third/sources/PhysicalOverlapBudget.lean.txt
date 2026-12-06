import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import Initialization.Geometry.CoframeFreezing

/-! Weighted jets of a full tangent tensor in a second chart on a compact overlap. -/

noncomputable section
open Set Filter Manifold IsManifold
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (ChartForm D) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (ChartForm D) := inferInstance

private theorem one_chart_transport_cost (A : D → ChartForm D) (τ : D → D) (j : ℕ) (z : D)
    (P B : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hA : ∀ l ≤ j, ‖iteratedFDeriv ℝ l A z‖ ≤ (l.factorial : ℝ) * P * B ^ l)
    (hτ : ∀ s, 1 ≤ s → s ≤ j + 1 → ‖iteratedFDeriv ℝ s τ z‖ ≤ B ^ s) :
    tensorTransportJetCost A τ j z ≤ tensorAtlasGainCost j 1 1 B 1 * P := by
  let term (s : ℕ) := (j.choose s : ℝ) * ‖iteratedFDeriv ℝ s (fun _ : D => (1 : ℝ)) z‖ *
    tensorTransportJetCost A τ (j - s) z
  have hterm (s : ℕ) : 0 ≤ term s := by
    dsimp only [term, tensorTransportJetCost]
    positivity
  have hzero : term 0 = tensorTransportJetCost A τ j z := by
    simp [term, norm_iteratedFDeriv_zero]
  have hconst (s : ℕ) : ‖iteratedFDeriv ℝ s (fun _ : D => (1 : ℝ)) z‖ ≤ 1 := by
    by_cases hs : s = 0
    · subst s
      simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hs (1 : ℝ), Pi.zero_apply, norm_zero]
      exact zero_le_one
  have hall := tensorAtlasSum_le ({()} : Finset Unit) j 1 (by simp) P 1 B 1
    hP zero_le_one hB zero_le_one (fun _ _ => (1 : ℝ)) (fun _ => A) (fun _ => τ) z
    (fun _ _ s _ => hconst s) (fun _ _ l hl => by
      calc
        _ ≤ (l.factorial : ℝ) * P * B ^ l := hA l hl
        _ = P * ((l.factorial : ℝ) * 1 * B ^ l) := by ring)
    (fun _ _ s hs hsj => hτ s hs hsj)
  calc
    tensorTransportJetCost A τ j z = term 0 := hzero.symm
    _ ≤ ∑ s ∈ Finset.range (j + 1), term s := Finset.single_le_sum (f := term)
      (fun s _ => hterm s) (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    _ ≤ tensorAtlasGainCost j 1 1 B 1 * P := by simpa only [Finset.sum_singleton] using hall

private theorem composed_field_jet_le (f : D → ChartForm D) (τ : D → D) {U V : Set D}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hτ : ContDiffOn ℝ ∞ τ U)
    (hmap : MapsTo τ U V) {z : D} (hz : z ∈ U) (l : ℕ) (P B : ℝ)
    (hP : ∀ i ≤ l, ‖iteratedFDeriv ℝ i f (τ z)‖ ≤ P)
    (hB : ∀ i, 1 ≤ i → i ≤ l → ‖iteratedFDeriv ℝ i τ z‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ l (f ∘ τ) z‖ ≤ (l.factorial : ℝ) * P * B ^ l := by
  have bound := norm_iteratedFDerivWithin_comp_le (n := l) hf hτ (by simp)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hz (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hV (hmap hz)]
      exact hP i hi) (fun i hi hil => by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      exact hB i hi hil)
  rwa [iteratedFDerivWithin_of_isOpen l hU hz] at bound

/-- The charts, compact observation overlap and grade fix a price before the
section, its positive width and its incoming price are supplied. -/
theorem exists_chartTensorField_overlap_weightedJetBound
    (a d : OpenPartialHomeomorph M D)
    (ha : a ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (K : Set D) (hK : IsCompact K) (hKd : K ⊆ d.target ∩ d.symm ⁻¹' a.source)
    (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : SectionM),
      ContDiffOn ℝ ∞ (chartTensorField a R) a.target →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 → ∀ L : ℝ,
        WeightedJetBound J δ a.target (chartTensorField a R) L →
        WeightedJetBound J δ K (chartTensorField d R) (C * L) := by
  let U := d.target ∩ d.symm ⁻¹' a.source
  let τ := (a : M → D) ∘ d.symm
  have hU : IsOpen U := d.isOpen_inter_preimage_symm a.open_source
  have hτ : ContDiffOn ℝ ∞ τ U := maximalTransition_contDiffOn ha hd
  have hmap : MapsTo τ U a.target := fun _ hy => a.map_source hy.2
  obtain ⟨c, hc, hder⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    hK hU hKd τ hτ
  let B := 1 + ∑ s ∈ Finset.range (J + 2), c s
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg (fun s _ => hc s))
  have hpower (z : D) (hz : z ∈ K) (s : ℕ) (hs : 1 ≤ s) (hsJ : s ≤ J + 1) :
      ‖iteratedFDeriv ℝ s τ z‖ ≤ B ^ s := by
    have hsum := Finset.single_le_sum (f := c) (fun i _ => hc i)
      (show s ∈ Finset.range (J + 2) from Finset.mem_range.mpr (by omega))
    exact (hder s z hz).trans (hsum.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ hB (by omega))))
  let price (j : ℕ) := tensorAtlasGainCost j 1 1 B 1
  have hprice (j : ℕ) : 0 ≤ price j := tensorAtlasGainCost_nonneg j 1 zero_le_one
    (zero_le_one.trans hB) zero_le_one
  let C := 1 + ∑ j ∈ Finset.range (J + 1), price j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hprice j))
  refine ⟨C, hC, ?_⟩
  intro R hf δ hδ L hL
  refine ⟨mul_nonneg (zero_le_one.trans hC) hL.1, ?_⟩
  intro j hj z hz
  have hzU : z ∈ U := hKd hz
  let f := chartTensorField a R
  let A := f ∘ τ
  have hA : ContDiffOn ℝ ∞ A U := hf.comp hτ hmap
  have hDτ : ContDiffOn ℝ ∞ (fderiv ℝ τ) U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hτ).2
  have hread : chartTensorField d R =ᶠ[𝓝 z]
      fun y => (A y).bilinearComp (fderiv ℝ τ y) (fderiv ℝ τ y) := by
    filter_upwards [hU.mem_nhds hzU] with y hy
    change chartTensorField d R y = (chartTensorField a R (a (d.symm y))).bilinearComp
      (fderiv ℝ τ y) (fderiv ℝ τ y)
    rw [chartTensorField_eq_maximalCoordinates d R, chartTensorField_eq_maximalCoordinates a R]
    exact maximalTensorCoordinates_transition ha hd (continuousTensorSection R) hy.1 hy.2
  have hpull : ‖iteratedFDeriv ℝ j (chartTensorField d R) z‖ ≤ tensorTransportJetCost A τ j z := by
    rw [(hread.iteratedFDeriv ℝ j).eq_of_nhds]
    simpa only [tensorTransportJetCost, norm_iteratedFDeriv_fderiv] using
      bilinearPullback_jet_le hU hzU hA hDτ j
  let P := L / (δ : ℝ) ^ j
  have hP : 0 ≤ P := div_nonneg hL.1 (pow_nonneg δ.property.le j)
  have hjet (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i f (τ z)‖ ≤ P := by
    apply (le_div_iff₀ (pow_pos δ.property j)).mpr
    have hpows : (δ : ℝ) ^ j ≤ (δ : ℝ) ^ i := pow_le_pow_of_le_one δ.property.le hδ hi
    calc
      _ ≤ ‖iteratedFDeriv ℝ i f (τ z)‖ * (δ : ℝ) ^ i :=
        mul_le_mul_of_nonneg_left hpows (norm_nonneg _)
      _ ≤ L := by simpa only [mul_comm] using hL.2 i (hi.trans hj) (τ z) (hmap hzU)
  have hcomp (l : ℕ) (hl : l ≤ j) : ‖iteratedFDeriv ℝ l A z‖ ≤ (l.factorial : ℝ) * P * B ^ l :=
    composed_field_jet_le f τ hU a.open_target hf hτ hmap hzU l P B
      (fun i hi => hjet i (hi.trans hl)) (fun s hs hsl => hpower z hz s hs (by omega))
  have hbound := hpull.trans (one_chart_transport_cost A τ j z P B hP (zero_le_one.trans hB)
    hcomp (fun s hs hsj => hpower z hz s hs (by omega)))
  have hcost : price j ≤ C :=
    (Finset.single_le_sum (f := price) (fun i _ => hprice i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ (δ : ℝ) ^ j * (price j * P) := mul_le_mul_of_nonneg_left hbound (pow_nonneg δ.property.le j)
    _ = price j * (L / (δ : ℝ) ^ j * (δ : ℝ) ^ j) := by dsimp only [P]; ring
    _ = price j * L := by rw [div_mul_cancel₀ L (pow_ne_zero j δ.property.ne')]
    _ ≤ C * L := mul_le_mul_of_nonneg_right hcost hL.1

end CriticalEmbedding.NewBatch09

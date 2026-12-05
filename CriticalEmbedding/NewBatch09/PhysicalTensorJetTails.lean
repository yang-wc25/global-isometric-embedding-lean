import CriticalEmbedding.NewBatch09.TensorGramTails
import CriticalEmbedding.NewBatch09.TargetRestrictedGram

/-! Quantitative tails of the actual full physical Gram jets, TeX 3678–3686.
One observing buffer and one all-order price family are used for the fixed
reference together with every entry of the same physical operation sequence. -/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- The stage with `l` installed increments is compared to the Gram of the
actual limit map. The two tails charge all omitted ordered interactions,
including the mixed reference terms and the infinitely long early/late strips. -/
theorem finiteBlocks_physicalTensorJetTails [IsManifold IM ∞ M] (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (grade : ℕ → ℕ) (hgrade : Tendsto grade atTop atTop)
    (ht0 : 0 ≤ t) (hq : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (x : M) : ∃ (W : Set (E n)) (a : ℕ → ℕ → ℝ),
      IsOpen W ∧ extChartAt IM x x ∈ W ∧ IsCompact (closure W) ∧
      closure W ⊆ (extChartAt IM x).target ∧ (∀ k, Summable (a k)) ∧ (∀ k, 0 ≤ a k) ∧
      (∀ k, Tendsto (fun l => tensorGramTailPrice a k
        (Finset.range (l+1)) (Finset.range (l+1))) atTop (𝓝 0)) ∧
      let ref := F ∘ (extChartAt IM x).symm
      let u := fun j => U j ∘ (extChartAt IM x).symm
      let aug := withReference ref u
      let gram := fun (f : E n → E N) y => orderedGram (fderiv ℝ f y) (fderiv ℝ f y)
      (∀ k j y, y ∈ W → ‖iteratedFDeriv ℝ k (aug j) y‖ ≤ a k j) ∧
      ∀ k l y, y ∈ W →
        ‖iteratedFDerivWithin ℝ k (gram (fun z => ref z + ∑' j, u j z)) W y -
          iteratedFDerivWithin ℝ k (gram (fun z => ref z + ∑ j ∈ Finset.range l, u j z)) W y‖ ≤
        tensorGramTailPrice a k (Finset.range (l+1)) (Finset.range (l+1)) := by
  obtain ⟨R, hR, hxR, _, hRT, hG⟩ := targetRestrictedGramBuffer F U x
    (finiteBlocks_tensorGramSeries F hF U t quota B grade hgrade ht0 hq hcover hblock hchart x)
  obtain ⟨ht, hc⟩ := Endpoint.chartControl_of_finiteBlocks U t quota B grade hgrade ht0 hq
    hcover hblock hchart
  obtain ⟨O, hO, hxO, hu, hbounds⟩ := hc x
  obtain ⟨P, hP, hxP, _, _, haug⟩ := physicalChartPrices F hF U t ht ht0 x hO hxO hu hbounds
  obtain ⟨W, hW, hxW, hsub, hKW⟩ := exists_open_between_and_isCompact_closure
    (K := {extChartAt IM x x}) isCompact_singleton (hR.inter hP) (singleton_subset_iff.mpr ⟨hxR, hxP⟩)
  have hWR : W ⊆ R := fun y hy => (hsub (subset_closure hy)).1
  have hWP : W ⊆ P := fun y hy => (hsub (subset_closure hy)).2
  let ref := F ∘ (extChartAt IM x).symm
  let u := fun j => U j ∘ (extChartAt IM x).symm
  let aug := withReference ref u
  let gram := fun (f : E n → E N) y => orderedGram (fderiv ℝ f y) (fderiv ℝ f y)
  obtain ⟨hreg, hbase⟩ := haug
  choose a ha ha0 hac using hbase
  have hcost (k j : ℕ) (y : E n) (hy : y ∈ W) : ‖iteratedFDeriv ℝ k (aug j) y‖ ≤ a k j :=
    hac k j y (hWP hy)
  have hregW (j : ℕ) : ContDiffOn ℝ ∞ (aug j) W := (hreg j).mono hWP
  obtain ⟨_, _, _, _, hlim⟩ := hG
  have heq : EqOn (fun z => ∑' p, chartGramTensor aug p z) (gram (fun z => ref z + ∑' j, u j z)) W :=
    fun z hz => hlim z (hWR hz)
  have hprefix (l : ℕ) : EqOn
      (fun z => ∑ p ∈ Finset.range (l+1) ×ˢ Finset.range (l+1), chartGramTensor aug p z)
      (gram (fun z => ref z + ∑ j ∈ Finset.range l, u j z)) W := by
    intro z hz
    exact physicalPrefix_tensor_eq ref u l z
      (((hregW 0).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
      (fun j _ => ((hregW (j+1)).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  refine ⟨W, a, hW, hxW (mem_singleton _), hKW, fun y hy => hRT (subset_closure (hsub hy).1),
    ha, ha0, tensorGramTailPrice_range_tendsto a ha, hcost, ?_⟩
  intro k l y hy
  rw [← iteratedFDerivWithin_congr (𝕜 := ℝ) heq hy k,
    ← iteratedFDerivWithin_congr (𝕜 := ℝ) (hprefix l) hy k]
  exact tensorGramSeries_jet_tail hW aug hregW a ha ha0 hcost k _ _ hy

end CriticalEmbedding.NewBatch09

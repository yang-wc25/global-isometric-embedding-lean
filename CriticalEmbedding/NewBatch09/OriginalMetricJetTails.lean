import CriticalEmbedding.NewBatch09.OriginalMetricGramTail
import CriticalEmbedding.NewBatch09.PhysicalTensorJetTails

/-!
# Full chart jets of the original metric residual

For fixed original g, a genuine maximal chart e, and a buffer W inside
e.target, the kth derivative of the difference of residuals of two smooth
maps equals the reversed difference of their Gram jets. For the actual
reference F and the same finite-block increments U, the square of side l+1
gives the explicit bound at every y ∈ W, with one summable augmented price
per derivative order. The price tends to zero along that same sequence.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance dualNorm {m : ℕ} : NormedAddCommGroup (E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance dualSpace {m : ℕ} : NormedSpace ℝ (E m →L[ℝ] ℝ) := inferInstance
private local instance formNorm {m : ℕ} : NormedAddCommGroup (E m →L[ℝ] E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formAdd {m : ℕ} : AddCommGroup (E m →L[ℝ] E m →L[ℝ] ℝ) :=
  (formNorm (m := m)).toAddCommGroup
private local instance formSpace {m : ℕ} : NormedSpace ℝ (E m →L[ℝ] E m →L[ℝ] ℝ) := inferInstance

/-- The derivative is taken after subtracting full tensor fields on the
observing window. The common pullback of the prescribed metric cancels there. -/
theorem originalResidual_jet_difference
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (L P : M → V) (hL : ContMDiff IM IV ∞ L) (hP : ContMDiff IM IV ∞ P)
    {W : Set (E n)} (hW : IsOpen W) (hWT : W ⊆ e.target) (k : ℕ)
    {z : E n} (hz : z ∈ W) :
    let gram := fun (f : M → V) y => orderedGram (fderiv ℝ (f ∘ (e.symm : E n → M)) y)
      (fderiv ℝ (f ∘ (e.symm : E n → M)) y)
    iteratedFDerivWithin ℝ k (fun y => chartTensorField e (originalResidual g L) y -
      chartTensorField e (originalResidual g P) y) W z =
      iteratedFDerivWithin ℝ k (gram P) W z - iteratedFDerivWithin ℝ k (gram L) W z := by
  let gram := fun (f : M → V) y => orderedGram (fderiv ℝ (f ∘ (e.symm : E n → M)) y)
    (fderiv ℝ (f ∘ (e.symm : E n → M)) y)
  have hs (Q : M → V) (hQ : ContMDiff IM IV ∞ Q) : ContDiffOn ℝ ∞ (gram Q) W := by
    have h := (hQ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    have hd := h.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
    exact (nativeGram_contDiffOn hd).mono hWT
  have heq : EqOn (fun y => chartTensorField e (originalResidual g L) y -
      chartTensorField e (originalResidual g P) y) (fun y => gram P y - gram L y) W := by
    intro y hy
    change chartTensorField e (originalResidual g L) y -
      chartTensorField e (originalResidual g P) y = gram P y - gram L y
    rw [chartTensorField_originalResidual_eqOn e he g L hL (hWT hy),
      chartTensorField_originalResidual_eqOn e he g P hP (hWT hy),
      sub_sub_sub_cancel_left]
    rfl
  rw [iteratedFDerivWithin_congr (𝕜 := ℝ) heq hz k]
  change iteratedFDerivWithin ℝ k (gram P - gram L) W z = _
  exact iteratedFDerivWithin_sub_apply (f := gram P) (g := gram L)
    ((hs P hP z hz).of_le (by simp)) ((hs L hL z hz).of_le (by simp)) hW.uniqueDiffOn hz

/-- From the block data alone, one actual chart and one sequence of augmented
prices simultaneously control the kth residual difference for every stage l.
Its right-hand side bounds the mass of all omitted ordered pairs. -/
theorem finiteBlocks_originalResidualJetTails
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → V) (hF : ContMDiff IM IV ∞ F) (U : ℕ → M → V)
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hgrade : Tendsto grade atTop atTop) (ht0 : 0 ≤ t) (hq : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r) (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (x : M) : ∃ (W : Set (E n)) (a : ℕ → ℕ → ℝ),
      IsOpen W ∧ (chartAt (E n) x) x ∈ W ∧ IsCompact (closure W) ∧
      closure W ⊆ (chartAt (E n) x).target ∧ (∀ k, Summable (a k)) ∧ (∀ k, 0 ≤ a k) ∧
      (∀ k, Tendsto (fun l => tensorGramTailPrice a k (Finset.range (l+1)) (Finset.range (l+1)))
        atTop (𝓝 0)) ∧
      let e := chartAt (E n) x
      let aug := withReference (F ∘ (e.symm : E n → M)) (fun j => U j ∘ (e.symm : E n → M))
      (∀ k j y, y ∈ W → ‖iteratedFDeriv ℝ k (aug j) y‖ ≤ a k j) ∧ ∀ k l y, y ∈ W →
        ‖iteratedFDerivWithin ℝ k (fun z =>
          chartTensorField e (originalResidual g (fun p => F p + ∑' j, U j p)) z -
          chartTensorField e (originalResidual g (fun p => F p + ∑ j ∈ Finset.range l, U j p)) z) W y‖ ≤
        tensorGramTailPrice a k (Finset.range (l+1)) (Finset.range (l+1)) := by
  obtain ⟨W, a, hW, hxW, hKW, hWT, ha, ha0, hrate, hcost, hjets⟩ :=
    finiteBlocks_physicalTensorJetTails F hF U t quota B grade hgrade ht0 hq hcover hblock hchart x
  obtain ⟨ht, hc⟩ := Endpoint.chartControl_of_finiteBlocks U t quota B grade hgrade ht0 hq
    hcover hblock hchart
  have hU (j : ℕ) : ContMDiff IM IV ∞ (U j) := by
    intro p
    obtain ⟨O, hO, hp, hr, _⟩ := hc p
    exact GlobalEmbedding.Offline.contMDiffAt_of_contDiffOn_extChartAt hO hp (hr j)
  have hL := (GlobalEmbedding.Offline.smooth_base_add_tsum_and_tendsto_mvfderiv F U t hF ht hc).2.1
  have hP (l : ℕ) : ContMDiff IM IV ∞ (fun p => F p + ∑ j ∈ Finset.range l, U j p) :=
    hF.add (ContMDiff.sum fun j _ => hU j)
  have htarget : closure W ⊆ (chartAt (E n) x).target := by
    intro y hy
    have h := hWT hy
    rw [extChartAt_target] at h
    exact h.1
  refine ⟨W, a, hW, hxW, hKW, htarget, ha, ha0, hrate, hcost, ?_⟩
  intro k l y hy
  rw [originalResidual_jet_difference (chartAt (E n) x) (IsManifold.chart_mem_maximalAtlas x)
    g (fun p => F p + ∑' j, U j p) (fun p => F p + ∑ j ∈ Finset.range l, U j p)
    hL (hP l) hW (fun _ h => htarget (subset_closure h)) k hy, norm_sub_rev]
  exact hjets k l y hy

end CriticalEmbedding.NewBatch09

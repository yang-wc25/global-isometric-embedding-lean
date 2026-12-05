import CriticalEmbedding.NewBatch09.SymmetricGramSeries
import CriticalEmbedding.NewBatch09.PhysicalGramSeries
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Operator-norm tails of the original prescribed metric residual in its actual
chart. Both tangent arguments use the derivative of the same inverse chart.
The observation buffer is explicitly contained in that chart's target. -/

noncomputable section
set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The price uses only the initial and increment derivatives in this physical
chart. In particular the last factor is the absolute tail of these derivatives. -/
def originalMetricChartTailPrice (e : OpenPartialHomeomorph M (E n)) (F : M → V)
    (U : ℕ → M → V) (z : E n) (s : Finset ℕ) : ℝ :=
  let D := fun i => fderiv ℝ (U i ∘ (e.symm : E n → M)) z
  (2 * ‖fderiv ℝ (F ∘ (e.symm : E n → M)) z‖ + (∑' i, ‖D i‖) + (∑ i ∈ s, ‖D i‖)) *
    (∑' i : {i // i ∉ s}, ‖D i‖)

/-- The displayed tail price itself vanishes over all finite subsets; hence
it also vanishes along the increasing operation prefixes. -/
theorem originalMetricChartTailPrice_tendsto (e : OpenPartialHomeomorph M (E n)) (F : M → V)
    (U : ℕ → M → V) (z : E n)
    (hd : Summable fun i => ‖fderiv ℝ (U i ∘ (e.symm : E n → M)) z‖) :
    Tendsto (originalMetricChartTailPrice e F U z) atTop (𝓝 0) := by
  let d i := ‖fderiv ℝ (U i ∘ (e.symm : E n → M)) z‖
  let base := 2 * ‖fderiv ℝ (F ∘ (e.symm : E n → M)) z‖ + ∑' i, d i
  have hfin : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, d i) atTop (𝓝 (∑' i, d i)) := hd.hasSum
  have h := (hfin.const_add base).mul (tendsto_tsum_compl_atTop_zero d)
  change Tendsto (fun s : Finset ℕ =>
    (base + ∑ i ∈ s, d i) * ∑' i : {i // i ∉ s}, d i) atTop (𝓝 0)
  simpa only [mul_zero] using h

variable [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

private theorem original_chart_gram (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (P : M → V) (hP : ContMDiff IM IV ∞ P) {z : E n} (hz : z ∈ e.target) :
    chartTensorField e (originalResidual g P) z =
      maximalTensorCoordinates e g.inner z -
        symmetricGram (fderiv ℝ (P ∘ (e.symm : E n → M)) z)
          (fderiv ℝ (P ∘ (e.symm : E n → M)) z) := by
  rw [chartTensorField_originalResidual_eqOn e he g P hP hz, symmetricGram_self]
  rfl

/-- Any genuine maximal chart with a priced sub-buffer computes the residual
of the original metric on the actual limit and the finite physical prefix.
The standard chart estimates on the manifold supply smoothness of the limit. -/
theorem originalResidual_maximalChart_tail
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → V) (hF : ContMDiff IM IV ∞ F) (U : ℕ → M → V)
    (t : ℕ → ℝ) (ht : Summable t)
    (hc : ∀ x : M, ∃ W : Set (E n), IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ W,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤ C * t j))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {O : Set (E n)} (hO : IsOpen O) (hOt : O ⊆ e.target)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (e.symm : E n → M)) O y‖ ≤ C * t j)
    {z : E n} (hz : z ∈ O) (s : Finset ℕ) :
    ‖chartTensorField e (originalResidual g (fun p => F p + ∑' j, U j p)) z -
      chartTensorField e (originalResidual g (fun p => F p + ∑ j ∈ s, U j p)) z‖ ≤
      originalMetricChartTailPrice e F U z s := by
  have hU (j : ℕ) : ContMDiff IM IV ∞ (U j) := by
    intro x
    obtain ⟨W, hW, hx, hreg, _⟩ := hc x
    exact GlobalEmbedding.Offline.contMDiffAt_of_contDiffOn_extChartAt hW hx (hreg j)
  have hlimit := (GlobalEmbedding.Offline.smooth_tsum_and_tendsto_mvfderiv_of_eventual_chart_bound
    U t ht hc).2.1
  have hprefix : ContMDiff IM IV ∞ (fun p => ∑ j ∈ s, U j p) := ContMDiff.sum fun j _ => hU j
  have href := ((hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOt
  have hlocal (j : ℕ) := (((hU j).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOt
  rw [original_chart_gram e he g (fun p => F p + ∑' j, U j p) (hF.add hlimit) (hOt hz),
    original_chart_gram e he g (fun p => F p + ∑ j ∈ s, U j p) (hF.add hprefix) (hOt hz)]
  exact chart_prescribedGram_residual_tail hO (maximalTensorCoordinates e g.inner)
    (F ∘ (e.symm : E n → M)) href (fun j => U j ∘ (e.symm : E n → M)) hlocal
    t ht hb hz s

/-- Starting solely with the graded finite-block estimates, choose one true
physical chart buffer for all its points and all finite prefixes. -/
theorem originalResidual_finiteBlocks_chart_tail
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → V) (hF : ContMDiff IM IV ∞ F) (U : ℕ → M → V)
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hgrade : Tendsto grade atTop atTop) (ht0 : 0 ≤ t) (hq : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r) (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ W : Set (E n), IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ W,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤ C * t j))
    (x : M) : ∃ O : Set (E n), IsOpen O ∧ (chartAt (E n) x) x ∈ O ∧
      O ⊆ (chartAt (E n) x).target ∧ ∀ z ∈ O,
      Tendsto (originalMetricChartTailPrice (chartAt (E n) x) F U z) atTop (𝓝 0) ∧
      ∀ s : Finset ℕ, ‖chartTensorField (chartAt (E n) x) (originalResidual g (fun p => F p + ∑' j, U j p)) z -
        chartTensorField (chartAt (E n) x) (originalResidual g (fun p => F p + ∑ j ∈ s, U j p)) z‖ ≤
          originalMetricChartTailPrice (chartAt (E n) x) F U z s := by
  obtain ⟨ht, hc⟩ := Endpoint.chartControl_of_finiteBlocks U t quota B grade hgrade ht0 hq
    hcover hblock hchart
  obtain ⟨W, hW, hx, regW, hb⟩ := hc x
  let e := chartAt (E n) x
  let O := W ∩ e.target
  have hO : IsOpen O := hW.inter e.open_target
  have hsub : O ⊆ e.target := inter_subset_right
  refine ⟨O, hO, ⟨hx, e.map_source (mem_chart_source (E n) x)⟩, hsub, ?_⟩
  have hprice (k : ℕ) : ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (U j ∘ (e.symm : E n → M)) O y‖ ≤ C * t j := by
    obtain ⟨C, J, hJ⟩ := hb k
    refine ⟨C, J, ?_⟩
    intro j hj y hy
    have h := hJ j hj y hy.1
    rw [iteratedFDerivWithin_of_isOpen _ hO hy]
    rw [iteratedFDerivWithin_of_isOpen _ hW hy.1] at h
    exact h
  intro z hz
  constructor
  · apply originalMetricChartTailPrice_tendsto
    have hr (j : ℕ) : ContDiffOn ℝ ∞ (U j ∘ (e.symm : E n → M)) O :=
      (regW j).mono inter_subset_left
    exact (chartDerivativeSeries hO _ hr t ht hprice hz).1
  intro s
  apply originalResidual_maximalChart_tail g F hF U t ht hc e (IsManifold.chart_mem_maximalAtlas x)
    hO hsub hprice hz s

end CriticalEmbedding.NewBatch09

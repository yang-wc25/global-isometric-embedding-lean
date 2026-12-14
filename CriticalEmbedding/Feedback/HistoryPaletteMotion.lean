import CriticalEmbedding.Convergence.PhysicalSelectedLetterWindows
import CriticalEmbedding.Feedback.HistoryChartComparison
import CriticalEmbedding.Feedback.HistoryPaletteRadius

/-! # Every palette letter has a nearby lattice address

The mask point and the original point witnessing membership in the
open palette can be different. Both lie in the same receiving ball.
The three-point chart estimate gives the bound on the actual owner
chart without requiring that the open sector be a charged window.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Classical Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint

variable {n stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_palette_motion (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) :
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
    site.atlas = atlas → site.window = win.window → site.amplitude ≤ (limit:ℝ) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    let h := site.amplitude
    let e := blockExponent stage
    ∀ (w : Pos), (w:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (o : L) (idx : Fin n → ℤ) (x : M),
    x ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin mesh o idx) →
    ∀ z ∈ nativeGridPaletteWindow site origin mesh o idx,
    ∀ {levels : ℕ}, 0 < levels → ∀ (t : Fin levels) (i : L) (p c : X),
    let d := bandWidth par levels h (t.val+1)
    let y := (site.chart o).symm z
    y ∈ site.window i → p ∈ closedBall c (4*(w:ℝ)) →
    ‖site.chart i y - p‖ ≤ d*(2/h^par.β) →
    dist c (site.chart i x) ≤ 17*(w:ℝ) ∧
    ‖site.chart i x-p‖ ≤ d*h^par.β*(2*h^(-(2:ℝ)*(par.β+par.η))) := by
  obtain ⟨δ,dp,A,one,compare⟩ := history_chart_comparison atlas win
  obtain ⟨limit,price⟩ := history_palette_radius par dp one
  refine ⟨limit,?_⟩
  intro site same paid entered carried h e w width origin mesh size o idx x hx z hz
    levels positive t i p c d y active lattice nearby
  obtain ⟨diameter,radius⟩ := price h site.positive site.small entered mesh size
  let ob := site.chart o
  let center := nativeGridCenter (origin o) mesh idx
  have resident := carried o (physicalGridMask_tsupport site.atlas site.center site.scale origin mesh o idx hx)
  have prev := (nativeGridPaletteWindow_spec site origin mesh o idx).2.2
    (show ob x ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx from
      ⟨x,hx,rfl⟩)
  have sep : dist (ob x) (ob y) ≤ 2*materialGridRadius n mesh := by
    rw [show ob y = z from ob.right_inv hz.1,two_mul]
    apply (dist_triangle _ center _).trans
    rw [dist_comm center]
    exact add_le_add (mem_ball.mp (nativeGridPaletteWindow_subset_receiver site origin mesh o idx prev)).le
      (mem_ball.mp (nativeGridPaletteWindow_subset_receiver site origin mesh o idx hz)).le
  have short := (mul_le_of_le_one_left dist_nonneg site.smallScale).trans (sep.trans diameter)
  have movement := (compare site same paid o i y x x active resident (site.inside _ resident)
    (ob.map_target hz.1) short short).2
  have distToPoint : dist (site.chart i x) p ≤ A*(2*materialGridRadius n mesh)+d*(2/h^par.β) :=
    (dist_triangle _ (site.chart i y) _).trans
      (add_le_add (movement.trans (mul_le_mul_of_nonneg_left sep (zero_le_one.trans one)))
        (by rw [dist_eq_norm]; exact nearby))
  refine ⟨?_,by rw [← dist_eq_norm]; exact distToPoint.trans (radius positive t).2⟩
  have narrow : dist (site.chart i x) p ≤ 4*(w:ℝ) := by
    rw [width]
    exact distToPoint.trans (radius positive t).1
  rw [dist_comm]
  exact (dist_triangle _ p _).trans ((add_le_add narrow (mem_closedBall.mp lattice)).trans
    (by linarith only [w.property]))

#print axioms history_palette_motion

end CriticalEmbedding.Feedback.PhysicalBand

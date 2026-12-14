import CriticalEmbedding.Feedback.HistoryReturnRooms
import CriticalEmbedding.Feedback.HistoryReturnRadius

/-! # A charged address after two upstream support enlargements

Move from the witnessed primary body along the two earlier cells and
then to any point of the current mask. Each leg starts on a mask and
ends in its own receiving chart. The new point is returned to the
owner window before using it to start the next leg.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_return_motion (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) (positive : 0 < levels) :
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M, site.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    let h := site.amplitude
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ b x, x ∈ tsupport (site.atlas.part b) →
        gridCardinalStencil (nativeChart (site.chart b) (origin b) mesh x) ⊆ box),
    let Cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition site.atlas site.center site.scale origin mesh box enough
    let room := fun c : Cuts => tsupport (part c)
    let W := fun c : Cuts => historyReceiver site origin mesh c.val.1 c.val.2
    ∀ (c : Cuts) (x : M), x ∈ room c →
    ∀ (t : Fin levels) (i : L) (p center : X),
    let d := bandWidth par levels h (t.val+1)
    let e₀ := site.chart i
    p ∈ closedBall center (4*u) →
    closedBall center (8*u) ⊆ e₀.target ∩ e₀.symm ⁻¹' site.window i →
    ∀ y ∈ returnSourceRegion room W (returnSourceRegion room W (room c)),
      y ∈ site.window i → ‖e₀ y-p‖ ≤ d*(2/h^par.β) →
      x ∈ site.window i ∧ dist center (e₀ x) ≤ 17*u ∧
      ‖e₀ x-p‖ ≤ d*h^par.β*(2*h^(-(2:ℝ)*(par.β+par.η))) ∧
      ‖e₀ x-p‖ ≤ (mesh:ℝ)*(2/h^par.β) := by
  obtain ⟨limit,buy⟩ := history_return_radius par dp big positive
  refine ⟨limit,?_⟩
  intro site small compare carry h e u origin mesh wide box enough Cuts part room W
    c x hx t i p center d e₀ inner fits y hy active close
  obtain ⟨diameter,paid⟩ := buy h site.positive site.small small mesh wide
  obtain ⟨short,count,reach⟩ := paid t
  let step := A*(2*materialGridRadius n mesh)
  let start := d*(2/h^par.β)
  have nn : 0 ≤ step := by
    have := mesh.property
    have : 0 ≤ A := zero_le_one.trans big
    unfold step materialGridRadius
    positivity
  have bound : start+step+step+step ≤ 4*u := by
    unfold step start
    linarith only [short]
  let live (r : ℝ) (w : M) := w ∈ site.window i ∧ dist (e₀ w) p ≤ r
  have once (b : Cuts) (w z : M) (hw : w ∈ room b) (hz : z ∈ W b)
      (r : ℝ) (bound : r+step ≤ 4*u) (hw₀ : live r w) : live (r+step) z := by
    let o := b.val.1
    let ob := site.chart o
    let base := nativeGridCenter (origin o) mesh b.val.2
    have ins := history_return_inside site origin mesh box enough b
    have old : w ∈ site.window o := carry o (ins.1 hw)
    have distBound : dist (ob z) (ob w) ≤ 2*materialGridRadius n mesh := by
      rw [two_mul]
      apply (dist_triangle _ base _).trans
      rw [dist_comm base]
      exact add_le_add (mem_closedBall.mp hz.2) (mem_closedBall.mp (ins.2 hw).2)
    have inc := (mul_le_of_le_one_left dist_nonneg site.smallScale).trans
      (distBound.trans diameter)
    obtain ⟨src,price⟩ := compare o i w z hw₀.1 old hz.1 inc
    have move : dist (e₀ z) p ≤ r+step := by
      rw [add_comm]
      exact (dist_triangle _ (e₀ w) _).trans
        (add_le_add (price.trans (mul_le_mul_of_nonneg_left distBound (zero_le_one.trans big))) hw₀.2)
    have visit : e₀ z ∈ closedBall center (8*u) := by
      rw [mem_closedBall]
      exact (dist_triangle _ p _).trans
        ((add_le_add (move.trans bound) (mem_closedBall.mp inner)).trans_eq (by ring))
    have forward : e₀.symm (e₀ z) ∈ site.window i := (fits visit).2
    exact ⟨by rwa [e₀.left_inv src] at forward,move⟩
  have lift (S : Set M) (r : ℝ) (bound : r+step ≤ 4*u) (w : M)
      (hz : w ∈ returnSourceRegion room W S) (ready : live r w) : ∃ z ∈ S, live (r+step) z := by
    rcases hz with mem | ⟨b,hb,z,mem,held⟩
    · exact ⟨w,mem,ready.1,ready.2.trans (le_add_of_nonneg_right nn)⟩
    · exact ⟨z,mem,once b w z hb held r bound ready⟩
  obtain ⟨w,hw,first⟩ := lift _ start (by linarith only [nn,bound]) y hy
    ⟨active,by rw [dist_eq_norm]; exact close⟩
  obtain ⟨z,hz,second⟩ := lift _ (start+step) (by linarith only [nn,bound]) w hw first
  obtain ⟨window,last⟩ := once c z x hz ((history_return_inside site origin mesh box enough c).2 hx)
    (start+step+step) bound second
  have dist₀ : dist (e₀ x) p ≤ 3*A*(2*materialGridRadius n mesh)+d*(2/h^par.β) :=
    last.trans_eq (by unfold start step; ring)
  have un : 0 ≤ u := by
    have := Real.rpow_pos_of_pos site.positive (e/2-e/640)
    unfold u h
    positivity
  rw [dist_eq_norm] at dist₀
  refine ⟨window,?_,dist₀.trans count,dist₀.trans reach⟩
  rw [dist_comm]
  exact (dist_triangle _ p _).trans
    ((add_le_add (last.trans bound) (mem_closedBall.mp inner)).trans (by linarith only [un]))

#print axioms history_return_motion

end CriticalEmbedding.Feedback.PhysicalBand

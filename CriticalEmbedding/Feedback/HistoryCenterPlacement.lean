import CriticalEmbedding.Convergence.PhysicalSelectedLetterWindows

/-! # Actual support to receiving ball

One common point on the physical grid mask pays the observer window.
Each retained lattice point is known to be in the inner room, while
its field support can extend by the full Gaussian cutoff length.
The paid step includes both that length and the observer diameter.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Correction.IntegerCarriers
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_center_placement (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    {δ A : ℝ} (nn : 0 ≤ A)
    (compare : ∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p))
    (carried : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (b : Pos) (o : L) (m : Fin n → ℤ)
    {u step cut : ℝ} (short : step ≤ 4*u)
    (collar : 2*materialGridRadius n b ≤ δ)
    (limit : A*(2*materialGridRadius n b)+cut ≤ step)
    {point room : X} {i : L} (lattice : point ∈ closedBall room (4*u))
    (source : closedBall room (8*u) ⊆
      (site.chart i).target ∩ (site.chart i).symm ⁻¹' site.window i)
    {y : X} (hit : y ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o m)
    (active : (site.chart o).symm y ∈ site.window i)
    (nearby : dist (site.chart i ((site.chart o).symm y)) point ≤ cut) :
    let ob := site.chart o
    let own := site.chart i
    let Z := closedBall (nativeGridCenter (origins o) b m) (materialGridRadius n b)
    y ∈ Z ∧ ob.symm y ∈ site.window o ∧
    ∀ z ∈ Z, z ∈ ob.target →
      let p := ob.symm z
      p ∈ own.source ∧ p ∈ site.window i ∧
      own p ∈ closedBall room (8*u) ∧ dist (own p) room ≤ step+4*u ∧
      dist (own p) point ≤ step := by
  intro ob own Z
  have inside := (nativeGridPaletteWindow_spec site origins b o m).2.2 hit
  have loc : y ∈ Z := ball_subset_closedBall
    (nativeGridPaletteWindow_subset_receiver site origins b o m inside)
  have resident : ob.symm y ∈ site.window o := by
    obtain ⟨x,hx,eq⟩ := hit
    have support := physicalGridMask_tsupport site.atlas site.center site.scale origins b o m hx
    change ob x = y at eq
    rw [← eq,ob.left_inv (site.atlas.subordinate o support)]
    exact carried o support
  refine ⟨loc,resident,?_⟩
  intro z hz target p
  have sep : dist (ob p) (ob (ob.symm y)) ≤ 2*materialGridRadius n b := by
    rw [show ob p = z from ob.right_inv target,ob.right_inv inside.1,two_mul]
    have back : dist (nativeGridCenter (origins o) b m) y ≤ materialGridRadius n b := by
      rw [dist_comm]
      exact mem_closedBall.mp loc
    exact (dist_triangle z (nativeGridCenter (origins o) b m) y).trans
      (add_le_add (mem_closedBall.mp hz) back)
  obtain ⟨valid,jump⟩ := compare o i (ob.symm y) p active resident (ob.map_target target)
    ((mul_le_of_le_one_left dist_nonneg site.smallScale).trans (sep.trans collar))
  have first : dist (own p) point ≤ step :=
    (dist_triangle _ (own (ob.symm y)) _).trans
      ((add_le_add (jump.trans (mul_le_mul_of_nonneg_left sep nn)) nearby).trans limit)
  have second : dist (own p) room ≤ step+4*u :=
    (dist_triangle _ point _).trans (add_le_add first (mem_closedBall.mp lattice))
  have visit : own p ∈ closedBall room (8*u) :=
    mem_closedBall.mpr (by linarith only [second,short])
  have paid : own.symm (own p) ∈ site.window i := (source visit).2
  rw [own.left_inv valid] at paid
  exact ⟨valid,paid,visit,second,first⟩

#print axioms history_center_placement

end CriticalEmbedding.Feedback.PhysicalBand

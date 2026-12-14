import CriticalEmbedding.Feedback.HistoryJacobianDrift
import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-! # Frequency comparison at the first surviving lattice point

Use the convex part of the first owner's room reached from the
observer. The paid step already includes the full receiver diameter
and one Gaussian flight. Every intermediate point lies in the second
owner's charged window too. Freeze only the transition between the
owners and retain the derivative at the actual observer center.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

theorem history_center_pair [CompactSpace M]
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M,
    site.atlas = atlas → site.window = window →
    ∀ (o i j : L) (A δ step u : ℝ), 0 ≤ A → 0 < u → step ≤ δ → A*step+step ≤ 4*u →
    (∀ (p y : M), p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    let ob := site.chart o
    let e := site.chart i
    let d := site.chart j
    ∀ (y₁ y₂ c₁ c₂ z : X), z ∈ ob.target →
    closedBall y₁ (8*u) ⊆ e.target ∩ e.symm ⁻¹' site.window i →
    closedBall y₂ (8*u) ⊆ d.target ∩ d.symm ⁻¹' site.window j →
    c₁ ∈ closedBall y₁ (4*u) → c₂ ∈ closedBall y₂ (4*u) →
    let p := ob.symm z
    p ∈ site.window i → p ∈ site.window j →
    e p ∈ closedBall y₁ (8*u) → dist (e p) c₁ ≤ step → dist (d p) c₂ ≤ step →
    let ref := d (e.symm c₁)
    let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
    let C := fderiv ℝ ((d : M → X) ∘ (ob.symm : X → M)) z
    let Z := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) c₁
    ref ∈ closedBall y₂ (8*u) ∧ dist c₂ ref ≤ A*step+step ∧ ‖Z‖ ≤ B ∧
    ∀ η ξ : Cov, ‖η.comp C-(ξ.comp Z).comp J‖ ≤
      (‖η-ξ‖*B+‖ξ‖*(B^2*step))*‖J‖ := by
  obtain ⟨B,one,paid⟩ := history_jacobian_drift atlas.chart atlas.smoothChart window
    (fun i => (closed i).isCompact) inside
  refine ⟨B,one,?_⟩
  intro site same aligned
  subst atlas
  subst window
  intro o i j A δ step u nn up collar fit compare ob e d y₁ y₂ c₁ c₂ z hz first
    second inner₁ inner₂ p hp hq start step₁ step₂ ref J C Z
  let x := e p
  let K := closedBall y₁ (8*u) ∩ closedBall x step
  have convex : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hx : x ∈ K := ⟨start,mem_closedBall_self (dist_nonneg.trans step₁)⟩
  have hc : c₁ ∈ K :=
    ⟨closedBall_subset_closedBall (by linarith only [up] : 4*u ≤ 8*u) inner₁,
      mem_closedBall.mpr (by rw [dist_comm]; exact step₁)⟩
  have movement (v) (hv : v ∈ K) : e.symm v ∈ d.source ∧
      d (e.symm v) ∈ closedBall y₂ (8*u) ∧ dist c₂ (d (e.symm v)) ≤ A*step+step := by
    have target := (first hv.1).1
    have near₁ : dist (e (e.symm v)) (e p) ≤ step := by
      rw [e.right_inv target]
      exact mem_closedBall.mp hv.2
    obtain ⟨present,move⟩ := compare p (e.symm v) hq hp (e.map_target target)
      ((mul_le_of_le_one_left dist_nonneg site.smallScale).trans (near₁.trans collar))
    have near₂ : dist (d (e.symm v)) c₂ ≤ A*step+step :=
      (dist_triangle _ (d p) _).trans
        (add_le_add (move.trans (mul_le_mul_of_nonneg_left near₁ nn)) step₂)
    refine ⟨present,mem_closedBall.mpr ((dist_triangle _ c₂ _).trans ?_),by rw [dist_comm]; exact near₂⟩
    have bound := mem_closedBall.mp inner₂
    linarith only [bound,near₂,fit]
  have place (v) (hv : v ∈ K) : v ∈ e.target ∧ e.symm v ∈ site.window j ∩ site.window i := by
    obtain ⟨present,visit,_⟩ := movement v hv
    have here : d.symm (d (e.symm v)) ∈ site.window j := (second visit).2
    rw [d.left_inv present] at here
    exact ⟨(first hv.1).1,here,(first hv.1).2⟩
  have read := paid site.center site.scale site.smallScale i j K convex place
  refine ⟨(movement _ hc).2.1,(movement _ hc).2.2,(read c₁ hc x hx).1,?_⟩
  let leg := (e : M → X) ∘ (ob.symm : X → M)
  let cross := (d : M → X) ∘ (e.symm : X → M)
  let direct := (d : M → X) ∘ (ob.symm : X → M)
  have U := (ob.isOpen_inter_preimage_symm e.open_source).mem_nhds
    (show z ∈ ob.target ∩ ob.symm ⁻¹' e.source from ⟨hz,site.inside i hp⟩)
  have V := (e.isOpen_inter_preimage_symm d.open_source).mem_nhds
    (show x ∈ e.target ∩ e.symm ⁻¹' d.source from ⟨(place x hx).1,(movement x hx).1⟩)
  have smooth (l : L) := nativeChart_mem_maximalAtlas (site.atlas.smoothChart l)
    (site.center l) site.scale
  have diff : DifferentiableAt ℝ leg z :=
    ((maximalTransition_contDiffOn (smooth i) (smooth o)).contDiffAt U).differentiableAt (by simp)
  have diff₂ : DifferentiableAt ℝ cross x :=
    ((maximalTransition_contDiffOn (smooth j) (smooth i)).contDiffAt V).differentiableAt (by simp)
  have agree : direct =ᶠ[𝓝 z] cross ∘ leg := by
    filter_upwards [U] with v hv
    change d (ob.symm v) = d (e.symm (e (ob.symm v)))
    rw [e.left_inv hv.2]
  have chain : C = (fderiv ℝ cross x).comp J :=
    agree.fderiv_eq.trans (fderiv_comp z (show DifferentiableAt ℝ cross (leg z) from diff₂) diff)
  intro η ξ
  rw [chain]
  change ‖(η.comp (fderiv ℝ cross x)-ξ.comp Z).comp J‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((read x hx c₁ hc).2.2 η ξ |>.trans ?_) (norm_nonneg _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left step₁ (sq_nonneg _)) (norm_nonneg _))

#print axioms history_center_pair

end CriticalEmbedding.Feedback.PhysicalBand

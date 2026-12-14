import CriticalEmbedding.Feedback.VisitTail
import CriticalEmbedding.Convergence.PhysicalGridCutoffJets

/-!
The physical partition covers every occupied packet centre. This uses
the actual grid, including the given finite truncation, before deciding
which Fourier labels survive. It does not require a nonzero self-mode.
-/

noncomputable section
open Set Function Filter Manifold Metric
open scoped ContDiff Topology
namespace CriticalEmbedding.Feedback
open Convergence Convergence.Smoothing Endpoint Installation

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L]

theorem physicalGrid_visit_center (A : BufferedScalarAtlas L n M)
    (base : L → E n) (s : {u : ℝ // 0 < u}) (origins : L → E n)
    (mesh : {u : ℝ // 0 < u}) (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (A.part i) →
      gridCardinalStencil (nativeChart (A.nativeCharts base s i) (origins i) mesh x) ⊆ box)
    (ob : OpenPartialHomeomorph M (E n)) (c : E n) (hc : c ∈ ob.target)
    (α : M → ℝ) (active : α (ob.symm c) ≠ 0) :
    ∃ i : L, ∃ m ∈ box,
      let mask := physicalGridMask A base s origins mesh i m
      let source := ob.target.indicator (mask ∘ (ob.symm : E n → M))
      ob.symm c ∈ tsupport mask ∩ tsupport α ∧ c ∈ tsupport source ∧
      ∀ (d R : ℝ), 0 < d → 0 < R → ∀ χ : E n → ℝ, Continuous χ →
        (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
        (∀ y : E n, c + d • y ∈ tsupport χ → ‖y‖ < R →
          χ =ᶠ[𝓝 (c+d • y)] fun _ => 1) →
        ∀ x ∈ ball c (d*R), χ =ᶠ[𝓝 x] fun _ => 1 := by
  classical
  let cells := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
  let part := physicalGridPartition A base s origins mesh box enough
  have total : (∑ q : ↥cells, part q (ob.symm c)) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ (ob.symm c))
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  let i := q.val.1
  let m := q.val.2
  let mask := physicalGridMask A base s origins mesh i m
  let source := ob.target.indicator (mask ∘ (ob.symm : E n → M))
  have eq : ⇑(part q) = mask :=
    (physicalGridPartition_spec A base s origins mesh box enough).1 q
  have nz : mask (ob.symm c) ≠ 0 := by rw [← eq]; exact hq
  have sc : c ∈ tsupport source := by
    apply subset_tsupport
    change ob.target.indicator (mask ∘ (ob.symm : E n → M)) c ≠ 0
    rw [Set.indicator_of_mem hc]
    exact nz
  refine ⟨i, m, (Finset.mem_product.mp q.property).2, ⟨subset_tsupport _ nz,
    subset_tsupport _ active⟩, sc, ?_⟩
  intro d R hd hr χ continuous flat plateau x hx
  have one : χ c = 1 := (flat c sc).eq_of_nhds
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact (visitMask_eq_center hd hr continuous plateau hy).trans one


/-- The chart and grid cell are fixed before any family of cutoffs.
Each member of the family works for every Schwartz profile on that
same centre, at the original width. -/
theorem physicalGrid_centered_profiles (A : BufferedScalarAtlas L n M)
    (base : L → E n) (s : {u : ℝ // 0 < u}) (origins : L → E n)
    (mesh : {u : ℝ // 0 < u}) (ob : OpenPartialHomeomorph M (E n))
    (c : E n) (hc : c ∈ ob.target) (α : M → ℝ) (active : α (ob.symm c) ≠ 0)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (A.part i) →
      gridCardinalStencil (nativeChart (A.nativeCharts base s i) (origins i) mesh x) ⊆ box)
    (d : {u : ℝ // 0 < u})
    {a ρ β γ : ℝ} (ha : 0 < a) (small : a ≤ 1) (hp : 0 < ρ)
    (N : ℕ) (order : γ ≤ (N:ℝ)*β) :
    ∃ i : L, ∃ m ∈ box,
      let mask := physicalGridMask A base s origins mesh i m
      let source := ob.target.indicator (mask ∘ (ob.symm : E n → M))
      ob.symm c ∈ tsupport mask ∩ tsupport α ∧
      ∀ _thin : (d:ℝ) ≤ mesh, ∀ (χ : E n → ℝ) (J : ℕ) (C : ℝ),
        ForcingJet J mesh univ univ χ C →
        (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
        (∀ y : E n, c + (d:ℝ) • y ∈ tsupport χ → ‖y‖ < ρ * a^(-β) →
          χ =ᶠ[𝓝 (c + (d:ℝ) • y)] fun _ => 1) →
        (∀ x ∈ ball c ((d:ℝ) * (ρ * a^(-β))), χ =ᶠ[𝓝 x] fun _ => 1) ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : SchwartzMap (E n) V),
          ForcingJet J d univ univ (fun x => (χ x - 1) • f ((d:ℝ)⁻¹ • (x-c)))
            ((2:ℝ)^J * (C+1) * ((∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ N k f)
              / ρ^N) * a^γ) := by
  obtain ⟨i, m, hm, atCell, atSource, all⟩ :=
    physicalGrid_visit_center A base s origins mesh box enough ob c hc α active
  refine ⟨i, m, hm, atCell, ?_⟩
  intro thin χ J C cut flat plateau
  refine ⟨all _ _ d.property (mul_pos hp (Real.rpow_pos_of_pos ha _)) χ
    (continuousOn_univ.mp cut.smooth.continuousOn) flat plateau, ?_⟩
  intro V inst₁ inst₂ f
  exact visit_paid_tail J N d mesh thin c f χ ha small hp order cut
    (flat c atSource).eq_of_nhds plateau

#print axioms physicalGrid_visit_center
#print axioms physicalGrid_centered_profiles

end CriticalEmbedding.Feedback

import CriticalEmbedding.Incidence.SiteCutoffs

/-!
# Every monotone turnoff bound persists for the same site functions

No new functions are chosen when a cost or budget is supplied. The finite
incidence pattern already retained by `exists_smooth_site_cutoffs` forces any
simultaneously present closed supports to have a common original core point.
This is the simultaneous-cost part of TeX 688–704, including points outside
the original loss locus and repeated targets. The graph-theoretic bound on
the original cores is still its separate input.
-/

set_option autoImplicit false

open Set

namespace CriticalEmbedding.Incidence

variable {σ M : Type*} [Fintype σ] [TopologicalSpace M]

noncomputable def siteCoreNames (K : σ → Set M) (x : M) : Finset σ := by
  classical
  exact Finset.univ.filter fun s => x ∈ K s

/-- Any finite set of actually active closed supports can be witnessed at
one point of the original compact cores. This is a finite-intersection
consequence and does not choose a new layout for the point. -/
theorem active_sites_have_common_core
    (K : σ → Set M) (χ : σ → M → ℝ)
    (hinc : ∀ f : Finset σ, (⋂ s ∈ f, K s) = ∅ →
      (⋂ s ∈ f, tsupport (χ s)) = ∅) (x : M) :
    ∃ y : M, activeSiteNames χ x ⊆ siteCoreNames K y := by
  classical
  have hn : (⋂ s ∈ activeSiteNames χ x, K s).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    apply eq_empty_iff_forall_notMem.mp (hinc _ he) x
    exact mem_iInter.mpr fun s => mem_iInter.mpr fun hs => (Finset.mem_filter.mp hs).2
  obtain ⟨y, hy⟩ := hn
  refine ⟨y, ?_⟩
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_iInter.mp (mem_iInter.mp hy s) hs⟩

/-- Every monotone cost bound on the original cores holds on the entire
material space for these same closed supports, with no multiplicative loss
from the number of colors or sites. -/
theorem site_cost_le_of_core_cost
    (K : σ → Set M) (χ : σ → M → ℝ)
    (hinc : ∀ f : Finset σ, (⋂ s ∈ f, K s) = ∅ →
      (⋂ s ∈ f, tsupport (χ s)) = ∅)
    (cost : Finset σ → ℕ) (hmono : Monotone cost) (budget : ℕ)
    (hbudget : ∀ y, cost (siteCoreNames K y) ≤ budget) (x : M) :
    cost (activeSiteNames χ x) ≤ budget := by
  obtain ⟨y, hxy⟩ := active_sites_have_common_core K χ hinc x
  exact (hmono hxy).trans (hbudget y)

/-- It suffices to establish the old cost bound on the actual loss locus
containing all cores, together with the cost of the empty active inventory. -/
theorem site_cost_le_of_loss_core_cost
    (Z : Set M) (K : σ → Set M) (χ : σ → M → ℝ)
    (hsite : ∀ s, K s ⊆ Z)
    (hinc : ∀ f : Finset σ, (⋂ s ∈ f, K s) = ∅ →
      (⋂ s ∈ f, tsupport (χ s)) = ∅)
    (cost : Finset σ → ℕ) (hmono : Monotone cost) (budget : ℕ)
    (hzero : cost ∅ ≤ budget)
    (hbudget : ∀ y ∈ Z, cost (siteCoreNames K y) ≤ budget) (x : M) :
    cost (activeSiteNames χ x) ≤ budget := by
  classical
  apply site_cost_le_of_core_cost K χ hinc cost hmono budget
  intro y
  by_cases hy : y ∈ Z
  · exact hbudget y hy
  have hempty : siteCoreNames K y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact hy (hsite s (Finset.mem_filter.mp hs).2)
  rw [hempty]
  exact hzero

end CriticalEmbedding.Incidence

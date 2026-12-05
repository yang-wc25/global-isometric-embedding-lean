import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
import CriticalEmbedding.Foundations.Target

/-! A closed observation set fixes one smooth cutoff before the endpoint maps and widths. -/

noncomputable section
open Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

/-- Choose a unit plateau around the closed observation set and keep the closed support
of its cutoff inside the genuine chart target. The observation set may be unbounded. -/
theorem exists_chartObservation_cutoff
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M (E n)) {Q : Set (E n)}
    (hQ : IsClosed Q) (hQa : Q ⊆ a.target) :
    ∃ (ψ : E n → ℝ) (V : Set (E n)),
      ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ a.target ∧
      IsOpen V ∧ Q ⊆ V ∧ V ⊆ a.target ∧ EqOn ψ (fun _ => 1) V ∧
      ∀ z, ψ z ∈ Icc (0 : ℝ) 1 := by
  have hd : Disjoint a.targetᶜ Q :=
    disjoint_left.mpr fun _ hz hq => hz (hQa hq)
  obtain ⟨ψ, hzero, hone, hrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E n)
      (n := ⊤) a.open_target.isClosed_compl hQ hd
  obtain ⟨U, hU, hQU, hUone⟩ := mem_nhdsSet_iff_exists.mp hone
  refine ⟨ψ, U ∩ a.target, ψ.contMDiff.contDiff, ?_, hU.inter a.open_target,
    subset_inter hQU hQa, inter_subset_right, ?_, hrange⟩
  · intro z hz
    by_contra hzout
    have hzeroAt := eventually_nhdsSet_iff_forall.mp hzero z hzout
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzeroAt) hz
  · intro z hz
    exact hUone hz.1

end CriticalEmbedding.NewBatch09

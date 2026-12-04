module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Baire.Lemmas

/-! Directed real shift election after the integral row scales are fixed,
manuscript lines 1177–1182. Only the finitely many actual nonzero linear
denominators are removed from the already chosen open neighborhood. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

theorem nonzeroLinearFormOpenDense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    IsOpen {x | L x ≠ 0} ∧ Dense {x | L x ≠ 0} := by
  refine ⟨isOpen_ne_fun L.continuous continuous_const, ?_⟩
  have hker : L.ker ≠ ⊤ := by
    intro h
    apply hL
    ext x
    have hx : x ∈ L.ker := by rw [h]; trivial
    exact hx
  have hint : interior (L.ker : Set E) = ∅ := by
    by_contra h
    exact hker (L.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
  exact interior_eq_empty_iff_dense_compl.mp hint

/-- All finite denominator exclusions are imposed on one point of the same
given real open set. The empty test family and zero-dimensional source are
handled by the statement itself. -/
theorem existsAvoidingFiniteLinearZeros {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype T]
    (L : T → E →L[ℝ] ℝ) (hL : ∀ t, L t ≠ 0)
    (U : Set E) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∀ t, L t x ≠ 0 := by
  let S : T → Set E := fun t => {x | L t x ≠ 0}
  have hS : Dense (⋂ t, S t) := by
    rw [← Set.sInter_range]
    exact (Set.finite_range S).dense_sInter
      (Set.forall_mem_range.mpr fun t => (nonzeroLinearFormOpenDense (L t) (hL t)).1)
      (Set.forall_mem_range.mpr fun t => (nonzeroLinearFormOpenDense (L t) (hL t)).2)
  obtain ⟨x, hxU, hx⟩ := hS.inter_open_nonempty U hU hUne
  exact ⟨x, hxU, fun t => Set.mem_iInter.mp hx t⟩

/-- Distinct directed shift slots give a true nonzero denominator form even
when one of its two coefficients is zero. All pairs are elected together. -/
theorem existsDirectedShiftsWithNonzeroDenominators {Name T : Type*}
    [Fintype Name] [Fintype T]
    (left right : T → Name) (hdistinct : ∀ t, left t ≠ right t)
    (a b : T → ℝ) (hnonzero : ∀ t, a t ≠ 0 ∨ b t ≠ 0)
    (U : Set (Name → ℝ)) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ c ∈ U, ∀ t, a t * c (left t) + b t * c (right t) ≠ 0 := by
  classical
  let L : T → (Name → ℝ) →L[ℝ] ℝ := fun t =>
    a t • ContinuousLinearMap.proj (left t) + b t • ContinuousLinearMap.proj (right t)
  have hL (t : T) : L t ≠ 0 := by
    intro hz
    rcases hnonzero t with ha | hb
    · have h := DFunLike.congr_fun hz (Pi.single (left t) 1)
      have hr : right t ≠ left t := (hdistinct t).symm
      apply ha
      simpa [L, hr] using h
    · have h := DFunLike.congr_fun hz (Pi.single (right t) 1)
      apply hb
      simpa [L, hdistinct t] using h
  obtain ⟨c, hc, hall⟩ := existsAvoidingFiniteLinearZeros L hL U hU hUne
  refine ⟨c, hc, ?_⟩
  intro t
  simpa [L] using hall t

#print axioms nonzeroLinearFormOpenDense
#print axioms existsAvoidingFiniteLinearZeros
#print axioms existsDirectedShiftsWithNonzeroDenominators

end CriticalEmbedding.Coefficients.Continuation

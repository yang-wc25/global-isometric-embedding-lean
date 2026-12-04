import CriticalEmbedding.Coefficients.Continuation.MaskedKernelFloor

/-! A single kernel margin for every fixed list of the prescribed size,
before selecting the list of varying physical labels (manuscript 1436–1460).
The label set may change discontinuously with the mark or tangent vector. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped BigOperators Classical

/-- A finite family of positive numbers has one positive lower bound,
including when the indexing type is empty. -/
theorem finitePositiveLowerBounds {D : Type*} [Fintype D]
    (a : D → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i, κ ≤ a i := by
  classical
  have h (s : Finset D) : ∃ κ : ℝ, 0 < κ ∧ ∀ i ∈ s, κ ≤ a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨κ, hκ, hle⟩ := ih
      refine ⟨min κ (a i), lt_min hκ (ha i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj)
  obtain ⟨κ, hκ, hle⟩ := h Finset.univ
  exact ⟨κ, hκ, fun i => hle i (Finset.mem_univ i)⟩

/-- All fixed lists of size `m` share the same strictly positive Gram
floor on the actual held kernels. Thus the list can be chosen afterwards,
with no regularity assumption on that choice and no division by a mask. -/
theorem compactAllMaskedListFloors {P E F I : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [DecidableEq I]
    (K : Set P) (hK : IsCompact K) (B : P → E →L[ℝ] F)
    (row : P → I → E →L[ℝ] ℝ) (mask : P → I → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun x => row x i) K)
    (hmask : ∀ i, ContinuousOn (fun x => mask x i) K)
    (k d m : ℕ) (hbudget : k + d ≤ m)
    (hloss : ∀ x ∈ K, (Finset.univ.filter fun i => mask x i = 0).card ≤ d)
    (hdetect : ∀ x ∈ K, ∀ v : E, B x v = 0 → v ≠ 0 →
      ∀ t : Finset I, t.card = k → ∃ i ∈ t, row x i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : Finset I, s.card = m → ∀ x ∈ K,
      ∀ v : E, B x v = 0 →
        κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask x i * row x i v) ^ 2 := by
  classical
  let Lists := {s : Finset I // s.card = m}
  have each (s : Lists) : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ K,
      ∀ v : E, B x v = 0 →
        κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s.val, (mask x i * row x i v) ^ 2 := by
    apply compactMaskedKernelFloor K hK B row mask hB hrow hmask s.val k d
    · simpa only [s.property] using hbudget
    · intro x hx
      apply le_trans (Finset.card_le_card ?_) (hloss x hx)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    · intro x hx v hv hv0 t ht hcard
      exact hdetect x hx v hv hv0 t hcard
  choose a ha hfloor using each
  obtain ⟨κ, hκ, hle⟩ := finitePositiveLowerBounds a ha
  refine ⟨κ, hκ, ?_⟩
  intro s hs x hx v hv
  exact (mul_le_mul_of_nonneg_right (hle ⟨s, hs⟩) (sq_nonneg ‖v‖)).trans
    (hfloor ⟨s, hs⟩ x hx v hv)

/-- A lower bound valid for every list of size `m` survives a later choice
inside an arbitrary active set with at least `m` members. -/
theorem squareSumFloor_on_active {I : Type*} [DecidableEq I]
    (active : Finset I) (reading : I → ℝ) (m : ℕ) (hsize : m ≤ active.card)
    (bound : ℝ)
    (hfixed : ∀ s : Finset I, s.card = m → bound ≤ ∑ i ∈ s, reading i ^ 2) :
    bound ≤ ∑ i ∈ active, reading i ^ 2 := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hsize
  exact (hfixed s hcard).trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => sq_nonneg (reading i)))

#print axioms finitePositiveLowerBounds
#print axioms compactAllMaskedListFloors
#print axioms squareSumFloor_on_active

end CriticalEmbedding.Coefficients.Continuation

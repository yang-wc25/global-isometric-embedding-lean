import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Phase-one checks for compact marked families

These are small interface checks for TeX 1513, 1531 and 1555--1559.
The actual incidence set, path-space evaluation, bundle smoothness and continuous
singular-value functions must still be constructed. The section-selection and
fixed-energy epimorphism conclusions are not asserted here.
-/

open Set

namespace CriticalEmbedding.Stress.Phase1

universe u v w

/-- Existential projection of a closed set along a compact mark space is closed. -/
theorem compactMarkedProjectionClosed
    {P : Type u} {K : Type v} [TopologicalSpace P] [TopologicalSpace K]
    [CompactSpace K] {C : Set (P × K)} (hC : IsClosed C) :
    IsClosed {p : P | ∃ k : K, (p, k) ∈ C} := by
  have heq : {p : P | ∃ k : K, (p, k) ∈ C} = Prod.fst '' C := by
    ext p
    simp
  rw [heq]
  exact isClosedMap_fst_of_compactSpace C hC

/-- Universal membership in an open set over compact marks is an open condition. -/
theorem compactMarkedConditionOpen
    {P : Type u} {K : Type v} [TopologicalSpace P] [TopologicalSpace K]
    [CompactSpace K] {O : Set (P × K)} (hO : IsOpen O) :
    IsOpen {p : P | ∀ k : K, (p, k) ∈ O} := by
  have heq : {p : P | ∀ k : K, (p, k) ∈ O} =
      {p : P | ∃ k : K, (p, k) ∈ Oᶜ}ᶜ := by
    ext p
    simp
  rw [heq]
  exact (compactMarkedProjectionClosed hO.isClosed_compl).isOpen_compl

/-- An explicit continuous evaluation gives the open all-marks test. -/
theorem compactMarkedEvaluationOpen
    {P : Type u} {K : Type v} {T : Type w}
    [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace T]
    [CompactSpace K] {f : P × K → T} (hf : Continuous f)
    {O : Set T} (hO : IsOpen O) :
    IsOpen {p : P | ∀ k : K, f (p, k) ∈ O} :=
  compactMarkedConditionOpen (hO.preimage hf)

/-- Continuous strict positivity on a compact base has a common positive bound,
including the empty base. -/
theorem compactPositiveFloor
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
  simpa using (isCompact_univ.exists_forall_le' (a := (0 : ℝ))
    hf.continuousOn (by simpa using hpos))

#print axioms compactMarkedProjectionClosed
#print axioms compactMarkedConditionOpen
#print axioms compactMarkedEvaluationOpen
#print axioms compactPositiveFloor

end CriticalEmbedding.Stress.Phase1

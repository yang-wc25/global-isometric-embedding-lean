import CriticalEmbedding.Stress.SphereEvaluation
import Mathlib.Data.Finset.Card

/-!
# From the nominated-list floor to the actual compression variation

An assertion about all lists of size m can be vacuous when there are fewer
than m labels. The cardinality condition is explicit below. It is discharged
by the separate dimension arithmetic in the intended large-dimension use.
-/

namespace CriticalEmbedding.Stress
open scoped BigOperators

variable {I W : Type*} [Fintype I]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Adding the other nonnegative named squares retains a floor on a chosen
list. No row or mask is replaced. -/
theorem full_row_floor_of_sublist
    (row : I → W →ₗ[ℝ] ℝ) (s : Finset I) (κ : ℝ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2) :
    ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2 := by
  intro w
  exact (hfloor w).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => sq_nonneg (row i w)))

/-- The existence of a list is checked before using the all-lists bound. -/
theorem full_row_floor_of_named_lists
    (row : I → W →ₗ[ℝ] ℝ) (m : ℕ) (hm : m ≤ Fintype.card I) (κ : ℝ)
    (hfloor : ∀ s : Finset I, s.card = m → ∀ w,
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2) :
    ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2 := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset I).card by simpa only [Finset.card_univ] using hm)
  exact full_row_floor_of_sublist row s κ (hfloor s hs)

/-- Direct connection of C05's actual named-list floor to the rank-three
double-reading tangent construction at a nominated held fiber. -/
theorem exists_compression_tangent_of_named_list_floor {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (row : I → W →ₗ[ℝ] ℝ) (m : ℕ) (hm : m ≤ Fintype.card I)
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ s : Finset I, s.card = m → ∀ w,
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hlin : ∀ i, LinearIndependent ℝ (r i))
    (hr : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (δC : W →ₗ[ℝ] E) (second : I → E) :
    ∃ H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∀ i, (∑ a : Fin 4, inner ℝ (A i (EuclideanSpace.single a 1))
        (H i (EuclideanSpace.single a 1))) = 0) ∧
      (∀ w, (∑ i, row i w • H i (r i 0)) = δC w) ∧
      ∀ i, H i (r i 1) = second i :=
  exists_compression_tangent_of_gram_floor row κ hκ
    (full_row_floor_of_named_lists row m hm κ hfloor) A r hlin hr δC second

#print axioms full_row_floor_of_sublist
#print axioms full_row_floor_of_named_lists
#print axioms exists_compression_tangent_of_named_list_floor

end CriticalEmbedding.Stress

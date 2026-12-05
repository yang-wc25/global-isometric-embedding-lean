import CriticalEmbedding.NewBatch04.HardyWords
import CriticalEmbedding.NewBatch04.Commutator
import CriticalEmbedding.NewBatch04.CompactCongruence

/-!
# Products of normally ordered Hardy monomials

The two coordinate lists of a monomial give its antiholomorphic and
holomorphic factors. Permuting either list preserves the bounded operator.
The finite-word multiplication law is the algebraic step in lines 1698–1702
of the pinned manuscript.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

theorem holomorphicWord_compactCommute_adjoint (a b : List (Fin m)) :
    compactCommute (holomorphicWord a) (holomorphicWord b).adjoint := by
  rw [adjoint_holomorphicWord]
  apply compactCommute_list_prod
  intro A hA B hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
  exact compactCommute_symm (isCompactOperator_hardyCommutator j i)

/-- Ordered multiplication of two monomials has exactly the scalar-symbol product
up to a compact error, for arbitrary holomorphic and antiholomorphic degrees. -/
theorem normalMonomial_mul_compact (β α δ γ : List (Fin m)) :
    compactCongruent (normalMonomial β α * normalMonomial δ γ)
      (normalMonomial (β ++ δ) (α ++ γ)) := by
  have hadj : (holomorphicWord (β ++ δ)).adjoint =
      (holomorphicWord β).adjoint * (holomorphicWord δ).adjoint := by
    rw [holomorphicWord_append, holomorphicWord_comm β δ]
    exact ContinuousLinearMap.adjoint_comp _ _
  have h := compactCongruent_mul_left (holomorphicWord β).adjoint
    (compactCongruent_mul_right (holomorphicWord_compactCommute_adjoint α δ)
      (holomorphicWord γ))
  unfold normalMonomial
  rw [hadj, holomorphicWord_append]
  simpa only [mul_assoc] using h

/-- The compact error for the product of two arbitrary finite scalar sums of
normal monomials. Both finite index sets can be empty. -/
theorem finiteNormalPolynomial_mul_compact {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ) (β α : ι → List (Fin m)) (δ γ : κ → List (Fin m)) :
    IsCompactOperator
      ((∑ i ∈ s, c i • normalMonomial (β i) (α i)) *
       (∑ j ∈ t, d j • normalMonomial (δ j) (γ j)) -
       ∑ i ∈ s, ∑ j ∈ t, (c i * d j) • normalMonomial (β i ++ δ j) (α i ++ γ j)) := by
  let F (i : ι) := normalMonomial (β i) (α i)
  let G (j : κ) := normalMonomial (δ j) (γ j)
  let P (i : ι) (j : κ) := normalMonomial (β i ++ δ j) (α i ++ γ j)
  change compactCongruent ((∑ i ∈ s, c i • F i) * (∑ j ∈ t, d j • G j))
    (∑ i ∈ s, ∑ j ∈ t, (c i * d j) • P i j)
  rw [Finset.sum_mul]
  apply compactCongruent_sum s
  intro i _
  rw [Finset.mul_sum]
  apply compactCongruent_sum t
  intro j _
  have h : compactCongruent ((c i * d j) • (F i * G j)) ((c i * d j) • P i j) :=
    compactCongruent_smul _ (normalMonomial_mul_compact _ _ _ _)
  have he : (c i • F i) * (d j • G j) = (c i * d j) • (F i * G j) := by
    apply ContinuousLinearMap.ext
    intro x
    change c i • F i (d j • G j x) = (c i * d j) • F i (G j x)
    rw [map_smul, smul_smul]
  rwa [he]

end CriticalEmbedding.NewBatch04

import CriticalEmbedding.NewBatch04.MonomialToeplitz
import CriticalEmbedding.NewBatch04.MatrixBlocks

/-! Finite complex matrix coefficients act on normalized Hardy monomials in the order in which
the matrices occur in the symbol product (manuscript lines 1700–1702). -/

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ} {I J K ι κ : Type*} [Fintype I] [Fintype J] [Fintype K]

def normalPolynomialMatrix (s : Finset ι) (A : ι → Matrix I J ℂ)
    (β α : ι → List (Fin m)) : Matrix I J (HardySpace m →L[ℂ] HardySpace m) :=
  fun i j => ∑ a ∈ s, A a i j • normalMonomial (β a) (α a)

/-- Multiplying finite sums of normal monomials with finite rectangular matrix coefficients
agrees modulo compacts with the product of their symbols, in the specified matrix order. -/
theorem matrixNormalPolynomial_compact (s : Finset ι) (t : Finset κ)
    (A : ι → Matrix I J ℂ) (B : κ → Matrix J K ℂ)
    (β α : ι → List (Fin m)) (δ γ : κ → List (Fin m)) :
    IsCompactOperator
      ((blockOperator (normalPolynomialMatrix s A β α)).comp
          (blockOperator (normalPolynomialMatrix t B δ γ)) -
        blockOperator (fun i k => ∑ a ∈ s, ∑ b ∈ t,
          ((A a * B b) i k) • normalMonomial (β a ++ δ b) (α a ++ γ b))) := by
  apply blockOperator_comp_sub_compact
  intro i k
  let T (a : ι) (b : κ) := normalMonomial (β a ++ δ b) (α a ++ γ b)
  let term (j : J) (a : ι) (b : κ) := (A a i j * B b j k) • T a b
  have hsum : (∑ j, ∑ a ∈ s, ∑ b ∈ t, term j a b) =
      ∑ a ∈ s, ∑ b ∈ t, (A a * B b) i k • T a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    exact (Finset.sum_smul (s := Finset.univ) (f := fun j => A a i j * B b j k)
      (x := T a b)).symm
  change compactCongruent (∑ j : J, normalPolynomialMatrix s A β α i j *
    normalPolynomialMatrix t B δ γ j k) (∑ a ∈ s, ∑ b ∈ t, (A a * B b) i k • T a b)
  rw [← hsum]
  exact compactCongruent_sum Finset.univ
    (fun j : J => normalPolynomialMatrix s A β α i j * normalPolynomialMatrix t B δ γ j k)
    (fun j => ∑ a ∈ s, ∑ b ∈ t, term j a b)
    (fun j _ => finiteNormalPolynomial_mul_compact s t (fun a => A a i j)
      (fun b => B b j k) β α δ γ)

end CriticalEmbedding.NewBatch04

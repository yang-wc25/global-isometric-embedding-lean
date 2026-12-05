module

public import CriticalEmbedding.NewBatch04.Checks
public import CriticalEmbedding.NewBatch04.HardyWords
public import CriticalEmbedding.NewBatch04.SphereRelation
public import CriticalEmbedding.NewBatch04.MatrixBlocks

/-! Pointwise symbols and ordered rectangular matrix multiplication for the
coefficient-space monomials. Disk checks detect the sign convention at the
constant monomial, where interchanging creation and annihilation changes the
operator by a rank-one projection. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ} {I J K ι κ : Type*}

/-- Complex value of a coordinate word at z. -/
def wordValue (z : Fin m → ℂ) (a : List (Fin m)) : ℂ :=
  (a.map z).prod

/-- The scalar symbol of a normally ordered operator is conjugate-linear
in the first coordinate word. -/
def normalMonomialValue (z : Fin m → ℂ) (β α : List (Fin m)) : ℂ :=
  star (wordValue z β) * wordValue z α

theorem normalMonomialValue_append (z : Fin m → ℂ) (β α δ γ : List (Fin m)) :
    normalMonomialValue z (β ++ δ) (α ++ γ) =
      normalMonomialValue z β α * normalMonomialValue z δ γ := by
  simp only [normalMonomialValue, wordValue, List.map_append, List.prod_append, star_mul]
  ring

/-- Pointwise evaluation of the same matrix coefficients and words used by
`normalPolynomialMatrix`. This definition applies to rectangular matrices. -/
def matrixSymbolValue (z : Fin m → ℂ) (s : Finset ι) (A : ι → Matrix I J ℂ)
    (β α : ι → List (Fin m)) : Matrix I J ℂ :=
  ∑ a ∈ s, normalMonomialValue z (β a) (α a) • A a

/-- The convolution of coefficient matrices in the compact-remainder formula
evaluates pointwise to the ordered product F(z)G(z), on and off the sphere. -/
theorem matrixSymbolValue_mul [Fintype J] (z : Fin m → ℂ) (s : Finset ι) (t : Finset κ)
    (A : ι → Matrix I J ℂ) (B : κ → Matrix J K ℂ)
    (β α : ι → List (Fin m)) (δ γ : κ → List (Fin m)) :
    matrixSymbolValue z s A β α * matrixSymbolValue z t B δ γ =
      ∑ a ∈ s, ∑ b ∈ t, normalMonomialValue z (β a ++ δ b) (α a ++ γ b) • (A a * B b) := by
  unfold matrixSymbolValue
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, normalMonomialValue_append]

/-- Every normally ordered monomial times the polynomial defining the unit
sphere relation quantizes to zero on the coefficient space. -/
theorem normalMonomial_sphere_sum (hm : 0 < m) (β α : List (Fin m)) :
    (∑ j : Fin m, normalMonomial (j :: β) (j :: α)) = normalMonomial β α := by
  have h (j : Fin m) : normalMonomial (j :: β) (j :: α) =
      ((holomorphicWord β).adjoint * ((hardyShift j).adjoint * hardyShift j)) *
      holomorphicWord α := by
    change star (hardyShift j * holomorphicWord β) * (hardyShift j * holomorphicWord α) = _
    rw [star_mul]
    simp only [mul_assoc]
    rfl
  have hI : (∑ j : Fin m, (hardyShift j).adjoint * hardyShift j) = 1 :=
    hardyShift_sum_adjoint_comp hm
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hI, mul_one]
  rfl

/-- In the disk, multiplying the holomorphic symbol first gives the negative
of the projection onto constants as the remainder. -/
theorem disk_hol_anti_error :
    normalMonomial ([] : List (Fin 1)) [0] * normalMonomial [0] [] - normalMonomial [0] [0] =
      -((lp.singleContinuousLinearMap ℂ (fun _ : HardyIndex 1 => ℂ) 2 0).comp
        (lp.evalCLM ℂ (fun _ : HardyIndex 1 => ℂ) 2 0)) := by
  have h := congrArg Neg.neg hardyCommutator_fin_one
  simpa only [normalMonomial, holomorphicWord_nil, holomorphicWord_cons, mul_one,
    ContinuousLinearMap.adjoint_one, one_mul, hardyCommutator, neg_sub,
    ContinuousLinearMap.mul_def] using h

/-- In the opposite disk order the product is already in normal form. -/
theorem disk_anti_hol_error :
    normalMonomial ([0] : List (Fin 1)) [] * normalMonomial [] [0] - normalMonomial [0] [0] = 0 := by
  simp only [normalMonomial, holomorphicWord_nil, holomorphicWord_cons, mul_one,
    ContinuousLinearMap.adjoint_one, one_mul, sub_self]

#print axioms matrixSymbolValue_mul
#print axioms normalMonomial_sphere_sum
#print axioms disk_hol_anti_error
#print axioms disk_anti_hol_error

end CriticalEmbedding.NewBatch04

import CriticalEmbedding.NewBatch06.PhysicalPairRestriction

/-! The compatibility readings and the Hermitian reading of one physical table. -/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι]

/-- The complex symplectic pairings of all the position and covector columns. -/
def phaseCompatibilityMatrix (X F : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  X.transpose * F - F.transpose * X

private theorem phaseCompatibilityMatrix_entry (X F : Matrix ι κ ℂ) (i j : κ) :
    phaseCompatibilityMatrix X F i j =
      (X.transpose * F) i j - (X.transpose * F) j i := by
  have ht : F.transpose * X = (X.transpose * F).transpose := by simp
  simp only [phaseCompatibilityMatrix, ht, Matrix.sub_apply, Matrix.transpose_apply]

variable [Fintype κ] [DecidableEq κ]

def physicalCompatibilityRealForm (X F : Matrix ι κ ℂ) : LinearMap.BilinForm ℝ (κ → ℝ) :=
  ((phaseCompatibilityMatrix X F).map Complex.re).toBilin'

def physicalCompatibilityImagForm (X F : Matrix ι κ ℂ) : LinearMap.BilinForm ℝ (κ → ℝ) :=
  ((phaseCompatibilityMatrix X F).map Complex.im).toBilin'

/-- Real compatibility, imaginary compatibility, and imaginary Hermitian
pairing in the order of the three independent physical readings. -/
def physicalReadingForms (X F : Matrix ι κ ℂ) : Fin 3 → LinearMap.BilinForm ℝ (κ → ℝ) :=
  ![physicalCompatibilityRealForm X F, physicalCompatibilityImagForm X F, physicalImagForm X F]

/-- Each entry on the selected actual columns is the complex compatibility
reading of the corresponding ordered real pair. -/
theorem phaseCompatibilityMatrix_realPair_apply (X F : Matrix ι κ ℂ) (a c : κ → ℝ)
    (i j : Fin 2) :
    phaseCompatibilityMatrix (X * realPairColumns a c) (F * realPairColumns a c) i j =
      ⟨physicalCompatibilityRealForm X F (![a,c] i) (![a,c] j),
        physicalCompatibilityImagForm X F (![a,c] i) (![a,c] j)⟩ := by
  have hp (P : Matrix κ (Fin 2) ℂ) :
      phaseCompatibilityMatrix (X * P) (F * P) =
        P.transpose * (phaseCompatibilityMatrix X F * P) := by
    simp only [phaseCompatibilityMatrix, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.mul_sub]
  rw [hp]
  apply Complex.ext <;>
    simp [realPairColumns, physicalCompatibilityRealForm, physicalCompatibilityImagForm,
      Matrix.toBilin'_apply, Matrix.mul_apply, Finset.mul_sum, Complex.mul_re,
      Complex.mul_im, mul_assoc]

theorem physicalReadingForms_isAlt (X F : Matrix ι κ ℂ) (i : Fin 3) :
    (physicalReadingForms X F i).IsAlt := by
  have h (a : κ → ℝ) :
      (⟨physicalCompatibilityRealForm X F a a, physicalCompatibilityImagForm X F a a⟩ : ℂ) = 0 :=
    (phaseCompatibilityMatrix_realPair_apply X F a a 0 0).symm.trans
      ((phaseCompatibilityMatrix_entry _ _ 0 0).trans (sub_self _))
  fin_cases i
  · exact fun a => congrArg Complex.re (h a)
  · exact fun a => congrArg Complex.im (h a)
  · exact physicalImagForm_isAlt X F

/-- Both real compatibility readings vanish precisely when the chosen two
physical columns have zero complex symplectic pairing matrix. -/
theorem phaseCompatibilityMatrix_realPair_eq_zero_iff (X F : Matrix ι κ ℂ) (a c : κ → ℝ) :
    phaseCompatibilityMatrix (X * realPairColumns a c) (F * realPairColumns a c) = 0 ↔
      physicalCompatibilityRealForm X F a c = 0 ∧ physicalCompatibilityImagForm X F a c = 0 := by
  let X' := X * realPairColumns a c
  let F' := F * realPairColumns a c
  have hcross := phaseCompatibilityMatrix_realPair_apply X F a c 0 1
  change phaseCompatibilityMatrix X' F' 0 1 =
    ⟨physicalCompatibilityRealForm X F a c, physicalCompatibilityImagForm X F a c⟩ at hcross
  constructor
  · intro h
    have h₀ := hcross.symm.trans (congrFun (congrFun h 0) 1)
    exact ⟨congrArg Complex.re h₀, congrArg Complex.im h₀⟩
  · rintro ⟨hA, hB⟩
    have h₀ : phaseCompatibilityMatrix X' F' 0 1 = 0 := hcross.trans (Complex.ext hA hB)
    have hswap : phaseCompatibilityMatrix X' F' 1 0 = 0 := by
      rw [phaseCompatibilityMatrix_entry] at h₀ ⊢
      exact sub_eq_zero.mpr (sub_eq_zero.mp h₀).symm
    have hdiag (i : Fin 2) : phaseCompatibilityMatrix X' F' i i = 0 :=
      (phaseCompatibilityMatrix_entry _ _ i i).trans (sub_self _)
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact h₀
    · exact hswap
    · exact hdiag 1

/-- Conjugating both physical tables changes the sign of precisely the
imaginary compatibility reading among the three alternating forms. -/
theorem physicalCompatibilityForms_conjugate (X F : Matrix ι κ ℂ) :
    physicalCompatibilityRealForm (X.map conj) (F.map conj) = physicalCompatibilityRealForm X F ∧
      physicalCompatibilityImagForm (X.map conj) (F.map conj) = -physicalCompatibilityImagForm X F ∧
      physicalImagForm (X.map conj) (F.map conj) = physicalImagForm X F := by
  have hΩ : phaseCompatibilityMatrix (X.map conj) (F.map conj) =
      (phaseCompatibilityMatrix X F).map conj := by
    ext i j
    simp [phaseCompatibilityMatrix, Matrix.mul_apply]
  have hA : ((phaseCompatibilityMatrix X F).map conj).map Complex.re =
      (phaseCompatibilityMatrix X F).map Complex.re := by ext i j; rfl
  have hB : ((phaseCompatibilityMatrix X F).map conj).map Complex.im =
      -((phaseCompatibilityMatrix X F).map Complex.im) := by ext i j; simp
  have hJ : (-((phaseRowGram X F).map conj)).map Complex.im =
      (phaseRowGram X F).map Complex.im := by ext i j; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [physicalCompatibilityRealForm, hΩ, hA]
  · simp only [physicalCompatibilityImagForm, hΩ, hB, map_neg]
  · simp only [physicalImagForm, phaseRowGram_conjugate, hJ]

/-- A conjugation elected by inertia preserves independence at the same real
left vector. The three evaluations scale by the units 1, −1, 1. -/
theorem physicalReadingForms_conjugate_independent_iff (X F : Matrix ι κ ℂ) (a : κ → ℝ) :
    LinearIndependent ℝ (fun i => physicalReadingForms (X.map conj) (F.map conj) i a) ↔
      LinearIndependent ℝ (fun i => physicalReadingForms X F i a) := by
  obtain ⟨hA, hB, hJ⟩ := physicalCompatibilityForms_conjugate X F
  let signs : Fin 3 → ℝˣ := ![1, -1, 1]
  have heq : (fun i => physicalReadingForms (X.map conj) (F.map conj) i a) =
      signs • (fun i => physicalReadingForms X F i a) := by
    funext i
    fin_cases i <;> simp [signs, physicalReadingForms, hA, hB, hJ, Units.smul_def]
    exact (neg_one_smul ℝ _).symm
  rw [heq]
  exact LinearIndependent.units_smul_iff _ _

end CriticalEmbedding.NewBatch06

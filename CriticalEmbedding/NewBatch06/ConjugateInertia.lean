import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.NewBatch06.Inertia
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Realizing the inertia sign by conjugating the physical columns

The two alternatives at manuscript line 1952 come from keeping the actual
position and covector matrices or conjugating them together. The rank test is
on the real part of their Hermitian contraction, before either choice.
-/

open Matrix
open scoped Matrix ComplexConjugate

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι]

/-- The unweighted physical contraction is Hermitian on all its columns. -/
theorem phaseRowGram_isHermitian (X F : Matrix ι κ ℂ) :
    (phaseRowGram X F).IsHermitian := by
  unfold Matrix.IsHermitian phaseRowGram
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  have hc : star ((2 * Complex.I)⁻¹ : ℂ) = -(2 * Complex.I)⁻¹ := by
    simp
  rw [hc, neg_smul, ← smul_neg, neg_sub]

/-- Simultaneous conjugation sends the entire physical Gram matrix to its
negative conjugate, for any number of columns. -/
theorem phaseRowGram_conjugate (X F : Matrix ι κ ℂ) :
    phaseRowGram (X.map conj) (F.map conj) = -((phaseRowGram X F).map conj) := by
  ext i j
  simp [phaseRowGram, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, map_ofNat]

variable [Fintype κ] [DecidableEq κ]

/-- Real bilinear form on coefficient vectors of the actual physical columns. -/
noncomputable def physicalRealForm (X F : Matrix ι κ ℂ) : LinearMap.BilinForm ℝ (κ → ℝ) :=
  Matrix.toBilin' ((phaseRowGram X F).map Complex.re)

theorem physicalRealForm_isSymm (X F : Matrix ι κ ℂ) :
    (physicalRealForm X F).IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.mpr
  ext i j
  have h := congrArg Complex.re ((phaseRowGram_isHermitian X F).apply i j)
  simpa using h

theorem physicalRealForm_conjugate (X F : Matrix ι κ ℂ) :
    physicalRealForm (X.map conj) (F.map conj) = -physicalRealForm X F := by
  have h : (phaseRowGram (X.map conj) (F.map conj)).map Complex.re =
      -((phaseRowGram X F).map Complex.re) := by
    rw [phaseRowGram_conjugate]
    ext i j
    simp
  simp only [physicalRealForm, h, map_neg]

/-- The matrix rank appearing in the physical data equals the rank of the
curried real form used by inertia. -/
theorem physicalRealForm_rank (X F : Matrix ι κ ℂ) :
    Module.finrank ℝ (physicalRealForm X F).range = ((phaseRowGram X F).map Complex.re).rank := by
  let A := (phaseRowGram X F).map Complex.re
  have hs : A.toBilin'.IsSymm := physicalRealForm_isSymm X F
  have hk : A.toBilin'.ker = A.mulVecLin.ker := by
    ext x
    change (A.toBilin' x = 0) ↔ A *ᵥ x = 0
    have he (y : κ → ℝ) : A.toBilin' x y = y ⬝ᵥ A *ᵥ x :=
      (hs.eq x y).trans (A.toBilin'_apply' y x)
    constructor
    · intro hx
      funext i
      have hi := DFunLike.congr_fun hx (Pi.single i 1)
      rw [he, single_one_dotProduct] at hi
      exact hi
    · intro hx
      apply LinearMap.ext
      intro y
      change A.toBilin' x y = 0
      rw [he, hx]
      simp
  have hb := A.toBilin'.finrank_range_add_finrank_ker
  have hm := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hb
  change Module.finrank ℝ A.toBilin'.range = Module.finrank ℝ A.mulVecLin.range
  omega

/-- A rank-nine real part gives a positive five-dimensional subspace for one
actual pair of physical matrices, either the input pair or its simultaneous conjugate. -/
theorem exists_positive_physical_columns (X F : Matrix ι κ ℂ)
    (hrank : 9 ≤ ((phaseRowGram X F).map Complex.re).rank) :
    ∃ X' F' : Matrix ι κ ℂ,
      ((X' = X ∧ F' = F) ∨ (X' = X.map conj ∧ F' = F.map conj)) ∧
      ∃ P : Submodule ℝ (κ → ℝ), 5 ≤ Module.finrank ℝ P ∧
        ∀ x ∈ P, x ≠ 0 → 0 < physicalRealForm X' F' x x := by
  obtain ⟨s, hs, P, hdim, hp⟩ := exists_five_dimensional_signed_positive_subspace
    (physicalRealForm X F) (physicalRealForm_isSymm X F) ((physicalRealForm_rank X F) ▸ hrank)
  rcases hs with rfl | rfl
  · exact ⟨X, F, Or.inl ⟨rfl, rfl⟩, P, hdim, by simpa using hp⟩
  · refine ⟨X.map conj, F.map conj, Or.inr ⟨rfl, rfl⟩, P, hdim, ?_⟩
    simpa [physicalRealForm_conjugate] using hp

/-- Real and imaginary column matrices reconstructed entry by entry. -/
def columnsOfRealImag (U V : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  fun i j => ⟨U i j, V i j⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem columnsOfRealImag_neg_im (U V : Matrix ι κ ℝ) :
    columnsOfRealImag U (-V) = (columnsOfRealImag U V).map conj := rfl

/-- In real coordinates, the simultaneous physical conjugation changes the
sign of every imaginary position and covector column with one common sign. -/
theorem exists_positive_physical_columns_of_real_imag (Xr Xi Fr Fi : Matrix ι κ ℝ)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag Xr Xi)
      (columnsOfRealImag Fr Fi)).map Complex.re).rank) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ P : Submodule ℝ (κ → ℝ),
      5 ≤ Module.finrank ℝ P ∧ ∀ x ∈ P, x ≠ 0 →
        0 < physicalRealForm (columnsOfRealImag Xr (s • Xi))
          (columnsOfRealImag Fr (s • Fi)) x x := by
  obtain ⟨X, F, hchoice, P, hdim, hp⟩ := exists_positive_physical_columns
    (columnsOfRealImag Xr Xi) (columnsOfRealImag Fr Fi) hrank
  rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, P, hdim, by simpa using hp⟩
  · exact ⟨-1, Or.inr rfl, P, hdim, by simpa [columnsOfRealImag_neg_im] using hp⟩

/-- When the position and covector columns are real-linear in the right input,
both column changes are realized by keeping the same real part and replacing
the imaginary right vector by itself or its negative. -/
theorem exists_positive_physical_right_pair {W : Type*} [AddCommGroup W] [Module ℝ W]
    (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank) :
    ∃ b₂' : W, (b₂' = b₂ ∨ b₂' = -b₂) ∧ ∃ P : Submodule ℝ (κ → ℝ),
      5 ≤ Module.finrank ℝ P ∧ ∀ x ∈ P, x ≠ 0 →
        0 < physicalRealForm (columnsOfRealImag (X b₁) (X b₂'))
          (columnsOfRealImag (F b₁) (F b₂')) x x := by
  obtain ⟨s, hs, P, hd, hp⟩ := exists_positive_physical_columns_of_real_imag
    (X b₁) (X b₂) (F b₁) (F b₂) hrank
  refine ⟨s • b₂, ?_, P, hd, ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · simpa only [map_smul] using hp

end CriticalEmbedding.NewBatch06

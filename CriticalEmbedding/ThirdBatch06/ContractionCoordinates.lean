import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms

/-! # Coordinates for the symplectic and Hermitian contractions

The first raw index selects the real or imaginary position; the second
selects the real or imaginary covector. Matrix row and column indices
retain the position-first order of manuscript lines 1941–1948.
-/

open Matrix CriticalEmbedding.NewBatch06
open scoped Matrix ComplexConjugate

namespace CriticalEmbedding.ThirdBatch06

/-- Read the two complex matrices from the four real contraction tables. -/
noncomputable def contractionReadings {κ : Type*}
    (R : Fin 2 → Fin 2 → Matrix κ κ ℝ) : Matrix κ κ ℂ × Matrix κ κ ℂ :=
  let C := columnsOfRealImag (R 0 0 - R 1 1) (R 0 1 + R 1 0)
  let D := columnsOfRealImag (R 0 0 + R 1 1) (R 0 1 - R 1 0)
  (C - C.transpose, (2 * Complex.I)⁻¹ • (D - Dᴴ))

/-- Four real tables realizing the two requested complex readings. -/
noncomputable def prescribedContractionTables {κ : Type*}
    (A B J S : Matrix κ κ ℝ) : Fin 2 → Fin 2 → Matrix κ κ ℝ :=
  ![![fun a c => A a c / 4 - J a c / 2, fun a c => B a c / 4 + S a c / 2],
    ![fun a c => B a c / 4 - S a c / 2, fun a c => -(A a c) / 4 - J a c / 2]]

/-- The explicit section preserves the order of the three alternating readings
and the symmetric reading. In complex coordinates it chooses C=Ω/2 and D=iT. -/
theorem contractionReadings_prescribed {κ : Type*} (A B J S : Matrix κ κ ℝ)
    (hA : A.transpose = -A) (hB : B.transpose = -B)
    (hJ : J.transpose = -J) (hS : S.transpose = S) :
    contractionReadings (prescribedContractionTables A B J S) =
      (columnsOfRealImag A B, columnsOfRealImag S J) := by
  let R := prescribedContractionTables A B J S
  let C := columnsOfRealImag (R 0 0 - R 1 1) (R 0 1 + R 1 0)
  let D := columnsOfRealImag (R 0 0 + R 1 1) (R 0 1 - R 1 0)
  have hC (a c : κ) : C a c = ⟨A a c / 2, B a c / 2⟩ := by
    apply Complex.ext
    · change (A a c / 4 - J a c / 2) - (-(A a c) / 4 - J a c / 2) = A a c / 2
      ring
    · change (B a c / 4 + S a c / 2) + (B a c / 4 - S a c / 2) = B a c / 2
      ring
  have hD (a c : κ) : D a c = ⟨-(J a c), S a c⟩ := by
    apply Complex.ext
    · change (A a c / 4 - J a c / 2) + (-(A a c) / 4 - J a c / 2) = -(J a c)
      ring
    · change (B a c / 4 + S a c / 2) - (B a c / 4 - S a c / 2) = S a c
      ring
  apply Prod.ext
  · apply Matrix.ext
    intro a c
    have ha : A c a = -(A a c) := congrFun (congrFun hA a) c
    have hb : B c a = -(B a c) := congrFun (congrFun hB a) c
    change C a c - C c a = ⟨A a c, B a c⟩
    rw [hC, hC, ha, hb]
    apply Complex.ext <;> dsimp <;> ring
  · apply Matrix.ext
    intro a c
    have hj : J c a = -(J a c) := congrFun (congrFun hJ a) c
    have hs : S c a = S a c := congrFun (congrFun hS a) c
    change ((2 : ℂ) * Complex.I)⁻¹ * (D a c - star (D c a)) = ⟨S a c, J a c⟩
    apply (inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)).mpr
    rw [hD, hD, hj, hs]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Substituting the actual position and covector columns gives the existing
physical compatibility and Gram matrices for the same pair of columns. -/
theorem contractionReadings_physical {ι κ : Type*} [Fintype ι]
    (Xr Xi Fr Fi : Matrix ι κ ℝ) :
    contractionReadings
      ![![Xr.transpose * Fr, Xr.transpose * Fi],
        ![Xi.transpose * Fr, Xi.transpose * Fi]] =
      (phaseCompatibilityMatrix (columnsOfRealImag Xr Xi) (columnsOfRealImag Fr Fi),
       phaseRowGram (columnsOfRealImag Xr Xi) (columnsOfRealImag Fr Fi)) := by
  let X := columnsOfRealImag Xr Xi
  let F := columnsOfRealImag Fr Fi
  let C := columnsOfRealImag (Xr.transpose * Fr - Xi.transpose * Fi)
    (Xr.transpose * Fi + Xi.transpose * Fr)
  let D := columnsOfRealImag (Xr.transpose * Fr + Xi.transpose * Fi)
    (Xr.transpose * Fi - Xi.transpose * Fr)
  have hC : C = X.transpose * F := by
    apply Matrix.ext
    intro a c
    apply Complex.ext <;>
      simp [C, X, F, columnsOfRealImag, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hD : D = Xᴴ * F := by
    apply Matrix.ext
    intro a c
    apply Complex.ext <;>
      simp [D, X, F, columnsOfRealImag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib, sub_eq_add_neg]
  change (C - C.transpose, (2 * Complex.I)⁻¹ • (D - Dᴴ)) =
    (phaseCompatibilityMatrix X F, phaseRowGram X F)
  rw [hC, hD]
  simp [phaseCompatibilityMatrix, phaseRowGram]

end CriticalEmbedding.ThirdBatch06

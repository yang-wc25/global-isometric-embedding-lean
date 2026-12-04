module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-! Coordinate transport for the fixed real plane tests at manuscript lines
1006–1009 and 1047–1079. These are actual finite-dimensional isometries and
Gram identities. Specializing a common numerical open set still requires the
mixed-incidence dimension producer; this file does not assert that producer. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Matrix

/-- Changing all material components carries both sides of the actual Gram
equation by the same congruence, leaving the formal coefficient matrix fixed. -/
theorem materialGramCongruence {K A B J : Type*} [CommRing K]
    [Fintype A] [Fintype B] [Fintype J]
    (U : Matrix B A K) (P : Matrix A J K) (D : Matrix J J K) :
    (U * P) * D * (U * P).transpose = U * (P * D * P.transpose) * U.transpose := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- An invertible material coordinate change preserves the same Gram
equation, including a prescribed nonzero right-hand side. -/
theorem materialGramCongruenceIff {K A J : Type*} [CommRing K]
    [Fintype A] [DecidableEq A] [Fintype J]
    (U R : Matrix A A K) (hRU : R * U = 1)
    (P : Matrix A J K) (D : Matrix J J K) (Q : Matrix A A K) :
    (U * P) * D * (U * P).transpose = U * Q * U.transpose ↔
      P * D * P.transpose = Q := by
  rw [materialGramCongruence]
  constructor
  · intro h
    have hinj (Z : Matrix A A K) :
        R * (U * Z * U.transpose) * R.transpose = Z := by
      calc
        _ = (R * U) * Z * (R * U).transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Z := by rw [hRU]; simp
    simpa only [hinj] using congrArg (fun Z : Matrix A A K => R * Z * R.transpose) h
  · intro h
    rw [h]

/-- In orthonormal material coordinates the negative metric matrix is fixed
by the same orthogonal transport used on every raw first derivative. -/
theorem orthogonalFixedGramEquationIff {A J : Type*}
    [Fintype A] [DecidableEq A] [Fintype J]
    (U : Matrix A A ℝ) (hleft : U.transpose * U = 1) (hright : U * U.transpose = 1)
    (P : Matrix A J ℝ) (D : Matrix J J ℝ) :
    (U * P) * D * (U * P).transpose = -1 ↔ P * D * P.transpose = -1 := by
  have hQ : U * (-1 : Matrix A A ℝ) * U.transpose = -1 := by
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hright]
  simpa only [hQ] using materialGramCongruenceIff U U.transpose hleft P D (-1)

/-- Two real material planes of the same dimension are related by an ambient
linear isometry. This is pointwise finite-dimensional geometry and imposes no
global frame or orientation on a material manifold. -/
theorem existsAmbientMaterialPlaneIsometry {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V) (hdim : Module.finrank ℝ S = Module.finrank ℝ T) :
    ∃ U : V ≃ₗᵢ[ℝ] V, S.map U.toLinearEquiv.toLinearMap = T := by
  let e : S ≃ₗᵢ[ℝ] T := (stdOrthonormalBasis ℝ S).repr.trans
    (((stdOrthonormalBasis ℝ T).reindex (finCongr hdim.symm)).repr.symm)
  let L : S →ₗᵢ[ℝ] V := T.subtypeₗᵢ.comp e.toLinearIsometry
  let U : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)
  have hU (s : S) : U s = (e s : V) := by
    change L.extend s = L s
    exact L.extend_apply s
  refine ⟨U, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : U y = (e ⟨y, hy⟩ : V) := hU ⟨y, hy⟩
    change U y = x at hxy
    rw [← hxy, heq]
    exact (e ⟨y, hy⟩).property
  · intro hx
    let s : S := e.symm ⟨x, hx⟩
    refine ⟨s, s.property, ?_⟩
    change U s = x
    rw [hU]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

#print axioms materialGramCongruence
#print axioms materialGramCongruenceIff
#print axioms orthogonalFixedGramEquationIff
#print axioms existsAmbientMaterialPlaneIsometry

end CriticalEmbedding.Coefficients.Continuation

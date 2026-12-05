import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A transverse family of two-planes at a positive direction

This is the linear-algebra step in manuscript line 1952, before opening the
high-corank Schur block. The real and complex forms are evaluated
on the frame supplied by the election at the same marked direction.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch06

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Determinant of the two-by-two Hermitian block with real part S and
alternating imaginary part J on the ordered pair (a,c). -/
def planeDiscriminant (S J : LinearMap.BilinForm ℝ X) (a c : X) : ℝ :=
  S a a * S c c - (S a c) ^ 2 - (J a c) ^ 2

/-- The determinant is polynomial on this affine line, including when
the ambient vector space has only the algebraic structure of a module. -/
theorem contDiff_planeDiscriminant_line {n : ℕ∞ω} (S J : LinearMap.BilinForm ℝ X) (a c₀ c₁ : X) :
    ContDiff ℝ n (fun t : ℝ => planeDiscriminant S J a (c₀ + t • c₁)) := by
  simp only [planeDiscriminant, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_planeDiscriminant_line (S J : LinearMap.BilinForm ℝ X) (a c₀ c₁ : X) :
    Continuous (fun t : ℝ => planeDiscriminant S J a (c₀ + t • c₁)) :=
  (contDiff_planeDiscriminant_line (n := 0) S J a c₀ c₁).continuous

/-- Positivity near zero uses the two positive diagonal values, the vanishing
real cross reading at the center and the normalized imaginary reading supplied
on the actual marked line. -/
theorem planeDiscriminant_window_of_readings (S J : LinearMap.BilinForm ℝ X)
    {a c₀ c₁ : X} (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hJline : ∀ t : ℝ, J a (c₀ + t • c₁) = t) :
    0 < planeDiscriminant S J a c₀ ∧
      ∀ᶠ t : ℝ in 𝓝 0, 0 < planeDiscriminant S J a (c₀ + t • c₁) := by
  have hJ₀ : J a c₀ = 0 := by simpa using hJline 0
  have h₀ : 0 < planeDiscriminant S J a c₀ := by
    simpa [planeDiscriminant, hS₀, hJ₀] using mul_pos ha hc
  refine ⟨h₀, continuousAt_const.eventually_lt
    (continuous_planeDiscriminant_line S J a c₀ c₁).continuousAt ?_⟩
  simpa using h₀

open scoped ComplexOrder ComplexConjugate Matrix

/-- The actual complex Hermitian block read on the ordered pair. Symmetry and
alternation identify the opposite off-diagonal entry with the conjugate. -/
def restrictedHermitianBlock (S J : LinearMap.BilinForm ℝ X) (a c : X) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let e : Fin 2 → X := ![a, c]
  Matrix.of fun i j => (⟨S (e i) (e j), J (e i) (e j)⟩ : ℂ)

private theorem restrictedHermitianBlock_eq (S J : LinearMap.BilinForm ℝ X)
    (hs : S.IsSymm) (hj : J.IsAlt) (a c : X) :
    restrictedHermitianBlock S J a c =
      !![(S a a : ℂ), (⟨S a c, J a c⟩ : ℂ);
        conj (⟨S a c, J a c⟩ : ℂ), (S c c : ℂ)] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [restrictedHermitianBlock, hj.self_eq_zero, hs.eq a c, hj.neg_eq a c]

private theorem hermitianPair_posDef {p q : ℝ} (z : ℂ) (hp : 0 < p)
    (h : 0 < p * q - Complex.normSq z) :
    (!![(p : ℂ), z; conj z, (q : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, z / (p : ℂ); 0, 1]
  let d : Fin 2 → ℂ := ![(p : ℂ), ((p * q - Complex.normSq z) / p : ℝ)]
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal (fun i => by
    fin_cases i
    · exact Complex.zero_lt_real.mpr hp
    · exact Complex.zero_lt_real.mpr (div_pos h hp))
  have hL : Function.Injective L.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr <| L.isUnit_iff_isUnit_det.mpr (by
      simp [L, Matrix.det_fin_two])
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have heq : Lᴴ * Matrix.diagonal d * L = !![(p : ℂ), z; conj z, (q : ℂ)] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [L, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, hpC, Complex.normSq_eq_conj_mul_self] <;>
      field_simp
    ring
  rw [← heq]
  exact hD.conjTranspose_mul_mul_same hL

/-- The inequalities used in the real crossing imply genuine complex positive
definiteness of the restricted form, including on non-real test vectors. -/
theorem restrictedHermitianBlock_posDef (S J : LinearMap.BilinForm ℝ X)
    (hs : S.IsSymm) (hj : J.IsAlt) {a c : X}
    (ha : 0 < S a a) (hd : 0 < planeDiscriminant S J a c) :
    (restrictedHermitianBlock S J a c).PosDef := by
  rw [restrictedHermitianBlock_eq S J hs hj]
  apply hermitianPair_posDef _ ha
  simpa [planeDiscriminant, Complex.normSq_mk, pow_two, sub_sub] using hd

theorem restrictedHermitianBlock_det (S J : LinearMap.BilinForm ℝ X)
    (hs : S.IsSymm) (hj : J.IsAlt) (a c : X) :
    (restrictedHermitianBlock S J a c).det = (planeDiscriminant S J a c : ℂ) := by
  rw [restrictedHermitianBlock_eq S J hs hj]
  simp [Matrix.det_fin_two, Complex.mul_conj, planeDiscriminant, Complex.normSq_mk, pow_two]
  ring

/-- The positive neighborhood for the actual complex Hermitian block, using
the frame supplied by the positive-cone election. -/
theorem positive_hermitian_window_of_readings (S J : LinearMap.BilinForm ℝ X)
    (hS : S.IsSymm) (hJ : J.IsAlt) {a c₀ c₁ : X}
    (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hJline : ∀ t : ℝ, J a (c₀ + t • c₁) = t) :
    ∀ᶠ t : ℝ in 𝓝 0, (restrictedHermitianBlock S J a (c₀ + t • c₁)).PosDef :=
  (planeDiscriminant_window_of_readings S J ha hc hS₀ hJline).2.mono fun _ ht =>
    restrictedHermitianBlock_posDef S J hS hJ ha ht

end CriticalEmbedding.NewBatch06

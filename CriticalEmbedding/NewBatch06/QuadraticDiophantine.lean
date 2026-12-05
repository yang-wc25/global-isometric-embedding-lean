import CriticalEmbedding.NewBatch06.QuadraticRatioBracket
import CriticalEmbedding.Correction.Phase1.AlgebraChecks
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-! A Diophantine estimate for the elected quadratic target and its
consequence for shifted occupations of the actual two signed values. -/

noncomputable section
open Polynomial
open scoped Polynomial

namespace CriticalEmbedding.NewBatch06

/-- A rational translate of the square root of two satisfies the denominator
bound used for the shifted occupation estimates. -/
theorem exists_quadraticSurd_diophantine_bound (q : ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 0 < j → ∀ i : ℤ,
      ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)| := by
  obtain ⟨A, B, D, hA, he⟩ := quadraticSurd_integral_equation q
  let f : ℤ[X] := C A * X ^ 2 + C B * X + C D
  have hdeg : f.natDegree = 2 := natDegree_quadratic hA.ne'
  have hne : f ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  have hroot : eval (quadraticSurd q) (f.map (algebraMap ℤ ℝ)) = 0 := by
    simpa [f] using he
  obtain ⟨K, hK, hgap⟩ :=
    Liouville.exists_pos_real_of_irrational_root (quadraticSurd_irrational q) hne hroot
  refine ⟨1 / K, one_div_pos.mpr hK, ?_⟩
  intro j hj i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let x : ℝ := (k : ℝ) + 1
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hscaled := hgap i k
  rw [hdeg] at hscaled
  change 1 ≤ x ^ 2 * (|quadraticSurd q - (i : ℝ) / x| * K) at hscaled
  have hdiff : x * |quadraticSurd q - (i : ℝ) / x| = |x * quadraticSurd q - (i : ℝ)| := by
    calc
      _ = |x * (quadraticSurd q - (i : ℝ) / x)| := by rw [abs_mul, abs_of_pos hx]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hx.ne']
  have hstrong : 1 / K / x ≤ |x * quadraticSurd q - (i : ℝ)| := by
    rw [div_div, div_le_iff₀ (mul_pos hK hx), ← hdiff]
    calc
      1 ≤ x ^ 2 * (|quadraticSurd q - (i : ℝ) / x| * K) := hscaled
      _ = _ := by ring
  have hsq : x ≤ x ^ 2 := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  simp only [Nat.cast_succ]
  exact (div_le_div_of_nonneg_left (one_div_pos.mpr hK).le hx hsq).trans hstrong

/-- One arithmetic constant applies on the entire exact ratio locus and to
all shifted occupations, with the common spectral factor supplied by c. -/
theorem exists_uniform_quadratic_shifted_floor {P : Type*}
    (lambdaPlus lambdaMinus : P → ℝ) (q : ℚ) {S : Set P} {c : ℝ}
    (hc : 0 < c) (hminus : ∀ p ∈ S, lambdaMinus p < 0)
    (hfloor : ∀ p ∈ S, c ≤ |lambdaMinus p|)
    (hratio : ∀ p ∈ S, quadraticSurd q = lambdaPlus p / |lambdaMinus p|) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ j : ℕ, 0 < j → ∀ i : ℤ,
        ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|) ∧
      ∀ p ∈ S, ∀ a b : ℕ,
        c * ε / ((a : ℝ) + 1) ^ 2 ≤
          |((a : ℝ) + 1) * lambdaPlus p + ((b : ℝ) + 1) * lambdaMinus p| ∧
        0 < |((a : ℝ) + 1) * lambdaPlus p + ((b : ℝ) + 1) * lambdaMinus p| := by
  obtain ⟨ε, hε, hgap⟩ := exists_quadraticSurd_diophantine_bound q
  refine ⟨ε, hε, hgap, ?_⟩
  intro p hp a b
  have hbound := (CriticalEmbedding.Correction.Phase1.shiftedCurlFloor_of_diophantine
    hε (hminus p hp) (hratio p hp) hgap).1 a b
  have hlower := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hfloor p hp) hε.le) (sq_nonneg ((a : ℝ) + 1))).trans hbound
  exact ⟨hlower, lt_of_lt_of_le (by positivity) hlower⟩

end CriticalEmbedding.NewBatch06

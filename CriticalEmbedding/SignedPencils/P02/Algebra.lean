import CriticalEmbedding.SignedPencils.P02.GapCoefficient
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The signed-line coefficient on a spectral gap

For the class `ell` of a line whose tensor square is trivial, the coefficient
identity at TeX 1813–1825 holds in every commutative ring. Working with the
geometric series avoids cancelling 2 in a ring with 2-torsion. The reduction
at 1897–1899 uses the same square relation.
-/

namespace CriticalEmbedding.SignedPencils.P02

open PowerSeries

variable {R : Type*} [CommRing R]

/-- TeX 1897–1898, indexed by the predecessor to include exactly positive powers. -/
theorem reducedLine_pow_succ (ell : R) (h : ell ^ 2 = 1) (k : ℕ) :
    (ell - 1) ^ (k + 1) = (-2 : R) ^ k * (ell - 1) := by
  have hsq : (ell - 1) ^ 2 = (-2 : R) * (ell - 1) := by linear_combination h
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (ell - 1) ^ (k + 1 + 1) = (ell - 1) ^ (k + 1) * (ell - 1) := pow_succ _ _
      _ = (-2 : R) ^ k * (ell - 1) ^ 2 := by rw [ih]; ring
      _ = (-2 : R) ^ (k + 1) * (ell - 1) := by rw [hsq, pow_succ]; ring

/-- The cover-product step after its geometric premise has supplied
`N * (ell - 1)^(k+1) = 0`. This conversion is valid with 2-torsion. -/
theorem positive_line_annihilator (ell N : R) (h : ell ^ 2 = 1) (k : ℕ)
    (hcover : N * (ell - 1) ^ (k + 1) = 0) :
    ((2 : R) ^ k * N) * (ell - 1) = 0 := by
  rw [reducedLine_pow_succ ell h k] at hcover
  have hsign : (-1 : R) ^ k * (-2 : R) ^ k = (2 : R) ^ k := by
    rw [← mul_pow]; norm_num
  calc
    _ = (-1 : R) ^ k * (N * ((-2 : R) ^ k * (ell - 1))) := by rw [← hsign]; ring
    _ = 0 := by rw [hcover, mul_zero]

private theorem one_sub_line_pow_succ (ell : R) (h : ell ^ 2 = 1) (k : ℕ) :
    (1 - ell) ^ (k + 1) = (2 : R) ^ k * (1 - ell) := by
  have hsq : (1 - ell) ^ 2 = (2 : R) * (1 - ell) := by linear_combination h
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (1 - ell) ^ (k + 1 + 1) = (1 - ell) ^ (k + 1) * (1 - ell) := pow_succ _ _
      _ = (2 : R) ^ k * (1 - ell) ^ 2 := by rw [ih]; ring
      _ = (2 : R) ^ (k + 1) * (1 - ell) := by rw [hsq, pow_succ]; ring

noncomputable section

/-- The numerator divided by `1 + ell*X`, expressed using only the integer
geometric series. The multiplication identity below identifies the quotient. -/
def lineRatio (ell : R) : PowerSeries R :=
  1 + C (1 - ell) * (mk 1 * X)

@[simp] theorem coeff_zero_lineRatio_pow (ell : R) (n : ℕ) :
    coeff 0 (lineRatio ell ^ n) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  simp [lineRatio]

theorem lineRatio_mul_denominator (ell : R) (h : ell ^ 2 = 1) :
    lineRatio ell * (1 + C ell * X) = 1 + X := by
  let g : PowerSeries R := mk 1
  have hg : g * (1 - X) = 1 := mk_one_mul_one_sub_eq_one R
  have he : (C ell : PowerSeries R) ^ 2 = 1 := by rw [← map_pow, h, map_one]
  change (1 + C (1 - ell) * (g * X)) * (1 + C ell * X) = 1 + X
  rw [map_sub, map_one]
  calc
    _ = 1 + C ell * X + (1 - C ell) * X * (g * (1 - X)) := by
      linear_combination -(g * X ^ 2) * he
    _ = _ := by rw [hg]; ring

theorem lineRatio_pow_mul_denominator (ell : R) (h : ell ^ 2 = 1) (n : ℕ) :
    lineRatio ell ^ n * (1 + C ell * X) ^ n = (1 + X) ^ n := by
  rw [← mul_pow, lineRatio_mul_denominator ell h]

/-- `invOfUnit` is Mathlib's formal inverse with the specified constant unit. -/
theorem lineRatio_eq_mul_invOfUnit (ell : R) (h : ell ^ 2 = 1) :
    lineRatio ell = (1 + X) * invOfUnit (1 + C ell * X) 1 := by
  have hi : (1 + C ell * X) * invOfUnit (1 + C ell * X) 1 = 1 :=
    mul_invOfUnit _ _ (by simp)
  calc
    _ = lineRatio ell * ((1 + C ell * X) * invOfUnit (1 + C ell * X) 1) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, lineRatio_mul_denominator ell h]

private theorem coeff_shifted_geom_pow (s u : ℕ) :
    coeff (s + 1) (((mk 1 : PowerSeries R) * X) ^ (u + 1)) = (s.choose u : R) := by
  rw [mul_pow, mk_one_pow_eq_mk_choose_add, coeff_mul_X_pow']
  by_cases h : u ≤ s
  · have he : u + (s + 1 - (u + 1)) = s := by omega
    rw [ite_eq_left (by omega), coeff_mk, he]
  · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem coeff_nonconstant_pow (ell : R) (h : ell ^ 2 = 1) (s u : ℕ) :
    coeff (s + 1) ((C (1 - ell) * (mk 1 * X)) ^ (u + 1)) =
      (2 : R) ^ u * (1 - ell) * (s.choose u : R) := by
  rw [mul_pow, ← map_pow, coeff_C_mul, coeff_shifted_geom_pow,
    one_sub_line_pow_succ ell h]

/-- TeX 1819–1825. Both range conventions agree because each out-of-range
binomial factor vanishes. -/
private theorem coefficient_sum_range (n s : ℕ) :
    (∑ u ∈ Finset.range n, 2 ^ u * n.choose (u + 1) * s.choose u) =
      gapCoefficient n (s + 1) := by
  simp only [gapCoefficient, Nat.add_sub_cancel]
  rcases le_total n (s + 1) with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro u _ hu
    have : n < u + 1 := by simp only [Finset.mem_range, not_lt] at hu; omega
    rw [Nat.choose_eq_zero_of_lt this, mul_zero, zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro u _ hu
    have : s < u := by simp only [Finset.mem_range, not_lt] at hu; omega
    rw [Nat.choose_eq_zero_of_lt this, mul_zero]

/-- The paper's universal coefficient identity, specialized by `ell` to any
commutative ring. The positive degree is `s+1`, and `n` may be zero. -/
theorem coeff_lineRatio_pow (ell : R) (h : ell ^ 2 = 1) (n s : ℕ) :
    coeff (s + 1) (lineRatio ell ^ n) =
      -(gapCoefficient n (s + 1) : R) * (ell - 1) := by
  rw [show -(gapCoefficient n (s + 1) : R) * (ell - 1) =
      (gapCoefficient n (s + 1) : R) * (1 - ell) by ring]
  unfold lineRatio
  rw [add_comm (1 : PowerSeries R), add_pow, map_sum]
  simp only [one_pow, mul_one, coeff_mul_natCast]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ite_false,
    zero_mul, add_zero, coeff_nonconstant_pow ell h]
  rw [← coefficient_sum_range, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  push_cast
  ring

/-- The coefficient of the actual formal quotient of TeX 1813–1825. -/
theorem coeff_gap_quotient (ell : R) (h : ell ^ 2 = 1) (n s : ℕ) :
    coeff (s + 1) (((1 + X) * invOfUnit (1 + C ell * X) 1) ^ n) =
      -(gapCoefficient n (s + 1) : R) * (ell - 1) := by
  rw [← lineRatio_eq_mul_invOfUnit ell h, coeff_lineRatio_pow ell h]

/-- Evaluation at the negative character gives the integer series of
TeX 1839–1844. The exponent `s+1` records the positive-degree restriction. -/
theorem coeff_negative_lineRatio_pow (n s : ℕ) :
    coeff (s + 1) (lineRatio (-1 : ℤ) ^ n) =
      2 * (gapCoefficient n (s + 1) : ℤ) := by
  rw [coeff_lineRatio_pow (-1 : ℤ) (by norm_num)]
  ring

/-- The coefficient equation used by the gap matrix (TeX 1827–1833).
The formal factorization and the two rank truncations are the precise
inputs supplied by the exterior powers of the two actual bundles. -/
theorem gap_row_relation (ell : R) (h : ell ^ 2 = 1) (n j i : ℕ)
    (smallKernel smallCokernel : PowerSeries R)
    (hfactor : smallCokernel = smallKernel * lineRatio ell ^ n)
    (hker : ∀ q, j < q → coeff q smallKernel = 0)
    (hcoker : ∀ q, j < q → coeff q smallCokernel = 0) :
    ∑ q ∈ Finset.range (j + 1),
      (gapCoefficient n (j + 1 + i - q) : R) * (ell - 1) * coeff q smallKernel = 0 := by
  let t := j + 1 + i
  have hj : j < t := by dsimp [t]; omega
  have htr :
      ∑ q ∈ Finset.range (j + 1), coeff q smallKernel * coeff (t - q) (lineRatio ell ^ n) =
      ∑ q ∈ Finset.range (t + 1), coeff q smallKernel * coeff (t - q) (lineRatio ell ^ n) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro q _ hq
    have hlarge : j < q := by simp only [Finset.mem_range, not_lt] at hq; omega
    rw [hker q hlarge, zero_mul]
  calc
    _ = -(∑ q ∈ Finset.range (j + 1), coeff q smallKernel * coeff (t - q) (lineRatio ell ^ n)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q < j + 1 := Finset.mem_range.mp hq
      have he : t - q = (t - q - 1) + 1 := by omega
      change (gapCoefficient n (t - q) : R) * (ell - 1) * coeff q smallKernel =
        -(coeff q smallKernel * coeff (t - q) (lineRatio ell ^ n))
      rw [he, coeff_lineRatio_pow ell h]
      ring
    _ = -coeff t (smallKernel * lineRatio ell ^ n) := by
      rw [htr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a smallKernel * coeff b (lineRatio ell ^ n)) t]
    _ = 0 := by rw [← hfactor, hcoker t hj, neg_zero]

end
end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.reducedLine_pow_succ
#print axioms CriticalEmbedding.SignedPencils.P02.lineRatio_mul_denominator
#print axioms CriticalEmbedding.SignedPencils.P02.lineRatio_pow_mul_denominator
#print axioms CriticalEmbedding.SignedPencils.P02.coeff_lineRatio_pow

#print axioms CriticalEmbedding.SignedPencils.P02.positive_line_annihilator
#print axioms CriticalEmbedding.SignedPencils.P02.coeff_gap_quotient

#print axioms CriticalEmbedding.SignedPencils.P02.gap_row_relation

#print axioms CriticalEmbedding.SignedPencils.P02.coeff_negative_lineRatio_pow

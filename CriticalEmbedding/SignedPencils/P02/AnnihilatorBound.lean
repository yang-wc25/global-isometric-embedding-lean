import CriticalEmbedding.SignedPencils.Checks.PencilSignature
import CriticalEmbedding.SignedPencils.P02.DeterminantPositivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Magnitude of the global pencil annihilator

The integer in lines 1897–1904 is formed from the actual determinants on
all `c` gaps. It is positive and strictly smaller than the required torsion
divisor, using precisely the real logarithms and ceiling in the paper's `d`.
-/

namespace CriticalEmbedding.SignedPencils.P02

open SignedPencilScratch (pencilTestDim)

/-- Candidate integer annihilator obtained by the product over the `c` gaps. -/
def gapAnnihilator (n c : ℕ) : ℤ :=
  2^(c-1) * ∏ j ∈ Finset.range c, gapDeterminant n j

/-- The exponent `m-1` of the divisor from the real projective plane. -/
noncomputable def gapTorsionExponent (c n : ℕ) : ℕ := (pencilTestDim c n + 1) / 2 - 1

theorem gapAnnihilator_pos (n c : ℕ) (hcn : c ≤ n) : 0 < gapAnnihilator n c := by
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro j hj
  exact gapDeterminant_pos n j (lt_of_lt_of_le (Finset.mem_range.mp hj) hcn)

/-- Coarse product bound, using only `c` and `n`. -/
theorem gapAnnihilator_le (n c : ℕ) (hcn : c ≤ n) :
    gapAnnihilator n c ≤ (2 : ℤ)^(c-1) * (((c:ℤ)+1)^(c^2) * (3*(n:ℤ))^(c^3)) := by
  let B : ℤ := ((c:ℤ)+1)^c * (3*(n:ℤ))^(c^2)
  have hb (j : ℕ) (hj : j < c) : gapDeterminant n j ≤ B := by
    have hfact : (j+1).factorial ≤ (c+1)^c :=
      (Nat.factorial_le hj).trans ((Nat.factorial_le_pow c).trans (Nat.pow_le_pow_left (by omega) c))
    have hpow : (3*n)^((j+1)^2) ≤ (3*n)^(c^2) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hj 2)
    apply (gapDeterminant_bounds n j (lt_of_lt_of_le hj hcn)).2.trans
    dsimp [B]
    exact_mod_cast Nat.mul_le_mul hfact hpow
  have hprod : (∏ j ∈ Finset.range c, gapDeterminant n j) ≤ ∏ _j ∈ Finset.range c, B :=
    Finset.prod_le_prod₀
      (fun j hj => (gapDeterminant_pos n j (lt_of_lt_of_le (Finset.mem_range.mp hj) hcn)).le)
      (fun j hj => hb j (Finset.mem_range.mp hj))
  have hB : B^c = ((c:ℤ)+1)^(c^2) * (3*(n:ℤ))^(c^3) := by
    dsimp [B]
    rw [mul_pow, ← pow_mul, ← pow_mul, show c*c = c^2 by ring, show c^2*c = c^3 by ring]
  simp only [Finset.prod_const, Finset.card_range, hB] at hprod
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The integer annihilator cannot reach the magnitude of the projective torsion divisor. -/
theorem gapAnnihilator_lt_torsionPower (n c : ℕ) (hc : 1 ≤ c) (hcn : c ≤ n) :
    gapAnnihilator n c < (2:ℤ)^(gapTorsionExponent c n) := by
  let x : ℝ := (c:ℝ)^3 * (Real.log (3*(n:ℝ)) / Real.log 2) +
    (c:ℝ)^2 * (Real.log ((c:ℝ)+1) / Real.log 2)
  let e := gapTorsionExponent c n
  have hcR : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (hc.trans hcn)
  have hn0 : 0 < (n:ℝ) := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 1 ≤ Real.log ((c:ℝ)+1) / Real.log 2 := by
    apply (le_div_iff₀ h2).mpr
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hnr : 0 ≤ Real.log (3*(n:ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) h2.le
  have hcx : (c:ℝ) ≤ x := by
    dsimp [x]
    calc
      _ ≤ (c:ℝ)^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℝ)) (by linarith : 0 ≤ (c:ℝ)-1)]
      _ ≤ (c:ℝ)^2 * (Real.log ((c:ℝ)+1) / Real.log 2) := by
        simpa using mul_le_mul_of_nonneg_left hr (sq_nonneg (c:ℝ))
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) hnr)
  have hd : pencilTestDim c n = ⌈8*x⌉₊ + 20 := by
    unfold pencilTestDim
    congr 2
    dsimp [x]
    ring
  have hceil : 8*x+20 ≤ (pencilTestDim c n : ℝ) := by
    rw [hd, Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.le_ceil (8*x)]
  have hround : pencilTestDim c n ≤ 2*e+2 := by dsimp [e, gapTorsionExponent]; omega
  have hroundR : (pencilTestDim c n : ℝ) ≤ 2*(e:ℝ)+2 := by exact_mod_cast hround
  have hsub : (((c-1 : ℕ):ℝ)) ≤ (c:ℝ) := by exact_mod_cast Nat.sub_le c 1
  have hex : (((c-1 : ℕ):ℝ)) + x < (e:ℝ) := by linarith
  let U : ℝ := (2:ℝ)^(c-1) * (((c:ℝ)+1)^(c^2) * (3*(n:ℝ))^(c^3))
  have hU : 0 < U := by dsimp [U]; positivity
  have hxlog : x * Real.log 2 = (c:ℝ)^3 * Real.log (3*(n:ℝ)) +
      (c:ℝ)^2 * Real.log ((c:ℝ)+1) := by
    dsimp [x]
    field_simp [ne_of_gt h2]
  have hlog : Real.log U = ((((c-1:ℕ):ℝ))+x) * Real.log 2 := by
    dsimp [U]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_pow]
    rw [add_mul, hxlog]
    ring
  have hu : U < (2:ℝ)^e := by
    apply (Real.log_lt_log_iff hU (by positivity)).mp
    rw [hlog, Real.log_pow]
    exact mul_lt_mul_of_pos_right hex h2
  have hI : (gapAnnihilator n c : ℝ) ≤ U := by
    dsimp [U]
    exact_mod_cast gapAnnihilator_le n c hcn
  exact_mod_cast hI.trans_lt hu

/-- The combinatorial integer cannot have the divisibility required on `RP^(2m-1)`. -/
theorem torsionPower_not_dvd_gapAnnihilator (n c : ℕ) (hc : 1 ≤ c) (hcn : c ≤ n) :
    ¬ (2:ℤ)^(gapTorsionExponent c n) ∣ gapAnnihilator n c := by
  intro h
  exact (gapAnnihilator_lt_torsionPower n c hc hcn).not_ge (Int.le_of_dvd (gapAnnihilator_pos n c hcn) h)

#print axioms gapAnnihilator_pos
#print axioms gapAnnihilator_lt_torsionPower
#print axioms torsionPower_not_dvd_gapAnnihilator

end CriticalEmbedding.SignedPencils.P02

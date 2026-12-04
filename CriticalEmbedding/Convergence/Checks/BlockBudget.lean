module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace CriticalEmbedding.Convergence.Checks

/-- Every finite block prefix obeys the geometric bound, for any q > 1. -/
theorem finite_prefix_quota (x p q C : ℝ) (hx : 0 < x) (hx' : x < 1)
    (hp : 0 < p) (hq : 1 < q) (hC : 0 ≤ C) (N : ℕ) :
    ∑ l ∈ Finset.range N, C * x ^ (p * q ^ l) ≤
      C * x ^ p / (1 - x ^ (p * (q - 1))) := by
  let r := x ^ (p * (q-1))
  have hr : 0 ≤ r := Real.rpow_nonneg hx.le _
  have hr' : r < 1 := Real.rpow_lt_one hx.le hx' (mul_pos hp (sub_pos.mpr hq))
  have term (l : ℕ) : x ^ (p * q ^ l) ≤ x ^ p * r ^ l := by
    have hb := one_add_mul_sub_le_pow (a := q) (by linarith) l
    calc
      x ^ (p * q ^ l) ≤ x ^ (p * (1 + (l : ℝ) * (q-1))) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx'.le (mul_le_mul_of_nonneg_left hb hp.le)
      _ = x ^ p * r ^ l := by
        rw [show p * (1 + (l:ℝ) * (q-1)) = p + (p*(q-1))*(l:ℝ) by ring,
          Real.rpow_add hx, Real.rpow_mul_natCast hx.le]
  have hsum : ∑ l ∈ Finset.range N, r ^ l ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr hr']
    exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun l _ => pow_nonneg hr l)
  calc
    _ ≤ ∑ l ∈ Finset.range N, (C * x ^ p) * r ^ l :=
      Finset.sum_le_sum fun l _ => (mul_le_mul_of_nonneg_left (term l) hC).trans_eq
        (mul_assoc _ _ _).symm
    _ = (C * x ^ p) * ∑ l ∈ Finset.range N, r ^ l := (Finset.mul_sum ..).symm
    _ ≤ (C * x ^ p) * (1-r)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (Real.rpow_nonneg hx.le _))
    _ = _ := by rw [div_eq_mul_inv]

/-- A single nonnegative control on operation indices is summable from its block quotas. -/
theorem summable_of_block_quotas (cost quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (hcost : 0 ≤ cost) (hquota : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, cost j ≤ quota r) : Summable cost := by
  apply (summable_partition hcost (s := fun r => (B r : Set ℕ)) hcover).2
  constructor
  · intro r
    exact (hasSum_fintype _).summable
  · apply hquota.of_nonneg_of_le
    · intro r
      exact tsum_nonneg fun j => hcost _
    · intro r
      simpa [tsum_fintype, Finset.sum_attach] using hblock r

/-- Applied to L¹, the positive-degree correction terms can have arbitrarily small total norm. -/
theorem signed_correction_norm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (base : ℝ → E) (a : ι → E) (d : ι → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hbase : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖base t‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ‖base t - ∑ i, (t ^ d i) • a i‖ ≤ 1 + ε := by
  let A : ℝ := ∑ i, ‖a i‖
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let t := min 1 (ε / (1 + A))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : t * (1+A) ≤ ε :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  refine ⟨t, ht, ht₁, ?_⟩
  have hpow (i) : t ^ d i ≤ t := by
    calc
      t ^ d i ≤ t ^ (1 : ℕ) := pow_le_pow_of_le_one ht.le ht₁ (hd i)
      _ = t := pow_one t
  have hsmall : ‖∑ i, (t ^ d i) • a i‖ ≤ ε := by
    calc
      _ ≤ ∑ i, ‖(t ^ d i) • a i‖ := norm_sum_le _ _
      _ ≤ ∑ i, t * ‖a i‖ := Finset.sum_le_sum (fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.le _)]
        exact mul_le_mul_of_nonneg_right (hpow i) (norm_nonneg _))
      _ = t * A := (Finset.mul_sum ..).symm
      _ ≤ ε := by linarith
  exact (norm_sub_le ..).trans (add_le_add (hbase t ht ht₁) hsmall)


/-- The finite signed correction preserves mass and cancels all specified positive moments.
The dual family and the moment formulas must be supplied by the bump/Gram construction. -/
theorem corrected_moments {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (mass : E →ₗ[ℝ] ℝ) (moment : ι → E →ₗ[ℝ] ℝ)
    (base : E) (dual : ι → E) (hbase : mass base = 1)
    (hmass : ∀ i, mass (dual i) = 0)
    (hdual : ∀ a b, moment a (dual b) = if a = b then 1 else 0) :
    let K := base - ∑ i, (moment i base) • dual i
    mass K = 1 ∧ ∀ a, moment a K = 0 := by
  dsimp
  constructor
  · simp [hbase, hmass]
  · intro a
    simp [map_sum, hdual, mul_ite]

#print axioms corrected_moments
#print axioms finite_prefix_quota
#print axioms summable_of_block_quotas
#print axioms signed_correction_norm
end CriticalEmbedding.Convergence.Checks

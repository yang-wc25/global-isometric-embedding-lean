import CriticalEmbedding.Endpoint.LogarithmicChecks
import CriticalEmbedding.Stress.Phase1.DimensionChecks

/-!
# Uniform arithmetic in the final dimension choice

Manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, lines 349–354, 409–444, 1123–1158,
1337–1342, 1381–1390, 1481–1520, 1567–1615, 1916–1923, 1948 and 3720.
The common threshold below has only a natural number as input. Its output quantifies
again over the loss at each mark and the dimensions of all the earlier tested spans.
Applications to the geometric data need a single absolute constant chosen before
a source or metric, bounding the applicable linear-direction losses by `C * ceilSqrt n`
and any additional exceptional positions by `C * (n * ceilSqrt n)`. In particular,
lines 1337–1342 and 1567–1573 require the evaluated one- and two-direction kernel
bounds. Their geometric production, identification of actual named slots and the incidence/election
arguments are separate obligations.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

/-- Lines 1148–1158. Multiplying by the denominator clears the union bound for
`2*n` second-batch rows. The estimate covers every candidate divisor simultaneously. -/
theorem largePrimeUnionFee {n m : ℕ} (hn : 0 < n) (hm : 100 < m) :
    2 ^ (2 * n) * m ^ (n / 20) < m ^ (2 * n - 7 * n / 5) := by
  let a := 2 * n - 7 * n / 5 - n / 20
  have hlen : a + n / 20 = 2 * n - 7 * n / 5 := by dsimp [a]; omega
  have hexp : 2 * n < 6 * a := by dsimp [a]; omega
  have hsub : 2 ^ (2 * n) < m ^ a := calc
    _ < 2 ^ (6 * a) := Nat.pow_lt_pow_right (by decide) hexp
    _ = (2 ^ 6) ^ a := pow_mul 2 6 a
    _ ≤ m ^ a := Nat.pow_le_pow_left (by omega) _
  calc
    _ < m ^ a * m ^ (n / 20) := Nat.mul_lt_mul_of_pos_right hsub (pow_pos (by omega) _)
    _ = _ := by rw [← pow_add, hlen]

/-- The two exact exponential comparisons after the indicator estimate on lines
1123–1137. A failed integer detection count lies below `floor (7*n/5)`, so the
respective deviations are at least `3*n/5` and `19*n/15`. -/
theorem smallPrimeUnionFees {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ (n / 20) * Real.exp (-(9 / 50 : ℝ) * n) < 1 ∧
    (100 : ℝ) ^ (n / 20) * Real.exp (-(361 / 450 : ℝ) * n) < 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 20 * ((n / 20 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show 20 * (n / 20) ≤ n by omega)
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h₁₀₀ : Real.log 100 ≤ 7 := calc
    _ ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    _ = 7 * Real.log 2 := by simpa only [Nat.cast_ofNat] using Real.log_pow 2 7
    _ ≤ 7 := by linarith
  have fee {b t : ℝ} (hb : 0 < b) (h : ((n / 20 : ℕ) : ℝ) * Real.log b + t < 0) :
      b ^ (n / 20) * Real.exp t < 1 := calc
    _ = Real.exp (((n / 20 : ℕ) : ℝ) * Real.log b + t) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hb]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr h
    _ = 1 := Real.exp_zero
  constructor
  · apply fee (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (n / 20) : (0 : ℝ) ≤ _)]
  · apply fee (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₁₀₀ (Nat.cast_nonneg (n / 20) : (0 : ℝ) ≤ _)]

private theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n ^ 2 := by
  have h : Real.sqrt (n : ℝ) ≤ (ceilSqrt n : ℝ) := Nat.le_ceil _
  have hs : (n : ℝ) ≤ (ceilSqrt n : ℝ) ^ 2 := calc
    _ = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  exact_mod_cast hs

/-- Line 352, with the least eligible power itself and a numerical degree bound.
Realizing the field plane of that order is the separate Incidence interface. -/
theorem dyadicPlaneInventory {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 4 * n ≤ (2 ^ k) ^ 2 + 2 ^ k + 1 ∧
      (∀ j < k, (2 ^ j) ^ 2 + 2 ^ j + 1 < 4 * n) ∧ 2 ^ k ≤ 4 * ceilSqrt n := by
  let eligible (k : ℕ) : Prop := 4 * n ≤ (2 ^ k) ^ 2 + 2 ^ k + 1
  have he : ∃ k, eligible k := by
    refine ⟨4 * n, ?_⟩
    dsimp [eligible]
    have h : 4 * n < 2 ^ (4 * n) := Nat.lt_two_pow_self
    omega
  classical
  let k := Nat.find he
  have hmin (j : ℕ) (hj : j < k) : (2 ^ j) ^ 2 + 2 ^ j + 1 < 4 * n :=
    lt_of_not_ge (Nat.find_min he hj)
  refine ⟨k, Nat.find_spec he, hmin, ?_⟩
  have hs := le_ceilSqrt_sq n
  have hS : 0 < ceilSqrt n := by
    by_contra! h
    have : ceilSqrt n = 0 := by omega
    simp [this] at hs
    omega
  cases hk : k with
  | zero => simp only [pow_zero]; omega
  | succ j =>
    have hfail := hmin j (by omega)
    have hstep : 2 ^ j < 2 * ceilSqrt n := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      rw [mul_pow] at hpow
      omega
    rw [pow_succ]
    omega

private theorem ceilSqrt_sq_le {n : ℕ} (hn : 0 < n) : ceilSqrt n ^ 2 ≤ 4 * n := by
  have h₁ : 1 ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    norm_num
    exact_mod_cast hn
  have hS : (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))).le
    change (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have h : (ceilSqrt n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := calc
    _ ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2
    _ = _ := by norm_num [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact_mod_cast h

/-- The two types and their two copies use this many measured positions (409–438). -/
def templateSlots (Δ : ℕ) : ℕ :=
  let d := 2 * (Δ + 3) + 15
  let m := d + 4
  let P := 3 * (m + 12)
  4 * (5 * m * P + 3 * P.choose 2)

/-- A loose explicit linear bound for both templates, including the pair measurements. -/
theorem templateSlots_le {n Δ : ℕ} (hn : 0 < n) (hΔ : Δ ≤ 4 * ceilSqrt n + 1) :
    templateSlots Δ ≤ 1400000 * n := by
  let S := ceilSqrt n
  let m := 2 * (Δ + 3) + 15 + 4
  let P := 3 * (m + 12)
  change Δ ≤ 4 * S + 1 at hΔ
  change 4 * (5 * m * P + 3 * P.choose 2) ≤ 1400000 * n
  have hs : S ^ 2 ≤ 4 * n := ceilSqrt_sq_le hn
  have hS : 0 < S := by
    have hlo : n ≤ S ^ 2 := le_ceilSqrt_sq n
    by_contra! h
    have : S = 0 := by omega
    simp [this] at hlo
    omega
  have hm : m ≤ 35 * S := by dsimp [m]; omega
  have hP : P ≤ 141 * S := by dsimp [P]; omega
  have hc : P.choose 2 ≤ P ^ 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left P (show P - 1 ≤ P by omega)
    rw [sq]
    omega
  nlinarith only [hc, Nat.mul_le_mul hm hP, Nat.pow_le_pow_left hP 2, hs]

/-- Slots with names explicitly given in lines 352–354, 409–444 and 1348–1354,
plus a further expense bounded by `C*n*S`. The ceiling reserve is charged separately. -/
theorem graphSlots_fit {n C Q Δ extra : ℕ} (hn : 2 ^ 40 ≤ n)
    (hscale : 100 * (C * ceilSqrt n + 128 * ceilSqrt n) ≤ n)
    (hQ : Q ≤ 4 * ceilSqrt n) (hΔ : Δ ≤ Q + 1)
    (hextra : extra ≤ C * (n * ceilSqrt n)) :
    Q ^ 2 + Q + 1 + 4 * n * (Q + 1) + templateSlots Δ +
      ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra < (n - 1) * (n - 2) / 2 := by
  let S := ceilSqrt n
  have hnpos : 0 < n := by omega
  have htemp := templateSlots_le hnpos (le_trans hΔ (Nat.add_le_add_right hQ 1))
  have hs : S ^ 2 ≤ 4 * n := ceilSqrt_sq_le hnpos
  have hSpos : 0 < S := by
    have hlo : n ≤ S ^ 2 := le_ceilSqrt_sq n
    by_contra! h
    have : S = 0 := by omega
    simp [this] at hlo
    omega
  change Q ≤ 4 * S at hQ
  change extra ≤ C * (n * S) at hextra
  change 100 * (C * S + 128 * S) ≤ n at hscale
  have hpoints : Q ^ 2 + Q + 1 + templateSlots Δ ≤ 1400100 * n := by
    have hq2 := Nat.pow_le_pow_left hQ 2
    rw [mul_pow] at hq2
    omega
  have hreserve : ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ ≤ 2 * n * S := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hdeg : Q + 1 ≤ 5 * S := by omega
  have hsub : 100 * (4 * n * (Q + 1) + ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra) ≤ n * n := by
    nlinarith only [Nat.mul_le_mul_left (4 * n) hdeg, hreserve, hextra,
      Nat.mul_le_mul_left n hscale, Nat.zero_le (n * S)]
  have hlin : 100 * (Q ^ 2 + Q + 1 + templateSlots Δ) ≤ n * n := by
    have h := Nat.mul_le_mul_right n (show 140010000 ≤ n by omega)
    omega
  have hprod : n * n ≤ 4 * ((n - 1) * (n - 2)) := calc
    _ ≤ (2 * (n - 1)) * (2 * (n - 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hpos := Nat.mul_le_mul (show 2 ≤ n - 1 by omega) (show 2 ≤ n - 2 by omega)
  omega

/-- Each of the `8*S` stalls charges `floor (S/2)` at lines 1381–1383.
`loss` is the entire square-root-sized parameter expense beyond `3*n+p`. -/
theorem stallCharge_of_sqrtBudget {n loss : ℕ} (hn : 0 < n)
    (hbudget : 100 * (loss + 128 * ceilSqrt n) ≤ n) :
    3 * n + n / 20 + loss < 8 * ceilSqrt n * (ceilSqrt n / 2) := by
  let S := ceilSqrt n
  change 100 * (loss + 128 * S) ≤ n at hbudget
  change 3 * n + n / 20 + loss < 8 * S * (S / 2)
  have hs : n ≤ S ^ 2 := le_ceilSqrt_sq n
  have hfloor : S ≤ 2 * (S / 2) + 1 := by omega
  have hfour : 4 * n ≤ 8 * S * (S / 2) + 4 * S := by
    nlinarith only [hs, Nat.mul_le_mul_left (4 * S) hfloor]
  omega

/-- Numerical exclusions on the same held kernel and signed sheet, with dimensions
from lines 1581–1603, 1610 and 1923. In the first two charges we move subtracted
fees across the strict inequality to keep the projective parameter costs exact. -/
structure PencilExclusionMargins (n J : ℕ) : Prop where
  highCorank : n + 1 + n / 20 + (n - 1) < (2 * ceilSqrt n) ^ 2
  zeroPencil : n + 1 + n / 20 + (n - 1) < n * (n - J)
  twoDirections : n + 1 + n / 20 < 2 + 2 * (n - 1 - pencilTestDimension n)
  evaluationDirect : ∀ L ≤ 64, 2 * J + 2 * L * ceilSqrt n + 2 <
    min (n - 1 - pencilTestDimension n) (n - 1 - 96 ^ 2)
  radicalDirect : ∀ L ≤ 64, n - 97 * n / 100 + 2 * L * ceilSqrt n - 2 <
    min (n - 1 - pencilTestDimension n) (n - 1 - 96 ^ 2)
  earlierLeft : ∀ H₀ ≤ 96 * (n / (17 * 96)), n - 97 * n / 100 + H₀ - 2 < n / 9 - 1 - 96 ^ 2
  earlierWeak : ∀ t ≤ 2 * (n / (17 * 96)), t + J < n / 9 - 1 - 96 ^ 2

/-- Given the two elementary budgets, all directions up to the required `L=64`,
including the four-point and unrestricted two-point cases, have strict slack. -/
theorem pencilExclusionMargins_of_budgets {n J : ℕ} (hn : 2 ^ 40 ≤ n)
    (hscale : 100 * (J + 128 * ceilSqrt n) ≤ n) : PencilExclusionMargins n J := by
  have hlog := pencilTestDimension_small hn
  have hsq := le_ceilSqrt_sq n
  have hlin : 1000000 ≤ n := by omega
  constructor
  · rw [mul_pow]
    omega
  · have hw : 3 ≤ n - J := by omega
    have hmul := Nat.mul_le_mul_left n hw
    omega
  · omega
  · intro L hL
    have h := Nat.mul_le_mul_right (ceilSqrt n) (show 2 * L ≤ 128 by omega)
    exact lt_min (by omega) (by omega)
  · intro L hL
    have h := Nat.mul_le_mul_right (ceilSqrt n) (show 2 * L ≤ 128 by omega)
    exact lt_min (by omega) (by omega)
  · intro H₀ hH₀
    omega
  · intro t ht
    omega

/-- One explicit tail for the following numerical inventory. Its parameter absorbs
the absolute `O(S)` constants uniformly over the entire applicable family. -/
def arithmeticThreshold (C : ℕ) : ℕ := max (2 ^ 40) ((200 * (C + 128)) ^ 2)

/-- Tests independent of marks, followed by all tests for each allowed expense. -/
structure ArithmeticOnTail (n C : ℕ) : Prop where
  dyadicPlane : ∃ k : ℕ, 4 * n ≤ (2 ^ k) ^ 2 + 2 ^ k + 1 ∧
    (∀ j < k, (2 ^ j) ^ 2 + 2 ^ j + 1 < 4 * n) ∧ 2 ^ k ≤ 4 * ceilSqrt n
  graphSlots : ∀ Q ≤ 4 * ceilSqrt n, ∀ Δ ≤ Q + 1, ∀ extra ≤ C * (n * ceilSqrt n),
    Q ^ 2 + Q + 1 + 4 * n * (Q + 1) + templateSlots Δ +
      ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra < (n - 1) * (n - 2) / 2
  largePrimes : ∀ m > 100, 2 ^ (2 * n) * m ^ (n / 20) < m ^ (2 * n - 7 * n / 5)
  smallPrimes : (2 : ℝ) ^ (n / 20) * Real.exp (-(9 / 50 : ℝ) * n) < 1 ∧
    (100 : ℝ) ^ (n / 20) * Real.exp (-(361 / 450 : ℝ) * n) < 1
  stressDimensions : Stress.Phase1.StressDimensionBounds n
  testDimension : pencilTestDimension n + 2 ≤ n / 9
  fourPoints : n + 1 + n / 20 + 4 * (3 * 96 + 2 * (n / 20) + 2 * 96 ^ 2) < 4 * n
  allGroups : 2 * n + n / 20 < 3916 * (n / (17 * 96))
  stalls : ∀ loss ≤ C * ceilSqrt n, 3 * n + n / 20 + loss < 8 * ceilSqrt n * (ceilSqrt n / 2)
  exclusions : ∀ J ≤ C * ceilSqrt n, PencilExclusionMargins n J
  restricted : ∀ J ≤ C * ceilSqrt n, ∀ l, n / 20 ≤ l + 1 →
    n + n / 20 + 1 + 64 * (J + 128 * ceilSqrt n + pencilTestDimension n) < 64 * l
  unrestricted : ∀ J ≤ C * ceilSqrt n,
    n + n / 20 + 1 + 2 * (J + 4 * ceilSqrt n + pencilTestDimension n) < 2 * n

/-- The order `C, n, loss/mark` keeps all internal choices off the threshold. -/
theorem arithmeticOnTail (C n : ℕ) (hn : arithmeticThreshold C ≤ n) : ArithmeticOnTail n C := by
  obtain ⟨hlog, hsqrt⟩ := max_le_iff.mp hn
  have hn' : 30000 ≤ n := by omega
  exact {
    dyadicPlane := dyadicPlaneInventory (by omega)
    graphSlots := fun _ hQ _ hΔ _ hextra ↦ graphSlots_fit hlog
      (sqrtLossBudget hsqrt (le_refl (C * ceilSqrt n))) hQ hΔ hextra
    largePrimes := fun _ hm ↦ largePrimeUnionFee (by omega) hm
    smallPrimes := smallPrimeUnionFees (by omega)
    stressDimensions := Stress.Phase1.stressDimensionBounds_of_forty_le n (by omega)
    testDimension := pencilTestDimension_fits hlog
    fourPoints := fourPointCharge hn'
    allGroups := simultaneousCubicCharge hn'
    stalls := fun _ h ↦ stallCharge_of_sqrtBudget (by omega) (sqrtLossBudget hsqrt h)
    exclusions := fun _ h ↦ pencilExclusionMargins_of_budgets hlog (sqrtLossBudget hsqrt h)
    restricted := fun _ h _ hl ↦ restrictedSchurCharge_of_budget (by omega) hl
      (schurBudget_of_corankBound hlog hsqrt h)
    unrestricted := fun _ h ↦ fullSchurCharge_of_budget (by omega)
      (schurBudget_of_corankBound hlog hsqrt h)
  }

#print axioms dyadicPlaneInventory
#print axioms templateSlots_le
#print axioms graphSlots_fit
#print axioms largePrimeUnionFee
#print axioms smallPrimeUnionFees
#print axioms stallCharge_of_sqrtBudget
#print axioms pencilExclusionMargins_of_budgets
#print axioms arithmeticOnTail

end CriticalEmbedding.Endpoint

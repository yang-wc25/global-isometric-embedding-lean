import CriticalEmbedding.Endpoint.UniformThreshold
import CriticalEmbedding.Foundations.Target

/-!
# Absolute rank and inertia dimension margins

The provisional two batches in manuscript lines 1250–1285 occupy actual
held slots before the ordinary quadric test. Their rank test, the remaining
quadric fee and the two inertia indices must all use the same dimension.
Lines 1313–1336 require a second quadratic fee, including restriction to
every prescribed basic image. The inequalities below pay those costs with
one square-root allowance, chosen before the manifold or any marked point.

All witness and marking costs are kept on the left of the inequalities.
This avoids using truncated natural subtraction as a dimension formula.
The geometric rank-locus and independent-equation theorems still produce
the respective codimensions; this module supplies their numerical margins.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

/-- The two provisional inertia batches each contain all squares and pair
sums on `floor (n / 2)` independent generators. -/
def inertiaBatchSlots (n : ℕ) : ℕ :=
  2 * ((n / 2) * (n / 2 + 1) / 2)

/-- The preliminary real rank cutoff `floor (0.28 n)`. -/
def inertiaRankCutoff (n : ℕ) : ℕ := 7 * n / 25

/-- The symmetric rank-locus codimension after a principal pivot. -/
def symmetricRankCodimension (n R : ℕ) : ℕ :=
  (n - R) * (n - R + 1) / 2

/-- The exact held inventory in which the two preliminary batches live. -/
def inertiaHeldSlots (n : ℕ) : ℕ := (n - 1) * (n - 2) / 2

/-- The ceiling convention used throughout the actual inventory gives the
needed square inequality without changing the dimension parameter. -/
theorem dimension_le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n ^ 2 := by
  have h : Real.sqrt (n : ℝ) ≤ (ceilSqrt n : ℝ) := Nat.le_ceil _
  have hs : (n : ℝ) ≤ (ceilSqrt n : ℝ) ^ 2 := calc
    _ = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  exact_mod_cast hs

/-- A positive common allowance with the stated linear reserve pays a
quadratic fee uniformly for every admissible lost-slot count. -/
theorem quadraticReserve_of_sqrtAllowance {n B lost : ℕ}
    (hn : 0 < n) (hB : 0 < B) (hscale : 10000000000 * B ≤ n)
    (hlost : lost ≤ n * B) :
    1000000000 * (n + lost) < n ^ 2 := by
  have hN : n ≤ n * B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hB
  have hp : 0 < n * B := Nat.mul_pos hn hB
  have hpaid := Nat.mul_le_mul_left n hscale
  nlinarith only [hN, hp, hpaid, hlost]

/-- The first rank drop of the two provisional basic batches costs more
than the whole material base. It also holds in the empty dimension. -/
theorem inertia_joint_rank_charge (n : ℕ) :
    n < (ceilSqrt n + 1) * (n - 2 * (n / 2) + ceilSqrt n + 1) := by
  have hs := dimension_le_ceilSqrt_sq n
  have hnonneg : 0 ≤ (ceilSqrt n + 1) * (n - 2 * (n / 2)) := Nat.zero_le _
  nlinarith only [hs, hnonneg, Nat.zero_le (ceilSqrt n)]

private theorem predecessor_product {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) * (n - 2) + 3 * n = n * n + 2 := by
  let k := n - 2
  have hk : n = k + 2 := by dsimp [k]; omega
  rw [hk]
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  ring

/-- A cleared form of the real quadric count. It pays both complete
provisional batches, all lost ordinary slots, the material base, and the
ambient symmetric-form parameters with one strictly positive margin. -/
theorem inertia_quadric_charge {n B lost : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n) (hlost : lost ≤ n * B) :
    criticalDim n + n + lost + inertiaBatchSlots n <
      inertiaHeldSlots n + symmetricRankCodimension n (inertiaRankCutoff n) := by
  let t := n / 2
  let d := n - inertiaRankCutoff n
  have hnpos : 0 < n := by omega
  have hquad := quadraticReserve_of_sqrtAllowance hnpos hB hscale hlost
  have hN : 2 * criticalDim n ≤ n * (n + 1) := by unfold criticalDim; omega
  have hq : (n - 1) * (n - 2) ≤ 2 * inertiaHeldSlots n + 1 := by
    unfold inertiaHeldSlots; omega
  have hcd : d * (d + 1) ≤
      2 * symmetricRankCodimension n (inertiaRankCutoff n) + 1 := by
    change d * (d + 1) ≤ 2 * (d * (d + 1) / 2) + 1
    omega
  have ht : 2 * t ≤ n := by dsimp [t]; omega
  have ht2 : 4 * t ^ 2 ≤ n ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left ht 2]
  have hbatch : inertiaBatchSlots n ≤ t * (t + 1) := by
    change 2 * (t * (t + 1) / 2) ≤ t * (t + 1)
    omega
  have hbatch4 : 4 * inertiaBatchSlots n ≤ n ^ 2 + 2 * n := by
    nlinarith only [hbatch, ht, ht2]
  have hd : 5 * n ≤ 7 * d := by dsimp [d, inertiaRankCutoff]; omega
  have hd2 : 25 * n ^ 2 ≤ 49 * d ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hd 2]
  have hprod := predecessor_product (show 2 ≤ n by omega)
  nlinarith only [hquad, hN, hq, hcd, hbatch4, hd2, hprod, Nat.zero_le d]

/-- Losses from the changed names and from the joint basic rank test leave
enough isotropic image dimensions to force both indices past `floor(n/8)`.
The count of components and all chart parameters are absent. -/
theorem inertia_index_charge {n B omitted : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n)
    (hS : ceilSqrt n ≤ B) (homit : omitted ≤ B) :
    n + ceilSqrt n + 2 * omitted + 2 * (n / 8) <
      2 * (n / 2) + inertiaRankCutoff n + 1 := by
  unfold inertiaRankCutoff
  omega

/-- All numerical conditions for the same two-batch inertia construction.
`lost` includes all exceptional and removed ordinary slots. The separate
`omitted` counts changed names whose generators are removed from the batches. -/
structure InertiaDimensionMargins (n lost omitted : ℕ) : Prop where
  jointRank :
    n < (ceilSqrt n + 1) * (n - 2 * (n / 2) + ceilSqrt n + 1)
  quadricExclusion :
    criticalDim n + n + lost + inertiaBatchSlots n <
      inertiaHeldSlots n + symmetricRankCodimension n (inertiaRankCutoff n)
  indexMargin :
    n + ceilSqrt n + 2 * omitted + 2 * (n / 8) <
      2 * (n / 2) + inertiaRankCutoff n + 1

/-- A single allowance simultaneously pays the real rank and inertia tests.
It is quantified before all actual changed-name and lost-slot counts. -/
theorem inertiaDimensionMargins_of_budget {n B lost omitted : ℕ}
    (hn : 2 ^ 40 ≤ n) (hB : 0 < B) (hscale : 10000000000 * B ≤ n)
    (hS : ceilSqrt n ≤ B) (hlost : lost ≤ n * B) (homit : omitted ≤ B) :
    InertiaDimensionMargins n lost omitted :=
  ⟨inertia_joint_rank_charge n, inertia_quadric_charge hn hB hscale hlost,
    inertia_index_charge hn hB hscale hS homit⟩

/-- Apply the last numerical margin to the dimensions of the two actual
isotropic images. The two inequalities are the outputs of the respective
projections to the positive and negative definite summands. -/
theorem InertiaDimensionMargins.indices {n lost omitted rank positive negative : ℕ}
    (h : InertiaDimensionMargins n lost omitted)
    (hrank : inertiaRankCutoff n < rank)
    (hpositive : 2 * (n / 2) + rank ≤
      n + ceilSqrt n + 2 * omitted + 2 * positive)
    (hnegative : 2 * (n / 2) + rank ≤
      n + ceilSqrt n + 2 * omitted + 2 * negative) :
    n / 8 ≤ positive ∧ n / 8 ≤ negative := by
  have hm := h.indexMargin
  omega

/-- A quadratic symmetric codimension whose defect is at least `n/8000`
dominates all the material, mark and missing-slot costs used below. -/
theorem symmetricCodimension_of_scaled_defect {n B lost d : ℕ}
    (hn : 0 < n) (hB : 0 < B) (hscale : 10000000000 * B ≤ n)
    (hlost : lost ≤ n * B) (hd : n ≤ 8000 * d) :
    4 * n + lost < d * (d + 1) / 2 := by
  have hquad := quadraticReserve_of_sqrtAllowance hn hB hscale hlost
  have hd2 : n ^ 2 ≤ 64000000 * d ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hd 2]
  have hdiv : d * (d + 1) ≤ 2 * (d * (d + 1) / 2) + 1 := by omega
  nlinarith only [hquad, hd2, hdiv, hn, Nat.zero_le d]

/-- The whole-form rank cutoff at `floor(0.98n)` supplies the required
quadratic fee before the stronger delivered lower bound `floor(0.97n)`. -/
theorem complex_whole_rank_charge {n B lost : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n) (hlost : lost ≤ n * B) :
    4 * n + lost < symmetricRankCodimension n (98 * n / 100) := by
  apply symmetricCodimension_of_scaled_defect (by omega) hB hscale hlost
  omega

/-- Restriction to any basic image of dimension at least `floor(n/400)`
has a common quadratic rank fee. All eligible images are covered at once,
including dimensions that can change from one rank-minor chart to another. -/
theorem complex_restriction_rank_charge {n B lost t : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n) (hlost : lost ≤ n * B)
    (ht : n / 400 ≤ t) :
    4 * n + lost < symmetricRankCodimension t (9 * t / 10) := by
  apply symmetricCodimension_of_scaled_defect (by omega) hB hscale hlost
  have hdim : n ≤ 800 * (n / 400) := by omega
  have hdefect : t ≤ 10 * (t - 9 * t / 10) := by omega
  omega

/-- The three basic register types used in the C04 conditional rank test
all meet the same lower dimension. Only the declared one-dimensional
rank loss is charged, not a replacement image chosen afterwards. -/
theorem basic_register_rank_lower {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    n / 400 ≤ n / 20 - 1 ∧
    n / 400 ≤ n / 20 / 5 - 1 ∧
    n / 400 ≤ n / 20 - 2 * (n / 20 / 5) - 1 ∧
    n / 400 ≤ n / 20 / 5 / 2 := by
  omega

/-- The returned whole-rank inequality is weaker than the excluded closed
stratum, leaving the stated integer buffer of the manuscript. -/
theorem complex_rank_cutoff_buffer {n r : ℕ} (hr : 98 * n / 100 < r) :
    97 * n / 100 ≤ r := by
  omega

/-- The numerical gate for the same collection of complex rank exclusions. -/
structure ComplexRankDimensionMargins (n lost : ℕ) : Prop where
  wholeRank : 4 * n + lost < symmetricRankCodimension n (98 * n / 100)
  everyBasicImage : ∀ t, n / 400 ≤ t →
    4 * n + lost < symmetricRankCodimension t (9 * t / 10)
  registerRanks :
    n / 400 ≤ n / 20 - 1 ∧
    n / 400 ≤ n / 20 / 5 - 1 ∧
    n / 400 ≤ n / 20 - 2 * (n / 20 / 5) - 1 ∧
    n / 400 ≤ n / 20 / 5 / 2

/-- Uniform over the actual lost slots and all prescribed basic-image ranks,
with no dependence on atlas size or any future derivative order. -/
theorem complexRankDimensionMargins_of_budget {n B lost : ℕ}
    (hn : 2 ^ 40 ≤ n) (hB : 0 < B) (hscale : 10000000000 * B ≤ n)
    (hlost : lost ≤ n * B) : ComplexRankDimensionMargins n lost :=
  ⟨complex_whole_rank_charge hn hB hscale hlost,
    fun _ ht ↦ complex_restriction_rank_charge hn hB hscale hlost ht,
    basic_register_rank_lower hn⟩

/-- Converting the fee to the marking dimension `n+1+floor(n/20)`
retains the `2n-1` difference between all symmetric slots and held slots.
Every term is charged exactly once. -/
theorem ComplexRankDimensionMargins.marked_whole_fee {n lost : ℕ}
    (h : ComplexRankDimensionMargins n lost) (hn : 1 ≤ n) :
    (n + 1 + n / 20) + (2 * n - 1) + lost <
      symmetricRankCodimension n (98 * n / 100) := by
  have hw := h.wholeRank
  omega

/-- The same marking fee on any prescribed basic image. Conditioning on
that image is a geometric step, while its dimension alone enters here. -/
theorem ComplexRankDimensionMargins.marked_restriction_fee {n lost t : ℕ}
    (h : ComplexRankDimensionMargins n lost) (hn : 1 ≤ n) (ht : n / 400 ≤ t) :
    (n + 1 + n / 20) + (2 * n - 1) + lost <
      symmetricRankCodimension t (9 * t / 10) := by
  have hw := h.everyBasicImage t ht
  omega

end CriticalEmbedding.Endpoint

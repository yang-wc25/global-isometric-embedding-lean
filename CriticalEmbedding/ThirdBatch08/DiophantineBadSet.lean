module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace CriticalEmbedding.ThirdBatch08

/-- Failure of the small-divisor floor at some positive denominator in the ratio window. -/
@[expose] def boundedRatioBadSet (R : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc (-(R : ℝ)) (R : ℝ) ∩
    {r | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
      |(j : ℝ) * r - (i : ℝ)| < ε / (j : ℝ)^2}

theorem measurableSet_boundedRatioBadSet (R : ℕ) (ε : ℝ) :
    MeasurableSet (boundedRatioBadSet R ε) := by
  apply measurableSet_Icc.inter
  have eq_union : {r : ℝ | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
      |(j : ℝ) * r - (i : ℝ)| < ε / (j : ℝ)^2} =
      ⋃ j : ℕ, ⋃ (_ : 0 < j), ⋃ i : ℤ,
        {r : ℝ | |(j : ℝ) * r - (i : ℝ)| < ε / (j : ℝ)^2} := by
    ext r
    simp
  rw [eq_union]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun i =>
      (isOpen_lt (((continuous_const.mul continuous_id).sub continuous_const).abs)
        continuous_const).measurableSet

private def numerators (R j : ℕ) : Finset ℤ :=
  Finset.Icc (-(((R + 1) * j : ℕ) : ℤ)) (((R + 1) * j : ℕ) : ℤ)

private def interval (ε : ℝ) (j : ℕ) (i : ℤ) : Set ℝ :=
  Set.Ioo ((i : ℝ) / j - ε / (j : ℝ)^3) ((i : ℝ) / j + ε / (j : ℝ)^3)

private def band (R : ℕ) (ε : ℝ) (j : ℕ) : Set ℝ :=
  ⋃ i ∈ numerators R j, interval ε j i

private theorem mem_band {R j : ℕ} {ε r : ℝ} {i : ℤ}
    (hj : 0 < j) (hr : r ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) (hε : ε ≤ 1)
    (hi : |(j : ℝ) * r - (i : ℝ)| < ε / (j : ℝ)^2) :
    r ∈ band R ε j := by
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj
  have he : ε / (j : ℝ)^2 ≤ 1 := (div_le_one (by positivity)).2
    (hε.trans (one_le_pow₀ hj₁))
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (hi.trans_le he)
  have il : -(((R : ℝ) + 1) * (j : ℝ)) ≤ (i : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr.1 hj₀.le]
  have iu : (i : ℝ) ≤ ((R : ℝ) + 1) * (j : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr.2 hj₀.le]
  have hi_mem : i ∈ numerators R j := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast il
    · exact_mod_cast iu
  apply Set.mem_iUnion₂.mpr
  refine ⟨i, hi_mem, ?_⟩
  have hdiff : r - (i : ℝ) / j = ((j : ℝ) * r - i) / j := by
    field_simp [ne_of_gt hj₀]
  have hdist : |r - (i : ℝ) / j| < ε / (j : ℝ)^3 := calc
    |r - (i : ℝ) / j| = |(j : ℝ) * r - i| / j := by
      rw [hdiff, abs_div, abs_of_pos hj₀]
    _ < (ε / (j : ℝ)^2) / j := div_lt_div_of_pos_right hi hj₀
    _ = ε / (j : ℝ)^3 := by field_simp [ne_of_gt hj₀]
  obtain ⟨hle, hge⟩ := abs_lt.mp hdist
  exact ⟨by linarith, by linarith⟩

private theorem volume_band_le (R : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ}
    (hj : 0 < j) :
    volume (band R ε j) ≤
      ENNReal.ofReal (2 * (2 * (R : ℝ) + 3) * ε * ((j : ℝ)^2)⁻¹) := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hcard : (((numerators R j).card : ℕ) : ℝ) =
      2 * (((R : ℝ) + 1) * j) + 1 := by
    have h := Int.card_Icc_of_le (a := -(((R + 1) * j : ℕ) : ℤ))
      (b := (((R + 1) * j : ℕ) : ℤ)) (by omega)
    dsimp [numerators]
    exact_mod_cast (show
      (((Finset.Icc (-(((R + 1) * j : ℕ) : ℤ))
        (((R + 1) * j : ℕ) : ℤ)).card : ℕ) : ℤ) =
        2 * (((R + 1) * j : ℕ) : ℤ) + 1 by omega)
  have hcount : ((numerators R j).card : ℝ) ≤ (2 * (R : ℝ) + 3) * j := by
    rw [hcard]
    nlinarith
  have hmeasure (i : ℤ) : volume (interval ε j i) =
      ENNReal.ofReal (2 * ε / (j : ℝ)^3) := by
    rw [interval, Real.volume_Ioo]
    congr 1
    ring
  calc
    volume (band R ε j) ≤ ∑ i ∈ numerators R j, volume (interval ε j i) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (((numerators R j).card : ℝ) * (2 * ε / (j : ℝ)^3)) := by
      simp_rw [hmeasure]
      rw [ENNReal.ofReal_mul (show 0 ≤ ((numerators R j).card : ℝ) by positivity),
        ENNReal.ofReal_natCast]
      simp [nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * (R : ℝ) + 3) * j) * (2 * ε / (j : ℝ)^3)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount (by positivity))
    _ = _ := by
      congr 1
      field_simp

private def denominatorPrefix (R : ℕ) (ε : ℝ) (N : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.Ioo 0 N, band R ε j

theorem volume_boundedRatioBadSet_le (R : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume (boundedRatioBadSet R ε) ≤
      ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε) := by
  have hcover : boundedRatioBadSet R ε ⊆ ⋃ N : ℕ, denominatorPrefix R ε N := by
    rintro r ⟨hr, j, hj, i, hi⟩
    apply Set.mem_iUnion.mpr
    exact ⟨j + 1, Set.mem_iUnion₂.mpr
      ⟨j, Finset.mem_Ioo.mpr ⟨hj, Nat.lt_succ_self _⟩, mem_band hj hr hε1 hi⟩⟩
  have hmono : Monotone (denominatorPrefix R ε) := by
    intro A B hab r hr
    obtain ⟨j, hj, hjr⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨hpos, hlt⟩ := Finset.mem_Ioo.mp hj
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hpos, hlt.trans_le hab⟩, hjr⟩
  refine (measure_mono hcover).trans ?_
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro N
  let K : ℝ := 2 * (2 * (R : ℝ) + 3) * ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : (∑ j ∈ Finset.Ioo 0 N, ((j : ℝ)^2)⁻¹) ≤ 2 := by
    simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 N)
  calc
    volume (denominatorPrefix R ε N) ≤ ∑ j ∈ Finset.Ioo 0 N, volume (band R ε j) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Ioo 0 N, ENNReal.ofReal (K * ((j : ℝ)^2)⁻¹) :=
      Finset.sum_le_sum fun j hj => volume_band_le R hε0 (Finset.mem_Ioo.mp hj).1
    _ = ENNReal.ofReal (K * (∑ j ∈ Finset.Ioo 0 N, ((j : ℝ)^2)⁻¹)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    _ ≤ ENNReal.ofReal (K * 2) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hsum hK)
    _ = _ := by
      congr 1
      dsimp [K]
      ring

end CriticalEmbedding.ThirdBatch08

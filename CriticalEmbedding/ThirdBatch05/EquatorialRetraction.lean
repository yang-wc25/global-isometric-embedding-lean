module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
# Equatorial deformation on a coefficient sphere

For a unit axis and a nonpolar coefficient, scale its height by time and
multiply its perpendicular component by the positive factor that restores
the original norm. This is the single-sphere calculation in the fixed
manuscript, line 1525.
-/

noncomputable section

open scoped InnerProductSpace

namespace CriticalEmbedding.ThirdBatch05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Height-scaling map on a sphere of radius `‖a‖` about a unit axis `u`. -/
@[expose] def equatorialRetraction (t : ℝ) (u a : E) : E :=
  let h := ⟪u, a⟫_ℝ
  let b := a - h • u
  (t * h) • u + Real.sqrt (1 + (1 - t ^ 2) * (h / ‖b‖) ^ 2) • b

theorem equatorialRetraction_one (u a : E) : equatorialRetraction 1 u a = a := by
  simp [equatorialRetraction]

theorem equatorialRetraction_of_inner_eq_zero (t : ℝ) (u a : E) (h : ⟪u, a⟫_ℝ = 0) :
    equatorialRetraction t u a = a := by
  simp [equatorialRetraction, h]

theorem equatorialRetraction_neg_axis (t : ℝ) (u a : E) :
    equatorialRetraction t (-u) a = equatorialRetraction t u a := by
  simp [equatorialRetraction, inner_neg_left, mul_neg, neg_div]

private theorem inner_perpendicular (u a : E) (hu : ‖u‖ = 1) :
    ⟪u, a - ⟪u, a⟫_ℝ • u⟫_ℝ = 0 := by
  simp [inner_sub_right, real_inner_smul_right, hu]

theorem equatorialRetraction_inner (t : ℝ) (u a : E) (hu : ‖u‖ = 1) :
    ⟪u, equatorialRetraction t u a⟫_ℝ = t * ⟪u, a⟫_ℝ := by
  simp [equatorialRetraction, inner_add_right, real_inner_smul_right,
    inner_perpendicular u a hu, hu]

private theorem radicand_pos (t h r : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (1 - t ^ 2) * (h / r) ^ 2 := by
  have ht' : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht' (sq_nonneg _))

theorem equatorialRetraction_norm (t : ℝ) (u a : E) (hu : ‖u‖ = 1)
    (hb : a - ⟪u, a⟫_ℝ • u ≠ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖equatorialRetraction t u a‖ = ‖a‖ := by
  let h := ⟪u, a⟫_ℝ
  let b := a - h • u
  let k := Real.sqrt (1 + (1 - t ^ 2) * (h / ‖b‖) ^ 2)
  have hub : ⟪u, b⟫_ℝ = 0 := inner_perpendicular u a hu
  have hpyth (x y : ℝ) : ‖x • u + y • b‖ ^ 2 = x ^ 2 + y ^ 2 * ‖b‖ ^ 2 := by
    simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hub,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu]
    ring
  have hnorm : ‖a‖ ^ 2 = h ^ 2 + ‖b‖ ^ 2 := by
    have heq : h • u + (1 : ℝ) • b = a := by
      dsimp [b]
      rw [one_smul]
      abel
    simpa only [heq, one_pow, one_mul] using hpyth h 1
  have hk : k ^ 2 * ‖b‖ ^ 2 = ‖b‖ ^ 2 + (1 - t ^ 2) * h ^ 2 := by
    dsimp only [k]
    rw [Real.sq_sqrt (radicand_pos t h ‖b‖ ht).le]
    have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    field_simp [hb']
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(t * h) • u + k • b‖ ^ 2 = ‖a‖ ^ 2
  rw [hpyth, hk, hnorm]
  ring

theorem equatorialRetraction_nonpolar (t : ℝ) (u a : E) (hu : ‖u‖ = 1)
    (hb : a - ⟪u, a⟫_ℝ • u ≠ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    equatorialRetraction t u a - ⟪u, equatorialRetraction t u a⟫_ℝ • u ≠ 0 := by
  let h := ⟪u, a⟫_ℝ
  let b := a - h • u
  let k := Real.sqrt (1 + (1 - t ^ 2) * (h / ‖b‖) ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr (radicand_pos t h ‖b‖ ht)
  rw [equatorialRetraction_inner t u a hu]
  change (t * h) • u + k • b - (t * h) • u ≠ 0
  rw [show (t * h) • u + k • b - (t * h) • u = k • b by abel]
  exact smul_ne_zero hk.ne' hb

theorem equatorialRetraction_zero_inner (u a : E) (hu : ‖u‖ = 1) :
    ⟪u, equatorialRetraction 0 u a⟫_ℝ = 0 := by
  rw [equatorialRetraction_inner 0 u a hu, zero_mul]

theorem continuousAt_equatorialRetraction (t : ℝ) (u a : E) (hb : a - ⟪u, a⟫_ℝ • u ≠ 0) :
    ContinuousAt (fun p : ℝ × E × E ↦ equatorialRetraction p.1 p.2.1 p.2.2) (t, u, a) := by
  let p : ℝ × E × E := (t, u, a)
  have ht : ContinuousAt (fun q : ℝ × E × E ↦ q.1) p := continuous_fst.continuousAt
  have hu : ContinuousAt (fun q : ℝ × E × E ↦ q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have ha : ContinuousAt (fun q : ℝ × E × E ↦ q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hh := hu.inner (𝕜 := ℝ) ha
  have hperp := ha.sub (hh.smul hu)
  have hquot := hh.div hperp.norm (norm_ne_zero_iff.mpr hb)
  exact ((ht.mul hh).smul hu).add
    ((continuousAt_const.add ((continuousAt_const.sub (ht.pow 2)).mul (hquot.pow 2))).sqrt.smul
      hperp)

end CriticalEmbedding.ThirdBatch05

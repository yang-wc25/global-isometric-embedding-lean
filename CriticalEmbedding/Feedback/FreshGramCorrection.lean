import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory Filter
open scoped Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {Ω V : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (μ : Measure Ω) [IsFiniteMeasure μ] (m : Ω → V) (cm : Continuous m)
local notation "DualV" => V →L[ℝ] ℝ

theorem fresh_gram_dim :
    Module.finrank ℝ (DualV) = Module.finrank ℝ V :=
  (LinearMap.toContinuousLinearMap :
    (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).symm.finrank_eq.trans Subspace.dual_finrank_eq

private def freshGram (H : Ω → ℝ) (ch : Continuous H) :
    (DualV) →ₗ[ℝ] V :=
  let F := fun (l : DualV) (x : Ω) => (H x * l (m x)) • m x
  have good (l : DualV) : Integrable (F l) μ :=
    ((ch.mul (l.continuous.comp cm)).smul cm).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  { toFun := fun l => ∫ x, F l x ∂μ
    map_add' := by
      intro l k
      rw [← integral_add (good l) (good k)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [F,ContinuousLinearMap.add_apply,mul_add,add_smul])
    map_smul' := by
      intro r l
      change (∫ x, F (r • l) x ∂μ) = r • ∫ x, F l x ∂μ
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [F,ContinuousLinearMap.smul_apply,smul_eq_mul,
          mul_left_comm (H x) r,smul_smul]) }

private theorem fresh_gram_read (H : Ω → ℝ) (ch : Continuous H) (l : DualV) :
    freshGram μ m cm H ch l = ∫ x, (H x * l (m x)) • m x ∂μ := rfl

private theorem fresh_gram_inverse [μ.IsOpenPosMeasure]
    (faithful : ∀ l : DualV, (∀ x, l (m x) = 0) → l = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : DualV,
      ‖l‖ ≤ B * ‖freshGram μ m cm (fun _ => 1) continuous_const l‖ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let G := freshGram μ m cm (fun _ => 1) continuous_const
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    change G l = 0 at hl
    let f := fun x => l (m x) • m x
    have g : (∫ x, f x ∂μ) = 0 := by
      simpa only [G,fresh_gram_read,one_mul,f] using hl
    have c : Continuous f := (l.continuous.comp cm).smul cm
    have i : Integrable f μ := c.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have nonneg : 0 ≤ fun x => l (f x) := by
      intro x
      change (0:ℝ) ≤ l (l (m x) • m x)
      rw [map_smul,smul_eq_mul]
      exact mul_self_nonneg _
    have zero : (∫ x, l (f x) ∂μ) = 0 := by rw [l.integral_comp_comm i,g,map_zero]
    have ae := (integral_eq_zero_iff_of_nonneg nonneg (l.integrable_comp i)).mp zero
    have everywhere : (fun x => l (f x)) = fun _ => 0 :=
      ((l.continuous.comp c).ae_eq_iff_eq μ continuous_const).mp ae
    apply faithful
    intro x
    have eq : l (l (m x) • m x) = 0 := congrFun everywhere x
    rw [map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).elim id id
  let e := (LinearEquiv.ofBijective G
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=G) fresh_gram_dim).mp inj⟩).toContinuousLinearEquiv
  refine ⟨1+‖e.symm.toContinuousLinearMap‖,by positivity,?_⟩
  intro l
  have h := e.symm.toContinuousLinearMap.le_opNorm (e l)
  change ‖e.symm (e l)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e l‖ at h
  rw [e.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

include cm in
/-- The same paid inverse is available to a finite angular rule integrating
products of two listed features.  This reading never requires that the
perturbed moment map have a new inverse of its own. -/
theorem fresh_moment_coercive [μ.IsOpenPosMeasure]
    (faithful : ∀ l : DualV, (∀ x, l (m x) = 0) → l = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : DualV,
      ‖l‖ ≤ B * ‖∫ x, l (m x) • m x ∂μ‖ := by
  obtain ⟨B,positive,price⟩ := fresh_gram_inverse μ m cm faithful
  exact ⟨B,positive,fun l => by simpa only [fresh_gram_read,one_mul] using price l⟩

include cm in
private theorem fresh_gram_mass (H : Ω → ℝ) (ch : Continuous H) (hle : ∀ x, H x ≤ 1)
    {C : ℝ} (bound : ∀ x, ‖m x‖ ≤ C) :
    ‖(∫ x, m x ∂μ) - ∫ x, H x • m x ∂μ‖ ≤ (∫ x, (1-H x) ∂μ)*C := by
  have im : Integrable m μ := cm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have iw : Integrable (fun x => H x • m x) μ :=
    (ch.smul cm).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have iu : Integrable (fun x => (1-H x)*C) μ :=
    ((continuous_const.sub ch).mul continuous_const).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  rw [←integral_sub im iw,←integral_mul_const]
  apply norm_integral_le_of_norm_le iu
  refine Eventually.of_forall fun x => ?_
  rw [show m x - H x • m x = (1-H x) • m x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hle x))]
  exact mul_le_mul_of_nonneg_left (bound x) (sub_nonneg.mpr (hle x))

private theorem fresh_gram_gap (H : Ω → ℝ) (ch : Continuous H) (hle : ∀ x, H x ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ x, ‖m x‖ ≤ C) (l : DualV) :
    ‖freshGram μ m cm (fun _ => 1) continuous_const l - freshGram μ m cm H ch l‖ ≤
      (∫ x, (1-H x) ∂μ)*(‖l‖*C*C) := by
  rw [fresh_gram_read,fresh_gram_read]
  simp only [one_mul,mul_smul]
  exact fresh_gram_mass μ (fun x => l (m x) • m x) ((l.continuous.comp cm).smul cm)
    H ch hle (fun x => by
      rw [norm_smul]
      exact mul_le_mul ((l.le_opNorm (m x)).trans
        (mul_le_mul_of_nonneg_left (bound x) (norm_nonneg _)))
        (bound x) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hc))

include cm in
/-- Fix the admissible loss before choosing a site, divisor, radius,
or rotating family of labels. A single correction, linear in the listed
moments and independent of the probe subsequently tested, restores *all*
moments. Its positive multiplier stays between 1/2 and 3/2. -/
theorem fresh_gram_correct [μ.IsOpenPosMeasure]
    (faithful : ∀ l : DualV, (∀ x, l (m x) = 0) → l = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 0 < B ∧
      ∀ H : Ω → ℝ, Continuous H → (∀ x, H x ≤ 1) →
      (∫ x, (1-H x) ∂μ) ≤ ε →
      ∃! l : DualV, ‖l‖ ≤ B ∧ (∀ x, |l (m x)| ≤ 1/2) ∧
        (∫ x, (H x * (1 + l (m x))) • m x ∂μ) = ∫ x, m x ∂μ := by
  obtain ⟨M,price⟩ := isCompact_univ.exists_bound_of_continuousOn (f:=m) cm.continuousOn
  let C := 1 + |M|
  have cp : 0 < C := by unfold C; positivity
  have bound (x : Ω) : ‖m x‖ ≤ C :=
    (price x (mem_univ _)).trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A,ap,inv⟩ := fresh_gram_inverse μ m cm faithful
  let ε := 1/(4*A*C*C)
  have ep : 0 < ε := by unfold ε; positivity
  have bill : A*ε*C*C = 1/4 := by unfold ε; field_simp <;> ring
  refine ⟨ε,ep,2*A*(ε*C),by positivity,?_⟩
  intro H ch hle small
  let H₀ := freshGram μ m cm (fun _ => 1) continuous_const
  let G := freshGram μ m cm H ch
  have lower (l : DualV) : ‖l‖ ≤ 2*A*‖G l‖ := by
    have gap : A*‖H₀ l - G l‖ ≤ (1/4)*‖l‖ := calc
      _ ≤ A*(ε*(‖l‖*C*C)) := mul_le_mul_of_nonneg_left
        ((fresh_gram_gap μ m cm H ch hle cp.le bound l).trans
          (mul_le_mul_of_nonneg_right small (by positivity))) ap.le
      _ = (A*ε*C*C)*‖l‖ := by ring
      _ = (1/4)*‖l‖ := by rw [bill]
    have triangle := norm_add_le (H₀ l - G l) (G l)
    rw [sub_add_cancel] at triangle
    have h := mul_le_mul_of_nonneg_left triangle ap.le
    have i : ‖l‖ ≤ A*‖H₀ l‖ := inv l
    linarith [norm_nonneg l]
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    change G l = 0 at hl
    have h := lower l
    rw [hl,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=G) fresh_gram_dim).mp inj
  let gap := (∫ x, m x ∂μ) - ∫ x, H x • m x ∂μ
  have iff_eq (l : DualV) :
      (∫ x, (H x * (1 + l (m x))) • m x ∂μ) = (∫ x, m x ∂μ) ↔ G l = gap := by
    have hi : Integrable (fun x => H x • m x) μ :=
      (ch.smul cm).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have hj : Integrable (fun x => (H x * l (m x)) • m x) μ :=
      ((ch.mul (l.continuous.comp cm)).smul cm).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    simp only [mul_add,mul_one,add_smul]
    rw [integral_add hi hj,add_comm,←eq_sub_iff_add_eq] <;> rfl
  obtain ⟨l,hl⟩ := sur gap
  have fee : ‖l‖ ≤ 2*A*(ε*C) := by
    refine (lower l).trans ?_
    rw [hl]
    exact mul_le_mul_of_nonneg_left
      ((fresh_gram_mass μ m cm H ch hle bound).trans (mul_le_mul_of_nonneg_right small cp.le))
      (by positivity)
  refine ⟨l,⟨fee,?_,(iff_eq l).2 hl⟩,?_⟩
  · intro x
    rw [← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans ((mul_le_mul fee (bound x) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by linarith)))
  · intro k hk
    exact inj (((iff_eq k).1 hk.2.2).trans hl.symm)

#print axioms fresh_moment_coercive
#print axioms fresh_gram_correct
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

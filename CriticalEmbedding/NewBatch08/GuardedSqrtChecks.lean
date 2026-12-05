import CriticalEmbedding.NewBatch08.GuardedSqrt
import CriticalEmbedding.NewBatch08.GuardedSqrtChart
import CriticalEmbedding.NewBatch08.GuardedSqrtJets
import CriticalEmbedding.NewBatch08.GuardedSqrtLocalJets
import CriticalEmbedding.NewBatch08.FiniteCorrectionTail
import CriticalEmbedding.NewBatch08.FiniteCorrectionTailJets
import CriticalEmbedding.NewBatch08.FiniteGuardedSqrt
import CriticalEmbedding.NewBatch08.FiniteGuardedSqrtLocalJets
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! Independent consumers for the canonical square root of the actual intensity. -/

noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.NewBatch08

-- This family of roots can vanish. Smoothness of the root is obtained
-- without assuming positivity of the intensity at those points.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} {S : Set M} {ζ : M → ℝ} (hζ : ContMDiffOn I 𝓘(ℝ, ℝ) k ζ S)
    (hζ₀ : ∀ x ∈ S, 0 ≤ ζ x) :
    ContMDiffOn I 𝓘(ℝ, ℝ) k
      (fun x => Real.sqrt (guardedIntensity ζ (fun _ => 1) (fun _ => 0) x)) S := by
  apply guardedSqrt_contMDiffOn hζ contMDiffOn_const contMDiffOn_const hζ₀
  · intro _ _ _
    exact zero_lt_one
  · intro x _ hx
    simp at hx

-- The same intensity family has a nonconstant smooth square root and a
-- zero at the origin. The formula is a consequence of the plateau theorem.
example : (fun x : ℝ => Real.sqrt
    (guardedIntensity (fun y : ℝ => y^2) (fun _ => 1) (fun _ => 0) x)) = fun x => x^2 := by
  have hp := guardedSqrt_eqOn_plateau (S := (Set.univ : Set ℝ))
    (ζ := fun y : ℝ => y^2) (Q := fun _ => (1 : ℝ)) (e := fun _ => (0 : ℝ))
    (fun y _ => sq_nonneg y) (fun _ _ he => (he rfl).elim)
  funext x
  simpa using hp (Set.mem_univ x)

-- Off the closed support of a zero guard the baseline may be arbitrary.
-- In particular the input Q need not even be continuous there.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} (S : Set M) (Q : M → ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) k
      (fun x => Real.sqrt (guardedIntensity (fun _ => 0) Q (fun _ => 0) x)) S := by
  apply guardedSqrt_contMDiffOn_of_localQ contMDiffOn_const contMDiffOn_const
    (fun _ _ => le_rfl)
  · intro _ _ hz
    simp at hz
  · intro _ _ hz
    simp at hz
  · intro _ _ he
    simp at he

-- One budget works for every width and every baseline, including
-- discontinuous baselines, when the active broad patch is empty.
example (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℝ → ℝ) (ell : ℝ), 0 < ell →
    ∀ k ≤ j, ∀ x : ℝ, ell^k * ‖iteratedFDeriv ℝ k
      (fun y => Real.sqrt (guardedIntensity (fun _ => 0) Q (fun _ => 0) y)) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := guardedSqrt_scaled_jets_of_localQ j 1 0 0 0 zero_lt_one le_rfl
  refine ⟨C, hC, ?_⟩
  intro Q ell hell k hk x
  exact h Set.univ ∅ Set.univ isOpen_univ isOpen_empty (fun _ hx => hx)
    (fun _ => 0) Q (fun _ => 0) (by simp) contDiffOn_const (by simp)
    contDiffOn_const (fun _ _ => le_rfl) (fun _ _ hn => (hn rfl).elim)
    ell hell (by simp) (by simp) (by simp) (by simp) k hk x (Set.mem_univ x)

-- On the active branch the correction is signed and nonzero; on the
-- other branch the guard itself vanishes. Use one common formula for both.
example : ∀ b : Bool, Real.sqrt (guardedIntensity
    (fun z : Bool => if z then 1 else 0)
    (fun _ => 4) (fun z : Bool => if z then -3 else 0) b) = if b then 1 else 0 := by
  let ζ := fun z : Bool => if z then (1 : ℝ) else 0
  let Q := fun _ : Bool => (4 : ℝ)
  let e := fun z : Bool => if z then (-3 : ℝ) else 0
  have hζ (b : Bool) (_ : b ∈ (Set.univ : Set Bool)) : 0 ≤ ζ b := by
    cases b <;> norm_num [ζ]
  have hp (b : Bool) (_ : b ∈ (Set.univ : Set Bool)) : e b ≠ 0 → ζ b = 1 := by
    cases b <;> simp [e, ζ]
  intro b
  calc
    _ = ζ b * Real.sqrt (Q b + e b) :=
      guardedSqrt_eqOn_plateau (Q := Q) hζ hp (Set.mem_univ b)
    _ = _ := by cases b <;> norm_num [ζ, Q, e]

-- The incompatible one-sided derivatives witness the failure below.
private theorem abs_not_diff_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have positiveSide : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 :=
    (hasDerivWithinAt_id 0 (Ici 0)).congr_of_mem (fun _ hx => abs_of_nonneg hx) self_mem_Ici
  have negativeSide : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 :=
    (hasDerivWithinAt_neg 0 (Iic 0)).congr_of_mem (fun _ hx => abs_of_nonpos hx) self_mem_Iic
  have hp := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt positiveSide
  have hn := (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt negativeSide
  norm_num [hp] at hn

-- A signed smooth guard gives the absolute value.
example : ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt
    (guardedIntensity id (fun _ => 1) (fun _ => 0) x)) 0 := by
  simpa only [guardedIntensity, id_eq, mul_one, add_zero, Real.sqrt_sq_eq_abs] using abs_not_diff_zero

-- In the qualitative theorem without a plateau hypothesis, positivity
-- only on the ordinary support of the correction fails even for a zero guard.
example : (∀ x : ℝ, x^2 ≠ 0 → 0 < guardedIntensity (fun _ => 0) (fun _ => 1)
    (fun y : ℝ => y^2) x) ∧ ¬ DifferentiableAt ℝ (fun x : ℝ => Real.sqrt
    (guardedIntensity (fun _ => 0) (fun _ => 1) (fun y : ℝ => y^2) x)) 0 := by
  constructor
  · intro x hx
    simpa [guardedIntensity] using lt_of_le_of_ne (sq_nonneg x) hx.symm
  · simpa [guardedIntensity, Real.sqrt_sq_eq_abs] using abs_not_diff_zero

-- Empty families have no degree obligations; the baseline survives
-- even if the degree assigned to the unused index is zero.
example {baseline m : ℝ} (hm : 0 < m) (hb : m ≤ baseline) : m / 2 ≤ baseline := by
  simpa using finite_correction_preserves_margin (∅ : Finset Unit) (fun _ => 0)
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (d := 0) (ell := 1)
    zero_lt_one le_rfl (by norm_num) (by simp) (by simp) hb (by simpa using (half_pos hm).le)

-- The positive-degree estimate is sharp for this negative, nonempty tail:
-- ell=2, d=1, a=1, r=-1, and baseline=m=2 attain the lower margin m/2.
example : (2 : ℝ) / 2 ≤ 2 + ∑ _a ∈ ({0} : Finset ℕ), (1 : ℝ)^1 * (-1 : ℝ) := by
  exact finite_correction_preserves_margin {0} (fun _ => 1) (fun _ => (-1 : ℝ))
    (fun _ => (2 : ℝ)) (d := 1) (ell := 2) (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by norm_num) le_rfl (by norm_num)

-- A degree-zero forcing term would break the finite gain at d = 0.
example : ¬ |(0 : ℝ)^0 * 1| ≤ (0 / 1 : ℝ) * 1 := by norm_num

-- The singleton higher coefficient uses the entire half-margin at the
-- active site. Recovery across the zero exterior comes from the same
-- finite sum. This pointwise assertion needs no regularity of the guard.
example :
    let ζ := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
    let r := fun (_ : Unit) (x : ℝ) => if x = 0 then (-1 : ℝ) else 0
    ∀ x : ℝ, Real.sqrt (guardedIntensity ζ (fun _ => 2)
      (finiteInnerCorrection {()} (fun _ => 1) 1 (fun _ => 0) r) x) ^ 2 =
        if x = 0 then 1 else 0 := by
  intro ζ r
  have h := finite_guarded_sqrt_recoverOn {()} (fun _ => 1) ζ (fun _ => 2)
    (fun _ => 0) r (fun _ => 2) (S := Set.univ) (d := 1) (ell := 2) (m := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
    (fun _ _ hn => (hn rfl).elim)
    (by
      intro a ha x hx hne
      by_cases hz : x = 0
      · simp [ζ, hz]
      · simp [r, hz] at hne)
    (by intro x hx; norm_num)
    (by intro a ha x hx; by_cases hz : x = 0 <;> norm_num [r, hz])
    (by norm_num)
  intro x
  rw [(h x (Set.mem_univ x)).2.1]
  by_cases hz : x = 0 <;> norm_num [guardedIntensity, finiteInnerCorrection, ζ, r, hz]

-- Record the elaborated signatures alongside the axiom inventory.
#check @finite_guarded_sqrt_scaled_jets
#check @finite_guarded_sqrt_scaled_jets_of_localQ
#check @finite_guarded_sqrt_contMDiffOn
#check @finite_guarded_sqrt_recoverOn
#check @guardedSqrt_scaled_jets_of_localQ
#check @guardedSqrt_contMDiff_of_openBaseline

#print axioms guardedIntensity_eqOn_plateau
#print axioms guardedSqrt_eqOn_plateau
#print axioms guardedSqrt_eventuallyEq_shoulder
#print axioms guardedSqrt_recoverOn
#print axioms guardedSqrt_contMDiffOn
#print axioms guardedSqrt_contMDiffOn_of_localQ
#print axioms guardedSqrt_recoverOn_of_localQ
#print axioms guardedSqrt_scaled_jets
#print axioms guardedSqrt_scaled_jets_of_localQ
#print axioms guardedSqrt_contMDiff_of_chart
#print axioms guardedSqrt_contMDiff_of_openBaseline
#print axioms guardedIntensity_and_sqrt_congr_of_chart
#print axioms guardedSqrt_tsupport_subset_guard
#print axioms guardedSqrt_hasCompactSupport
#print axioms guardedSqrt_tsupport_eq_guard
#print axioms finite_positive_degree_tail_abs_le
#print axioms finite_correction_preserves_margin
#print axioms finite_correction_pos
#print axioms finite_correction_tail_jet_le
#print axioms finiteInnerCorrection_plateau
#print axioms finiteInnerCorrection_floor
#print axioms finite_guarded_sqrt_recoverOn
#print axioms finiteInnerCorrection_contMDiffOn
#print axioms finite_guarded_sqrt_contMDiffOn
#print axioms finite_guarded_sqrt_scaled_jets
#print axioms finite_guarded_sqrt_scaled_jets_of_localQ
#print axioms guardedIntensity
#print axioms finiteInnerCorrection

end CriticalEmbedding.NewBatch08

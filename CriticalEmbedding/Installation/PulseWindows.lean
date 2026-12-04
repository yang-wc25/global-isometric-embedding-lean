import CriticalEmbedding.Installation.PulsePrimitive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Disjoint smooth angular profiles for the spare pulse

At TeX 2042–2054 the normalized square of each scalar pulse requires a
strictly positive denominator. The profiles below use opposite signs in
two separated ranges of the same sine. Their closed supports are disjoint
across labels, including the boundary of every angular window.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.PulseWindows
open PulsePrimitive

private def center {m : ℕ} (i : Fin m) : ℝ := 3*((i.val : ℝ)+1)
private def scale (m : ℕ) : ℝ := 3*((m : ℝ)+1)

private theorem center_lower {m : ℕ} (i : Fin m) : 3 ≤ center i := by
  unfold center
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Opposite windows around the two signed levels of the same physical angle. -/
def profile {m : ℕ} (i : Fin m) (θ : ℝ) : ℝ :=
  expNegInvGlue (1-(scale m * Real.sin θ-center i)^2) -
  expNegInvGlue (1-(scale m * Real.sin θ+center i)^2)

theorem profile_smooth {m : ℕ} (i : Fin m) : ContDiff ℝ ∞ (profile i) := by
  unfold profile
  fun_prop

theorem profile_periodic {m : ℕ} (i : Fin m) : Function.Periodic (profile i) (2*Real.pi) := by
  intro θ
  simp [profile,Real.sin_add_two_pi]

theorem profile_half_period {m : ℕ} (i : Fin m) (θ : ℝ) :
    profile i (θ+Real.pi) = -profile i θ := by
  simp only [profile,Real.sin_add_pi]
  rw [show (scale m * -Real.sin θ-center i)^2 = (scale m * Real.sin θ+center i)^2 by ring,
    show (scale m * -Real.sin θ+center i)^2 = (scale m * Real.sin θ-center i)^2 by ring]
  ring

theorem profile_mean_zero {m : ℕ} (i : Fin m) :
    periodMean (2*Real.pi) (profile i) = 0 := by
  let f (t : ℝ) := profile i (2*Real.pi*t)
  have href (t : ℝ) : f (1-t) = -f t := by
    have he : 2*Real.pi*(1-t) = 2*Real.pi-2*Real.pi*t := by ring
    simp only [f,profile,he,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi,zero_mul,one_mul,zero_sub]
    rw [show (scale m * -Real.sin (2*Real.pi*t)-center i)^2 =
         (scale m * Real.sin (2*Real.pi*t)+center i)^2 by ring,
       show (scale m * -Real.sin (2*Real.pi*t)+center i)^2 =
         (scale m * Real.sin (2*Real.pi*t)-center i)^2 by ring]
    ring
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  simp only [href,intervalIntegral.integral_neg,sub_self,sub_zero] at h
  change (∫ t in (0:ℝ)..1, f t) = 0
  linarith

private theorem support_subset {m : ℕ} (i : Fin m) :
    tsupport (profile i) ⊆ {θ : ℝ | |scale m*Real.sin θ-center i| ≤ 1} ∪
      {θ : ℝ | |scale m*Real.sin θ+center i| ≤ 1} := by
  apply closure_minimal
  · intro θ hθ
    contrapose! hθ
    change ¬ (|scale m*Real.sin θ-center i| ≤ 1 ∨ |scale m*Real.sin θ+center i| ≤ 1) at hθ
    have ha : 1 < |scale m*Real.sin θ-center i| := lt_of_not_ge (fun h => hθ (Or.inl h))
    have hb : 1 < |scale m*Real.sin θ+center i| := lt_of_not_ge (fun h => hθ (Or.inr h))
    have hi {z : ℝ} (h : 1 < |z|) : 1-z^2 ≤ 0 := by nlinarith [sq_abs z]
    simp [Function.mem_support,profile,expNegInvGlue.zero_of_nonpos (hi ha),
      expNegInvGlue.zero_of_nonpos (hi hb)]
  · exact (isClosed_le (by fun_prop) continuous_const).union (isClosed_le (by fun_prop) continuous_const)

/-- Even the closed supports at different labels have an angular gap. -/
theorem disjoint_tsupport {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    Disjoint (tsupport (profile i)) (tsupport (profile j)) := by
  apply Set.disjoint_left.mpr
  intro θ hi hj
  have hci := center_lower i
  have hcj := center_lower j
  have hgap : center i+3 ≤ center j ∨ center j+3 ≤ center i := by
    rcases lt_or_gt_of_ne hne with h|h
    · left
      have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      unfold center
      linarith
    · right
      have hh : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      unfold center
      linarith
  obtain hi|hi := support_subset i hi
  all_goals obtain hj|hj := support_subset j hj
  all_goals simp only [Set.mem_ofPred_eq,abs_le] at hi hj
  all_goals rcases hgap with h|h <;> linarith

/-- Every label has a genuinely positive value inside the angular period. -/
theorem exists_positive {m : ℕ} (i : Fin m) :
    ∃ θ ∈ Ioo (0:ℝ) (2*Real.pi), 0 < profile i θ := by
  have hs : 0 < scale m := by unfold scale; positivity
  have hc := center_lower i
  have hcs : center i < scale m := by
    have hh : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    unfold center scale
    linarith
  let q := center i / scale m
  have hq : 0 < q := div_pos (by linarith) hs
  have hq1 : q < 1 := (div_lt_one hs).mpr hcs
  have he : scale m * Real.sin (Real.arcsin q) = center i := by
    rw [Real.sin_arcsin (by linarith) hq1.le]
    dsimp [q]
    field_simp [hs.ne']
  refine ⟨Real.arcsin q,⟨Real.arcsin_pos.mpr hq, ?_⟩, ?_⟩
  · linarith [Real.arcsin_le_pi_div_two q,Real.pi_pos]
  · have hn : 1-(center i+center i)^2 ≤ 0 := by nlinarith
    simpa [profile,he,expNegInvGlue.zero_of_nonpos hn] using
      (expNegInvGlue.pos_of_pos zero_lt_one)

/-- Positive normalizers for the squared pulse in the acceleration. -/
theorem square_mean_pos {m : ℕ} (i : Fin m) :
    0 < periodMean (2*Real.pi) (fun θ => (profile i θ)^2) := by
  obtain ⟨θ,hθ,hpos⟩ := exists_positive i
  have hT : 0 < 2*Real.pi := by positivity
  apply intervalIntegral.integral_pos zero_lt_one
    ((((profile_smooth i).continuous.pow 2).comp (continuous_const.mul continuous_id)).continuousOn)
    (fun _ _ => sq_nonneg _)
  refine ⟨θ/(2*Real.pi),⟨(div_pos hθ.1 hT).le,(div_le_one hT).mpr hθ.2.le⟩,?_⟩
  change 0 < (profile i ((2*Real.pi)*(θ/(2*Real.pi))))^2
  rw [show (2*Real.pi)*(θ/(2*Real.pi)) = θ by field_simp [hT.ne']]
  exact sq_pos_of_pos hpos

#print axioms profile_smooth
#print axioms profile_periodic
#print axioms profile_half_period
#print axioms profile_mean_zero
#print axioms disjoint_tsupport
#print axioms exists_positive
#print axioms square_mean_pos
end CriticalEmbedding.Installation.PulseWindows

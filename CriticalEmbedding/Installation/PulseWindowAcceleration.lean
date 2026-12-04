import CriticalEmbedding.Installation.PulseWindows
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Mean and ray avoidance of the spare-pulse acceleration

At each material point TeX 2042–2054 uses the same finite angular
windows in the longitudinal and transverse components. Units are
required only for labels with active material weight. The space below
may be the individual normal fibre at that point.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Installation.PulseWindowAcceleration
open PulsePrimitive PulseWindows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

private def mode (i : Fin m) (p v : V) (θ : ℝ) : V :=
  ((-(periodMean (2*Real.pi) (fun t => (profile i t)^2))⁻¹) * (profile i θ)^2) • p +
  profile i θ • v

/-- Actual directed acceleration for a held unit and weighted weak vectors. -/
def acceleration (p : V) (weight : Fin m → ℝ) (v : Fin m → V) (θ : ℝ) : V :=
  p + ∑ i, weight i • mode i p (v i) θ

private theorem mode_smooth (i : Fin m) (p v : V) : ContDiff ℝ ∞ (mode i p v) := by
  unfold mode
  exact (contDiff_const.mul ((profile_smooth i).pow 2)).smul contDiff_const |>.add
    ((profile_smooth i).smul contDiff_const)

theorem acceleration_smooth (p : V) (weight : Fin m → ℝ) (v : Fin m → V) :
    ContDiff ℝ ∞ (acceleration p weight v) := by
  unfold acceleration
  exact contDiff_const.add (ContDiff.sum fun i _ => (mode_smooth i p (v i)).const_smul (weight i))

theorem acceleration_periodic (p : V) (weight : Fin m → ℝ) (v : Fin m → V) :
    Function.Periodic (acceleration p weight v) (2*Real.pi) := by
  intro θ
  simp only [acceleration,mode,profile_periodic _ θ]

private theorem no_other_window {i : Fin m} {θ : ℝ} (hi : profile i θ ≠ 0) :
    ∀ j : Fin m, j ≠ i → profile j θ = 0 := by
  intro j hji
  by_contra hj
  exact (Set.disjoint_left.mp (disjoint_tsupport hji))
    (subset_closure (show θ ∈ Function.support (profile j) from hj))
    (subset_closure (show θ ∈ Function.support (profile i) from hi))

/-- All angular correction vanishes in the gaps between supports. -/
theorem acceleration_of_no_window (p : V) (weight : Fin m → ℝ) (v : Fin m → V)
    {θ : ℝ} (h : ∀ i : Fin m, profile i θ = 0) : acceleration p weight v θ = p := by
  simp [acceleration,mode,h]

/-- The unique active angular window determines both physical components. -/
theorem acceleration_of_active_window (p : V) (weight : Fin m → ℝ) (v : Fin m → V)
    {i : Fin m} {θ : ℝ} (hi : profile i θ ≠ 0) :
    acceleration p weight v θ = p + weight i •
      (((-(periodMean (2*Real.pi) (fun t => (profile i t)^2))⁻¹) * (profile i θ)^2) • p +
        profile i θ • v i) := by
  unfold acceleration
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    simp [mode,no_other_window hi j hji]
  · simp

/-- Any intersection with the line of the held axis occurs at the held unit itself. -/
theorem only_held_point_on_axis (p : V) (weight : Fin m → ℝ) (v : Fin m → V)
    (hp : inner ℝ p p = 1)
    (hv : ∀ i, weight i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1)
    (θ t : ℝ) (h : acceleration p weight v θ = t • p) : t = 1 := by
  have held (heq : p = t • p) : t = 1 := by
    have hi := congrArg (fun z => inner ℝ z p) heq
    simpa only [real_inner_smul_left,hp,mul_one] using hi.symm
  by_cases ha : ∃ i : Fin m, profile i θ ≠ 0
  · obtain ⟨i,hi⟩ := ha
    rw [acceleration_of_active_window p weight v hi] at h
    by_cases hw : weight i = 0
    · apply held
      simpa [hw] using h
    · have hx := congrArg (fun z => inner ℝ z (v i)) h
      obtain ⟨hor,hunit⟩ := hv i hw
      simp only [inner_add_left,real_inner_smul_left,hor,hunit,mul_zero,mul_one,
        zero_add] at hx
      exact False.elim ((mul_ne_zero hw hi) hx)
  · push Not at ha
    apply held
    simpa only [acceleration_of_no_window p weight v ha] using h

theorem misses_nonpositive_axis (p : V) (weight : Fin m → ℝ) (v : Fin m → V)
    (hp : inner ℝ p p = 1)
    (hv : ∀ i, weight i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1)
    (θ t : ℝ) (ht : t ≤ 0) : acceleration p weight v θ ≠ t • p := by
  intro heq
  linarith [only_held_point_on_axis p weight v hp hv θ t heq]

variable [CompleteSpace V]

private theorem mode_mean (i : Fin m) (p v : V) : periodMean (2*Real.pi) (mode i p v) = -p := by
  let T := 2*Real.pi
  let k := periodMean T (fun θ => (profile i θ)^2)
  let a (t : ℝ) := profile i (T*t)
  have ha : Continuous a := (profile_smooth i).continuous.comp (continuous_const.mul continuous_id)
  change (∫ t in (0:ℝ)..1, ((-k⁻¹)*(a t)^2) • p + a t • v) = -p
  rw [intervalIntegral.integral_add (f := fun t => ((-k⁻¹)*(a t)^2) • p) (g := fun t => a t • v)
    ((continuous_const.mul (ha.pow 2)).smul continuous_const |>.intervalIntegrable _ _)
    (ha.smul continuous_const |>.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul]
  change ((-k⁻¹)*k) • p + (periodMean T (profile i)) • v = -p
  have hk : k ≠ 0 := (square_mean_pos i).ne'
  simp [T,profile_mean_zero,neg_mul,hk]

/-- Partition weights of total one pay exactly the longitudinal term, while
every transverse mode has zero angular integral. -/
theorem acceleration_mean_zero (p : V) (weight : Fin m → ℝ) (v : Fin m → V)
    (hs : ∑ i, weight i = 1) : periodMean (2*Real.pi) (acceleration p weight v) = 0 := by
  let T := 2*Real.pi
  have hc (i : Fin m) : Continuous (fun t : ℝ => weight i • mode i p (v i) (T*t)) :=
    ((mode_smooth i p (v i)).continuous.comp (continuous_const.mul continuous_id)).const_smul (weight i)
  change (∫ t in (0:ℝ)..1, p + ∑ i, weight i • mode i p (v i) (T*t)) = 0
  rw [intervalIntegral.integral_add (f := fun _ => p) (g := fun t => ∑ i, weight i • mode i p (v i) (T*t))
    (continuous_const.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _ => hc i)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_smul]
  change p + ∑ i, weight i • periodMean (2*Real.pi) (mode i p (v i)) = 0
  simp only [mode_mean,← Finset.sum_smul,hs,one_smul,add_neg_cancel]

#print axioms acceleration_smooth
#print axioms acceleration_periodic
#print axioms acceleration_of_no_window
#print axioms acceleration_of_active_window
#print axioms only_held_point_on_axis
#print axioms misses_nonpositive_axis
#print axioms acceleration_mean_zero
end CriticalEmbedding.Installation.PulseWindowAcceleration

import CriticalEmbedding.Installation.PulsePrimitive
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The actual mean-zero tangent companion of the one-spare pulse

Fixed paper TeX 2054–2063. The scalar companion is a genuine period integral
of the centered squared speed of the same twice-integrated profile. Its
derivative cancels the full nonconstant leading normal Gram on both slots.
The acceleration profile and its joint geometric election remain inputs.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PulsePrimitive

namespace CriticalEmbedding.Installation.PulseCompanion

section Centering
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def centered (T : ℝ) (f : ℝ → V) (θ : ℝ) : V := f θ-periodMean T f

theorem periodMean_sub_const (T : ℝ) (f : ℝ → V) (hf : Continuous f) (v : V) :
    periodMean T (fun θ => f θ-v) = periodMean T f-v := by
  have h : Continuous (fun t => f (T*t)) := hf.comp (continuous_const.mul continuous_id)
  unfold periodMean
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]

theorem centered_average_zero (T : ℝ) (f : ℝ → V) (hf : Continuous f) :
    periodMean T (centered T f) = 0 := by
  change periodMean T (fun θ => f θ-periodMean T f) = 0
  rw [periodMean_sub_const T f hf, sub_self]

omit [CompleteSpace V] in
theorem centered_periodic (T : ℝ) (f : ℝ → V) (hp : Function.Periodic f T) :
    Function.Periodic (centered T f) T := by
  intro θ
  simp only [centered, hp θ]

omit [CompleteSpace V] in
theorem centered_contDiff (T : ℝ) (f : ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (centered T f) := hf.sub contDiff_const

end Centering

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Squared speed of the actual twice-periodic primitive. -/
def speedSquare (T : ℝ) (K : ℝ → V) (θ : ℝ) : ℝ :=
  ‖periodicPrimitive T K θ‖^2

def energy (T : ℝ) (K : ℝ → V) : ℝ := periodMean T (speedSquare T K)

/-- The exact scalar primitive used in the old dual tangent lift. -/
def tangentProfile (T : ℝ) (K : ℝ → V) (a θ : ℝ) : ℝ :=
  (-a^2/2) * periodicPrimitive T (centered T (speedSquare T K)) θ

theorem speedSquare_continuous (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hper : Function.Periodic K T) :
    Continuous (speedSquare T K) :=
  (periodicPrimitive_continuous T hT K hK hper).norm.pow 2

omit [CompleteSpace V] in
theorem speedSquare_periodic (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hper : Function.Periodic K T) : Function.Periodic (speedSquare T K) T := by
  intro θ
  simp only [speedSquare, periodicPrimitive_periodic T hT K hper θ]

theorem speedSquare_contDiff (T : ℝ) (K : ℝ → V) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (speedSquare T K) :=
  (periodicPrimitive_contDiff T K hK).norm_sq ℝ

omit [CompleteSpace V] in
theorem energy_nonneg (T : ℝ) (K : ℝ → V) : 0 ≤ energy T K :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)

/-- No derivative of the input profile is assumed to establish this identity. -/
theorem tangentProfile_hasDerivAt (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hper : Function.Periodic K T) (a θ : ℝ) :
    HasDerivAt (tangentProfile T K a)
      ((-a^2/2) * (speedSquare T K θ-energy T K)) θ := by
  have hs := speedSquare_continuous T hT K hK hper
  have hc : Continuous (centered T (speedSquare T K)) := hs.sub continuous_const
  have h := (periodicPrimitive_hasDerivAt T hT (centered T (speedSquare T K)) hc
    (centered_periodic T _ (speedSquare_periodic T hT K hper)) θ).const_mul (-a^2/2)
  change HasDerivAt (fun y => (-a^2/2) * periodicPrimitive T
    (centered T (speedSquare T K)) y) _ θ
  simpa only [centered_average_zero T _ hs, sub_zero, centered, energy,
    tangentProfile] using h

theorem tangentProfile_derivative_payment (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hper : Function.Periodic K T) (a θ : ℝ) :
    2*deriv (tangentProfile T K a) θ = -a^2*(speedSquare T K θ-energy T K) := by
  rw [(tangentProfile_hasDerivAt T hT K hK hper a θ).deriv]
  ring

theorem tangentProfile_contDiff (T : ℝ) (K : ℝ → V) (hK : ContDiff ℝ ∞ K) (a : ℝ) :
    ContDiff ℝ ∞ (tangentProfile T K a) :=
  contDiff_const.mul (periodicPrimitive_contDiff T _
    (centered_contDiff T _ (speedSquare_contDiff T K hK)))

omit [CompleteSpace V] in
theorem tangentProfile_periodic (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hper : Function.Periodic K T) (a : ℝ) :
    Function.Periodic (tangentProfile T K a) T := by
  intro θ
  simp only [tangentProfile, periodicPrimitive_periodic T hT _
    (centered_periodic T _ (speedSquare_periodic T hT K hper)) θ]

theorem tangentProfile_average_zero (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hper : Function.Periodic K T) (a : ℝ) :
    periodMean T (tangentProfile T K a) = 0 := by
  have hs := speedSquare_continuous T hT K hK hper
  have hc : Continuous (centered T (speedSquare T K)) := hs.sub continuous_const
  have hm := periodicPrimitive_average_zero T hT (centered T (speedSquare T K)) hc
    (centered_periodic T _ (speedSquare_periodic T hT K hper))
    (centered_average_zero T _ hs)
  unfold periodMean tangentProfile
  rw [intervalIntegral.integral_const_mul]
  change (-a^2/2) * periodMean T (periodicPrimitive T (centered T (speedSquare T K))) = 0
  rw [hm, mul_zero]

/-- Both actual tangent slots are retained in the leading pulse cancellation. -/
theorem leading_gram_payment (T : ℝ) (hT : T ≠ 0) (K : ℝ → V)
    (hK : Continuous K) (hper : Function.Periodic K T)
    (a μ θ ξv ξw : ℝ) :
    inner ℝ ((μ*a*ξv) • periodicPrimitive T K θ)
      ((μ*a*ξw) • periodicPrimitive T K θ) +
      (2*μ^2*deriv (tangentProfile T K a) θ)*ξv*ξw =
    μ^2*a^2*energy T K*ξv*ξw := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (tangentProfile_hasDerivAt T hT K hK hper a θ).deriv]
  unfold speedSquare
  ring

#print axioms tangentProfile_hasDerivAt
#print axioms tangentProfile_derivative_payment
#print axioms tangentProfile_contDiff
#print axioms tangentProfile_average_zero
#print axioms leading_gram_payment

end CriticalEmbedding.Installation.PulseCompanion

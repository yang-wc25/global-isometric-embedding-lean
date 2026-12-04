import CriticalEmbedding.Installation.PulseMetric
import CriticalEmbedding.Installation.PulsePrimitiveUniqueness
import CriticalEmbedding.Installation.PulsePrimitiveBounds
import CriticalEmbedding.Installation.PulseLinearTransport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open PulsePrimitive PulseCompanion PulsePrimitiveUniqueness

namespace CriticalEmbedding.Installation.PulseMetricConsumer

private theorem mean_sin : periodMean (2*Real.pi) Real.sin = 0 := by
  unfold periodMean
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity)]
  simp

private theorem mean_cos : periodMean (2*Real.pi) Real.cos = 0 := by
  unfold periodMean
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity)]
  simp

private theorem mean_cos_sq : periodMean (2*Real.pi) (fun t => (Real.cos t)^2) = 1/2 := by
  unfold periodMean
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => (Real.cos t)^2)
    (by positivity : 2*Real.pi ≠ 0)]
  simp only [mul_zero,mul_one]
  rw [integral_cos_sq]
  norm_num
  field_simp

theorem canonical_sine :
    periodicPrimitive (2*Real.pi) Real.sin = (fun t => -Real.cos t) ∧
    twicePrimitive (2*Real.pi) Real.sin = (fun t => -Real.sin t) ∧
    energy (2*Real.pi) Real.sin = 1/2 := by
  have hτ : 2*Real.pi ≠ 0 := by positivity
  have hp : Function.Periodic Real.sin (2*Real.pi) := fun t => Real.sin_add_two_pi t
  have hmc : periodMean (2*Real.pi) (fun t => -Real.cos t) = 0 := by
    unfold periodMean
    rw [intervalIntegral.integral_neg]
    exact neg_eq_zero.mpr mean_cos
  have hms : periodMean (2*Real.pi) (fun t => -Real.sin t) = 0 := by
    unfold periodMean
    rw [intervalIntegral.integral_neg]
    exact neg_eq_zero.mpr mean_sin
  have hdc (t : ℝ) : HasDerivAt (fun y => -Real.cos y) (Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).neg using 1
    simp only [neg_neg]
  have hds (t : ℝ) : HasDerivAt (fun y => -Real.sin y) (-Real.cos t) t :=
    (Real.hasDerivAt_sin t).neg
  have hu := periodicPrimitive_eq_of_hasDerivAt _ hτ Real.sin _
    Real.continuous_sin hp mean_sin hdc hmc
  have hv := twicePrimitive_eq_of_two_derivatives _ hτ Real.sin _ _
    Real.continuous_sin hp mean_sin hdc hmc hds hms
  refine ⟨hu,hv,?_⟩
  unfold energy speedSquare
  simp only [hu,Real.norm_eq_abs,abs_neg,sq_abs]
  exact mean_cos_sq

def changingK (q : ℝ × ℝ) : ℝ := (1+q.1)*Real.sin q.2
def changingPhase (x : ℝ) : ℝ := x+Real.pi/2

private theorem changing_profile (x t : ℝ) :
    PulseStage.profile (2*Real.pi) changingK (x,t) = -(1+x)*Real.sin t := by
  let f : ℝ → ℝ := fun z => (1+x)*Real.sin z
  let h : ℝ → ℝ := fun z => -(1+x)*Real.cos z
  let g : ℝ → ℝ := fun z => -(1+x)*Real.sin z
  have hm : periodMean (2*Real.pi) f = 0 := by
    unfold periodMean f
    rw [intervalIntegral.integral_const_mul]
    change (1+x)*periodMean (2*Real.pi) Real.sin = 0
    rw [mean_sin,mul_zero]
  have hhm : periodMean (2*Real.pi) h = 0 := by
    unfold periodMean h
    rw [intervalIntegral.integral_const_mul]
    change -(1+x)*periodMean (2*Real.pi) Real.cos = 0
    rw [mean_cos,mul_zero]
  have hgm : periodMean (2*Real.pi) g = 0 := by
    unfold periodMean g
    rw [intervalIntegral.integral_const_mul]
    change -(1+x)*periodMean (2*Real.pi) Real.sin = 0
    rw [mean_sin,mul_zero]
  have hh (z : ℝ) : HasDerivAt h (f z) z := by
    convert (Real.hasDerivAt_cos z).const_mul (-(1+x)) using 1
    dsimp only [h,f]
    ring
  have hg (z : ℝ) : HasDerivAt g (h z) z := (Real.hasDerivAt_sin z).const_mul _
  have he := twicePrimitive_eq_of_two_derivatives (2*Real.pi) (by positivity) f h g
    (continuous_const.mul Real.continuous_sin)
    (fun z => by simp [f,Real.sin_add_two_pi]) hm hh hhm hg hgm
  exact congrFun he t

/-- A real material derivative survives when the angular velocity vanishes.
Dropping the material slot would incorrectly return zero instead of -1. -/
theorem nonconstant_material_velocity :
    PulseStage.slowVelocity (2*Real.pi) changingK (fun _ => 1) changingPhase 0 1 = -1 ∧
    fderiv ℝ (PulseStage.normalPosition (2*Real.pi) changingK (fun _ => 1) changingPhase) 0 1 = -1 := by
  have he : PulseStage.profile (2*Real.pi) changingK =
      (fun q : ℝ × ℝ => -(1+q.1)*Real.sin q.2) := by
    funext q
    exact changing_profile q.1 q.2
  have hf (q : ℝ × ℝ) : fderiv ℝ
      (fun p : ℝ × ℝ => -(1+p.1)*Real.sin p.2) q (1,0) = -Real.sin q.2 := by
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).const_add (1:ℝ)
    have h₂ := (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hh := (h₁.neg.mul h₂).fderiv
    have hval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hh
    change fderiv ℝ (fun p : ℝ × ℝ => -(1+p.1)*Real.sin p.2) q (1,0) =
      -(1+q.1)*(Real.cos q.2*0)+Real.sin q.2 * (-1:ℝ) at hval
    simpa only [mul_zero,zero_add,mul_neg_one] using hval
  have hslow : PulseStage.slowVelocity (2*Real.pi) changingK (fun _ => 1) changingPhase 0 1 = -1 := by
    unfold PulseStage.slowVelocity
    rw [he,hf]
    norm_num [changingPhase]
  refine ⟨hslow,?_⟩
  have hp : PulseStage.normalPosition (2*Real.pi) changingK (fun _ => 1) changingPhase =
      (fun x : ℝ => -(1+x)*Real.sin (x+Real.pi/2)) := by
    funext x
    simp only [PulseStage.normalPosition,one_smul,changing_profile,changingPhase]
  rw [hp,fderiv_eq_deriv_mul]
  have hd : HasDerivAt (fun x : ℝ => -(1+x)*Real.sin (x+Real.pi/2)) (-1) 0 := by
    convert (((hasDerivAt_const (0:ℝ) 1).add (hasDerivAt_id (0:ℝ))).neg).mul
      (((hasDerivAt_id (0:ℝ)).add_const (Real.pi/2)).sin) using 1
    · funext x
      rfl
    · norm_num
  rw [hd.deriv,mul_one]

theorem actual_sine_bounds (T a θ : ℝ) :
    ‖twicePrimitive T Real.sin θ‖ ≤ |T|^2 ∧
    ‖tangentProfile T Real.sin a θ‖ ≤ a^2*|T|^3 := by
  have hb (t : ℝ) : ‖Real.sin t‖ ≤ (1:ℝ) := Real.abs_sin_le_one t
  have hu := PulsePrimitiveBounds.twicePrimitive_norm_le T 1 zero_le_one Real.sin hb θ
  have hh := PulsePrimitiveBounds.tangentProfile_norm_le T 1 zero_le_one Real.sin hb a θ
  simpa only [one_pow,mul_one] using And.intro hu hh

theorem actual_nonisometric_row :
    twicePrimitive (2*Real.pi) (fun t => (7:ℝ)*Real.sin t) (Real.pi/2) = -7 := by
  let L : ℝ →L[ℝ] ℝ := (7:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h := PulseLinearTransport.twicePrimitive_clm L (2*Real.pi) (by positivity)
    Real.sin Real.continuous_sin (fun t => Real.sin_add_two_pi t) (Real.pi/2)
  rw [canonical_sine.2.1] at h
  simpa [L] using h

#print axioms actual_nonisometric_row
#print axioms actual_sine_bounds
#print axioms canonical_sine
#print axioms nonconstant_material_velocity
#print axioms PulseMetric.complete_metric_identity

end CriticalEmbedding.Installation.PulseMetricConsumer

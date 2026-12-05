import CriticalEmbedding.Installation.PulseAcceleration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation
open PulseAcceleration PulsePrimitive PulseJointHessian

private theorem mean_cos : periodMean (2*Real.pi) Real.cos = 0 := by
  unfold periodMean
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity)]
  simp

-- This literal U″(0)=1 is realized by a smooth periodic nonzero source.
example : second (weighted (2*Real.pi) (fun p : ℝ×ℝ => Real.cos p.2) (fun x : ℝ => 1+x))
    (0,0) (0,1) (0,1) = (1:ℝ) := by
  rw [vertical_acceleration (2*Real.pi) (by positivity) (fun p : ℝ×ℝ => Real.cos p.2) (Real.contDiff_cos.comp contDiff_snd) (fun x : ℝ => 1+x)
    (contDiff_const.add contDiff_id) 0 0 Real.cos_periodic mean_cos]
  simp

#print axioms CriticalEmbedding.Installation.PulseAcceleration.weighted
#print axioms CriticalEmbedding.Installation.PulseAcceleration.weighted_contDiff
#print axioms CriticalEmbedding.Installation.PulseAcceleration.vertical_acceleration
#print axioms CriticalEmbedding.Installation.PulseAcceleration.normalPosition_second

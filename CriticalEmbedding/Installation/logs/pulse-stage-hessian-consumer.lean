import CriticalEmbedding.Installation.PulseStageHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation
open PulseStageHessian PulseJointHessian PulseAcceleration PulsePrimitive
local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- A genuine codimension-one old graph, cosine acceleration, nonlinear
-- phase, arbitrary signed scale. The columns may be chosen normal to I.
example (I : E →ₗᵢ[ℝ] V) (e : V) (k : E →L[ℝ] ℝ) (a μ : ℝ) (x v w : E) :
    let K := fun q : E×ℝ => Real.cos q.2 • e
    let θ := fun y : E => Real.sin (k y)
    let T := 2*Real.pi
    second (PulseMetric.stageMap I T K (fun _=>a) θ μ) x v w =
      second I x v w + μ • ((a*fderiv ℝ θ x v*fderiv ℝ θ x w) • K (x,θ x) +
        slowHessian (weighted T K (fun _=>a)) θ x v w) +
      μ^2 • companionHessian I (PulseStage.companion T K (fun _=>a)) θ x v w := by
  intro K θ T
  have hi : Function.Injective (fderiv ℝ (I:E→V) x) := by
    change Function.Injective (fderiv ℝ (I.toContinuousLinearMap : E→V) x)
    rw [I.toContinuousLinearMap.fderiv]
    exact I.injective
  apply stage_second _ _ (by positivity : 2*Real.pi≠0) _ ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_const) _ _ contDiff_const _ _ _ _
    I.toContinuousLinearMap.contDiff.contDiffAt (Real.contDiff_sin.comp k.contDiff).contDiffAt hi
  · intro t
    change Real.cos (t+2*Real.pi) • e = Real.cos t • e
    rw [Real.cos_periodic t]
  · unfold periodMean
    change (∫ t in (0:ℝ)..1, Real.cos ((2*Real.pi)*t) • e) = 0
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_comp_mul_left _ (by positivity)]
    simp

#print axioms CriticalEmbedding.Installation.PulseStageHessian.companionHessian
#print axioms CriticalEmbedding.Installation.PulseStageHessian.tangent_second
#print axioms CriticalEmbedding.Installation.PulseStageHessian.stage_second

import CriticalEmbedding.Installation.PulseMaterialHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation PulseJointHessian PulseMaterialHessian PulsePrimitive
local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- Two independent positive radii; genuine quadratic phase, nonconstant
-- amplitude and cosine acceleration. The computed material and physical
-- coordinates are related by r ((s/r)y)=s y.
example (e : V) (k : E →L[ℝ] ℝ) (c y v w : E) (s r : {t:ℝ//0<t}) :
    let T := 2*Real.pi
    let K := fun q : E×ℝ => Real.cos q.2 • e
    let a := fun z : E => 1+k z
    let φ := fun z : E => (k z)^2
    let δ := (s:ℝ)/(r:ℝ)
    let x := c+(s:ℝ) • y
    let θ := nativePhase φ c s
    let u := jointAtRadius T K a c r
    let h := fderiv ℝ φ x
    second (PulseStage.normalPosition T (fun q => K (c+(s:ℝ) • q.1,q.2))
      (fun z => a (c+(s:ℝ) • z)) θ) y v w =
      (a x*h v*h w) • K (x,θ y) + slow u (δ • y,θ y) δ h ((s:ℝ) • fderiv ℝ (fderiv ℝ φ) x) v w := by
  intro T K a φ δ x θ u h
  apply native_normal_second T (by positivity : 2*Real.pi≠0) K ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_const)
    a φ (contDiff_const.add k.contDiff) c s r y v w (k.contDiff.pow 2).contDiffAt
  · intro t
    change Real.cos (t+2*Real.pi) • e = Real.cos t • e
    rw [Real.cos_periodic t]
  · unfold periodMean
    change (∫ t in (0:ℝ)..1, Real.cos ((2*Real.pi)*t) • e) = 0
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_comp_mul_left _ (by positivity)]
    simp

#print axioms CriticalEmbedding.Installation.PulseMaterialHessian.slow
#print axioms CriticalEmbedding.Installation.PulseMaterialHessian.jointAtRadius
#print axioms CriticalEmbedding.Installation.PulseMaterialHessian.dilated_reading
#print axioms CriticalEmbedding.Installation.PulseMaterialHessian.native_normal_second

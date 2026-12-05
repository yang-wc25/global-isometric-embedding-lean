import CriticalEmbedding.Installation.PulseJointHessian
import CriticalEmbedding.Installation.PulseMetric

/-! The leading acceleration of the literal pulse position is its prescribed
periodic zero-mean input. Horizontal derivatives refer to the weighted
joint primitive; the tangent companion contributes its own Hessian. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.PulseAcceleration
open PulseJointHessian PulsePrimitive

variable {E : Type} {V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def weighted (T : ℝ) (K : E × ℝ → V) (a : E → ℝ) (z : E × ℝ) : V :=
  a z.1 • PulseStage.profile T K z

theorem weighted_contDiff (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V) (hK : ContDiff ℝ ∞ K)
    (a : E → ℝ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (weighted T K a) :=
  (ha.comp contDiff_fst).smul (PulseStage.profiles_contDiff T hT K hK a ha).1

omit [CompleteSpace V] in
private theorem scalar_second (g : ℝ → V) (t : ℝ) (hg : ContDiffAt ℝ 2 g t) :
    second g t 1 1 = deriv (deriv g) t := by
  let L := ContinuousLinearMap.apply ℝ V (1:ℝ)
  change _ = fderiv ℝ (L ∘ fderiv ℝ g) t 1
  have h := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_comp t L.differentiableAt h,L.fderiv]
  rfl

theorem vertical_acceleration (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V) (hK : ContDiff ℝ ∞ K)
    (a : E → ℝ) (ha : ContDiff ℝ ∞ a) (x : E) (t : ℝ)
    (hp : Function.Periodic (fun r => K (x,r)) T) (hm : periodMean T (fun r => K (x,r)) = 0) :
    second (weighted T K a) (x,t) (0,1) (0,1) = a x • K (x,t) := by
  let k := fun r => K (x,r)
  have hc : Continuous k := hK.continuous.comp (continuous_const.prodMk continuous_id)
  let U := twicePrimitive T k
  let b := fun r => a x • U r
  have hw := weighted_contDiff T hT K hK a ha
  have hb : ContDiff ℝ ∞ b := hw.comp (contDiff_const.prodMk contDiff_id)
  rw [vertical_second _ _ _ ((hw.of_le (by simp)).contDiffAt)]
  change second b t 1 1 = _
  rw [scalar_second _ _ ((hb.of_le (by simp)).contDiffAt)]
  have hdb : deriv b = fun r => a x • deriv U r := by
    funext r
    exact deriv_const_smul (a x) (twicePrimitive_hasDerivAt T hT k hc hp hm r).differentiableAt
  rw [hdb]
  exact ((twicePrimitive_secondDeriv T hT k hc hp hm t).const_smul (a x)).deriv

/-- Separate the pure angular purchase from all material derivatives,
including the derivative of the actual phase covector. -/
theorem normalPosition_second (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V) (hK : ContDiff ℝ ∞ K)
    (a θ : E → ℝ) (ha : ContDiff ℝ ∞ a) (x v w : E) (hθ : ContDiffAt ℝ 2 θ x)
    (hp : Function.Periodic (fun r => K (x,r)) T) (hm : periodMean T (fun r => K (x,r)) = 0) :
    second (PulseStage.normalPosition T K a θ) x v w =
      (a x * fderiv ℝ θ x v * fderiv ℝ θ x w) • K (x,θ x) +
        slowHessian (weighted T K a) θ x v w := by
  have hw := weighted_contDiff T hT K hK a ha
  have h := reading_second (weighted T K a) θ x v w ((hw.of_le (by simp)).contDiffAt) hθ
  rw [vertical_acceleration T hT K hK a ha x (θ x) hp hm,smul_smul] at h
  rw [show (fderiv ℝ θ x v * fderiv ℝ θ x w) * a x = a x * fderiv ℝ θ x v * fderiv ℝ θ x w by ring] at h
  exact h

end CriticalEmbedding.Installation.PulseAcceleration

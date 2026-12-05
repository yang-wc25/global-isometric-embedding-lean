import CriticalEmbedding.Installation.PulseAcceleration
import CriticalEmbedding.Installation.NativeCircleAcceleration

/-! Hessian of the actual old graph, normal pulse and tangential companion. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.PulseStageHessian
open PulseJointHessian PulsePrimitive PulseAcceleration TangentPrimitive ParameterizedTangent

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem second_add_smul (P Z : E → V) (μ : ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hZ : ContDiffAt ℝ 2 Z x) :
    second (P+μ • Z) x v w = second P x v w+μ • second Z x v w := by
  have hnear : fderiv ℝ (P+μ • Z) =ᶠ[𝓝 x] fderiv ℝ P + μ • fderiv ℝ Z := by
    filter_upwards [hP.eventually (by norm_num),hZ.eventually (by norm_num)] with y hp hz
    have hp0 := hp.differentiableAt (by norm_num)
    have hz0 := hz.differentiableAt (by norm_num)
    rw [fderiv_add hp0 (hz0.const_smul μ),fderiv_const_smul hz0]
    rfl
  have p' := (hP.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have z' := (hZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  unfold second
  rw [hnear.fderiv_eq,fderiv_add p' (z'.const_smul μ),fderiv_const_smul z']
  rfl

private theorem coefficient_c2 (P : E → V) (θ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 3 P x) (hθ : ContDiffAt ℝ 3 θ x) (hi : Function.Injective (fderiv ℝ P x)) :
    ContDiffAt ℝ 2 (coefficient P (fderiv ℝ θ)) x := by
  let O : Set ((E →L[ℝ] V) × StrongDual ℝ E) := {q | Function.Injective q.1}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  have hx : (fderiv ℝ P x,fderiv ℝ θ x) ∈ O := hi
  have hc := contDiffOn_dualTangentLift.contDiffAt (hO.mem_nhds hx)
  exact (hc.of_le (by simp)).comp x ((hP.fderiv_right (m:=2) (by norm_num)).prodMk
    (hθ.fderiv_right (m:=2) (by norm_num)))

/-- Both mixed derivatives of the scalar compensation and the moving old
dual lift are retained. Pure phase and mixed material derivatives of the
companion itself are evaluated on its true joint integral. -/
def companionHessian (P : E → V) (H : E × ℝ → ℝ) (θ : E → ℝ) (x v w : E) : V :=
  let C := coefficient P (fderiv ℝ θ)
  let h := reading H θ
  ((fderiv ℝ θ x v*fderiv ℝ θ x w) • second H (x,θ x) (0,1) (0,1) + slowHessian H θ x v w) • C x +
    fderiv ℝ h x w • fderiv ℝ C x v + fderiv ℝ h x v • fderiv ℝ C x w +
    h x • second C x v w

theorem tangent_second (P : E → V) (H : E × ℝ → ℝ) (θ : E → ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 3 P x) (hθ : ContDiffAt ℝ 3 θ x) (hi : Function.Injective (fderiv ℝ P x))
    (hH : ContDiffAt ℝ 2 H (x,θ x)) :
    second (position P (fderiv ℝ θ) H θ) x v w = companionHessian P H θ x v w := by
  let C := coefficient P (fderiv ℝ θ)
  let h := reading H θ
  have hc : ContDiffAt ℝ 2 C x := coefficient_c2 P θ x hP hθ hi
  have hθ' : ContDiffAt ℝ 2 θ x := hθ.of_le (by norm_num)
  have hh : ContDiffAt ℝ 2 h x := hH.comp x (contDiffAt_id.prodMk hθ')
  obtain ⟨O,hoSub,ho,hx⟩ := mem_nhds_iff.mp ((hh.eventually (by norm_num)).and (hc.eventually (by norm_num)))
  have hho : ContDiffOn ℝ 2 h O := fun y hy => (hoSub hy).1.contDiffWithinAt
  have hco : ContDiffOn ℝ 2 C O := fun y hy => (hoSub hy).2.contDiffWithinAt
  have ht := NativeCircleAcceleration.hessian_smul h C O ho hho hco x v w hx
  change second (fun y => h y • C y) x v w = second h x v w • C x + _ + _ + _ at ht
  rw [show second h x v w = _ from reading_second H θ x v w hH hθ'] at ht
  exact ht

/-- All Hessian terms of the same native map for every signed μ,
including zero phase covectors and zero defect. Only the old graph is
assumed immersive at the observation point. -/
theorem stage_second (P : E → V) (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (hK : ContDiff ℝ ∞ K) (a θ : E → ℝ) (ha : ContDiff ℝ ∞ a) (μ : ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 3 P x) (hθ : ContDiffAt ℝ 3 θ x) (hi : Function.Injective (fderiv ℝ P x))
    (hp : Function.Periodic (fun r => K (x,r)) T) (hm : periodMean T (fun r => K (x,r)) = 0) :
    second (PulseMetric.stageMap P T K a θ μ) x v w = second P x v w +
      μ • ((a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • K (x,θ x) +
        slowHessian (weighted T K a) θ x v w) +
      μ^2 • companionHessian P (PulseStage.companion T K a) θ x v w := by
  have hθ' : ContDiffAt ℝ 2 θ x := hθ.of_le (by norm_num)
  have hP' : ContDiffAt ℝ 2 P x := hP.of_le (by norm_num)
  have hg := contDiffAt_id.prodMk hθ'
  have hu : ContDiffAt ℝ 2 (PulseStage.normalPosition T K a θ) x :=
    ((weighted_contDiff T hT K hK a ha).of_le (by simp)).contDiffAt.comp x hg
  have hh : ContDiffAt ℝ 2 (PulseStage.companion T K a) (x,θ x) :=
    ((PulseStage.profiles_contDiff T hT K hK a ha).2.of_le (by simp)).contDiffAt
  have hc := coefficient_c2 P θ x hP hθ hi
  have hw : ContDiffAt ℝ 2 (PulseMetric.tangentPosition P T K a θ) x := (hh.comp x hg).smul hc
  unfold PulseMetric.stageMap
  rw [second_add_smul (P+μ • PulseStage.normalPosition T K a θ) (PulseMetric.tangentPosition P T K a θ) (μ^2) x v w (hP'.add (hu.const_smul μ)) hw,
    second_add_smul P (PulseStage.normalPosition T K a θ) μ x v w hP' hu,
    normalPosition_second T hT K hK a θ ha x v w hθ' hp hm]
  rw [PulseMetric.tangentPosition,tangent_second P _ θ x v w hP hθ hi hh]

end CriticalEmbedding.Installation.PulseStageHessian

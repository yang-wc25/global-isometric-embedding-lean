import CriticalEmbedding.Installation.PulseStage

/-! # Complete metric payment by one actual pulse stage

The same old native graph determines the normal fibres, the old Hessian
and the dual tangent lift. The same acceleration determines U, H and its
energy. The identity is valid for every real defect scale, including zero.
It retains the old normal response, both material velocity products, the
whole slow self-product, both normal/tangent products and the tangent Gram.
It is an exact identity; finite-jet estimates are separate obligations.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion
open CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.Installation.PulseMetric

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

def tangentPosition (P : E → V) (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ) : E → V :=
  ParameterizedTangent.position P (fderiv ℝ θ) (PulseStage.companion T K a) θ

def stageMap (P : E → V) (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ)
    (μ : ℝ) : E → V :=
  (P+μ • PulseStage.normalPosition T K a θ)+μ^2 • tangentPosition P T K a θ

/-- The actual normal primitive inherits normality of the acceleration at
each angle; all integrations occur in the same old normal fibre. -/
theorem normalPosition_normal (P : E → V) (T : ℝ) (K : E × ℝ → V)
    (a θ : E → ℝ) (x : E)
    (hn : ∀ᶠ y in 𝓝 x, ∀ t, K (y,t) ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) :
    ∀ᶠ y in 𝓝 x, PulseStage.normalPosition T K a θ y ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ := by
  filter_upwards [hn] with y hy
  exact Submodule.smul_mem _ (a y)
    (PulseStage.profile_mem_submodule T (fun t => K (y,t)) _ hy (θ y))

/-- H5's pulse debit is the leading term of the actual finite map, with
each remaining term displayed before any estimate or division by μ. -/
theorem complete_metric_identity (P : E → V) (T : ℝ) (hT : T ≠ 0)
    (K : E × ℝ → V) (a θ : E → ℝ) (μ : ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hinj : Function.Injective (fderiv ℝ P x))
    (hK : ContDiff ℝ ∞ K) (ha : ContDiff ℝ ∞ a) (hθ : ContDiff ℝ ∞ θ)
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hm : periodMean T (fun t => K (x,t)) = 0)
    (hn : ∀ᶠ y in 𝓝 x, ∀ t, K (y,t) ∈
      (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) :
    let Z := PulseStage.normalPosition T K a θ
    let W := tangentPosition P T K a θ
    let H := PulseStage.companion T K a
    coordinateGram (stageMap P T K a θ μ) x v w-coordinateGram P x v w =
      μ^2*(a x)^2*energy T (fun t => K (x,t))*fderiv ℝ θ x v*fderiv ℝ θ x w -
      2*μ*inner ℝ (fderiv ℝ (fderiv ℝ P) x v w) (Z x) +
      μ^2*(PulseStage.slowGram T K a θ x v w +
        ParameterizedTangent.slowStrain P (fderiv ℝ θ) H θ x v w) +
      μ^3*(inner ℝ (fderiv ℝ Z x v) (fderiv ℝ W x w) +
        inner ℝ (fderiv ℝ W x v) (fderiv ℝ Z x w)) +
      μ^4*coordinateGram W x v w := by
  intro Z W H
  obtain ⟨hu,hh⟩ := PulseStage.profiles_contDiff T hT K hK a ha
  have huc := hu.differentiable (by simp)
  have hhc := hh.differentiable (by simp)
  have hac := ha.differentiable (by simp)
  have htc := hθ.differentiable (by simp)
  have hp' := hP.differentiableAt (by norm_num)
  have hθ2 : ContDiffAt ℝ 2 θ x := hθ.contDiffAt.of_le (by simp)
  have hξ : DifferentiableAt ℝ (fderiv ℝ θ) x :=
    (hθ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hz : DifferentiableAt ℝ Z x :=
    PulseStage.normalPosition_differentiableAt T K a θ x (huc _) (hac x) (htc x)
  have hr : DifferentiableAt ℝ (ParameterizedTangent.reading H θ) x :=
    (hhc (x,θ x)).comp x (differentiableAt_id.prodMk (htc x))
  have hw : DifferentiableAt ℝ W x :=
    hr.smul (TangentPrimitive.coefficient_differentiableAt P (fderiv ℝ θ) x hP hξ hinj)
  have hzμ := hz.const_smul μ
  have hwμ := hw.const_smul (μ^2)
  have hnormal := NormalStrain.mixed_terms_hessian P Z x v w hP hz
    (normalPosition_normal P T K a θ x hn)
  have htangent := ParameterizedTangent.position_mixed_strain P (fderiv ℝ θ) H θ x v w
    hP hξ (hhc _) (htc x) hinj
  have hkc : Continuous (fun t => K (x,t)) :=
    hK.continuous.comp (continuous_const.prodMk continuous_id)
  have hvelocity := PulseStage.normalPosition_gram T hT K a θ x v w
    (huc _) (hac x) (htc x) hkc hp hm
  have hpayment := ParameterizedTangent.pulse_angularDerivative T hT K a θ x hkc hp
  have hg (f : E → V) : coordinateGram f x v w =
      inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) :=
    (gramOperator_pair f x v w).symm.trans ((fderiv ℝ f x).adjoint_inner_right _ _)
  have hfull : coordinateGram (stageMap P T K a θ μ) x v w-coordinateGram P x v w =
      μ*(inner ℝ (fderiv ℝ P x v) (fderiv ℝ Z x w) +
        inner ℝ (fderiv ℝ Z x v) (fderiv ℝ P x w)) +
      μ^2*coordinateGram Z x v w +
      μ^2*(inner ℝ (fderiv ℝ P x v) (fderiv ℝ W x w) +
        inner ℝ (fderiv ℝ W x v) (fderiv ℝ P x w)) +
      μ^3*(inner ℝ (fderiv ℝ Z x v) (fderiv ℝ W x w) +
        inner ℝ (fderiv ℝ W x v) (fderiv ℝ Z x w)) +
      μ^4*coordinateGram W x v w := by
    change coordinateGram ((P+μ • Z)+μ^2 • W) x v w-coordinateGram P x v w = _
    simp only [hg,fderiv_add (hp'.add hzμ) hwμ,fderiv_add hp' hzμ,
      fderiv_const_smul hz,fderiv_const_smul hw,add_apply,smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [hfull,hnormal,hg Z,hvelocity]
  change _ = _ at htangent
  rw [show (inner ℝ (fderiv ℝ P x v) (fderiv ℝ W x w) +
      inner ℝ (fderiv ℝ W x v) (fderiv ℝ P x w)) =
      ParameterizedTangent.angularDerivative H θ x *
        (fderiv ℝ θ x v*fderiv ℝ θ x w + fderiv ℝ θ x w*fderiv ℝ θ x v) +
      ParameterizedTangent.slowStrain P (fderiv ℝ θ) H θ x v w from htangent]
  change ParameterizedTangent.angularDerivative H θ x = _ at hpayment
  rw [hpayment]
  ring

#print axioms normalPosition_normal
#print axioms complete_metric_identity

end CriticalEmbedding.Installation.PulseMetric

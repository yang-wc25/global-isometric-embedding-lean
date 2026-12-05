import CriticalEmbedding.NewBatch09.Normal.HessianPair
import CriticalEmbedding.Installation.InitialShapeRadius

/-! The Hessian paired with a genuine normal vector can be projected in
its ambient index. An immersion supplies smooth projected Hessians on
every material window contained in the native coordinate domain. -/

noncomputable section
open Manifold Set GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n N : ℕ}

/-- Pairing the entire second form against a normal vector agrees with
pairing the raw Hessian against the same vector, at the same point. -/
theorem normalHessianPair_nativeSecondFormArray (f : E n → E N) (y : E n) (z : E N)
    (hz : z ∈ PolarGap.firstJetNormal (fderiv ℝ f y)) :
    normalHessianPair z (nativeSecondFormArray f y) =
      normalHessianPair z (fderiv ℝ (fderiv ℝ f) y) := by
  let S := PolarGap.firstJetNormal (fderiv ℝ f y)
  have hfix : S.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change inner ℝ z (S.starProjection (fderiv ℝ (fderiv ℝ f) y v w)) =
    inner ℝ z (fderiv ℝ (fderiv ℝ f) y v w)
  rw [← Submodule.inner_starProjection_left_eq_right S z _, hfix]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

/-- Pull back the smooth chart second form to an arbitrary native window
whose image under the affine coordinate map lies in the true chart target. -/
theorem contDiffOn_nativeSecondFormArray_of_immersion (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (O : Set (E n))
    (hO : MapsTo (fun y => c + (s : ℝ) • y) O e.target) :
    ContDiffOn ℝ ∞ (nativeSecondFormArray (nativePosition (F ∘ (e.symm : E n → M)) c s)) O := by
  let a := fun y : E n => c + (s : ℝ) • y
  have ha : ContDiff ℝ ∞ a := by dsimp [a]; fun_prop
  have hQ := (contDiffOn_chartSecondFormArray F hF hi e he).comp ha.contDiffOn hO
  exact (hQ.const_smul (s : ℝ)).congr fun y hy =>
    nativeSecondFormArray_eq_scaled F hF e he c s y (hO hy)

end CriticalEmbedding.NewBatch09

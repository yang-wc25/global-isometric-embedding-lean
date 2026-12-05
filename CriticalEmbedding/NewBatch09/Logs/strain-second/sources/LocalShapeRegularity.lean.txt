import CriticalEmbedding.Installation.InitialShapeRadius
import GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection

/-! Finite-order regularity of the complete second form for an immersion
on an open coordinate domain. The projection uses the actual derivative
of the same map at each point. -/

noncomputable section
open Set GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n N : ℕ}

/-- A locally injective first derivative gives a regular normal projection.
Applying it to the actual Hessian costs two derivatives of the map. -/
theorem contDiffOn_nativeSecondFormArray_of_injective_fderiv
    (f : E n → E N) {O : Set (E n)} (hO : IsOpen O) (k : ℕ)
    (hf : ContDiffOn ℝ (k + 2 : ℕ) f O)
    (hi : ∀ x ∈ O, Function.Injective (fderiv ℝ f x)) :
    ContDiffOn ℝ k (nativeSecondFormArray f) O := by
  have hD : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ f) O :=
    hf.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hDk : ContDiffOn ℝ k (fderiv ℝ f) O :=
    hD.of_le (by exact_mod_cast (Nat.le_succ k))
  have hH : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) O :=
    hD.fderiv_of_isOpen hO (by simp)
  have hP : ContDiffOn ℝ k
      (fun x => (PolarGap.firstJetNormal (fderiv ℝ f x)).starProjection) O :=
    smooth_normed_frame_normal_projection (fderiv ℝ f) hDk hi
  let L := ContinuousLinearMap.compL ℝ (E n) (E N) (E N)
  have hL : ContDiff ℝ k L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k)
    (E := E N →L[ℝ] E N) (F := (E n →L[ℝ] E N) →L[ℝ] E n →L[ℝ] E N) L
  exact (ContDiff.fun_comp_contDiffOn (g := L) hL hP).clm_comp hH

end CriticalEmbedding.NewBatch09

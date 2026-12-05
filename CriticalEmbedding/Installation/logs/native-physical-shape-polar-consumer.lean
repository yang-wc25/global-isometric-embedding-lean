import CriticalEmbedding.Installation.NativePhysicalShapePolar
noncomputable section
open scoped ContDiff
open GlobalEmbedding.NormalPolar CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativePhysicalShapePolar CriticalEmbedding.Installation.NativeShapeJetIdentity
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.PolarGap
local notation "D" => EuclideanSpace ℝ (Fin 2)
local notation "V" => EuclideanSpace ℝ (Fin 4)

-- Nonzero normal radial purchase on independent nonannihilated slots.
example (A : D →ₗᵢ[ℝ] V) (k : D →L[ℝ] ℝ) (v w : D) (hv : k v=1) (hw : k w=1)
    (e p : V) (he : e≠0) (en : e ∈ firstJetNormal A.toContinuousLinearMap) (pn : p ∈ firstJetNormal A.toContinuousLinearMap) :
    let B := radialPurchase (fun _=>1) (k:D→ℝ) (fun _=>e) (fun _=>p) 0 v w
    B≠0 ∧ B∈firstJetNormal A.toContinuousLinearMap := by
  intro B
  refine ⟨?_,purchase_mem (fun _=>1) (k:D→ℝ) (fun _=>e) (fun _=>p) 0 v w _ en pn⟩
  simpa [B,radialPurchase,primitiveCircle,k.fderiv,hv,hw] using he

#print axioms CriticalEmbedding.Installation.NativePhysicalShapePolar.purchase_mem
#print axioms CriticalEmbedding.Installation.NativePhysicalShapePolar.shapeError_polar_apply

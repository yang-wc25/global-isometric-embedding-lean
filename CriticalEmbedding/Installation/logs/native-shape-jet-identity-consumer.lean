import CriticalEmbedding.Installation.NativeShapeJetIdentity
noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeShapeJetIdentity
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- The purchased angular Hessian is a nonzero normal vector at the
-- center, for independent source slots on which the material covector is one.
example (k : D →L[ℝ] ℝ) (e p : V) (v w : D) (hv : k v=1) (hw : k w=1) (he : e≠0) :
    radialPurchase (fun _=>1) (k : D→ℝ) (fun _=>e) (fun _=>p) 0 v w = e ∧
      radialPurchase (fun _=>1) (k : D→ℝ) (fun _=>e) (fun _=>p) 0 v w ≠ 0 := by
  have h : radialPurchase (fun _=>1) (k : D→ℝ) (fun _=>e) (fun _=>p) 0 v w = e := by
    simp [radialPurchase,primitiveCircle,k.fderiv,hv,hw]
  exact ⟨h,h.trans_ne he⟩

#print axioms CriticalEmbedding.Installation.NativeShapeJetIdentity.radialPurchase
#print axioms CriticalEmbedding.Installation.NativeShapeJetIdentity.unit_hessian
#print axioms CriticalEmbedding.Installation.NativeShapeJetIdentity.oldRowError
#print axioms CriticalEmbedding.Installation.NativeShapeJetIdentity.shapeError
#print axioms CriticalEmbedding.Installation.NativeShapeJetIdentity.shapeError_eq

import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField

/-! Finite-grade position bounds for the displacement in the strengthened frame. -/

noncomputable section
open Set
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation.NativeAccelerationJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

/-- The frame, strength and generated coefficient tables bound their actual normal
displacement on the same observation set and at the same derivative scale. -/
theorem inImageNormalDisplacement_frame_jetBudget (μ : ℝ) (F : E n → E p)
    (frame : E n → E q →L[ℝ] E p) (strength : E n → E q →L[ℝ] E q)
    (W : E n → Form) {O S : Set (E n)} (hO : IsOpen O) (hSO : S ⊆ O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (KE KA KC : ℝ)
    (hframe : JetBudget J δ O S frame KE) (hstrength : JetBudget J δ O S strength KA)
    (hcoeff : JetBudget J δ O S (inImageNormalCoefficient μ F
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W) KC) :
    JetBudget J δ O S (inImageNormalDisplacement μ F
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W)
      (2^J * (2^J * KE * KA) * KC) := by
  let U := fun (i : Fin q) (x : E n) => frame x (strength x (EuclideanSpace.single i 1))
  let c := inImageNormalCoefficient μ F U W
  have hN : inImageNormalDisplacement μ F U W = fun x => frame x (strength x (c x)) := by
    funext x
    change (∑ i : Fin q, (c x) i • frame x (strength x (EuclideanSpace.single i 1))) = _
    have h := congrArg ((frame x).comp (strength x))
      ((EuclideanSpace.basisFun (Fin q) ℝ).sum_repr (c x))
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.comp_apply] using h
  have hcomposed : JetBudget J δ O S (fun x => (frame x).comp (strength x)) (2^J * KE * KA) :=
    JetBudget.bilinear hO hSO (ContinuousLinearMap.compL ℝ (E q) (E q) (E p))
      (ContinuousLinearMap.norm_compL_le ℝ (E q) (E q) (E p)) hframe hstrength
  change JetBudget J δ O S (inImageNormalDisplacement μ F U W) _
  rw [hN]
  exact JetBudget.bilinear (f := fun x => (frame x).comp (strength x)) (g := c)
    hO hSO (ContinuousLinearMap.id ℝ (E q →L[ℝ] E p)) ContinuousLinearMap.norm_id_le hcomposed hcoeff

end CriticalEmbedding.NewBatch09

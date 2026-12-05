import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual coordinates of the divided second form against strengthened
frame columns. The formula records the adjoint of each factor. -/

noncomputable section
open GlobalEmbedding.Paper

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n N q : ℕ}

/-- Evaluating the strengthened column gives the corresponding coordinate
of the second form after applying the frame and strength adjoints. -/
theorem normalizedNormalShapeRow_frame_apply (μ : ℝ) (F : E n → E N)
    (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
    (i : Fin q) (x v w : E n) :
    normalizedNormalShapeRow μ F
        (fun y => frame y (strength y (EuclideanSpace.single i 1))) x v w =
      ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray F x v w))) i / μ := by
  change μ⁻¹ * inner ℝ (frame x (strength x (EuclideanSpace.single i 1)))
    (nativeSecondFormArray F x v w) = _
  rw [← (frame x).adjoint_inner_right (strength x (EuclideanSpace.single i 1)) _,
    ← (strength x).adjoint_inner_right (EuclideanSpace.single i 1) _]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, div_eq_mul_inv, mul_comm]

/-- For a self-adjoint strength the row is the coordinate of the actual
strength applied to the frame-adjoint second form and divided by μ. -/
theorem normalizedNormalShapeRow_selfAdjoint_frame_apply (μ : ℝ) (F : E n → E N)
    (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
    (i : Fin q) (x v w : E n) (hself : (strength x).adjoint = strength x) :
    normalizedNormalShapeRow μ F
        (fun y => frame y (strength y (EuclideanSpace.single i 1))) x v w =
      (strength x ((frame x).adjoint (nativeSecondFormArray F x v w))) i / μ := by
  rw [normalizedNormalShapeRow_frame_apply μ F frame strength i x v w, hself]

end CriticalEmbedding.NewBatch09

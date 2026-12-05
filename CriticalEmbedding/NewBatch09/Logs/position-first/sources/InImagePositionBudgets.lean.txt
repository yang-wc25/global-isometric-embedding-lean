import CriticalEmbedding.NewBatch09.Normal.FramePositionBudget
import CriticalEmbedding.NewBatch09.Normal.InImageCoefficientBudgets

/-! The actual row and forcing inputs produce the position budget of the
same normal field in the actual strengthened frame. -/

noncomputable section
open Set
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- Generate the actual half-coefficient table once, then compose and
evaluate the actual frame and strength to price the same displacement. -/
theorem inImage_frame_position_jetBudget (μ : ℝ) (F : E n → E p)
    (frame : E n → E q →L[ℝ] E p) (strength : E n → E q →L[ℝ] E q)
    (W : E n → Form) {O : Set (E n)} (hO : IsOpen O) (J : ℕ)
    (δ : {r : ℝ // 0 < r}) (B a T KE KA : ℝ) (R : Fin q → ℝ) (ha : 0 < a)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hclass : ∀ x ∈ O, normalRowEntryMap μ F
      (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x ∈
        FirstJetClass.firstJets B a)
    (hR : ∀ i, WeightedJetBound J δ O
      (normalizedNormalShapeRow μ F
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound J δ O W T)
    (hframe : JetBudget J δ O O frame KE)
    (hstrength : JetBudget J δ O O strength KA) :
    JetBudget J δ O O
      (inImageNormalDisplacement μ F
        (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W)
      (2^J * (2^J * KE * KA) *
        halfCoefficientJetBudget J a (‖bilinearEntries n‖ * ∑ i, R i)
          (‖bilinearEntries n‖ * T)) := by
  have hc := inImageNormalCoefficient_weightedJetBound μ F
    (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    hO J δ B a T R ha hrow hW hclass hR hT
  exact inImageNormalDisplacement_frame_jetBudget μ F frame strength W hO
    (Set.Subset.refl _) J δ KE KA _ hframe hstrength
    ⟨hc.1.of_le (by simp), hc.2⟩

end CriticalEmbedding.NewBatch09

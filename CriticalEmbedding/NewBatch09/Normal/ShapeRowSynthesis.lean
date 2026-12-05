import CriticalEmbedding.NewBatch09.Normal.BilinearEntries
import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows

/-! The actual finite synthesis of normalized normal shape rows, followed
by the faithful reading of all ordered Euclidean basis slots. -/

noncomputable section
open Set
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ
local notation "Entries" => EuclideanSpace ℝ (Fin n × Fin n)

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance synthesisNorm : NormedAddCommGroup (E q →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance synthesisSpace : NormedSpace ℝ (E q →L[ℝ] Form) := inferInstance

private def coefficientCoordinate (i : Fin q) : E q →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap

/-- Synthesize the complete normalized tensor from the actual normal rows. -/
def normalRowSynthesis (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p)
    (x : E n) : E q →L[ℝ] Form :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (E q) Form (coefficientCoordinate i)
    (normalizedNormalShapeRow μ F (U i) x)

/-- Each coefficient multiplies the same actual full two-slot row. -/
theorem normalRowSynthesis_apply (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (x : E n) (e : E q) :
    normalRowSynthesis μ F U x e =
      ∑ i, e i • normalizedNormalShapeRow μ F (U i) x := by
  simp only [normalRowSynthesis, _root_.sum_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  rfl

/-- The actual row operator in the faithful ordered-slot Euclidean reading. -/
def normalRowEntryMap (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p)
    (x : E n) : E q →L[ℝ] Entries :=
  (bilinearEntries n).comp (normalRowSynthesis μ F U x)

/-- The finite synthesis is performed before taking its complete entries. -/
theorem normalRowEntryMap_apply (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (x : E n) (e : E q) :
    normalRowEntryMap μ F U x e =
      bilinearEntries n (∑ i, e i • normalizedNormalShapeRow μ F (U i) x) := by
  rw [normalRowEntryMap, ContinuousLinearMap.comp_apply, normalRowSynthesis_apply]

/-- The regularity of the actual rows produces regularity of the whole
coefficient operator, in every finite or infinite differentiability order. -/
theorem contDiffOn_normalRowEntryMap (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) {O : Set (E n)} {k : ℕ∞ω}
    (hrow : ∀ i, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O) :
    ContDiffOn ℝ k (normalRowEntryMap μ F U) O := by
  have hsum : ContDiffOn ℝ k (normalRowSynthesis μ F U) O := by
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (E q) Form (coefficientCoordinate i)).contDiff.comp_contDiffOn
      (hrow i)
  exact (ContinuousLinearMap.compL ℝ (E q) Form Entries (bilinearEntries n)).contDiff.comp_contDiffOn hsum

end CriticalEmbedding.NewBatch09

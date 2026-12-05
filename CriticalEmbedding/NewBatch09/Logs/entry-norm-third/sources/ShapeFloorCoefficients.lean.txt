import CriticalEmbedding.NewBatch09.Normal.BilinearEntryLower
import CriticalEmbedding.NewBatch09.Normal.InImageCoefficientBudgets

/-! Actual row jet tables pay for the upper bound. The original synthesis
floor then supplies the numerical class used by the existing coefficient
estimate, without assuming that class or a coefficient table separately. -/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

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

/-- The genuine common floor of the original full-tensor synthesis, together
with the actual row and forcing tables, produces the same half coefficient's
smoothness and finite-order price. The displayed dimension factor is exact. -/
theorem inImageNormalCoefficient_weightedJetBound_of_shape_floor
    (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p) (W : E n → Form)
    {O : Set (E n)} (hO : IsOpen O) (J : ℕ) (δ : {r : ℝ // 0 < r})
    (a T : ℝ) (R : Fin q → ℝ) (ha : 0 < a)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hfloor : ∀ x ∈ O, ∀ e : E q, a * ‖e‖ ≤ ‖normalRowSynthesis μ F U x e‖)
    (hR : ∀ i, WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i))
    (hT : WeightedJetBound J δ O W T) :
    ContDiffOn ℝ ∞ (inImageNormalCoefficient μ F U W) O ∧
      WeightedJetBound J δ O (inImageNormalCoefficient μ F U W)
        (halfCoefficientJetBudget J a (Real.sqrt (n : ℝ) * ∑ i, R i)
          (Real.sqrt (n : ℝ) * T)) := by
  have hrowJ (i : Fin q) : ContDiffOn ℝ J (normalizedNormalShapeRow μ F (U i)) O :=
    (hrow i).of_le (by simp)
  have hAjet := normalRowEntryMap_weightedJetBound μ F U hO J δ R hrowJ hR
  let B := ‖bilinearEntries n‖ * ∑ i, R i
  have hclass : ∀ x ∈ O, normalRowEntryMap μ F U x ∈ FirstJetClass.firstJets B a := by
    intro x hx
    constructor
    · have h := hAjet.2 0 (Nat.zero_le J) x hx
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
    · intro e
      exact (hfloor x hx e).trans
        (norm_le_bilinearEntries n (normalRowSynthesis μ F U x e))
  have hc := inImageNormalCoefficient_weightedJetBound μ F U W hO J δ B a T R ha
    hrow hW hclass hR hT
  simpa only [norm_bilinearEntries] using hc

end CriticalEmbedding.NewBatch09

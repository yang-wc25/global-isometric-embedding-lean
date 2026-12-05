import CriticalEmbedding.NewBatch09.Normal.ShapeRowJetBudgets
import CriticalEmbedding.NewBatch09.Normal.HalfCoefficientJets
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain

/-! The real full-tensor input tables produce the budget of the same
coefficient field used by the actual finite normal strain. -/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation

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

/-- The actual row and forcing tables, together with the actual numerical
lower reserve, produce a price for the displayed half-Gram coefficient. -/
theorem inImageNormalCoefficient_weightedJetBound (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (B a T : ℝ) (R : Fin q → ℝ) (ha : 0 < a)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hclass : ∀ x ∈ O, normalRowEntryMap μ F U x ∈ FirstJetClass.firstJets B a)
    (hR : ∀ i, WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i))
    (hT : WeightedJetBound J δ O W T) :
    ContDiffOn ℝ ∞ (inImageNormalCoefficient μ F U W) O ∧
      WeightedJetBound J δ O (inImageNormalCoefficient μ F U W)
        (halfCoefficientJetBudget J a (‖bilinearEntries n‖ * ∑ i, R i) (‖bilinearEntries n‖ * T)) := by
  have hA : ContDiffOn ℝ ∞ (normalRowEntryMap μ F U) O :=
    contDiffOn_normalRowEntryMap μ F U hrow
  have hw : ContDiffOn ℝ ∞ (fun x => bilinearEntries n (W x)) O :=
    (bilinearEntries n).contDiff.comp_contDiffOn hW
  have hrowJ (i : Fin q) : ContDiffOn ℝ J (normalizedNormalShapeRow μ F (U i)) O :=
    (hrow i).of_le (by simp)
  have hWJ : ContDiffOn ℝ J W O := hW.of_le (by simp)
  have hAjet := normalRowEntryMap_weightedJetBound μ F U hO J δ R hrowJ hR
  have hwjet := bilinearEntries_weightedJetBound n J δ hO W T hWJ hT
  exact halfFrameCoefficient_weightedJetBound (normalRowEntryMap μ F U)
    (fun x => bilinearEntries n (W x)) hO hA hw J δ B a
    (‖bilinearEntries n‖ * ∑ i, R i) (‖bilinearEntries n‖ * T) ha hclass hAjet hwjet

/-- The produced coefficient budget and the exact negative forcing strain
refer to the same coefficient field and the same actual finite displacement. -/
theorem inImage_normal_strain_with_coefficient_budget (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (B a T : ℝ) (R : Fin q → ℝ) (ha : 0 < a)
    (hF : ContDiffOn ℝ 2 F O) (hU : ∀ i, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hclass : ∀ x ∈ O, normalRowEntryMap μ F U x ∈ FirstJetClass.firstJets B a)
    (hR : ∀ i, WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i))
    (hT : WeightedJetBound J δ O W T)
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    WeightedJetBound J δ O (inImageNormalCoefficient μ F U W)
        (halfCoefficientJetBudget J a (‖bilinearEntries n‖ * ∑ i, R i) (‖bilinearEntries n‖ * T)) ∧
      EqOn (fun x => μ⁻¹ • normalMixedTensor F
        (fun y => ∑ i, (inImageNormalCoefficient μ F U W y) i • U i y) x)
        (fun x => -W x) O := by
  refine ⟨(inImageNormalCoefficient_weightedJetBound μ F U W hO J δ B a T R ha
    hrow hW hclass hR hT).2, ?_⟩
  apply inImage_normal_strain_eqOn μ F U W hO hF hU hn
    (fun i => (hrow i).of_le (by simp)) (hW.of_le (by simp))
  · intro x hx
    exact UniformPolar.injective_of_lower (normalRowEntryMap μ F U x) a ha (hclass x hx).2
  · exact himage

end CriticalEmbedding.NewBatch09

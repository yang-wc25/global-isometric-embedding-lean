import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import CriticalEmbedding.NewBatch09.Normal.InImageCoefficients
import CriticalEmbedding.NewBatch09.Normal.FrameNormalStrain

/-! Produce the coefficient field from an actual image forcing, and use
that same field in the complete finite normal displacement and strain. -/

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

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The actual half-Gram coefficient of the actual normalized shape rows. -/
def inImageNormalCoefficient (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p)
    (W : E n → Form) (x : E n) : E q :=
  halfFrameCoefficient (normalRowEntryMap μ F U x) (bilinearEntries n (W x))

/-- The displayed coefficient field inherits regularity from the actual
rows and forcing, on their true injectivity locus. -/
theorem contDiffOn_inImageNormalCoefficient (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} {k : ℕ∞ω}
    (hrow : ∀ i, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ k W O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x)) :
    ContDiffOn ℝ k (inImageNormalCoefficient μ F U W) O :=
  contDiffOn_halfFrameCoefficient (normalRowEntryMap μ F U)
    (fun x => bilinearEntries n (W x)) (contDiffOn_normalRowEntryMap μ F U hrow)
    ((bilinearEntries n).contDiff.comp_contDiffOn hW) hinj

/-- Faithful full entries recover the original bilinear tensor, not merely
some selected directional readings. -/
theorem twice_normalRowSynthesis_inImageNormalCoefficient (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) (x : E n)
    (hinj : Function.Injective (normalRowEntryMap μ F U x))
    (himage : bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    (2 : ℝ) • normalRowSynthesis μ F U x (inImageNormalCoefficient μ F U W x) = W x := by
  apply bilinearEntries_injective n
  rw [map_smul]
  exact twice_map_halfFrameCoefficient (normalRowEntryMap μ F U x)
    (bilinearEntries n (W x)) hinj himage

/-- An actual image forcing generates a differentiable finite normal
displacement whose complete normalized linear strain is minus that forcing. -/
theorem inImage_normal_strain_eqOn (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ 2 F O) (hU : ∀ i, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (hrow : ∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ 1 W O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    EqOn (fun x => μ⁻¹ • normalMixedTensor F
      (fun y => ∑ i, (inImageNormalCoefficient μ F U W y) i • U i y) x)
      (fun x => -W x) O := by
  let c : Fin q → E n → ℝ := fun i x => inImageNormalCoefficient μ F U W x i
  have hcoeff : ContDiffOn ℝ 1 (inImageNormalCoefficient μ F U W) O :=
    contDiffOn_inImageNormalCoefficient μ F U W hrow hW hinj
  have hc (i : Fin q) : DifferentiableOn ℝ (c i) O :=
    (((ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap).contDiff.comp_contDiffOn hcoeff).differentiableOn
      (by norm_num)
  have heq := finite_normal_strain_eqOn Finset.univ μ F c U hO hF
    (fun i _ => hc i) (fun i _ => hU i) (fun i _ => hn i)
  intro x hx
  calc
    μ⁻¹ • normalMixedTensor F
        (fun y => ∑ i, (inImageNormalCoefficient μ F U W y) i • U i y) x =
        (-2 : ℝ) • ∑ i, (inImageNormalCoefficient μ F U W x) i • normalizedNormalShapeRow μ F (U i) x :=
      heq hx
    _ = -((2 : ℝ) • normalRowSynthesis μ F U x (inImageNormalCoefficient μ F U W x)) := by
      rw [normalRowSynthesis_apply, neg_smul]
    _ = -W x := congrArg Neg.neg
      (twice_normalRowSynthesis_inImageNormalCoefficient μ F U W x (hinj x hx) (himage x hx))

end CriticalEmbedding.NewBatch09

import CriticalEmbedding.NewBatch09.Normal.SupportedNormalStrain
import CriticalEmbedding.NewBatch09.SymmetricGramSeries

/-! The actual supported image forcing is symmetric, by the already
verified canonical normal-strain identity. No scalar scale is cancelled. -/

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

theorem inImage_forcing_isSymmetric_of_tsupport (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (hbuf : tsupport W ⊆ O)
    (hF : ContDiffOn ℝ 2 F O) (hU : ∀ i, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (hrow : ∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ 1 W O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    ∀ x, (W x).toLinearMap₁₂.IsSymm
 := by
  intro x
  refine ⟨?_⟩
  intro v w
  have hid := congrFun (inImage_normal_strain_eq_of_tsupport μ F U W hO hbuf
    hF hU hn hrow hW hinj himage) x
  have hvw := congrArg (fun A : Form => A v w) hid
  have hwv := congrArg (fun A : Form => A w v) hid
  have hs := symmetricGram_swap_slots (fderiv ℝ F x)
    (fderiv ℝ (inImageNormalDisplacement μ F U W) x) v w
  change (1 / 2 : ℝ) * normalMixedTensor F (inImageNormalDisplacement μ F U W) x v w =
    (1 / 2 : ℝ) * normalMixedTensor F (inImageNormalDisplacement μ F U W) x w v at hs
  have hm : normalMixedTensor F (inImageNormalDisplacement μ F U W) x v w =
      normalMixedTensor F (inImageNormalDisplacement μ F U W) x w v := by
    linarith only [hs]
  change μ⁻¹ * normalMixedTensor F (inImageNormalDisplacement μ F U W) x v w =
    -(W x v w) at hvw
  change μ⁻¹ * normalMixedTensor F (inImageNormalDisplacement μ F U W) x w v =
    -(W x w v) at hwv
  change W x v w = W x w v
  rw [hm] at hvw
  linarith only [hvw, hwv]

end CriticalEmbedding.NewBatch09

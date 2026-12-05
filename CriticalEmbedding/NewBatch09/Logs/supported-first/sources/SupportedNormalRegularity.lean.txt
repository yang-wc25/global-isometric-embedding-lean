import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField

/-! Regularity of the same finite normal displacement used in the strain.
Only the actual rows, forcing, and columns on the material window enter. -/

noncomputable section
open Set Manifold
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The actual row coefficient is smooth to order k on its injectivity
window. Its coordinates multiply the given columns there. -/
theorem contDiffOn_inImageNormalDisplacement (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} {k : ℕ∞ω}
    (hrow : ∀ i, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ k W O) (hU : ∀ i, ContDiffOn ℝ k (U i) O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x)) :
    ContDiffOn ℝ k (inImageNormalDisplacement μ F U W) O := by
  have hc := contDiffOn_inImageNormalCoefficient μ F U W hrow hW hinj
  unfold inImageNormalDisplacement
  apply ContDiffOn.sum
  intro i _
  have hi : ContDiffOn ℝ k (fun x => (inImageNormalCoefficient μ F U W x) i) O :=
    ((ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap).contDiff.comp_contDiffOn hc
  exact hi.smul (hU i)

/-- When the closed support of the forcing lies in the open window, every
point of the displacement's closed support already has a regular germ. -/
theorem contDiff_inImageNormalDisplacement_of_tsupport (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} {k : ℕ∞ω}
    (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (hrow : ∀ i, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ k W O) (hU : ∀ i, ContDiffOn ℝ k (U i) O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x)) :
    ContDiff ℝ k (inImageNormalDisplacement μ F U W) := by
  have hlocal := contDiffOn_inImageNormalDisplacement μ F U W hrow hW hU hinj
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro x hx
  have hmem := hbuf (tsupport_inImageNormalDisplacement_subset μ F U W hx)
  exact (hlocal.contDiffAt (hO.mem_nhds hmem)).contMDiffAt

end CriticalEmbedding.NewBatch09

import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField

/-! Global normality and the complete normalized strain of the same
canonical displacement when the forcing has a true closed-support buffer. -/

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

/-- The same generated displacement is normal everywhere. Outside the
supporting window it is the zero vector, without any exterior rank premise. -/
theorem inImageNormalDisplacement_mem_normal (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)}
    (hbuf : tsupport W ⊆ O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (x : E n) : inImageNormalDisplacement μ F U W x ∈
      (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ := by
  classical
  by_cases hx : x ∈ O
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hn i x hx)
  · have hW : W x = 0 := by
      by_contra h
      exact hx (hbuf (subset_closure h))
    rw [inImageNormalDisplacement_eq_zero_of_forcing_eq_zero μ F U W x hW]
    exact Submodule.zero_mem _

/-- The local image-forcing identity is the full global function identity
for the same canonical field. Its exterior derivative is zero by support. -/
theorem inImage_normal_strain_eq_of_tsupport (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (hbuf : tsupport W ⊆ O)
    (hF : ContDiffOn ℝ 2 F O) (hU : ∀ i, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (hrow : ∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ 1 W O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    (fun x => μ⁻¹ • normalMixedTensor F (inImageNormalDisplacement μ F U W) x) =
      (fun x => -W x) := by
  classical
  funext x
  by_cases hx : x ∈ O
  · exact inImage_normal_strain_eqOn μ F U W hO hF hU hn hrow hW hinj himage hx
  · have hWx : W x = 0 := by
      by_contra h
      exact hx (hbuf (subset_closure h))
    have hxN : x ∉ tsupport (inImageNormalDisplacement μ F U W) :=
      fun h => hx (hbuf (tsupport_inImageNormalDisplacement_subset μ F U W h))
    have hDN := fderiv_of_notMem_tsupport ℝ hxN
    simp [normalMixedTensor, hDN, hWx]

end CriticalEmbedding.NewBatch09

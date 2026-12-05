import CriticalEmbedding.NewBatch09.Normal.SupportedNormalRegularity
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalStrain
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalJets

/-! Independent checks of the support and the global Euclidean jets of
the same canonical finite normal displacement. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance checkDualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance checkDualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance checkFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance checkFormSpace : NormedSpace ℝ Form := inferInstance

/-- Zero forcing gives the zero global function, for arbitrary columns
and comparison map, including points of deficient rank. -/
theorem supportedNormal_zero_forcing (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p) :
    inImageNormalDisplacement μ F U (fun _ => (0 : Form)) = fun _ => 0 := by
  funext x
  exact inImageNormalDisplacement_eq_zero_of_forcing_eq_zero μ F U _ x rfl

/-- A forcing with closed support in the empty window has a canonical
displacement with zero global budget at every grade and positive width. -/
theorem supportedNormal_empty_window_zero_budget (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form)
    (hbuf : tsupport W ⊆ (∅ : Set (E n))) (J : ℕ) (δ : {r : ℝ // 0 < r}) :
    Installation.WeightedJetBound J δ Set.univ (inImageNormalDisplacement μ F U W) 0 := by
  apply inImageNormalDisplacement_weightedJetBound_univ μ F U W hbuf J δ 0
  refine ⟨le_rfl, ?_⟩
  intro k hk x hx
  exact False.elim hx

#check @inImageNormalDisplacement
#check @inImageNormalCoefficient_eq_zero_of_forcing_eq_zero
#check @inImageNormalDisplacement_eq_zero_of_forcing_eq_zero
#check @tsupport_inImageNormalDisplacement_subset
#check @hasCompactSupport_inImageNormalDisplacement
#check @contDiffOn_inImageNormalDisplacement
#check @contDiff_inImageNormalDisplacement_of_tsupport
#check @inImageNormalDisplacement_mem_normal
#check @inImage_normal_strain_eq_of_tsupport
#check @inImageNormalDisplacement_weightedJetBound_univ

#print axioms _root_.contMDiff_of_tsupport
#print axioms _root_.fderiv_of_notMem_tsupport
#print axioms _root_.support_iteratedFDeriv_subset
#print axioms CriticalEmbedding.Installation.WeightedJetBound
#print axioms inImageNormalDisplacement
#print axioms inImageNormalCoefficient_eq_zero_of_forcing_eq_zero
#print axioms inImageNormalDisplacement_eq_zero_of_forcing_eq_zero
#print axioms tsupport_inImageNormalDisplacement_subset
#print axioms hasCompactSupport_inImageNormalDisplacement
#print axioms contDiffOn_inImageNormalDisplacement
#print axioms contDiff_inImageNormalDisplacement_of_tsupport
#print axioms inImageNormalDisplacement_mem_normal
#print axioms inImage_normal_strain_eq_of_tsupport
#print axioms inImageNormalDisplacement_weightedJetBound_univ
#print axioms supportedNormal_zero_forcing
#print axioms supportedNormal_empty_window_zero_budget

end CriticalEmbedding.NewBatch09

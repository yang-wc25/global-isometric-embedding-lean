import CriticalEmbedding.NewBatch09.Normal.FrameMetricChangeBudget

/-! Independent checks of the true history budget on the forcing support. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000

namespace CriticalEmbedding.NewBatch09

open Installation Installation.NativeAccelerationJets

/-- Empty support permits a zero global cross price for arbitrary smooth
history velocity, without any numerical bound on that velocity anywhere. -/
example {n p : ℕ} (Werr N : E n → E p) (hS : tsupport N ⊆ (∅ : Set (E n)))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (hHist : ContDiff ℝ J (fderiv ℝ Werr))
    (hN : ContDiff ℝ J (fderiv ℝ N)) :
    JetBudget J δ Set.univ Set.univ (normalMixedTensor Werr N) 0 := by
  have hz (A : E n → E n →L[ℝ] E p) : WeightedJetBound J δ (∅ : Set (E n)) A 0 :=
    ⟨le_rfl, fun _ _ _ hx => False.elim hx⟩
  simpa only [mul_zero] using normalMixedTensor_jetBudget_of_support Werr N hS J δ hHist
    (hz (fderiv ℝ Werr)) ⟨hN.contDiffOn, hz (fderiv ℝ N)⟩

/-- The two actual collinear velocities in the supported parabolic example
have mixed value `2L`, with no bound independent of the history amplitude. -/
example (L : ℝ) :
    let A := ContinuousLinearMap.id ℝ ℝ
    orderedGram (L • A) A 1 1 + orderedGram A (L • A) 1 1 = 2 * L := by
  change inner ℝ (L * 1) 1 + inner ℝ 1 (L * 1) = 2 * L
  simp only [Real.inner_apply]
  ring

#check @normalMixedTensor_jetBudget_of_support
#check @inImage_originalResidual_change_jetBudget
#check @inImage_frame_originalResidual_change_jetBudget

#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear
#print axioms _root_.tsupport_fderiv_subset
#print axioms _root_.support_iteratedFDeriv_subset
#print axioms normalMixedTensor_jetBudget_of_support
#print axioms inImage_originalResidual_change_jetBudget
#print axioms inImage_frame_originalResidual_change_jetBudget

end CriticalEmbedding.NewBatch09

import CriticalEmbedding.NewBatch09.Normal.OriginalMetricUpdate
import CriticalEmbedding.NewBatch09.Normal.VelocitySelfGramBudget

/-! A position bound on the generated normal gives a bound on the complete
compensated change of the original divided residual, including the history term. -/

noncomputable section
open Set Manifold Bundle CriticalEmbedding.Convergence
open CriticalEmbedding.Installation.NativeAccelerationJets
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n q : ℕ}
local notation "D" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- Price the actual divided residual change after restoring its historical
cross term and subtracting the prescribed image forcing. The same field N
enters the physical map update, its historical pairing and its position table. -/
theorem inImage_originalResidual_update_jetBudget
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (U : Fin q → D → V) (W : D → Form) {O : Set D}
    (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) O) (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ Fbar (U i)) O)
    (hn : ∀ i, ∀ x ∈ O,
      U i x ∈ (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ Fbar U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ Fbar U x).range)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {P : ℝ}
    (hP : JetBudget (J+1) δ univ univ (inImageNormalDisplacement μ Fbar U W) P) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ univ univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x + normalMixedTensor Werr N x)
      (2^J * (P / (δ : ℝ))^2) := by
  let N := inImageNormalDisplacement μ Fbar U W
  have hG : JetBudget J δ univ univ
      (fun x => orderedGram (fderiv ℝ N x) (fderiv ℝ N x))
      (2^J * (P / (δ : ℝ))^2) :=
    (velocity_selfGram_jetBudget N isOpen_univ (Subset.refl _) J δ hP).2
  have hneg := JetBudget.const_smul isOpen_univ (Subset.refl _) (-1 : ℝ) hG
  have heq := inImage_originalResidual_update_eq g μ hμ F Fbar Werr hF hFbar hWerr hdiff
    U W hO hbuf hU hW hrow hn hinj himage
  dsimp only at heq ⊢
  rw [heq]
  simp only [abs_neg, abs_one, one_mul, neg_one_smul, Pi.neg_def, N] at hneg
  with_unfolding_all exact hneg

end CriticalEmbedding.NewBatch09

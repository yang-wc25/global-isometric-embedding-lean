import CriticalEmbedding.NewBatch09.Normal.OriginalMetricUpdateBudget
import CriticalEmbedding.NewBatch09.Normal.SupportedHistoryCross
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalJets
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalRegularity

/-! The change in the prescribed metric residual after charging the actual
history interaction on the closed support of the forcing. -/

noncomputable section
open Set Manifold Bundle CriticalEmbedding.Convergence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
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

/-- Charge the complete change of the divided residual relative to the
prescribed forcing, using the actual history velocity and generated normal
position tables on the closed support of that forcing. -/
theorem inImage_originalResidual_change_jetBudget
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
    (hP : WeightedJetBound (J+1) δ (tsupport W)
      (inImageNormalDisplacement μ Fbar U W) P)
    (H : ℝ) (hHist : WeightedJetBound J δ (tsupport W) (fderiv ℝ Werr) H) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ univ univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x)
      (2^J * ((P / (δ : ℝ))^2 + 2 * H * (P / (δ : ℝ)))) := by
  let N := inImageNormalDisplacement μ Fbar U W
  let e := OpenPartialHomeomorph.refl D
  let changeField : D → Form := fun x =>
    chartHistoryTensor g μ (F + μ • N) e x - chartHistoryTensor g μ F e x - W x
  let mixed : D → Form := normalMixedTensor Werr N
  let K := P / (δ : ℝ)
  have hN : ContDiff ℝ ∞ N :=
    contDiff_inImageNormalDisplacement_of_tsupport μ Fbar U W hO hbuf hrow hW hU hinj
  have hreg : ContDiffOn ℝ (J+1 : ℕ) N univ := hN.contDiffOn.of_le (by simp)
  have hglobal : JetBudget (J+1) δ univ univ N P :=
    ⟨hreg, inImageNormalDisplacement_weightedJetBound_univ μ Fbar U W
      (Subset.refl (tsupport W)) (J+1) δ P hP⟩
  have hlocal : JetBudget (J+1) δ univ (tsupport W) N P := ⟨hreg, hP⟩
  have hdN : JetBudget J δ univ (tsupport W) (fderiv ℝ N) K :=
    (velocity_selfGram_jetBudget N isOpen_univ (subset_univ _) J δ hlocal).1
  have hDerr : ContDiff ℝ J (fderiv ℝ Werr) := hWerr.fderiv_right (by simp)
  have hcross : JetBudget J δ univ univ mixed (2^J * (2 * H * K)) :=
    normalMixedTensor_jetBudget_of_support Werr N
      (tsupport_inImageNormalDisplacement_subset μ Fbar U W) J δ hDerr hHist hdN
  have hcompRaw := inImage_originalResidual_update_jetBudget g μ hμ F Fbar Werr
    hF hFbar hWerr hdiff U W hO hbuf hU hW hrow hn hinj himage J δ hglobal
  have hcomp : JetBudget J δ univ univ (changeField + mixed) (2^J * K^2) := by
    with_unfolding_all exact hcompRaw
  have hneg := JetBudget.const_smul isOpen_univ (Subset.refl _) (-1 : ℝ) hcross
  have hsum := JetBudget.add isOpen_univ (Subset.refl _) hcomp hneg
  rw [abs_neg, abs_one, one_mul, neg_one_smul, add_neg_cancel_right] at hsum
  change JetBudget J δ univ univ changeField (2^J * (K^2 + 2 * H * K))
  rw [mul_add]
  exact hsum

end CriticalEmbedding.NewBatch09

import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch09.Normal.NormalStrainJets

/-! A full tensor price for the history cross term on the support of the update. -/

noncomputable section
open Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {n p : ℕ}
local notation "D" => E n
local notation "V" => E p

private local instance velocityNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance velocitySpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (D →L[ℝ] D →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (D →L[ℝ] D →L[ℝ] ℝ) := inferInstance

/-- Both orders of the history pairing use velocity prices only where the
displacement can be supported. Its full tensor inherits that price globally. -/
theorem normalMixedTensor_jetBudget_of_support
    (Werr N : D → V) {S : Set D} (hNS : tsupport N ⊆ S)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {H K : ℝ}
    (hDerr : ContDiff ℝ J (fderiv ℝ Werr))
    (hHist : WeightedJetBound J δ S (fderiv ℝ Werr) H)
    (hDN : JetBudget J δ univ S (fderiv ℝ N) K) :
    JetBudget J δ univ univ (normalMixedTensor Werr N) (2^J * (2 * H * K)) := by
  classical
  have herr : JetBudget J δ univ S (fderiv ℝ Werr) H := ⟨hDerr.contDiffOn, hHist⟩
  have hforward := JetBudget.bilinear isOpen_univ (subset_univ S)
    (orderedGram (X := D) (H := V)) norm_orderedGram_le_one herr hDN
  have hreverse := JetBudget.bilinear isOpen_univ (subset_univ S)
    (orderedGram (X := D) (H := V)) norm_orderedGram_le_one hDN herr
  have hlocal : JetBudget J δ univ S (normalMixedTensor Werr N) (2^J * (2 * H * K)) := by
    have hsum := JetBudget.add isOpen_univ (subset_univ S) hforward hreverse
    rw [show (2 : ℝ)^J * H * K + 2^J * K * H = 2^J * (2 * H * K) by ring] at hsum
    exact hsum
  have hsupp : tsupport (normalMixedTensor Werr N) ⊆ tsupport N := by
    apply closure_minimal _ (isClosed_tsupport N)
    intro x hx
    by_contra h
    exact hx (by simp [normalMixedTensor, fderiv_of_notMem_tsupport ℝ h])
  refine ⟨hlocal.1, hlocal.2.1, ?_⟩
  intro k hk x _
  by_cases hx : x ∈ S
  · exact hlocal.2.2 k hk x hx
  · have hz : iteratedFDeriv ℝ k (normalMixedTensor Werr N) x = 0 := by
      by_contra h
      exact hx (hNS (hsupp (support_iteratedFDeriv_subset (𝕜 := ℝ) k h)))
    simpa only [hz, norm_zero, mul_zero] using hlocal.2.1

end CriticalEmbedding.NewBatch09

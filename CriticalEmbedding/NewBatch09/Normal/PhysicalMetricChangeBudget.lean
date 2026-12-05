import CriticalEmbedding.NewBatch09.Normal.PhysicalMetricHistory
import CriticalEmbedding.Installation.Bridges

/-! Transfer the same full numerical change to the original prescribed metric. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)
local notation "MetricD" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

theorem chartHistoryChange_weightedJetBound_of_cutoffMetric
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys Nphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys) (hNphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    {Q : Set D} (hQt : Q ⊆ a.target) (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (hNrep : ∀ z ∈ Q, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - W z) L := by
  have hupdatedPhys : ContMDiff IM 𝓘(ℝ,Y) ∞ (Fphys + μ • Nphys) :=
    hFphys.add (GlobalEmbedding.Offline.contMDiff_const_rescale Nphys hNphys μ)
  have hupdated : ContDiff ℝ ∞ (F + μ • N) := hF.add (hN.const_smul μ)
  refine ⟨hbudget.1, ?_⟩
  intro j hj z hz
  have hupdatedRep : F + μ • N =ᶠ[𝓝 z]
      (Fphys + μ • Nphys) ∘ (a.symm : D → M) := by
    filter_upwards [hFrep z hz, hNrep z hz] with y hFy hNy
    change F y + μ • N y = Fphys (a.symm y) + μ • Nphys (a.symm y)
    simpa only [Function.comp_apply] using
      congrArg₂ (fun s t : Y => s + μ • t) hFy hNy
  have hafter := chartHistoryTensor_eq_of_cutoffMetric_germ a ha ψ g gMat hmetric
    μ (Fphys + μ • Nphys) (F + μ • N) hupdatedPhys hupdated (hQt hz)
    (hone z hz) hupdatedRep
  have hbefore := chartHistoryTensor_eq_of_cutoffMetric_germ a ha ψ g gMat hmetric
    μ Fphys F hFphys hF (hQt hz) (hone z hz) (hFrep z hz)
  have hchange :
      (fun y => chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) y -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) y - W y) =ᶠ[𝓝 z]
      (fun y => chartHistoryTensor g μ (Fphys + μ • Nphys) a y -
        chartHistoryTensor g μ Fphys a y - W y) := by
    filter_upwards [hafter, hbefore] with y hay hby
    rw [hay, hby]
  rw [← (hchange.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hbudget.2 j hj z hz

end CriticalEmbedding.NewBatch09

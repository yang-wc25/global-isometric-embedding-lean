import CriticalEmbedding.NewBatch09.Normal.PhysicalMetricChangeBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension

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

theorem chartSourceIndicator_originalMetricChange_weightedJetBound
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    {Q : Set D} (hQt : Q ⊆ a.target) (hsN : tsupport N ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source)
    (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys ∧
      tsupport Nphys ⊆ closure (a.symm '' Q) ∧
      WeightedJetBound J δ Q (fun z =>
        chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
          chartHistoryTensor g μ Fphys a z - W z) L := by
  have hdata := chartSourceIndicator_contMDiff_of_support_buffer a ha N
    hN.contDiffOn hsN hbuffer
  rcases hdata with ⟨hphys, hsphys, _, hrep⟩
  refine ⟨hphys, hsphys, ?_⟩
  exact chartHistoryChange_weightedJetBound_of_cutoffMetric a ha ψ g gMat hmetric
    μ Fphys (a.source.indicator (N ∘ (a : M → D))) F N W
    hFphys hphys hF hN hQt hone hFrep
    (fun z hz => hrep z (hQt hz)) J δ hbudget

end CriticalEmbedding.NewBatch09

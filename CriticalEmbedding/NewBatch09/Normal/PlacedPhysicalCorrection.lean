import CriticalEmbedding.NewBatch09.Normal.LiftedPhysicalMetricBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorExtension
import CriticalEmbedding.NewBatch09.Normal.SupportedPhysicalResidual
import CriticalEmbedding.NewBatch09.Normal.PhysicalErrorReadout
import CriticalEmbedding.NewBatch09.Normal.PhysicalTargetBudget
import CriticalEmbedding.NewBatch09.Normal.RawPhysicalChange

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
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

theorem chartSourceTensor_originalResidual_physical_budget
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N) (hW : ContDiffOn ℝ ∞ W a.target)
    {Q : Set D} (hQt : Q ⊆ a.target) (hsN : tsupport N ⊆ Q) (hsW : tsupport W ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source)
    (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    let Tlin : Correction.Phase1.TensorSection (I := IM) (M := M) :=
      fun x => (T x).toLinearMap₁₂
    let K := closure (a.symm '' Q)
    let Rchange := originalResidual g (Fphys + μ • Nphys) - originalResidual g Fphys
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys ∧
      tsupport Nphys ⊆ K ∧
      ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞ (fun x => TotalSpace.mk' Form x (T x)) ∧
      closure {x : M | T x ≠ 0} ⊆ K ∧
      EqOn (chartTensorField a Tlin) W a.target ∧
      closure {x : M | Err x ≠ 0} ⊆ K ∧
      closure {x : M | Raw x ≠ 0} ⊆ K ∧
      WeightedJetBound J δ a.target (chartTensorField a Err) L ∧
      WeightedJetBound J δ a.target (chartTensorField a Raw) (μ ^ 2 * L) ∧
      ∀ (d : OpenPartialHomeomorph M D) (z : D), z ∈ d.target → d.symm z ∉ K →
        (∀ᶠ y in 𝓝 (d.symm z), originalResidual g (Fphys + μ • Nphys) y =
          originalResidual g Fphys y) ∧
        (chartTensorField d Err =ᶠ[𝓝 z] (fun _ => 0)) ∧
        (chartTensorField d Raw =ᶠ[𝓝 z] (fun _ => 0)) ∧
        ∀ k : ℕ, iteratedFDeriv ℝ k (chartTensorField d Err) z = 0 ∧
          iteratedFDeriv ℝ k (chartTensorField d Raw) z = 0
 := by
  intro Nphys T Tlin K Rchange Err Raw
  obtain ⟨hNphysical, hNs, hlocal⟩ :=
    chartSourceIndicator_originalMetricChange_weightedJetBound a ha ψ g gMat hmetric
      μ Fphys F N W hFphys hF hN hQt hsN hbuffer hone hFrep J δ hbudget
  obtain ⟨hTsmooth, hTs, _, hread⟩ :=
    chartSourceTensor_contMDiff_of_support_buffer a ha W hW hsW hbuffer
  have htarget : WeightedJetBound J δ a.target (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - chartTensorField a Tlin z) L :=
    chartSourceTensor_change_weightedJetBound_target a ha g μ Fphys N W hsN hsW J δ hlocal
  have hErrRead : chartTensorField a Err = (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - chartTensorField a Tlin z) :=
    chartTensorField_normalizedOriginalMetricChange g μ Fphys Nphys Tlin a
  have hErrBudget : WeightedJetBound J δ a.target (chartTensorField a Err) L := by
    rw [hErrRead]
    exact htarget
  have hRawBudget : WeightedJetBound J δ a.target (chartTensorField a Raw) (μ ^ 2 * L) :=
    originalResidual_change_weightedJetBound_of_divided a g μ Fphys Nphys Tlin
      a.target J δ htarget
  have hlin_zero (x : M) (hx : T x = 0) : Tlin x = 0 := by
    change (T x).toLinearMap₁₂ = 0
    rw [hx]
    rfl
  have houtside (x : M) (hx : x ∉ K) :
      (∀ᶠ y in 𝓝 x, originalResidual g (Fphys + μ • Nphys) y =
        originalResidual g Fphys y) ∧ Tlin x = 0 := by
    have hn : x ∉ tsupport Nphys := fun h => hx (hNs h)
    have hzero : Nphys =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hup : Fphys + μ • Nphys =ᶠ[𝓝 x] Fphys := by
      filter_upwards [hzero] with y hy
      change Fphys y + μ • Nphys y = Fphys y
      rw [hy, smul_zero, add_zero]
    have hTzero : T x = 0 := by
      by_contra h
      exact hx (hTs (subset_closure h))
    exact ⟨originalResidual_eventuallyEq_of_physical_germ g (Fphys + μ • Nphys) Fphys hup,
      hlin_zero x hTzero⟩
  have hErr0 (x : M) (hx : x ∉ K) : Err x = 0 := by
    obtain ⟨hr, ht⟩ := houtside x hx
    change (μ ^ 2)⁻¹ • (originalResidual g (Fphys + μ • Nphys) x -
      originalResidual g Fphys x) - Tlin x = 0
    rw [hr.self_of_nhds, ht]
    ext v w
    change (μ ^ 2)⁻¹ * (originalResidual g Fphys x v w -
      originalResidual g Fphys x v w) - 0 = 0
    ring
  have hRaw0 (x : M) (hx : x ∉ K) : Raw x = 0 := by
    obtain ⟨hr, ht⟩ := houtside x hx
    change originalResidual g (Fphys + μ • Nphys) x - originalResidual g Fphys x -
      μ ^ 2 • Tlin x = 0
    rw [hr.self_of_nhds, ht]
    ext v w
    change originalResidual g Fphys x v w - originalResidual g Fphys x v w -
      μ ^ 2 * 0 = 0
    ring
  have hErrs : closure {x : M | Err x ≠ 0} ⊆ K := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (hErr0 x hn)
  have hRaws : closure {x : M | Raw x ≠ 0} ⊆ K := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (hRaw0 x hn)
  refine ⟨hNphysical, hNs, hTsmooth, hTs, hread, hErrs, hRaws, hErrBudget, hRawBudget, ?_⟩
  intro d z hz hx
  have he := chartTensorField_eventuallyEq_zero_off_carrier Err d hz (fun h => hx (hErrs h))
  have hr := chartTensorField_eventuallyEq_zero_off_carrier Raw d hz (fun h => hx (hRaws h))
  refine ⟨(houtside (d.symm z) hx).1, he, hr, ?_⟩
  intro k
  constructor
  · simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using (he.iteratedFDeriv ℝ k).eq_of_nhds
  · simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using (hr.iteratedFDeriv ℝ k).eq_of_nhds

end CriticalEmbedding.NewBatch09

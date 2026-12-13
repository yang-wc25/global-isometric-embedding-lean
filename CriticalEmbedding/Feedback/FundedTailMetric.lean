import CriticalEmbedding.Feedback.FundedMetricProjection

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailMetric
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailMetricFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailMetricFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The owner metric and its coercivity are read from the original
compact menu at the same sampled points for every attained installation. -/
theorem exists_funded_tail_metric_price
    (ag : BufferedScalarAtlas idx n M) (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) (d : ℕ) :
    ∃ Mmetric : ℝ, 0 ≤ Mmetric ∧ ∃ c : ℝ, 0 < c ∧
      ∀ site : Site, site.atlas = ag →
      ∀ (i : idx) (N : NormalMeanChart S q site.reference (site.chart i) site.σ),
      N.stress = j → N.support ⊆ site.obs i →
      ∀ ell : {v : ℝ // 0 < v}, (ell:ℝ) ≤ 1 →
      let C := fundedMetricChart site g i N
      ForcingJet d ell N.domain N.support (fun y ↦ (C.metric y).toContinuousLinearMap) Mmetric ∧
      ∀ z ∈ N.support, ∀ w : S, c * ‖w‖^2 ≤ C.metric z w w := by
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu ag g (fun _ ↦ j)
  obtain ⟨Mmetric,hM,c,hc,buy⟩ := exists_compact_metric_menu_pullback_price d
    menu.1.domain menu.1.samples menu.1.openDomain menu.1.compact menu.1.inside
    menu.1.metric menu.1.smooth menu.1.positive
  refine ⟨Mmetric,hM,c,hc,?_⟩
  intro site same i N stress seen ell unit C
  let aff := fun y : X ↦ site.center i + (site.scale:ℝ) • y
  have wide : (ell:ℝ)*(site.scale:ℝ) ≤ 1 :=
    (mul_le_of_le_one_left site.scale.2.le unit).trans site.smallScale
  have valid : MapsTo aff N.domain (menu.1.domain i) := by
    rw [menu.2.1]
    change MapsTo aff N.domain (ag.chart i).target
    rw [← same]
    exact fun _ hy ↦ N.inside hy
  have sample : MapsTo aff N.support (menu.1.samples i) := by
    rw [menu.2.2.1]
    change MapsTo aff N.support (tsupport (ag.cutoff i))
    rw [← same]
    intro y hy
    have obs := seen hy
    change y ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at obs
    rw [nativeOuterCutoff_tsupport] at obs
    exact obs
  have chosen : EqOn (fun y ↦ (C.metric y).toContinuousLinearMap)
      (fun y ↦ (menu.1.metric i (aff y)).toContinuousLinearMap) N.domain := by
    intro y _
    change ((BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g
      (fun _ ↦ N.stress)).1.metric i (aff y)).toContinuousLinearMap = _
    rw [stress,same] <;> rfl
  obtain ⟨jet,_,coercive⟩ := buy i (site.center i) site.scale ell N.domain N.support C.metric
    wide N.openDomain N.buffered valid sample chosen
  exact ⟨jet,coercive⟩

#print axioms exists_funded_tail_metric_price

end FundedTailMetric
end CriticalEmbedding.Convergence
end

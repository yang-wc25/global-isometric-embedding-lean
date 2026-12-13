import CriticalEmbedding.Feedback.QuadraticVelocity
import CriticalEmbedding.Feedback.DemandTests

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedInitialComponents
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 220000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (collar : MaterialPhaseCollar ag (spatialObservedPriceGeometry ag).window)
    (plan : SpatialGridPriceBook)
local notation "geom" => spatialObservedPriceGeometry ag
local notation "initialGrade" => Checks.outputGrade (blockExponent (0+1))
local notation "rates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse 0 i))
local notation "sampling₀" => pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geom
  0 initialGrade rates₀ (plan.seed 0)
local notation "windows₀" => (⟨geom,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩ : FeedbackMaterialWindows ag Key)

/-- Realize the quiet first state on a unit mesh. For the empty history
only the two upper width tests and the prepaid grid cap are needed.
There is no determinant or collar threshold beyond the original cap. -/
theorem funded_initial_quiet_components
    {blocks : PhysicalTransferBlocks ag} {comparison velocity : ℕ → ℝ≥0}
    (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y}
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ h : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {hp : 0 < h} {small : h < 1}
    (eligible : h ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geom collar plan 0)
    (quiet : FundedQuietDemand (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ 0
      (sampling₀) (PhysicalIterationState.first h hp small) windows₀) 0 initialGrade (plan.seed 0)) :
    let book := spatialFeedbackPrices (q:=q) j dual basis ag geom 0 initialGrade
      (plan.inverse 0) (plan.seed 0)
    let K : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryK 0) (fun i ↦ (book i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryFee 0) (fun i ↦ (book i).2.toNNReal)
    ∃ actual : FeedbackMaterialWindows ag Key, Nonempty (FeedbackComponentWeights
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ 0 (sampling₀)
        (PhysicalIterationState.first h hp small) actual) (blocks.block (0+1)).grade K fee) := by
  classical
  intro book K fee
  let m := initialGrade
  let P := sampling₀
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ 0 P
    (PhysicalIterationState.first h hp small) windows₀
  let o : idx → X := fun _ ↦ 0
  let b : {v : ℝ // 0 < v} := ⟨1,zero_lt_one⟩
  have fits (y : ℝ) (hy : y = blockExponent 0 ∨ y = blockExponent 0+2*P.β) :
      Real.sqrt (site.amplitude^y) ≤ (b:ℝ) := by
    have nonneg : 0 ≤ y := by
      rcases hy with rfl | rfl <;> linarith only [blockExponent_pos 0,P.beta_pos]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small nonneg)).trans_eq
      Real.sqrt_one
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o b
  let phase : Key → M → ℝ := fun _ _ ↦ 0
  let wave : Key → ℝ := fun _ ↦ 0
  let live := site.withMaterialPhases phase wave
  let primary := fundedEmptyPrimary live m (plan.primaryK 0) (plan.primaryFee 0)
  let cover := fundedEmptyCover live m (plan.primaryK 0) (plan.primaryFee 0)
  have few : cover.countRate ≤ (plan.seed 0).primaryCount.coefficient := by
    change (0:ℝ≥0) ≤ _
    exact bot_le
  let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geom collar plan 0
  have price := pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geom 0 m rates₀
    (plan.seed 0) fraction
  obtain ⟨hist⟩ := funded_quiet_history (q:=q) j dual basis site phase wave 0 m (plan.inverse 0)
    (plan.seed 0) (plan.primaryK 0) (plan.primaryFee 0) o b box stencil le_rfl fits rfl
    (eligible.trans price.2.2.2) (spatialObservedPriceGeometry_carries ag) quiet
  obtain ⟨parts,_⟩ := hist.componentWeights j dual basis site phase wave 0 m (plan.inverse 0)
    (plan.seed 0) box primary.selected cover primary rfl few
  let actual : FeedbackMaterialWindows ag Key := ⟨geom,live.phase,live.wavelength⟩
  have grade : (blocks.block (0+1)).grade = m := (ticket.prices (0+1)).1
  refine ⟨actual,?_⟩
  rw [grade]
  exact ⟨parts⟩

#print axioms funded_initial_quiet_components
end FundedInitialComponents
end CriticalEmbedding.Convergence
end

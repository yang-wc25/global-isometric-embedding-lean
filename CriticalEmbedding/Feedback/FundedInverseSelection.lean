import CriticalEmbedding.Feedback.FundedInverseFailure
import CriticalEmbedding.Feedback.SelectedGridFailure

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section InverseGridConsumer
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (collar : MaterialPhaseCollar ag (spatialObservedPriceGeometry ag).window)
  (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n)
  (heightMap : M → E ((n-2)*(n-1)/2)) (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
  (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)

/-- Keep the inverse receipt inside the selected execution. Its map, scale,
slope and atlas are exactly those used by the reached state. -/
def SelectedGridFailureWithInverse (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag)
    (r : ℕ) (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin) : Prop :=
  SelectedGridFailureWithRows (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src
    (Endpoint.FundedRightInverseRows ag j q)

local notation "inverseTrace" => SelectedGridFailureWithInverse (q:=q) j dual basis ag collar
  g h7 heightMap chord gap L α guard hg rowBound origin
local notation "inverseFailure" => SpatialGridPriceBook.FailedWithInverse (q:=q) j dual basis ag
  (spatialObservedPriceGeometry ag) collar g h7 heightMap chord gap L α guard hg rowBound origin

theorem SelectedGridFailureWithInverse.toOrigin
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ)
    (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (bad : inverseTrace plan blocks r t target tag src) :
    SelectedGridFailureWithOrigin (q:=q) j dual basis ag collar
      g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src := by
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,tail⟩ := bad
  unfold SelectedGridFailureWithOrigin SelectedGridFailureWithRows
  exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,
    Endpoint.FundedRightInverseRows.toRows rows,tail⟩

/-- The limit is chosen before the blocks and the installation. -/
theorem exists_selected_inverse_grid_limit (plan : SpatialGridPriceBook) (r : ℕ)
    (t : ℝ) (pos : 0 < t) (target : {v : ℝ // 0 < v}) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ t ∧
      ∀ blocks : PhysicalTransferBlocks ag, inverseFailure plan blocks r limit →
        ∃ tag src, inverseTrace plan blocks r t target tag src :=
  exists_selected_grid_limit_with_rows (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin
    (Endpoint.FundedRightInverseRows ag j q) plan r t pos target

/-- The same prefix, offer, plan and observed blocks survive selection.
The threshold and the target are still chosen independently. -/
theorem blocked_selected_grid_with_inverse
    (blocked : SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ t : ℝ, 0 < t → inverseFailure plan blocks r t)) :
    SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ t : ℝ, 0 < t → ∀ target : {v : ℝ // 0 < v},
          ∃ tag src, inverseTrace plan blocks r t target tag src) := by
  obtain ⟨r,past,offers⟩ := blocked
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,earlier,agree,blocks,observed,persist⟩ := offers offer
  refine ⟨plan,earlier,agree,blocks,observed,?_⟩
  intro t ht target
  obtain ⟨limit,pos,_,selectAt⟩ := exists_selected_inverse_grid_limit (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin plan r t ht target
  exact selectAt blocks (persist limit pos)

/-- The same finite observation recurs as all three mean allowances grow.
Every selected state carries the two prices from its own installation. -/
theorem fixed_mean_source_with_inverse
    (blocked : SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ t : ℝ, 0 < t → inverseFailure plan blocks r t)) :
    FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
          inverseTrace plan blocks r (t:ℝ) t tag.1 tag.2) := by
  apply funded_mean_observation
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_with_inverse (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin blocked
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,blocks,observed,persist⟩ := offers offer
  obtain ⟨tag,uniform⟩ := funded_small_colour
    (fun (tag : FundedSlot idx n × FundedOrigin) t ↦ inverseTrace plan blocks r (t:ℝ) t tag.1 tag.2) (by
      intro t
      obtain ⟨slot,src,found⟩ := persist (t:ℝ) t.2 t
      exact ⟨(slot,src),found⟩)
  exact ⟨plan,prior,agree,tag,blocks,observed,uniform⟩

#print axioms SelectedGridFailureWithInverse.toOrigin
#print axioms exists_selected_inverse_grid_limit
#print axioms blocked_selected_grid_with_inverse
#print axioms fixed_mean_source_with_inverse

end InverseGridConsumer
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

@[reducible] private local instance (priority := 2500) fundedSelectionRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section FundedGrid
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 8800000 in

theorem _root_.CriticalEmbedding.Endpoint.original_metric_inverse_selected
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M) (requestedJ : ℕ)
    (absent : ¬ ∃ f : M → Y, PrescribedMetricWitness g f) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              SelectedGridFailureWithInverse (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,blocked⟩ :=
      Endpoint.original_metric_inverse_blocked dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,?_⟩
  intro origin
  exact fixed_mean_source_with_inverse (q:=qFrame) j dual basis ag collar g h7
    (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin (blocked origin)

#print axioms CriticalEmbedding.Endpoint.original_metric_inverse_selected

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

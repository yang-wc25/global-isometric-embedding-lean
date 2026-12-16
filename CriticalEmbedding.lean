import CriticalEmbedding.Convergence.PhysicalChargedDouble
import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Feedback.PurchasedDraw
import CriticalEmbedding.Feedback.BandAssembly
import CriticalEmbedding.Feedback.BandResidual
import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.PhysicalHistoryWidth
import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Feedback.HistoryProfileOrders
import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.MatchedVisits
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.LayerEnvelopes
import CriticalEmbedding.Feedback.ReachedOwnerGeometry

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

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

/-- Price the three returned weights on the installed atlas's actual observation
windows. The two primary rates and the physical seed and inverse rates are
received before the blocks and before a reached state selects a history. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) (requestedJ : ℕ) :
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
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates) (seed : ℕ → NativeGridSeedCosts),
        let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) r
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (inverse r) (seed r)
        let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
        let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
        Endpoint.NativePricedComponentRun ag g h7 (fun x ↦ scale • height x) chord gap L α guard hg Key K fee sampling := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_prices (κ:=Key) (g:=g) (sampling:=sampling)
      (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,
    ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro primaryK primaryFee inverse seed book K fee
  exact buy K fee

/-- Read the prescribed metric of the sum represented by an executed
four-weight series on its original terminal map. -/
theorem _root_.CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {orders : ℕ → ℕ} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ : ℝ} {c : idx → X}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {K fee : ℕ → Fin 4 → ℝ≥0}
    {analytic β : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard} {h : ℝ} {hp : 0 < h} {h₁ : h < 1}
    {L α rowPrice : ℝ}
    (series : UniformFeedbackPhysicalSeries ag blocks orders g Fstar μ c s hs K fee analytic β guard hg h hp h₁ L α rowPrice) :
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  obtain ⟨H,fields,_,_,witness⟩ := series
  exact ⟨_,witness⟩

/-- The receiving geometry and both extra derivatives of the first Taylor
mark fit the order requested of this same grouped terminal history. -/
theorem _root_.CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (book : ObservedQuarticBlockPrices blocks comparison velocity)
    (requestedJ : ℕ) :
    let d := nativeGridFeedbackDepth n 0
    let m := (blocks.block 1).grade
    let Q := spatialCollaredNativeTaylorOrder n 0 m
    let N := quarticFeedbackOrder m d
    Q+2 ≤ N ∧ N+1 ≤ max 1 (max requestedJ (physicalQuarticFeedbackOrder 0 d+1)) := by
  intro d m Q N
  constructor
  · change m+2*d+2+2 ≤ m+5+3*d
    omega
  · change quarticFeedbackOrder (blocks.block 1).grade d+1 ≤ _
    rw [(book.prices 1).1]
    exact (le_max_right requestedJ (physicalQuarticFeedbackOrder 0 d+1)).trans (le_max_right 1 _)

#print axioms CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders

/-- The component continuation of a grid installed with the width and caps
computed from its own atlas, material collar and three inverse prices. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  ∃ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ ∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s hs
          g Fstar μ L α h budget guard hg ∧
        (ReachedFeedbackComponents (κ:=Key) ag blocks (nativeGridFeedbackDepth n) g Fstar smooth μ hμ hμ₁ c s hs
          K fee budget sampling guard hg h hp hsmall L α rowPrice → ∃ F : M → Y, PrescribedMetricWitness g F)

/-- Install the grouped chain with its own priced-grid sampling parameters and the
amplitude cap of the elected material collar. The finite exit bounds apply after
tightening the analytic budget at every reached prefix of this installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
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
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,?_⟩
  intro primaryK primaryFee inverse kernel seed grade rates sampling book K fee fraction cap
  have positive (r : ℕ) : 0 < cap r :=
    (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).1
  obtain ⟨blocks,ticket,mc,mcPos,_,install⟩ := buy K fee sampling
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩ := install cap positive
  let initial := weightInitialAllowance cap mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  refine ⟨blocks,ticket.1,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,?_⟩
  intro c
  obtain ⟨hs,budget,rowPrice,bounded,_,_,_,_,_,reader,_,run⟩ := atCenter c
  refine ⟨hs,budget,rowPrice,fun r ↦ ⟨(bounded r).1,?_⟩,reader,fun parts ↦ (run parts).exists_prescribed_metric⟩
  exact (finiteExitCap_le_weight_allowance ag blocks budget guard hg r).trans ((bounded r).2.trans (min_le_left _ _))

/-- Buy the primary velocity and comparison slots from the fixed growing
menu, its physical overlap count and the single-node reconstruction price.
The other three slots, their schedule and their caps use the same seed table. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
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
      ∀ (menu : ℕ → GrowingPrimaryMenu Index Param n) (tags nodes : ℕ → ℕ)
        (halo overlap atom freq nodeError : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (initial : ℕ → NativeGridSeedCosts),
        let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
        let order := fun r ↦ quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)
        let gains := fun r ↦ spatialPrimaryTotalPrice n (tags r) (nodes r) (halo r) (atom r)
        let count := fun r ↦ primaryGridCountRate n (tags r * nodes r) (halo r) (overlap r)
        let raw := fun r ↦ (initial r).withSpatialGaussian ag geometry r (grade r) (count r) (atom r)
          ((menu r).positionPrice (order r+1)) (freq r)
        let movement := fun r ↦ (gains r * (packetTransitionPrice
          (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (order r)) (order r) *
          spatialPrimaryNativePrice (order r) (freq r) ((menu r).positionPrice (order r+1)))).toNNReal
        let errorFee := fun r ↦ (gains r * (gaussianProjectionFactor ag geometry.window geometry.closed
          geometry.inside (grade r) * nodeError r)).toNNReal
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg movement errorFee inverse kernel raw := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,collar,buy⟩ :=
    Endpoint.absoluteEndpoint_spatial_grid_installation (q:=q) j dual basis dimension g requestedJ
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  refine ⟨collar,?_⟩
  intro menu tags nodes halo overlap atom freq nodeError inverse kernel initial grade order gains count raw movement errorFee
  exact buy movement errorFee inverse kernel raw

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation


#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
#print axioms CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric

section SampledPureReturn

open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

/-- Decode the physical address of a registered lattice letter, down to the
original Haar sample. The normal row and its stress metric belong to the
owner chart recorded in the register. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_ordinary_address
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order : ℕ) (step : {s : ℝ // 0 < s}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ a : Fin (Fintype.card layout),
      let node := (Fintype.equivFin layout).symm a
      let i := node.1.1
      let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
      let c := physicalLatticeSite (step : ℝ) key.2.val
      let P := (R i.val).packet
      let θ := (atoms i node.1.2).point node.2.2
      let t := P.key key.1 θ
      let field := P.original key.1
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
      E₀.chargedGridPhaseData R order step d atoms a = (owner i.val,c,ξ) ∧
        c ∈ P.window ∧ (R i.val).normal.metric c = met := by
  classical
  intro layout a node i key c P θ t field ξ
  have hc : c ∈ (R i.val).active := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  refine ⟨?_,(R i.val).subset hc,congrFun (R i.val).metric_eq c⟩
  change (owner i.val,c,(R i.val).ground.gate c • ξ) = (owner i.val,c,ξ)
  rw [((R i.val).ground.plateau c (subset_closure hc)).eq_of_nhds,one_smul]

#print axioms CriticalEmbedding.Endpoint.charged_grid_ordinary_address

/-- The positive doubled letter of the selected first weight is sent through the
ordinary inverse on its own room. The projected inhomogeneous source and both
remainder operators use the same four Schwartz fields at the sampled wavelength. -/
theorem _root_.CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (step : {s : ℝ // 0 < s})
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (other : Key → M → ℝ) (later : Key → ℝ) («D» : MixedIntegerWord Key ι S F n q)
    (mask : X → ℝ) (reg : ContDiff ℝ ∞ mask) (compact : HasCompactSupport mask) :
    let d := Real.sqrt (site.amplitude^x)
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight Key n M := ⟨originalSiteLatticeWeight atoms prim (fun _ ↦ d^2),sampledPrimaryLabel⟩
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site),
      let L := site.withMaterialPhases (chargedPhaseRegister src other) (chargedWaveRegister U.weight.count d later)
      ∀ (cover : MixedPrimaryCover L U),
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms)
          (E₀.chargedGridRoom R order step atoms) →
    ∀ (slot : Fin U.weight.count), «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      «D».source = cover.source slot →
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
    let j := key.1
    let c := physicalLatticeSite (step : ℝ) key.2.val
    let N := (R i.val).normal
    let P := (R i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let e := site.chart (owner i.val)
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let ξ := (src slot).frequency
    let symbol := mixedStressPencil tensor (N.row c) ξ
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    ∀ {ε floor cap : ℝ}, 0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    0 < floor → 0 ≤ cap → P.PolynomialGaussianBounds P.samplingRadius floor cap →
    tsupport mask ⊆ P.window ∩ e.target →
    finrank ℝ (mixedStressPencil N.stress (N.row c) ((P.original j).frequency
       (c,(P.original j).offset c+P.samplingRadius • t.val))).ker = 2 →
    fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ ∧
    L.wavelength «D».source (.inl slot.val) = d^2 ∧
    ∃ A B : SchwartzMap X ℂ, ∃ a b : SchwartzMap X (StrongDual ℝ X), ∀ v : (N.row c).ker,
      let pos := P.ordinaryOffsetSymbols j c t v 1
      let neg := P.ordinaryOffsetSymbols j c t v (-1)
      let remP := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
      let remN := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
      let complement := fun y ↦ Complex.I*(2:ℂ)*((symbol (a y) v:ℂ)+Complex.I*(symbol (b y) v:ℂ))
      let rhs := fun y ↦
        let x := c+d • y
        let pulled := metricKernelProjection met (N.row x) v.val
        ((W.forcing.1 x pulled : ℂ)+Complex.I*(W.forcing.2 x pulled : ℂ))/2
      (∀ y, P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y ∧
        ordinaryOffsetOperator d 2 c pos.1 pos.2.1 pos.2.2 A y+
          ordinaryOffsetOperator d 2 c neg.1 neg.2.1 neg.2.2 B y+complement y = rhs y+(remP y+remN y)) ∧
      ∀ (J : ℕ) (buf K₀ : ℝ), d ≤ buf → buf ≤ 1 → 0 ≤ K₀ →
        ContDiff ℝ ∞ pos.1 → (∀ i, ContDiff ℝ ∞ (pos.2.1 i)) → ContDiff ℝ ∞ pos.2.2 →
        ContDiff ℝ ∞ neg.1 → (∀ i, ContDiff ℝ ∞ (neg.2.1 i)) → ContDiff ℝ ∞ neg.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ pos.1 pos.2.1 pos.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ neg.1 neg.2.1 neg.2.2 →
        ∀ k ≤ J, ∀ l ≤ J, ∀ y : X,
          (1+‖y‖)^k*(‖iteratedFDeriv ℝ l remP y‖+‖iteratedFDeriv ℝ l remN y‖) ≤
            (d/buf)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*K₀*
              (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
  classical
  intro d prim U layout src L cover receipt slot label actual node i key j c N P t e W ξ symbol
  intro basis ε floor cap εpos separated lower upper paid supported dim
  let lifts := U.carriers (L.phase (owner i.val)) (L.wavelength (owner i.val))
  let tab := WeightCarrierTable.integer U.weight U.label (L.phase (owner i.val)) (L.wavelength (owner i.val))
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center _) site.scale
  have regular (a : Fin U.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) (P.window ∩ e.target) := by
    let angle := L.phase (owner i.val) (.inl a.val)
    let wave := L.wavelength (owner i.val) (.inl a.val)
    have smooth : ContDiffOn ℝ ∞ angle (P.window ∩ e.target) := by
      intro z hz
      change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘ (e.symm : X → M)) _ z
      simp only [chargedPhaseRegister,dif_pos a.isLt]
      exact ((((src a).extension.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz.2)).contDiffAt).contDiffWithinAt
    have one : tab.phase a = fun z ↦ Complex.exp (Complex.I*((angle z/wave:ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (Finsupp.single (.inl a.val : Key) 1) _ _ z = _
      simp [materialIntegerPhase,angle,wave]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth.div_const wave))).cexp
  have imag (l : Fin U.weight.count) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.weight.imagField l) := by
    let k := (Fintype.equivFin layout).symm l
    exact ((atoms k.1.1 k.1.2).positions (prim k.1.1 k.1.2)).imagSmooth k.2.2
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  have address := Endpoint.charged_grid_ordinary_address R E₀ order step d atoms slot
  have member : c ∈ P.window := address.2.1
  have ownerEq : «D».source = owner i.val :=
    actual.trans (((receipt.1 slot).1).trans (congrArg Prod.fst address.1))
  have sameFreq : ξ = (P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • t.val) :=
    ((receipt.1 slot).2.2.2.1).trans (congrArg (fun p ↦ p.2.2) address.1)
  have stressEq : N.stress = tensor := (R i.val).tensor_eq
  have metEq : N.metric = fun _ ↦ met := (R i.val).metric_eq
  have live : c ∈ (src slot).body := by
    rw [(receipt.2 slot).2.1]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  let mat := src slot
  have hc : c ∈ mat.chart.target := mat.target live
  have inside : mat.chart (mat.chart.symm c) ∈ mat.body := by
    rw [mat.chart.right_inv hc]
    exact live
  have angular := (mat.extension.observed_germ mat.chart hc (mat.chart.map_target hc) inside).symm
  change mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 c]
      fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center) at angular
  have affine : (fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center)) =ᶠ[𝓝 c]
      fun z : X ↦ ξ z - ξ mat.center := by
    filter_upwards [mat.chart.open_target.mem_nhds hc] with z hz
    rw [mat.chart.right_inv hz,map_sub]
  have source : «D».source = mat.source := actual.trans (receipt.1 slot).2.1.symm
  have grad : fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ := by
    rw [source]
    change fderiv ℝ (chargedPhaseRegister src other (.inl slot.val) ∘ (mat.chart.symm : X → M)) c = ξ
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact (angular.trans affine).fderiv_eq.trans ((ξ.hasFDerivAt.sub_const (ξ mat.center)).fderiv)
  refine ⟨grad,by simp [L,MixedPhysicalSite.withMaterialPhases,chargedWaveRegister,slot.isLt],?_⟩
  have sameRows : W.forcing = quarticFoldedSourceRows N.stress lifts lifts lifts e e
      (Finsupp.single (.inl slot.val : Key) 2) 0 mask := by
    dsimp only [W,MixedIntegerWord.withFoldedSource]
    rw [ownerEq,label,stressEq] <;> rfl
  obtain ⟨A,B,a,b,solve⟩ := P.pure_quartic_complete_rows j c member t εpos separated lower upper paid
    atlas lifts lifts lifts imag imag imag
    regular regular regular mask reg compact supported (.inl slot.val : Key) 2 (by decide) 0 d hd dim
  refine ⟨A,B,a,b,?_⟩
  intro v pos neg remP remN complement rhs
  constructor
  · intro y
    have center := P.ordinaryKernelAction_first basis j c member t 2 A B y v
    have result : P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y := by
      dsimp only [complement,rhs,symbol]
      rw [sameRows,sameFreq,← stressEq]
      simpa [metEq] using solve y v
    refine ⟨result,?_⟩
    rw [ordinaryOffsetOperator_eq d 2 hd.ne' c pos.1 pos.2.1 pos.2.2 A y,
      ordinaryOffsetOperator_eq d 2 hd.ne' c neg.1 neg.2.1 neg.2.2 B y]
    have zp : pos.1 c = 0 := center.2.1
    have zn : neg.1 c = 0 := center.2.2
    simp only [zp,zn,mul_zero,zero_mul,zero_add]
    rw [center.1] at result
    dsimp only [remP,remN]
    linear_combination result
  · intro J buf K₀ fit small nonneg p₀ pi p₂ n₀ ni n₂ bookP bookN k hk l hl y
    have plus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      pos.1 pos.2.1 pos.2.2 p₀ pi p₂ bookP A hk hl y
    have minus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      neg.1 neg.2.1 neg.2.2 n₀ ni n₂ bookN B hk hl y
    simpa only [mul_add] using add_le_add plus minus

#print axioms CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return

/-- At a common material point the transported projected test belongs to the
owner's stressed kernel. Its difference from the owner projection is the raw
right inverse applied to the variation of the frozen-center row. -/
private theorem projection_difference_of_kernel_transport
    {S Q : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    (h h₁ : S ≃L[ℝ] StrongDual ℝ S) (B B₀ B₁ : S →L[ℝ] Q) (T : S →L[ℝ] S)
    (positive : ∀ v : S, v ≠ 0 → 0 < h v v) (onto : Function.Surjective B)
    (transport : ∀ v ∈ B.ker, T v ∈ B₁.ker) (q : B₀.ker) :
    let P := metricKernelProjection h B
    let P₁ := metricKernelProjection h₁ B₁
    let inv := metricRowRightInverse h B
    T (P q.val) - P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) ∧
      ‖T (P q.val) - P₁ (T q.val)‖ ≤
        ‖P₁‖*‖T‖*‖inv‖*‖B-B₀‖*‖q.val‖ := by
  intro P P₁ inv
  have belongs := transport (P q.val) (metricKernelProjection_mem h positive B onto q.val)
  have fixed : P₁ (T (P q.val)) = T (P q.val) := metricKernelProjection_of_mem h₁ B₁ _ belongs
  have delta : (B-B₀) q.val = B q.val := by
    rw [ContinuousLinearMap.sub_apply,show B₀ q.val = 0 from q.property,sub_zero]
  have back : P q.val = q.val-inv (B q.val) := rfl
  have exactError : T (P q.val)-P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) := by
    calc
      _ = P₁ (T (P q.val))-P₁ (T q.val) := by rw [fixed]
      _ = _ := by rw [back,map_sub,map_sub,delta]; abel
  refine ⟨exactError,?_⟩
  rw [exactError,norm_neg]
  calc
    _ ≤ ‖P₁‖*‖T (inv ((B-B₀) q.val))‖ := P₁.le_opNorm _
    _ ≤ ‖P₁‖*(‖T‖*(‖inv‖*(‖B-B₀‖*‖q.val‖))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B-B₀).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

private theorem normal_room_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {map₀ : M → Y} (reg : ContMDiff IM 𝓘(ℝ,Y) ∞ map₀) {σ : ℝ}
    {ob own : OpenPartialHomeomorph M X} (hob : ob ∈ maximalAtlas IM ∞ M) (hown : own ∈ maximalAtlas IM ∞ M)
    (B : NormalMeanChart S q map₀ ob σ) (C : NormalMeanChart S q map₀ own σ)
    (h : X → S ≃L[ℝ] StrongDual ℝ S) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ z ∈ B.domain, ∀ a : S, a ≠ 0 → 0 < h z a a)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q))
    (imm : ∀ x ∈ B.domain, Function.Injective (fderiv ℝ (map₀ ∘ (ob.symm : X → M)) x)) :
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap B.stress C.stress (fderiv ℝ back x)
    let P := fun x ↦ metricKernelProjection (h x) (B.row x)
    let P₁ := fun x ↦ metricKernelProjection met (C.row (back x))
    let inv := fun x ↦ metricRowRightInverse (h x) (B.row x)
    ∀ z ∈ B.domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (B.row c).ker),
      let error := fun x ↦ T x (P x v.val)-P₁ x (T x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -P₁ x (T x (inv x ((B.row x-B.row c) v.val)))) ∧
        ‖error z‖ ≤ ‖P₁ z‖*‖T z‖*‖inv z‖*‖B.row z-B.row c‖*‖v.val‖ := by
  intro back T P P₁ inv z hz overlap reached c v error
  have localError (y : X) (hy : y ∈ B.domain) (ho : ob.symm y ∈ own.source) (hc : back y ∈ C.domain) :=
    projection_difference_of_kernel_transport (h y) met (B.row y) (B.row c) (C.row (back y)) (T y)
      (positive y hy) (B.onto y hy)
      (fun u hu ↦ ((material_normal_row_kernel_at_common_point map₀ reg σ ob own hob hown
        B C y hy ho hc dim (imm y hy)).2.2 u).mp hu) v
  have window : ob.target ∩ (ob.symm : X → M) ⁻¹' own.source ∈ 𝓝 z :=
    (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨B.inside hz,overlap⟩
  have smoothBack := maximalTransition_contDiffOn hown hob
  have inRoom : back ⁻¹' C.domain ∈ 𝓝 z :=
    (smoothBack.continuousOn.continuousAt window).preimage_mem_nhds (C.openDomain.mem_nhds reached)
  refine ⟨?_,(localError z hz overlap reached).2⟩
  filter_upwards [B.openDomain.mem_nhds hz,window,inRoom] with y hy ho hc
  exact (localError y hy ho.2 hc).1

/-- The ordinary test at a charged room and the selected raw word may use
different charts, frames and stress metrics. Their exact discrepancy on a
common observation neighborhood only sees the raw row's spatial variation.
All geometry on the observing side comes from the same raw word. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_raw_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype J] [DecidableEq J]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    («D» : MixedIntegerWord Key ι S F n q) (N : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ : ℝ)
    (raw : «D».Raw tensor β basis (site.chart «D».source) site.G site.slope site.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ N)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let rawProj := fun x ↦ metricKernelProjection («D».H x) («D».B x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse («D».H x) («D».B x)
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ v : («D».B «D».center).ker,
      let error := fun x ↦ transport x (rawProj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((«D».B x-«D».B «D».center) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖«D».B z-«D».B «D».center‖*‖v.val‖ := by
  intro ob own C back transport rawProj ownProj inv z hz overlap reached v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun v : Y ↦ (site.scale:ℝ)⁻¹ • v) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have physical := (reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn
  have rows : ContDiffOn ℝ ∞ «D».B «D».domain := by
    apply (physicalMaterialShapeRow_smooth tensor site.slope (site.G ∘ (ob.symm : X → M))
      «D».frame «D».strength raw.rowSmooth).congr
    intro y hy
    exact PhysicalRowReading.eq_material (j:=tensor) (μ:=site.slope) (G:=site.G ∘ (ob.symm : X → M))
      (frame:=«D».frame) (strength:=«D».strength) (B:=«D».B) (raw.shape y hy)
      (physical.contDiffAt (ob.open_target.mem_nhds (raw.inChart hy)))
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := «D».domain, openDomain := raw.openDomain, inside := raw.inChart,
      support := ∅, compact := isCompact_empty, buffered := empty_subset _,
      stress := tensor, metric := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv,
      row := «D».B, frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := 0,
      metricSmooth := contDiffOn_const, rowSmooth := rows, frameSmooth := raw.frameSmooth.clm_comp raw.strengthSmooth,
      forcingSmooth := contDiffOn_const, positive := fun _ _ _ hn ↦ real_inner_self_pos.mpr hn,
      onto := raw.surj, vanishes := fun _ _ _ ↦ rfl, normal := raw.normal, shape := raw.shape }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have localError := normal_room_projection_germ reg hob hown actual C «D».H met raw.positive dim
    raw.immersion z hz overlap reached «D».center v
  simpa only [actual,sameStress] using localError

#print axioms CriticalEmbedding.Endpoint.charged_room_raw_projection_germ

/-- The physical column budget counts every row derivative on the same
segment. Converting the coordinate readings to the material operator uses
only the stress identification and the Euclidean coordinate equivalence. -/
private theorem physical_row_variation_from_columns
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (op : IsOpen Ω) {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (positive : 0 < ell) (first : 1 ≤ N) {K : Set X} (convex : Convex ℝ K)
    (interior : K ⊆ Ω) (priced : K ⊆ Z) {c z : X} (hc : c ∈ K) (hz : z ∈ K) :
    let row := physicalMaterialShapeRow tensor μ G frame strength
    let coord := (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap
    ‖row z-row c‖ ≤ ‖coord‖*‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖ := by
  intro row coord
  let read := integerFeedbackStressRead tensor
  let col := fun k : Fin q ↦ normalizedNormalShapeRow μ G (physicalShapeColumns frame strength k)
  have total (y : X) (hy : y ∈ K) :
      (∑ k : Fin q, ell*‖fderiv ℝ (col k) y‖) ≤ R₀*Δ := by
    simpa only [col,pow_one,norm_iteratedFDeriv_one] using geo.rows 1 le_rfl first y (priced hy)
  have nn : 0 ≤ R₀*Δ :=
    (Finset.sum_nonneg (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) z)))).trans (total z hz)
  have rateNN : 0 ≤ R₀*Δ/ell := div_nonneg nn positive.le
  have varies (k : Fin q) : ‖col k z-col k c‖ ≤ (R₀*Δ/ell)*‖z-c‖ := by
    apply convex.norm_image_sub_le_of_norm_fderiv_le _ _ hc hz
    · intro y hy
      exact ((geo.components k).contDiffAt (op.mem_nhds (interior hy))).differentiableAt (by simp)
    · intro y hy
      apply (le_div_iff₀ positive).2
      rw [mul_comm]
      exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) y)))
        (Finset.mem_univ k)).trans (total y hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let tab := fun x : X ↦ fun k : Fin q ↦ read (col k x) v
  have coords : ‖tab z-tab c‖ ≤ ‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    change ‖read (col k z) v-read (col k c) v‖ ≤ _
    rw [←ContinuousLinearMap.sub_apply,←map_sub]
    exact ((read (col k z-col k c)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((read.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (varies k) (norm_nonneg _))) (norm_nonneg _))
  change ‖coord (tab z)-coord (tab c)‖ ≤ _
  rw [←map_sub]
  calc
    _ ≤ ‖coord‖*‖tab z-tab c‖ := coord.le_opNorm _
    _ ≤ ‖coord‖*(‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖) := mul_le_mul_of_nonneg_left coords (norm_nonneg _)
    _ = _ := by dsimp only [read]; ring

/-- Before selecting any determinant or solving a word, the actual divided
normal geometry of the observing cell already transports the same tests to a
charged owner. The price of the discrepancy keeps the row difference explicit. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (o : ι)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (openΩ : IsOpen Ω) (inside : Ω ⊆ (site.chart o).target)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart o).symm : X → M)) frame strength
      Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart o
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) frame strength
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let proj := fun x ↦ metricKernelProjection met (row x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    ∀ z ∈ Ω, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (row c).ker),
      let error := fun x ↦ transport x (proj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((row x-row c) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ Ω → K ⊆ Z → c ∈ K → z ∈ K →
          ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*
              ‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖)*‖v.val‖ := by
  intro ob own C row back transport proj ownProj inv z hz overlap reached c v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a : Y ↦ (site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := Ω, openDomain := openΩ, inside := inside, support := ∅, compact := isCompact_empty,
      buffered := empty_subset _, stress := tensor, metric := fun _ ↦ met, row := row,
      frame := fun x ↦ (frame x).comp (strength x), forcing := 0, metricSmooth := contDiffOn_const,
      rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth, forcingSmooth := contDiffOn_const,
      positive := fun _ _ a ha ↦ by simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside a ha,
      onto := geo.onto, vanishes := fun _ _ _ ↦ rfl, normal := geo.normal, shape := geo.reading }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have result := normal_room_projection_germ reg hob hown actual C (fun _ ↦ met) met actual.positive dim
    geo.immersion z hz overlap reached c v
  refine ⟨by simpa only [actual,sameStress] using result.1,?_,?_⟩
  · simpa only [actual,sameStress] using result.2
  · intro hell first K convex interior priced hc hzK
    have drift := physical_row_variation_from_columns tensor site.slope (site.G ∘ (ob.symm : X → M))
      frame strength openΩ geo hell first convex interior priced hc hzK
    have original : ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ := by
      simpa only [actual,sameStress] using result.2
    exact original.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left drift (by positivity)) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ

/-- Pull both stress duals of the complete selected source to the solving
chart. The mask is the same function of the material point in both charts. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_rows_in_owner_chart
    {S F ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key ι n M)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (k : Fin 3) (mask : M → ℝ) («D» : MixedIntegerWord Key ι S F n q)
    (inside : «D».domain ⊆ (site.chart «D».source).target) (owner : ι) :
    let L := site.withMaterialPhases phase wave
    let ob := site.chart «D».source
    let own := site.chart owner
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let W := «D».withFoldedSource tensor L U V Z k (mask ∘ (ob.symm : X → M))
    let DW := ({«D» with source := owner} : MixedIntegerWord Key ι S F n q)
    let O := DW.withFoldedSource tensor L U V Z k (mask ∘ (own.symm : X → M))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source →
      let T := meanObserverStressMap tensor tensor (fderiv ℝ back z)
      W.forcing.1 z = (O.forcing.1 (back z)).comp T ∧
        W.forcing.2 z = (O.forcing.2 (back z)).comp T := by
  intro L ob own back W DW O z hz hit T
  have target : back z ∈ own.target := own.map_source hit
  have samePoint : own.symm (back z) = ob.symm z := own.left_inv hit
  let KU := U.carriers (L.phase owner) (L.wavelength owner)
  let KV := V.carriers (L.phase owner) (L.wavelength owner)
  let KZ := Z.carriers (L.phase owner) (L.wavelength owner)
  have self : ((own : M → X) ∘ (own.symm : X → M)) =ᶠ[𝓝 (back z)] id :=
    (show EqOn ((own : M → X) ∘ (own.symm : X → M)) id own.target from
      fun _ h ↦ own.right_inv h).eventuallyEq_of_mem (own.open_target.mem_nhds target)
  have jac (u : X) : fderiv ℝ ((own : M → X) ∘ (own.symm : X → M)) (back z) u = u := by
    rw [self.fderiv_eq,fderiv_id] <;> rfl
  have principal (u v : X) :
      integerReturnPrincipal tensor W.forcing u v z =
        integerReturnPrincipal tensor O.forcing (fderiv ℝ back z u) (fderiv ℝ back z v) (back z) := by
    have raw := «D».withFoldedSource_reads tensor site phase wave U V Z k (mask ∘ (ob.symm : X → M))
      inside owner z hz hit u v
    have material := quarticFoldedSourceRows_principal tensor KU KV KZ own own «D».label k
      (mask ∘ (own.symm : X → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)
    change integerReturnPrincipal tensor W.forcing u v z =
      (mask (ob.symm z) : ℂ)*(foldedIntegerSource (L.forcing U V Z k owner (fderiv ℝ back z u)
        (fderiv ℝ back z v) (back z)) «D».label + foldedIntegerSource (L.forcing U V Z k owner
        (fderiv ℝ back z v) (fderiv ℝ back z u) (back z)) «D».label)/2 at raw
    apply raw.trans
    symm
    simpa only [jac,Function.comp_apply,own.right_inv target,samePoint] using material
  constructor
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_re] using congrArg Complex.re (principal u v)
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_im] using congrArg Complex.im (principal u v)

#print axioms CriticalEmbedding.Endpoint.folded_rows_in_owner_chart

/-- On a common observation neighborhood the actual folded half-source on
the raw word splits into the owner's ordinary tested source and the priced
projection error. The register, mask, and both lower-field quadratures are
the same even when the owner and solving chart identifiers differ. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_half_source_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : M → ℝ) (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    {samples : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain samples ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) «D».frame «D».strength
    let P := fun x ↦ metricKernelProjection met (row x)
    let P₁ := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade (mask ∘ (ob.symm : X → M))
    let O := ({«D» with source := owner i.val} : MixedIntegerWord Key ι S F n q).withFoldedSource tensor L U V Z grade
      (mask ∘ (own.symm : X → M))
    let half := fun x ↦ (2:ℂ)⁻¹ • ((Complex.ofRealCLM.comp (O.forcing.1 (back x))) +
      Complex.I • (Complex.ofRealCLM.comp (O.forcing.2 (back x))))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ (E₀.collarEquation R i).domain →
      ∀ c (v : (row c).ker),
        let raw := fun x ↦ (((W.forcing.1 x (P x v.val):ℝ):ℂ)+Complex.I*((W.forcing.2 x (P x v.val):ℝ):ℂ))/2
        let principal := fun x ↦ half x (P₁ x (T x v.val))
        (raw =ᶠ[𝓝 z] fun x ↦ principal x-half x (P₁ x (T x (inv x ((row x-row c) v.val))))) ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ «D».domain → K ⊆ samples → c ∈ K → z ∈ K →
          ‖raw z-principal z‖ ≤ ‖half z‖*(‖P₁ z‖*‖T z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*‖integerFeedbackStressRead tensor‖*
              (R₀*Δ/ell)*‖z-c‖)*‖v.val‖) := by
  intro ob own back T row P P₁ inv L W O half z hz hit live c v raw principal
  have pulled (x : X) (hx : x ∈ «D».domain) (ho : ob.symm x ∈ own.source) :
      raw x = half x (T x (P x v.val)) := by
    obtain ⟨re,im⟩ := Endpoint.folded_rows_in_owner_chart tensor site phase wave U V Z grade mask «D» inside
      (owner i.val) x hx ho
    change W.forcing.1 x = (O.forcing.1 (back x)).comp (T x) at re
    change W.forcing.2 x = (O.forcing.2 (back x)).comp (T x) at im
    dsimp only [raw]
    rw [re,im]
    simp only [half,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  obtain ⟨germ,_,price⟩ := Endpoint.charged_room_carrier_projection_germ R E₀ i «D».source «D».frame «D».strength
    op inside geo dim z hz hit live c v
  have visible := (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨inside hz,hit⟩
  constructor
  · filter_upwards [op.mem_nhds hz,visible,germ] with x hx ho compare
    rw [pulled x hx ho.2]
    change T x (P x v.val)-P₁ x (T x v.val) = -P₁ x (T x (inv x ((row x-row c) v.val))) at compare
    rw [sub_eq_iff_eq_add.mp compare,map_add,map_neg]
    dsimp only [principal]
    abel
  · intro hell first K convex interior priced hc hzK
    rw [pulled z hz hit]
    change ‖half z (T z (P z v.val))-half z (P₁ z (T z v.val))‖ ≤ _
    rw [←map_sub]
    exact ((half z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (price hell first K convex interior priced hc hzK) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_folded_half_source_germ

/-- Place the real and imaginary normal displacements of the registered
folded word on its true support. Their divided metric variation recovers
the complete row-space reading, with the original stress metric and the
same material character in both quadratures. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_normal_positions
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : X → ℝ) (N : ℕ)
    (native : MixedWordNativeSource tensor «D» (site.withMaterialPhases phase wave) U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (compact : IsCompact «D».outerBody) (buffer : «D».outerBody ⊆ «D».domain)
    (small : site.amplitude^«D».exponent ≤ 1)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain «D».samples ell Δ N cG G₀ R₀ R_B F₀ E₁) :
    let e := site.chart «D».source
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade mask
    let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
    let B := physicalMaterialShapeRow tensor site.slope (site.G ∘ (e.symm : X → M)) «D».frame «D».strength
    let P := fun y ↦ metricKernelProjection met (B y)
    let rhs := fun (im : Bool) (y : X) ↦ if im then
      (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
      (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
    let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
        ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
    ContDiffOn ℝ ∞ a «D».domain →
    ∃ mode : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField ∧
      tsupport mode.realField ⊆ e.symm '' W.body ∧ tsupport mode.imagField ⊆ e.symm '' W.body ∧
      (∀ y ∈ «D».domain, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
        mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true) ∧
      ∀ y ∈ «D».domain, ∀ u v : X,
        let t := tensor.symm (symmetricSquareProduct X u v)
        let full := ((W.forcing.1 y t : ℝ):ℂ)+Complex.I*((W.forcing.2 y t : ℝ):ℂ)
        let ker := ((W.forcing.1 y (P y t) : ℝ):ℂ)+Complex.I*((W.forcing.2 y (P y t) : ℝ):ℂ)
        let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
        ((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ) = a y*(full-ker) := by
  classical
  intro e L W a B P rhs ν reg
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (site.amplitude^«D».exponent)) N «D».seed W.forcing at input
  have sub : W.body ⊆ «D».outerBody := mixedWordBody_subset W.forcing compact.isClosed input.2.2.1
  have cc : IsCompact W.body := compact.of_isClosed_subset isClosed_closure sub
  have positive (s : S) (hs : s ≠ 0) : 0 < met s s := by
    simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside s hs
  have re : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) «D».domain := Complex.reCLM.contDiff.comp_contDiffOn reg
  have im : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) «D».domain := Complex.imCLM.contDiff.comp_contDiffOn reg
  let C (b : Bool) : NormalMeanChart S q site.G e site.slope :=
    { domain := «D».domain, openDomain := op, inside := inside, support := W.body, compact := cc,
      buffered := sub.trans buffer, stress := tensor, metric := fun _ ↦ met, row := B,
      frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := rhs b,
      metricSmooth := contDiffOn_const, rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth,
      forcingSmooth := by
        cases b
        · exact (re.smul input.1).sub (im.smul input.2.1)
        · exact (im.smul input.1).add (re.smul input.2.1)
      positive := fun _ _ ↦ positive, onto := geo.onto, normal := geo.normal, shape := geo.reading,
      vanishes := by
        intro x hx off
        obtain ⟨h₁,h₂⟩ := mixedWordBody_exterior W.forcing hx off
        cases b <;> simp [rhs,h₁,h₂] }
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  obtain ⟨realField,rs,rg⟩ := (C false).exists_placed atlas
  obtain ⟨imagField,isupp,ig⟩ := (C true).exists_placed atlas
  let output : QuarticModeField n M := ⟨realField.field,imagField.field,realField.smooth⟩
  refine ⟨output,imagField.smooth,rs,isupp,fun y hy ↦ ⟨rg y hy,ig y hy⟩,?_⟩
  intro y hy u v t full ker strain
  have rread := (C false).strain atlas smooth site.slope_ne hy (rg y hy) u v
  have iread := (C true).strain atlas smooth site.slope_ne hy (ig y hy) u v
  change strain output.realField = rhs false y t-rhs false y (P y t) at rread
  change strain output.imagField = rhs true y t-rhs true y (P y t) at iread
  rw [rread,iread]
  apply Complex.ext <;> simp [rhs,full,ker,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms CriticalEmbedding.Endpoint.charged_folded_normal_positions

/-- The doubled charged primary has a placed normal component at its true
wavelength. The carrier and its transition price are read on the closed
folded body of the same registered material. The remaining principal is
exactly the projection tested by the ordinary tangential inverse. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (m : ℕ)
    (H₀ R₀ R_B F₀ E₀ V T : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) (owner : M → «ι») {H : «ι» → Type*}
      {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
      {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
      (E : ReachedGaussianPartition R) (i : ↥E.labels) («D» : MixedIntegerWord Key «ι» S F n q)
      (U : MixedPhysicalWeight Key n M) (src : Fin U.weight.count → FixedGaussianMaterial site)
      (other : Key → M → ℝ) (later : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let phase := chargedPhaseRegister src other
      let wave := chargedWaveRegister U.weight.count b later
      let L := site.withMaterialPhases phase wave
      let W := «D».withFoldedSource tensor L U U U 0 mask
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
        (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        (W.forcing.1 x t : ℂ)+Complex.I*(W.forcing.2 x t:ℂ)-
          ((W.forcing.1 x (P x t):ℂ)+Complex.I*(W.forcing.2 x (P x t):ℂ))
      let value := K*max 0 «D».seed
      «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      (∀ l, U.label l=Finsupp.single (.inl l.val : Key) 1) →
      ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ‖(geometry slot).2.2‖ ≤ V → site.transition (m+1) ≤ T →
      MixedWordNativeSource tensor «D» L U U U 0 (m+1) mask → IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 → ∀ cG G₀ : ℝ,
      PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b (m+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  obtain ⟨K,hK,buy⟩ := Endpoint.exists_charged_double_of_positive_rows
    (n:=n) (q:=q) (M:=M) tensor met positive m R₀ R_B F₀ E₀ V T hR hinv hF hE hV hT
  refine ⟨K,hK,?_⟩
  intro F «ι» _ _ _ site owner H law body r R E i «D» U src other later mask slot e w b phase wave
    L W G B P a rhs ν principal value label named cover geometry layout bounded transition
    native op inside sample compact buffer seen small cG G₀ geo _
  exact buy site «D» U src other later mask slot label named cover geometry layout bounded transition
    native op inside sample compact buffer seen small cG G₀ geo

#print axioms CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode

section PaidWideOrdinaryOffsets

open Metric
local notation "OffsetPos" => {t : ℝ // 0 < t}
variable {VG : Type} [NormedAddCommGroup VG] [InnerProductSpace ℝ VG] [FiniteDimensional ℝ VG]
  {dim₀ : ℕ}

/-- Before cutting, subtract the center value of the actual coefficient. The
zero-order estimate is from the same derivative ticket on the whole segment,
not from an assumed global bound on the coefficient. -/
private theorem charged_centered_difference_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set X} (ho : IsOpen O) (c : X) (b : OffsetPos)
    (sub : closedBall c (b:ℝ) ⊆ O)
    {N : ℕ} (f : X → V) (reg : ContDiffOn ℝ ∞ f O) {K : ℝ}
    (cost : ForcingJet N b O (closedBall c (b:ℝ)) (fderiv ℝ f) K) :
    ForcingJet (N+1) b O (closedBall c (b:ℝ)) (fun z ↦ f z-f c) ((b:ℝ)*K) := by
  have sf : ContDiffOn ℝ ∞ (fun z ↦ f z-f c) O := reg.sub contDiffOn_const
  refine ⟨sf,sf.of_le (by simp),mul_nonneg b.property.le cost.budget.2.1,?_⟩
  intro k hk x hx
  cases k with
  | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      have hg := (convex_closedBall c (b:ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (reg.contDiffAt (ho.mem_nhds (sub hy))).differentiableAt (by simp))
        (fun y hy ↦ by
          simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
            cost.budget.2.2 0 (Nat.zero_le _) y hy)
        (mem_closedBall_self b.property.le) hx
      exact hg.trans (by rw [mul_comm (b:ℝ) K]; exact
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using mem_closedBall.mp hx)
          cost.budget.2.1)
  | succ k =>
      have hf := (reg.contDiffAt (ho.mem_nhds (sub hx))).of_le
        (by simp : ((k+1:ℕ):ℕ∞ω) ≤ ∞)
      change (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (f-(fun _ : X ↦ f c)) x‖ ≤ _
      rw [iteratedFDeriv_sub_apply hf contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega : k+1≠0) (f c),Pi.zero_apply,sub_zero,
        ← norm_iteratedFDeriv_fderiv]
      calc
        _ = (b:ℝ)*((b:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cost.budget.2.2 k (by omega) x hx) b.property.le

/-- The first difference of the actual derivative prices the second
centered deficit. The affine jet is retained separately for the native solve. -/
private theorem charged_centered_affine_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set X} (ho : IsOpen O) (c : X) (b : OffsetPos)
    (sub : closedBall c (b:ℝ) ⊆ O)
    {N : ℕ} (f : X → V) (reg : ContDiffOn ℝ ∞ f O) {K : ℝ}
    (cost : ForcingJet N b O (closedBall c (b:ℝ)) (fderiv ℝ (fderiv ℝ f)) (K/(b:ℝ))) :
    let R := fun x ↦ f x-f c-fderiv ℝ f c (x-c)
    EqOn (fderiv ℝ R) (fun x ↦ fderiv ℝ f x-fderiv ℝ f c) O ∧
    ForcingJet (N+2) b O (closedBall c (b:ℝ)) R ((b:ℝ)*K) := by
  intro R
  have sf := reg.fderiv_of_isOpen ho (by simp)
  have first := charged_centered_difference_jet ho c b sub (fderiv ℝ f) sf cost
  have first' : ForcingJet (N+1) b O (closedBall c (b:ℝ))
      (fun x ↦ fderiv ℝ f x-fderiv ℝ f c) K := by
    rw [show (b:ℝ)*(K/(b:ℝ))=K by field_simp [b.property.ne']] at first
    exact first
  have affreg : ContDiff ℝ ∞ (fun x : X ↦ fderiv ℝ f c (x-c)) :=
    (fderiv ℝ f c).contDiff.comp (contDiff_id.sub contDiff_const)
  have regR : ContDiffOn ℝ ∞ R O := (reg.sub contDiffOn_const).sub affreg.contDiffOn
  have co : EqOn (fderiv ℝ R) (fun x ↦ fderiv ℝ f x-fderiv ℝ f c) O := by
    intro x hx
    have dh := (reg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have affine : HasFDerivAt (fun y ↦ fderiv ℝ f c (y-c)) (fderiv ℝ f c) x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (fderiv ℝ f c).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    exact ((dh.hasFDerivAt.sub_const (f c)).sub affine).fderiv
  have returned := charged_centered_difference_jet ho c b sub R regR
    (ForcingJet.congr ho sub first' co)
  have zero : R c = 0 := by simp [R]
  rw [zero] at returned
  exact ⟨co, by simpa only [sub_zero] using returned⟩


/-- Buy the ordinary remainder on its actual observation window. The global
coefficients used for the oscillator estimate are the compactly supported
deficits, not the raw coefficients or an unbounded affine extension. -/
private theorem ordinary_localized_offset_smooth
    (c:X) (d m:ℝ) (A:X→ℂ) (dir:Fin n→X→ℂ) (Γ:X→ℂ) (f:SchwartzMap X ℂ)
    (sa:ContDiff ℝ ∞ A) (sd:∀ i,ContDiff ℝ ∞ (dir i)) (sg:ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (ordinaryOffsetRemainder d m c A dir Γ f) := by
  let x : X → X := fun y ↦ c+d • y
  have smoothX : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  have second : ContDiff ℝ ∞ (materialSecondDifference d c A) :=
    (((sa.comp smoothX).sub contDiff_const).sub ((fderiv ℝ A c).contDiff.const_smul d)).const_smul _
  have directions (i:Fin n) : ContDiff ℝ ∞ (materialFirstDifference d c (dir i)) :=
    (((sd i).comp smoothX).sub contDiff_const).const_smul _
  let g : X → X →L[ℝ] ℂ := fderiv ℝ (f:X→ℂ)
  have gs : ContDiff ℝ ∞ g := f.smooth'.fderiv_right (by simp)
  have phase : ContDiff ℝ ∞ (fun y ↦ (Complex.I*(m:ℂ))*materialSecondDifference d c A y*f y) :=
    (contDiff_const.mul second).mul f.smooth'
  have drift := (sg.comp smoothX).mul f.smooth'
  have gradient : ContDiff ℝ ∞ (fun y : X ↦ ∑ i : Fin n,
      materialFirstDifference d c (dir i) y * g y (EuclideanSpace.single i (1:ℝ))) :=
    ContDiff.sum (s:=Finset.univ) fun i _ ↦ (directions i).mul (gs.clm_apply contDiff_const)
  exact contDiff_const.mul ((phase.add gradient).add drift)

private theorem charged_ordinary_offset_rectangle
    {O I : Set X} (ho : IsOpen O) (hi : IsOpen I)
    (c : X) (b : OffsetPos) (hc : c ∈ I) (sub : closedBall c (b:ℝ) ⊆ O)
    (d m : ℝ) (hd : 0 < d) (fit : d ≤ (b:ℝ)) (unit : (b:ℝ) ≤ 1)
    (J : ℕ) (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ)
    (Areg : ContDiffOn ℝ ∞ A O) (dreg : ∀ i, ContDiffOn ℝ ∞ (dir i) O)
    (κ : X → ℝ) (C K : ℝ) (nn : 0 ≤ K)
    (tail : tsupport κ ⊆ closedBall c (b:ℝ)) (flat : ∀ x ∈ I, κ x = 1)
    (cut : ForcingJet (J+2) b O (closedBall c (b:ℝ)) κ C)
    (ahead : ForcingJet J b O (closedBall c (b:ℝ)) (fderiv ℝ (fderiv ℝ A)) (K/(b:ℝ)))
    (directions : ∀ i, ForcingJet J b O (closedBall c (b:ℝ)) (fderiv ℝ (dir i)) K)
    (connection : ForcingJet J b O (closedBall c (b:ℝ)) Γ (K/(b:ℝ)))
    (f : SchwartzMap X ℂ) {k l : ℕ} (hk : k ≤ J) (hl : l ≤ J)
    (y : X) (hy : c+d • y ∈ I) :
    let price := (2:ℝ)^(J+2)*C*K
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (ordinaryOffsetRemainder d m c A dir Γ f) y‖ ≤
      (d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^l*price*ordinarySchwartzRectangle n J f := by
  intro price
  let R := fun x : X ↦ A x-A c-fderiv ℝ A c (x-c)
  let B := fun (i : Fin n) (x : X) ↦ dir i x-dir i c
  let A' := fun x : X ↦ κ x • R x
  let dir' := fun (i : Fin n) (x : X) ↦ κ x • B i x
  let Γ' := fun x : X ↦ κ x • Γ x
  have hn := cut.budget.2.1
  have hp : 0 ≤ price := mul_nonneg (mul_nonneg (by positivity) hn) nn
  have hcO : c ∈ O := sub (mem_closedBall_self b.property.le)
  have lower (j : ℕ) (hj : j ≤ J+2) : ForcingJet j b O (closedBall c (b:ℝ)) κ C :=
    ⟨cut.smooth,cut.smooth.of_le (by simp),hn,
      fun k hk x hx ↦ cut.budget.2.2 k (hk.trans hj) x hx⟩
  obtain ⟨dR,locA⟩ := charged_centered_affine_jet ho c b sub A Areg ahead
  have ga : ForcingJet (J+2) b univ univ A' (price*(b:ℝ)) := by
    have out := ForcingJet.global_product ho sub tail cut locA
    convert out using 1 <;> dsimp only [price] <;> ring
  have gd (i : Fin n) : ForcingJet (J+1) b univ univ (dir' i) (price*(b:ℝ)) := by
    have out := ForcingJet.global_product ho sub tail (lower (J+1) (by omega))
      (charged_centered_difference_jet ho c b sub (dir i) (dreg i) (directions i))
    refine out.increase ?_
    calc
      _ ≤ (2:ℝ)^(J+2)*C*((b:ℝ)*K) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hn)
        (mul_nonneg b.property.le nn)
      _ = _ := by dsimp only [price]; ring
  have gg : ForcingJet J b univ univ Γ' (price/(b:ℝ)) := by
    have out := ForcingJet.global_product ho sub tail (lower J (by omega)) connection
    refine out.increase ?_
    calc
      _ ≤ (2:ℝ)^(J+2)*C*(K/(b:ℝ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hn)
        (div_nonneg nn b.property.le)
      _ = _ := by dsimp only [price]; ring
  have globallyPaid : OrdinaryOffsetCoefficientPrice b J price A' dir' Γ' := by
    refine ⟨?_,?_,fun k hk x ↦ gg.budget.2.2 k hk x (mem_univ x)⟩
    · intro k hk x
      apply (le_div_iff₀ b.property).2
      apply (mul_le_mul_right₀ b.property).mp
      calc
        _ = (b:ℝ)^(k+2)*‖iteratedFDeriv ℝ (k+2) A' x‖ := by rw [pow_add, pow_two]; ring
        _ ≤ _ := ga.budget.2.2 (k+2) (by omega) x (mem_univ x)
    · intro i k hk x
      apply (mul_le_mul_right₀ b.property).mp
      calc
        _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (dir' i) x‖ := by rw [pow_succ]; ring
        _ ≤ _ := (gd i).budget.2.2 (k+1) (by omega) x (mem_univ x)
  have ac : A' c = 0 := by simp [A',R]
  have dc (i : Fin n) : dir' i c = 0 := by simp [dir',B]
  have da : fderiv ℝ A' c = 0 := by
    have same : EqOn A' R I := fun x hx ↦ by simp only [A',flat x hx,one_smul]
    rw [(same.eventuallyEq_of_mem (hi.mem_nhds hc)).fderiv_eq,dR hcO,sub_self]
  have moved : ∀ᶠ z in 𝓝 y, c+d • z ∈ I :=
    (continuous_const.add (continuous_id.const_smul d)).continuousAt.preimage_mem_nhds (hi.mem_nhds hy)
  have germ : ordinaryOffsetRemainder d m c A' dir' Γ' f =ᶠ[𝓝 y]
      ordinaryOffsetRemainder d m c A dir Γ f := by
    filter_upwards [moved] with z hz
    have aHere : A' (c+d • z) = A (c+d • z)-A c-d • fderiv ℝ A c z := by
      simp only [A',R,flat _ hz,one_smul,add_sub_cancel_left,map_smul]
    have dHere (i : Fin n) : dir' i (c+d • z) = dir i (c+d • z)-dir i c := by
      simp only [dir',B,flat _ hz,one_smul]
    have gHere : Γ' (c+d • z) = Γ (c+d • z) := by simp only [Γ',flat _ hz,one_smul]
    simp only [ordinaryOffsetRemainder,materialSecondDifference,materialFirstDifference,
      aHere,dHere,gHere,ac,dc,da,ContinuousLinearMap.zero_apply,sub_zero,smul_zero]
  have smooth := ordinary_localized_offset_smooth c d m A' dir' Γ' f
    (contDiffOn_univ.mp ga.smooth) (fun i ↦ contDiffOn_univ.mp (gd i).smooth)
    (contDiffOn_univ.mp gg.smooth)
  refine ⟨smooth.contDiffAt.congr_of_eventuallyEq germ.symm,?_⟩
  rw [←(germ.iteratedFDeriv ℝ l).eq_of_nhds]
  exact ordinaryOffsetRemainder_rectangle c d b m hd fit unit J price hp A' dir' Γ'
    (contDiffOn_univ.mp ga.smooth) (fun i ↦ contDiffOn_univ.mp (gd i).smooth)
    (contDiffOn_univ.mp gg.smooth) globallyPaid f hk hl y


/-- The coefficient for both measured signs. It depends only on the installed
tensor and bought caps, not the sample, center, spatial width or test. -/
def ordinaryWideRoomJetPrice (tensor : VG ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (H D C V ν : ℝ) : ℝ :=
  let column := 2*‖Complex.ofRealCLM‖*‖contractionKernelCovectorOperator tensor.toLinearMap‖*V
  let connection := ‖Complex.ofRealCLM‖*((2:ℝ)^J*C*H)
  column*ν*D+(connection+connection)+∑ i : Fin n, column*‖EuclideanSpace.proj i‖*D

private theorem ordinaryWideRoomJetPrice_nonneg (tensor : VG ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) {H D C V ν : ℝ} (hH : 0≤H) (hD : 0≤D) (hC : 0≤C)
    (hV : 0≤V) (hν : 0≤ν) : 0≤ordinaryWideRoomJetPrice tensor J H D C V ν := by
  unfold ordinaryWideRoomJetPrice
  dsimp only
  have col : 0≤2*‖Complex.ofRealCLM‖*‖contractionKernelCovectorOperator tensor.toLinearMap‖*V := by
    positivity
  have con : 0≤‖Complex.ofRealCLM‖*((2:ℝ)^J*C*H) := by positivity
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg col hν) hD) (add_nonneg con con))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg col (norm_nonneg _)) hD)

private theorem measured_mixed_covector_norm
    (tensor : VG ≃ₗ[ℝ] SymmetricSquare X) (ξ β : StrongDual ℝ X) :
    ‖mixedStressCovector tensor ξ β‖ ≤
      ‖ξ‖*(‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖β‖) := by
  let T := contractionKernelCovectorOperator tensor.toLinearMap
  change ‖ξ.comp (T β)‖ ≤ ‖ξ‖*(‖T‖*‖β‖)
  exact (ξ.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))

/-- Read the two envelope columns on the literal measured kernel, at the
actual center and angle. Its already paid derivative is not obtained by a
new division by the spatial width. -/
private theorem measured_ordinary_jet_at_wide_room
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:X)
    (t:body (P.sheet j) (P.arity j)) (q:(N₁.row c).ker)
    (sign:ℝ) (unitSign:|sign|=1) {O Z:Set X} (op:IsOpen O) (inside:Z⊆O)
    (b:{s:ℝ // 0<s}) (J:ℕ) (H D C V ν:ℝ) :
    let field := P.original j
    let point := (c,field.offset c+P.samplingRadius • t.val)
    let β := field.angular.right point
    let proj := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x)
    let G := F₁ ∘ (chart.symm : X → M)
    let slot := fun i : Fin 2 ↦ homogeneousStress N₁.stress G
      (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i))
    ForcingJet J b O Z proj H → ForcingJet (J+1) b O Z (fderiv ℝ proj) D →
    (∀ i, ForcingJet J b O Z (slot i) (C/(b:ℝ))) →
    ‖β‖≤V → ‖field.frequency point‖≤ν →
    let sym := P.ordinaryOffsetSymbols j c t q sign
    let K := ordinaryWideRoomJetPrice N₁.stress J H D C V ν*‖q.val‖
    ContDiffOn ℝ ∞ sym.1 O ∧ (∀ i, ContDiffOn ℝ ∞ (sym.2.1 i) O) ∧
    0≤K ∧
      ForcingJet J b O Z (fderiv ℝ (fderiv ℝ sym.1)) (K/(b:ℝ)) ∧
      (∀ i, ForcingJet J b O Z (fderiv ℝ (sym.2.1 i)) K) ∧
      ForcingJet J b O Z sym.2.2 (K/(b:ℝ)) := by
  intro field point β proj G slot pj dp cov right frequency sym K
  let eval : (VG →L[ℝ] VG) →L[ℝ] VG := ContinuousLinearMap.apply ℝ VG q.val
  let R (ζ : StrongDual ℝ X) : VG →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (mixedStressCovector N₁.stress ζ (β 0)) +
      (Complex.I*(sign:ℂ)) • Complex.ofRealCLM.comp (mixedStressCovector N₁.stress ζ (β 1))
  let post (ζ : StrongDual ℝ X) :
      (X →L[ℝ] VG →L[ℝ] VG) →L[ℝ] (X →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ X (VG →L[ℝ] VG) ℂ ((R ζ).comp eval)
  let letter (ζ : StrongDual ℝ X) := (R ζ).comp eval ∘ proj
  have regular (ζ : StrongDual ℝ X) : ContDiffOn ℝ ∞ (letter ζ) O :=
    ((R ζ).comp eval).contDiff.comp_contDiffOn pj.smooth
  have dirPrice (ζ : StrongDual ℝ X) :
      ForcingJet (J+1) b O Z (fderiv ℝ (letter ζ)) (‖post ζ‖*D) := by
    apply ForcingJet.congr op inside (ForcingJet.linear op inside (post ζ) dp)
    intro x hx
    exact fderiv_comp x (((R ζ).comp eval).differentiableAt)
      ((pj.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  have ca : sym.1 = letter (field.frequency point) := rfl
  have cd (i : Fin n) : sym.2.1 i = letter (EuclideanSpace.proj i) := rfl
  let symbolPrice := ‖post (field.frequency point)‖*D
  have symbolPaid : ForcingJet (J+1) b O Z (fderiv ℝ sym.1) symbolPrice := by
    rw [ca]; exact dirPrice (field.frequency point)
  have ah : ForcingJet J b O Z (fderiv ℝ (fderiv ℝ sym.1)) (symbolPrice/(b:ℝ)) := by
    apply ForcingJet.derivative op symbolPaid.smooth
      (div_nonneg symbolPaid.budget.2.1 b.property.le)
    intro k hk x hx
    apply (le_div_iff₀ b.property).2
    calc
      _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (fderiv ℝ sym.1) x‖ := by
        rw [norm_iteratedFDeriv_fderiv,pow_succ]; ring
      _ ≤ _ := symbolPaid.budget.2.2 (k+1) (by omega) x hx
  let scalar : Fin 2 → (VG →L[ℝ] ℝ) →L[ℝ] (VG →L[ℝ] ℂ) :=
    ![ContinuousLinearMap.compL ℝ VG ℝ ℂ Complex.ofRealCLM,
       ContinuousLinearMap.compL ℝ VG ℝ ℂ ((Complex.I*(sign:ℂ)) • Complex.ofRealCLM)]
  have fieldPay := ForcingJet.linear op inside eval pj
  let connection (i : Fin 2) : ℝ := ‖scalar i‖*((2:ℝ)^J*C*(‖eval‖*H))
  have oneRow (i : Fin 2) : ForcingJet J b O Z
      (fun x ↦ scalar i (slot i x) (eval (proj x))) (connection i/(b:ℝ)) := by
    have read := ForcingJet.linear op inside (scalar i) (cov i)
    have product := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (VG →L[ℝ] ℂ))
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=VG →L[ℝ] ℂ)) read fieldPay
    refine product.increase (le_of_eq ?_)
    dsimp only [connection]; ring
  let GPrice := connection 0+connection 1
  have gamma : ForcingJet J b O Z sym.2.2 (GPrice/(b:ℝ)) := by
    have both := ForcingJet.add op inside (oneRow 0) (oneRow 1)
    rw [←add_div] at both
    exact both
  let raw := symbolPrice+GPrice+∑ i : Fin n, ‖post (EuclideanSpace.proj i)‖*D
  have dpn := dp.budget.2.1
  have extra : 0≤∑ i : Fin n, ‖post (EuclideanSpace.proj i)‖*D :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) dpn
  have cb : 0≤C := by
    have h := (le_div_iff₀ b.property).mp (cov 0).budget.2.1
    simpa only [zero_mul] using h
  have gn (i : Fin 2) : 0≤connection i :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) cb)
      (mul_nonneg (norm_nonneg _) pj.budget.2.1))
  have gp : 0≤GPrice := add_nonneg (gn 0) (gn 1)
  have sp : 0≤symbolPrice := symbolPaid.budget.2.1
  have sg : ‖Complex.I*(sign:ℂ)‖=1 := by
    rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,unitSign,one_mul]
  have vNN := (norm_nonneg β).trans right
  have νNN := (norm_nonneg (field.frequency point)).trans frequency
  let col := 2*‖Complex.ofRealCLM‖*‖contractionKernelCovectorOperator N₁.stress.toLinearMap‖*V
  let gamma := ‖Complex.ofRealCLM‖*((2:ℝ)^J*C*H)
  have colNN : 0≤col := by dsimp only [col]; positivity
  have boundβ (i : Fin 2) : ‖β i‖≤V := (norm_le_pi_norm β i).trans right
  have normEval : ‖eval‖ ≤ ‖q.val‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖z q.val‖≤‖q.val‖*‖z‖
    exact (z.le_opNorm q.val).trans_eq (mul_comm _ _)
  have oneMixed (ζ : StrongDual ℝ X) (i : Fin 2) :
      ‖Complex.ofRealCLM.comp (mixedStressCovector N₁.stress ζ (β i))‖ ≤
        ‖Complex.ofRealCLM‖*(‖ζ‖*
          (‖contractionKernelCovectorOperator N₁.stress.toLinearMap‖*V)) := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (measured_mixed_covector_norm N₁.stress ζ (β i)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (boundβ i) (norm_nonneg _)) (norm_nonneg _))
  have readR (ζ : StrongDual ℝ X) : ‖R ζ‖≤col*‖ζ‖ := by
    dsimp only [R,col]
    apply (norm_add_le _ _).trans
    rw [norm_smul,sg,one_mul]
    have h := add_le_add (oneMixed ζ 0) (oneMixed ζ 1)
    apply h.trans
    exact le_of_eq (by ring)
  have readPost (ζ : StrongDual ℝ X) : ‖post ζ‖≤col*‖ζ‖*‖q.val‖ := by
    calc
      ‖post ζ‖ ≤ ‖ContinuousLinearMap.compL ℝ X (VG →L[ℝ] VG) ℂ‖*‖(R ζ).comp eval‖ :=
        (ContinuousLinearMap.compL ℝ X (VG →L[ℝ] VG) ℂ).le_opNorm _
      _ ≤ ‖(R ζ).comp eval‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le _ _ _ _)
      _ ≤ ‖R ζ‖*‖eval‖ := (R ζ).opNorm_comp_le eval
      _ ≤ _ := mul_le_mul (readR ζ) normEval (norm_nonneg _) (mul_nonneg colNN (norm_nonneg _))
  have normScalar (i : Fin 2) : ‖scalar i‖ ≤ ‖Complex.ofRealCLM‖ := by
    fin_cases i
    · change ‖ContinuousLinearMap.compL ℝ VG ℝ ℂ Complex.ofRealCLM‖ ≤ ‖Complex.ofRealCLM‖
      exact ((ContinuousLinearMap.compL ℝ VG ℝ ℂ).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le _ _ _ _))
    · change ‖ContinuousLinearMap.compL ℝ VG ℝ ℂ ((Complex.I*(sign:ℂ)) • Complex.ofRealCLM)‖ ≤ _
      apply ((ContinuousLinearMap.compL ℝ VG ℝ ℂ).le_opNorm _).trans
      rw [norm_smul,sg,one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le _ _ _ _)
  have hp (ζ : StrongDual ℝ X) : ‖post ζ‖*D≤(col*‖ζ‖*D)*‖q.val‖ := by
    exact (mul_le_mul_of_nonneg_right (readPost ζ) dpn).trans_eq (by ring)
  have symBound : symbolPrice≤(col*ν*D)*‖q.val‖ := by
    exact (hp _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left frequency colNN) dpn) (norm_nonneg _))
  have gammaBound (i : Fin 2) : connection i≤gamma*‖q.val‖ := by
    dsimp only [connection,gamma]
    apply (mul_le_mul (normScalar i)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right normEval pj.budget.2.1)
        (mul_nonneg (by positivity) cb))
      (mul_nonneg (mul_nonneg (by positivity) cb)
        (mul_nonneg (norm_nonneg _) pj.budget.2.1)) (norm_nonneg _)).trans_eq
    ring
  have rawBound : raw≤K := by
    change symbolPrice+GPrice+(∑ i : Fin n, ‖post (EuclideanSpace.proj i)‖*D) ≤
      (col*ν*D+(gamma+gamma)+(∑ i : Fin n, col*‖EuclideanSpace.proj i‖*D))*‖q.val‖
    simpa only [add_mul,Finset.sum_mul] using
      (add_le_add (add_le_add symBound (add_le_add (gammaBound 0) (gammaBound 1)))
        (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hp (EuclideanSpace.proj i)))
  have aFit : symbolPrice≤raw := by dsimp only [raw]; linarith
  have gFit : GPrice≤raw := by dsimp only [raw]; linarith
  refine ⟨by rw [ca]; exact regular _,fun i ↦ by rw [cd]; exact regular _,
    sp.trans (aFit.trans rawBound),
    ah.increase (div_le_div_of_nonneg_right (aFit.trans rawBound) b.property.le),?_,
    gamma.increase (div_le_div_of_nonneg_right (gFit.trans rawBound) b.property.le)⟩
  intro i
  rw [cd]
  have d₁ := dirPrice (EuclideanSpace.proj i)
  have priceBound : ‖post (EuclideanSpace.proj i)‖*D≤K := by
    have h := Finset.single_le_sum (fun k (_ : k∈Finset.univ) ↦
      mul_nonneg (norm_nonneg (post (EuclideanSpace.proj k))) dpn) (Finset.mem_univ i)
    have adding : (∑ i : Fin n, ‖post (EuclideanSpace.proj i)‖*D)≤raw := by
      dsimp only [raw]; linarith
    exact h.trans (adding.trans rawBound)
  exact ⟨d₁.smooth,d₁.smooth.of_le (by simp),
    le_trans (mul_nonneg (norm_nonneg _) dpn) priceBound,
    fun k hk x hx ↦ (d₁.budget.2.2 k (hk.trans (Nat.le_succ _)) x hx).trans priceBound⟩


/-- The selected original mark supplies both signed remainders on one
already paid wide room. In particular neither the raw coefficients outside
that room nor a different measured kernel are used. -/
theorem MaterialHaarRoom.ordinary_offset_wide_room_rectangles
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:X)
    (t:body (P.sheet j) (P.arity j)) (q:(N₁.row c).ker)
    (b:{s:ℝ // 0<s}) (J:ℕ) (H D C V ν:ℝ) {O I:Set X} (op:IsOpen O) (hi:IsOpen I)
    (hc:c∈I) (inside:Metric.closedBall c (b:ℝ)⊆O)
    (κ:X→ℝ) (Fχ:ℝ) (support:tsupport κ⊆Metric.closedBall c (b:ℝ))
    (flat:∀x∈I,κ x=1) (cut:ForcingJet (J+2) b O (Metric.closedBall c (b:ℝ)) κ Fχ)
    (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1) :
    let field := P.original j
    let point := (c,field.offset c+P.samplingRadius • t.val)
    let β := field.angular.right point
    let proj := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x)
    let G := F₁ ∘ (chart.symm : X → M)
    let slot := fun i : Fin 2 ↦ homogeneousStress N₁.stress G
      (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i))
    let Z := Metric.closedBall c (b:ℝ)
    ForcingJet J b O Z proj H → ForcingJet (J+1) b O Z (fderiv ℝ proj) D →
    (∀ i, ForcingJet J b O Z (slot i) (C/(b:ℝ))) →
    ‖β‖≤V → ‖field.frequency point‖≤ν →
    let K := (2:ℝ)^(J+2)*Fχ*ordinaryWideRoomJetPrice N₁.stress J H D C V ν
    ∀ A B:SchwartzMap X ℂ, ∀ k≤J,∀ l≤J,∀ y:X,c+d • y∈I →
      let pos := P.ordinaryOffsetSymbols j c t q 1
      let neg := P.ordinaryOffsetSymbols j c t q (-1)
      let rem₁ := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
      let rem₂ := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
      ContDiffAt ℝ ∞ rem₁ y ∧ ContDiffAt ℝ ∞ rem₂ y ∧
      (1+‖y‖)^k*(‖iteratedFDeriv ℝ l rem₁ y‖+‖iteratedFDeriv ℝ l rem₂ y‖) ≤
        (d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*(K*‖q.val‖)*
          (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
  intro field point β proj G slot Z hproj hdiff hslot right frequency K
  obtain ⟨sr₁,sd₁,nn,ap,dp,gp⟩ := measured_ordinary_jet_at_wide_room P j c t q 1 (by norm_num)
    op inside b J H D C V ν hproj hdiff hslot right frequency
  obtain ⟨sr₂,sd₂,_,aq,dq,gq⟩ := measured_ordinary_jet_at_wide_room P j c t q (-1) (by norm_num)
    op inside b J H D C V ν hproj hdiff hslot right frequency
  let total := ordinaryWideRoomJetPrice N₁.stress J H D C V ν*‖q.val‖
  intro A B k hk l hl y hy pos neg rem₁ rem₂
  have plus := charged_ordinary_offset_rectangle op hi c b hc inside d 2 hd fit small J
    pos.1 pos.2.1 pos.2.2 sr₁ sd₁ κ Fχ total nn support flat cut ap dp gp A hk hl y hy
  have minus := charged_ordinary_offset_rectangle op hi c b hc inside d 2 hd fit small J
    neg.1 neg.2.1 neg.2.2 sr₂ sd₂ κ Fχ total nn support flat cut aq dq gq B hk hl y hy
  have priceEq : (2:ℝ)^(J+2)*Fχ*total = K*‖q.val‖ := by dsimp only [total,K]; ring
  refine ⟨plus.1,minus.1,?_⟩
  simpa only [rem₁,rem₂,priceEq,mul_add] using add_le_add plus.2 minus.2


/-- Consume the original paid physical shape, rather than a separately
asserted projector or connection window. The output is still the remainder
of the registered measured slot. -/
theorem exists_ordinary_offset_wide_room_of_geometry
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (met:VG ≃L[ℝ] StrongDual ℝ VG)
    (positive:∀ u:VG,u≠0→0<met u u)
    (J:ℕ) (cG G₀ R₀ R_B V ν Fχ:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (cutNN:0≤Fχ) :
    ∃ K H D:ℝ,0≤K ∧ 0≤H ∧ 0≤D ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (stress:N₁.stress=tensor)
      (slot:Fin P.count) (c:X)
      (t:body (P.sheet slot) (P.arity slot)) (q:(N₁.row c).ker)
      (fixed:N₁.metric = fun _ ↦ met) (σpos:0<σ₁) (σunit:σ₁≤1)
      (b:OffsetPos) (F₀ E₀:ℝ) {O I:Set X} (op:IsOpen O) (hi:IsOpen I) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (domain:O⊆N₁.domain)
      (κ:X→ℝ) (support:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (J+2) b O (closedBall c (b:ℝ)) κ Fχ)
      (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1)
      (right:‖(P.original slot).angular.right
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁ ∘ (chart.symm:X→M))
        N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀))
        O (closedBall c (b:ℝ)) b b (J+2) cG G₀ R₀ R_B F₀ E₀),
    let Π := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x)
    ForcingJet J b O (closedBall c (b:ℝ)) Π H ∧
    ForcingJet (J+1) b O (closedBall c (b:ℝ)) (fderiv ℝ Π) D ∧
    ∀ A B:SchwartzMap X ℂ, ∀ k≤J,∀ l≤J,∀ y:X,c+d • y∈I →
      let pos := P.ordinaryOffsetSymbols slot c t q 1
      let neg := P.ordinaryOffsetSymbols slot c t q (-1)
      let rem₁ := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
      let rem₂ := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
      ContDiffAt ℝ ∞ rem₁ y ∧ ContDiffAt ℝ ∞ rem₂ y ∧
      (1+‖y‖)^k*(‖iteratedFDeriv ℝ l rem₁ y‖+‖iteratedFDeriv ℝ l rem₂ y‖) ≤
        (d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*(K*‖q.val‖)*
          (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
  obtain ⟨H,D,hH,hD,buy⟩ := Convergence.ReachedNormal.exists_paid_material_projection_jets
    (q:=dim₀) tensor met positive (J+1) R₀ R_B r0
  obtain ⟨C,hC,conn⟩ := PhysicalSourceRowGeometry.constant_stress_jets_from_position
    (k:=dim₀) tensor J cG G₀ imm g0
  let K := (2:ℝ)^(J+2)*Fχ*ordinaryWideRoomJetPrice tensor J H D (C*V) V ν
  have kn : 0≤K := mul_nonneg (mul_nonneg (by positivity) cutNN)
    (ordinaryWideRoomJetPrice_nonneg tensor J hH hD (mul_nonneg hC v0) v0 ν0)
  refine ⟨K,H,D,kn,hH,hD,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress slot c t q fixed σpos σunit b F₀ E₀ O I
    op hi hc inside domain κ support flat cut d hd fit small right frequency geo
  let G := F₁ ∘ (chart.symm:X→M)
  let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)
  let B := physicalMaterialShapeRow tensor σ₁ G N₁.frame str
  let Z := closedBall c (b:ℝ)
  let proj := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x)
  let trueProj := fun x ↦ metricKernelProjection met (B x)
  have scene := buy b small σ₁ cG G₀ F₀ E₀ G N₁.frame str O Z op inside geo
  have same : EqOn proj trueProj O := by
    intro x hx
    have row := normalChart_physical_shape N₁ x (domain hx)
      (geo.smooth.contDiffAt (op.mem_nhds hx))
    change metricKernelProjection (N₁.metric x) (N₁.row x) = metricKernelProjection met (B x)
    rw [show N₁.metric x=met from congrFun fixed x]
    have eq : N₁.row x=B x := by simpa only [B,stress] using row
    rw [eq]
  have projJ : ForcingJet J b O Z proj H :=
    ForcingJet.congr op inside ⟨scene.1.smooth,scene.1.smooth.of_le (by simp),hH,
      fun l hl x hx ↦ scene.1.budget.2.2 l (hl.trans (Nat.le_succ _)) x hx⟩ same
  have projD : ForcingJet (J+1) b O Z (fderiv ℝ proj) D :=
    ForcingJet.congr op inside scene.2 fun x hx ↦ (same.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq
  let β := (P.original slot).angular.right (c,(P.original slot).offset c+P.samplingRadius • t.val)
  have paid (i : Fin 2) : ForcingJet J b O Z (homogeneousStress N₁.stress G
      (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i))) ((C*V)/(b:ℝ)) := by
    have original := conn b σ₁ σpos σunit G N₁.frame str O Z op inside R₀ R_B F₀ E₀
      (geo.lower (Nat.le_succ _)) ((InnerProductSpace.toDual ℝ X).symm (β i))
    rw [stress]
    refine original.increase (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) b.property.le)
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_le_pi_norm β i).trans right
  have bought := P.ordinary_offset_wide_room_rectangles slot c t q b J H D (C*V) V ν
    op hi hc inside κ Fχ support flat cut d hd fit small projJ projD paid right frequency
  exact ⟨projJ,projD,by simpa only [K,stress] using bought⟩

#print axioms exists_ordinary_offset_wide_room_of_geometry

#print axioms MaterialHaarRoom.ordinary_offset_wide_room_rectangles

/-- Read the actual physical cutoff in the same offset coordinates; unlike
the auxiliary extension, this multiplier really occurs in the return. -/
private theorem ordinary_actual_cut_dilated_norm (c:X) (d:ℝ) (hd:0≤d)
    (J:ℕ) (χ:X→ℝ) (bχ:OffsetPos) (fit:d≤(bχ:ℝ)) (Cχ:ℝ)
    (gate:ForcingJet J bχ univ univ χ Cχ) (y:X) (l:ℕ) (hl:l≤J) :
    ‖iteratedFDeriv ℝ l (fun z ↦ χ (c+d • z)) y‖≤Cχ := by
  let shift : X → ℝ := fun z ↦ χ (c+z)
  have regular := contDiffOn_univ.mp gate.smooth
  have reg : ContDiff ℝ l shift :=
    (regular.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have scaled := congrFun (iteratedFDeriv_comp_const_smul d reg) y
  change ‖iteratedFDeriv ℝ l (fun z ↦ shift (d • z)) y‖≤Cχ
  rw [scaled,norm_smul,norm_pow,Real.norm_of_nonneg hd]
  calc
    _ = d^l*‖iteratedFDeriv ℝ l χ (c+d • y)‖ :=
      congrArg (fun A ↦ d^l*‖A‖) (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=χ) l c (d • y))
    _ ≤ (bχ:ℝ)^l*‖iteratedFDeriv ℝ l χ (c+d • y)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd fit l) (norm_nonneg _)
    _ ≤ Cχ := gate.budget.2.2 l hl _ (mem_univ _)


private theorem ordinary_offset_normalize_jet
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c:X) (d b:OffsetPos) (fit:(d:ℝ)≤(b:ℝ)) {J:ℕ} {f:X→A} {C:ℝ}
    (geo:ForcingJet J b univ univ f C) :
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ (fun y ↦ f (c+(d:ℝ) • y)) C := by
  have mapReg : ContDiff ℝ ∞ (fun y:X ↦ c+(d:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have smooth := (contDiffOn_univ.mp geo.smooth).comp mapReg
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),geo.budget.2.1,?_⟩
  intro k hk y _
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero d.property.ne') k y
  simp only [inv_inv] at scale
  simp only [one_pow,one_mul]
  rw [scale,norm_smul,Real.norm_of_nonneg (pow_nonneg d.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le fit k) (norm_nonneg _)).trans
    (geo.budget.2.2 k hk _ (mem_univ _))

private theorem ordinary_cut_derivative_zero_off
    (χ:X→ℝ) {x:X} (h:x∉tsupport χ) : fderiv ℝ χ x=0 := by
  have zero := notMem_tsupport_iff_eventuallyEq.mp h
  rw [zero.fderiv_eq]
  simp

/-- The derivative of the physical cutoff is charged at its own width, not
at the wide-room width. Its entire jet vanishes on the true plateau, so
the already purchased Schwartz tail pays this term separately from the
principal return contraction. -/
theorem measured_ordinary_cut_covector_jet
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (c:X) (d b bχ:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (clip:(d:ℝ)≤(bχ:ℝ)) (J:ℕ)
    {O I I₀ Z:Set X} (op:IsOpen O) (op₀:IsOpen I₀) (sub:Z⊆O)
    (χ κ:X→ℝ) (Cχ Cκ H:ℝ) (β:StrongDual ℝ X) (q:VG) (Π:X→VG→L[ℝ] VG)
    (gate:ForcingJet (J+1) bχ univ univ χ Cχ) (plat:∀ x∈I₀,χ x=1)
    (inside:tsupport χ⊆I)
    (extension:ForcingJet J b O Z κ Cκ) (tail:tsupport κ⊆Z)
    (flat:∀ x∈I,κ x=1) (proj:ForcingJet J b O Z Π H) :
    let x := fun y:X ↦ c+(d:ℝ) • y
    let f := fun y:X ↦ (d:ℝ)*mixedStressCovector tensor (fderiv ℝ χ (x y)) β (Π (x y) q)
    let rate := (2:ℝ)^(2*J)*Cχ*Cκ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖*
      ‖β‖*‖q‖*((d:ℝ)/(bχ:ℝ))
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ f rate ∧
      ∀ y:X,x y∈I₀→∀l:ℕ,iteratedFDeriv ℝ l f y=0 := by
  intro x f rate
  let T := contractionKernelCovectorOperator tensor.toLinearMap
  let eval : (VG→L[ℝ] VG)→L[ℝ] VG := ContinuousLinearMap.apply ℝ VG q
  let E := (T β).comp eval
  have eNorm : ‖E‖≤(‖T‖*‖β‖)*‖q‖ := by
    have ev : ‖eval‖≤‖q‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro A
      change ‖A q‖≤‖q‖*‖A‖
      exact (A.le_opNorm q).trans_eq (mul_comm _ _)
    exact ((T β).opNorm_comp_le eval).trans
      (mul_le_mul (T.le_opNorm β) ev (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have pjet := ordinary_offset_normalize_jet c d b fit (ForcingJet.global_product op sub tail extension proj)
  have col := ForcingJet.linear isOpen_univ (Subset.refl _) E pjet
  have sg : ForcingJet J bχ univ univ (fderiv ℝ χ) (Cχ/(bχ:ℝ)) := by
    apply ForcingJet.derivative isOpen_univ gate.smooth
      (div_nonneg gate.budget.2.1 bχ.property.le)
    intro k hk y _
    apply (le_div_iff₀ bχ.property).2
    calc
      _ = (bχ:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) χ y‖ := by
        rw [norm_iteratedFDeriv_fderiv,pow_succ]; ring
      _ ≤ _ := gate.budget.2.2 (k+1) (by omega) y (mem_univ _)
  have derivative := ordinary_offset_normalize_jet c d bχ clip sg
  have product := ForcingJet.bilinear isOpen_univ (Subset.refl _)
    (ContinuousLinearMap.id ℝ (X→L[ℝ] ℝ))
    (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=X→L[ℝ] ℝ)) derivative col
  have scaled := ForcingJet.scale isOpen_univ (Subset.refl _) (d:ℝ) product
  have paid := scaled.increase (show
      |(d:ℝ)|*((2:ℝ)^J*(Cχ/(bχ:ℝ))*(‖E‖*((2:ℝ)^J*Cκ*H)))≤rate from by
    rw [abs_of_nonneg d.property.le]
    calc
      _ ≤ (d:ℝ)*((2:ℝ)^J*(Cχ/(bχ:ℝ))*(((‖T‖*‖β‖)*‖q‖)*((2:ℝ)^J*Cκ*H))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right eNorm
              (mul_nonneg (mul_nonneg (by positivity) extension.budget.2.1) proj.budget.2.1))
            (mul_nonneg (by positivity) sg.budget.2.1)) d.property.le
      _ = rate := by dsimp only [rate,T]; rw [two_mul,pow_add]; ring)
  have actual : ForcingJet J ⟨1,zero_lt_one⟩ univ univ f rate := by
    apply ForcingJet.congr isOpen_univ (Subset.refl _) paid
    intro y _
    by_cases live : x y∈tsupport χ
    · change (d:ℝ)*(fderiv ℝ χ (x y)) (T β (Π (x y) q)) =
        (d:ℝ) • (fderiv ℝ χ (x y)) (E (κ (x y) • Π (x y)))
      rw [flat (x y) (inside live),one_smul]
      rfl
    · change (d:ℝ)*(fderiv ℝ χ (x y)) (T β (Π (x y) q)) =
        (d:ℝ) • (fderiv ℝ χ (x y)) (E (κ (x y) • Π (x y)))
      simp only [ordinary_cut_derivative_zero_off χ live,ContinuousLinearMap.zero_apply,mul_zero,smul_zero]
  refine ⟨actual,?_⟩
  intro y hy l
  have con : Continuous x := continuous_const.add (continuous_id.const_smul _)
  have stay := con.continuousAt.preimage_mem_nhds (op₀.mem_nhds hy)
  have zero : f =ᶠ[𝓝 y] (0:X→ℝ) := by
    filter_upwards [stay] with v hv
    have eq : EqOn χ (fun _ : X ↦ (1:ℝ)) I₀ := plat
    have dv : fderiv ℝ χ (x v)=0 := by
      rw [(eq.eventuallyEq_of_mem (op₀.mem_nhds hv)).fderiv_eq]
      simp
    change (d:ℝ)*(fderiv ℝ χ (x v)) (T β (Π (x v) q))=0
    rw [dv,ContinuousLinearMap.zero_apply,mul_zero]
  rw [(zero.iteratedFDeriv ℝ l).eq_of_nhds]
  simp

#print axioms measured_ordinary_cut_covector_jet

private theorem ordinary_weighted_paid_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J p k l : ℕ) (hl:l≤J) (y:X) (f:X→V) (smooth:ContDiffAt ℝ ∞ f y)
    (g:X→ℝ) (C T price:ℝ) (paid:ForcingJet J ⟨1,zero_lt_one⟩ univ univ g C)
    (tNN:0≤T) (pn:0≤price) (plateau:Prop)
    (dead:plateau→∀ i≤l,iteratedFDeriv ℝ i g y=0)
    (tail:¬plateau→1≤T*(1+‖y‖)^p)
    (fine:∀ i≤J,(1+‖y‖)^(k+p)*‖iteratedFDeriv ℝ i f y‖≤price) :
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ g v • f v) y‖≤(2:ℝ)^l*C*T*price := by
  classical
  let W := 1+‖y‖
  have wn : 0≤W := by dsimp only [W]; positivity
  have cn := paid.budget.2.1
  have nn : 0≤T*price := mul_nonneg tNN pn
  have reg : ContDiffAt ℝ ∞ g y := (contDiffOn_univ.mp paid.smooth).contDiffAt
  have raw := norm_iteratedFDeriv_smul_le reg smooth y (n:=l) (by simp)
  apply (mul_le_mul_of_nonneg_left raw (pow_nonneg wn _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (l+1),(l.choose i:ℝ)*(C*(T*price)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hii := Finset.mem_range.mp hi
      by_cases inPlateau : plateau
      · rw [dead inPlateau i (by omega)]
        simpa only [norm_zero,mul_zero,zero_mul] using
          mul_nonneg (show 0≤(l.choose i:ℝ) by positivity) (mul_nonneg cn nn)
      · have cost : ‖iteratedFDeriv ℝ i g y‖≤C := by
          simpa only [one_pow,one_mul] using paid.budget.2.2 i (by omega) y (mem_univ _)
        have rect := fine (l-i) ((Nat.sub_le _ _).trans hl)
        have out : W^k*‖iteratedFDeriv ℝ (l-i) f y‖≤T*price := by
          calc
            _ ≤ (W^k*(T*W^p))*‖iteratedFDeriv ℝ (l-i) f y‖ :=
              mul_le_mul_of_nonneg_right
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (tail inPlateau) (pow_nonneg wn k))
                (norm_nonneg _)
            _ = T*(W^(k+p)*‖iteratedFDeriv ℝ (l-i) f y‖) := by rw [pow_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left rect tNN
        calc
          _ = (l.choose i:ℝ)*(‖iteratedFDeriv ℝ i g y‖*(W^k*‖iteratedFDeriv ℝ (l-i) f y‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul cost out (mul_nonneg (pow_nonneg wn k) (norm_nonneg _)) cn) (by positivity)
    _ = _ := by rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]; push_cast; ring

/-- The extra moment belongs to the original profile, and is used only off
the plateau. Thus the collar term spends the previously bought decay,
rather than pretending that the clip width is the wide-room width. -/
theorem charged_cut_profile_tail_rectangle
    (J p k l : ℕ) (hl:l≤J) (y:X) (f:SchwartzMap X ℂ)
    (g:X→ℝ) (C T:ℝ) (paid:ForcingJet J ⟨1,zero_lt_one⟩ univ univ g C)
    (tNN:0≤T) (plateau:Prop)
    (dead:plateau → ∀ i≤l,iteratedFDeriv ℝ i g y=0)
    (tail:¬plateau → 1≤T*(1+‖y‖)^p) :
    let price := (2:ℝ)^(k+p)*((Finset.Iic (k+p,J)).sup (schwartzSeminormFamily ℂ X ℂ)) f
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ g v • f v) y‖ ≤ (2:ℝ)^l*C*T*price := by
  intro price
  refine ordinary_weighted_paid_smul J p k l hl y f f.smooth'.contDiffAt g C T price paid
    tNN (mul_nonneg (by positivity) (apply_nonneg _ _)) plateau dead tail ?_
  intro i hi
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(k+p,J)) le_rfl hi f y

#print axioms charged_cut_profile_tail_rectangle


/-- Evaluate the same complementary Schwartz profile and its true
coordinate derivative. The enlarged rectangle is paid on that profile;
the coefficient cutoff only spends the explicitly bought extra moments. -/
theorem ordinary_complement_profile_products
    (J p k l:ℕ) (hl:l≤J) (y u v:X) (f:SchwartzMap X (StrongDual ℝ X))
    (g:X→ℝ) (C T:ℝ) (paid:ForcingJet J ⟨1,zero_lt_one⟩ univ univ g C)
    (tNN:0≤T) (plateau:Prop) (dead:plateau→∀ i≤l,iteratedFDeriv ℝ i g y=0)
    (tail:¬plateau→1≤T*(1+‖y‖)^p) :
    let coord := fun z:X ↦ f z u
    let deriv := fun z:X ↦ fderiv ℝ coord z v
    let price := (2:ℝ)^(k+p)*((Finset.Iic (k+p,J+1)).sup
      (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) f
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun z ↦ g z*coord z) y‖≤
      (2:ℝ)^l*C*T*(‖u‖*price) ∧
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun z ↦ g z*deriv z) y‖≤
      (2:ℝ)^l*C*T*(‖v‖*(‖u‖*price)) := by
  intro coord deriv price
  let e : (StrongDual ℝ X)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have sCoord : ContDiff ℝ ∞ coord := e.contDiff.comp f.smooth'
  have sDeriv : ContDiff ℝ ∞ deriv :=
    (sCoord.fderiv_right (by simp)).clm_apply contDiff_const
  have nn : 0≤price := mul_nonneg (by positivity) (apply_nonneg _ _)
  have fine (i:ℕ) (hi:i≤J+1) :
      (1+‖y‖)^(k+p)*‖iteratedFDeriv ℝ i coord y‖≤‖u‖*price := by
    have h := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=u) (n:=i) (x:=y)
      f.smooth'.contDiffAt (by simp)
    have raw := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(k+p,J+1))
      le_rfl hi f y
    calc
      _ ≤ (1+‖y‖)^(k+p)*(‖iteratedFDeriv ℝ i (f:X→StrongDual ℝ X) y‖*‖u‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ‖u‖*((1+‖y‖)^(k+p)*‖iteratedFDeriv ℝ i (f:X→StrongDual ℝ X) y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left raw (norm_nonneg _)
  have fineDeriv (i:ℕ) (hi:i≤J) :
      (1+‖y‖)^(k+p)*‖iteratedFDeriv ℝ i deriv y‖≤‖v‖*(‖u‖*price) := by
    have h := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=v) (n:=i) (x:=y)
      ((sCoord.fderiv_right (by simp)).contDiffAt) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    calc
      _ ≤ (1+‖y‖)^(k+p)*(‖iteratedFDeriv ℝ (i+1) coord y‖*‖v‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ‖v‖*((1+‖y‖)^(k+p)*‖iteratedFDeriv ℝ (i+1) coord y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (fine (i+1) (by omega)) (norm_nonneg _)
  exact ⟨ordinary_weighted_paid_smul J p k l hl y coord sCoord.contDiffAt g C T _ paid
      tNN (mul_nonneg (norm_nonneg _) nn) plateau dead tail (fun i hi ↦ fine i (by omega)),
    ordinary_weighted_paid_smul J p k l hl y deriv sDeriv.contDiffAt g C T _ paid
      tNN (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) nn)) plateau dead tail fineDeriv⟩

#print axioms ordinary_complement_profile_products

/-- The first term of the native kernel remainder uses the actual return
cutoff. Its price is global even though the uncut coefficients were only
bought in the wide observation window. -/
theorem charged_double_taylor_cut_rectangle
    (c:X) (d:ℝ) (hd:0≤d) (J:ℕ) (χ:X→ℝ) (bχ:OffsetPos) (fit:d≤(bχ:ℝ))
    (Cχ T:ℝ) (tNN:0≤T) (gate:ForcingJet J bχ univ univ χ Cχ)
    {I:Set X} (support:tsupport χ⊆I) (R₁ R₂:X→ℂ) (k:ℕ) (y:X)
    (paid:c+d • y∈I → ContDiffAt ℝ ∞ R₁ y ∧ ContDiffAt ℝ ∞ R₂ y ∧
      ∀ l≤J,(1+‖y‖)^k*(‖iteratedFDeriv ℝ l R₁ y‖+‖iteratedFDeriv ℝ l R₂ y‖)≤T)
    (l:ℕ) (hl:l≤J) :
    ContDiffAt ℝ ∞ (fun z ↦ (χ (c+d • z):ℂ)*(R₁ z+R₂ z)) y ∧
    (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun z ↦ (χ (c+d • z):ℂ)*(R₁ z+R₂ z)) y‖≤
      (2:ℝ)^l*Cχ*T := by
  let a : X → ℝ := fun z ↦ χ (c+d • z)
  let r : X → ℂ := fun z ↦ R₁ z+R₂ z
  let W := 1+‖y‖
  have nw : 0≤W^k := by dsimp only [W]; positivity
  have χ₀ := gate.budget.2.1
  have xreg : ContDiff ℝ ∞ (fun z:X ↦ c+d • z) := contDiff_const.add (contDiff_id.const_smul d)
  have cutReg : ContDiff ℝ ∞ a := (contDiffOn_univ.mp gate.smooth).comp xreg
  change ContDiffAt ℝ ∞ (fun z ↦ a z • r z) y ∧ W^k*‖iteratedFDeriv ℝ l (fun z ↦ a z • r z) y‖≤_
  by_cases live : c+d • y∈tsupport χ
  · obtain ⟨s₁,s₂,bought⟩ := paid (support live)
    have rr : ContDiffAt ℝ ∞ r y := s₁.add s₂
    refine ⟨cutReg.contDiffAt.smul rr,?_⟩
    have nr (i:ℕ) (hi:i≤J) : W^k*‖iteratedFDeriv ℝ i r y‖≤T := by
      change W^k*‖iteratedFDeriv ℝ i (R₁+R₂) y‖≤T
      rw [iteratedFDeriv_add_apply (s₁.of_le (by simp)) (s₂.of_le (by simp))]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) nw).trans (bought i hi)
    have raw := norm_iteratedFDeriv_smul_le cutReg.contDiffAt rr y (n:=l) (by simp)
    apply (mul_le_mul_of_nonneg_left raw nw).trans
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i∈Finset.range (l+1),(l.choose i:ℝ)*(Cχ*T) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h := Finset.mem_range.mp hi
        have nc : ‖iteratedFDeriv ℝ i a y‖≤Cχ :=
          ordinary_actual_cut_dilated_norm c d hd J χ bχ fit Cχ gate y i (by omega)
        calc
          _ = (l.choose i:ℝ)*(‖iteratedFDeriv ℝ i a y‖*(W^k*‖iteratedFDeriv ℝ (l-i) r y‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul nc (nr _ ((Nat.sub_le _ _).trans hl))
              (mul_nonneg nw (norm_nonneg _)) χ₀) (by positivity)
      _ = _ := by
        rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
        push_cast
        ring
  · have vanish := (notMem_tsupport_iff_eventuallyEq.mp live).comp_tendsto
      xreg.continuous.continuousAt
    have zero : (fun z ↦ a z • r z) =ᶠ[𝓝 y] (0:X→ℂ) := by
      filter_upwards [vanish] with z hz
      change a z=0 at hz
      simp only [hz,zero_smul,Pi.zero_apply]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq zero,?_⟩
    rw [((zero.iteratedFDeriv ℝ l).eq_of_nhds)]
    have zn := (ForcingJet.zero (N:=J) (ell:=bχ) (U:=(univ:Set X)) (Z:=univ) (V:=ℂ)).budget.2.2
      l hl y (mem_univ _)
    have dz : ‖iteratedFDeriv ℝ l (0:X→ℂ) y‖≤0 :=
      le_of_not_gt (fun pz ↦ (not_lt_of_ge zn) (mul_pos (pow_pos bχ.property l) pz))
    exact (mul_nonpos_of_nonneg_of_nonpos nw dz).trans (mul_nonneg (mul_nonneg (by positivity) χ₀) tNN)

#print axioms charged_double_taylor_cut_rectangle


/-- Scale the genuine complementary stress in its original packet
coordinates. The derivative and constant-field connection pieces are
from the very same complementary profile, not newly selected rows. -/
theorem ordinary_complement_strain_offset_coordinate
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (G:X→Y) (c:X) (d:ℝ) (hd:0<d)
    (a:SchwartzMap X (StrongDual ℝ X)) (y:X) (q:VG) :
    let x := c+d • y
    let axis := EuclideanSpace.basisFun (Fin n) ℝ
    let coords := fun (i:Fin n) v ↦ a v (axis i)
    let raw := fun v ↦ (InnerProductSpace.toDual ℝ X).symm (a (d⁻¹ • (v-c)))
    d^2*homogeneousStress tensor G raw x q =
      ∑ i, (d^2*homogeneousStress tensor G (fun _ ↦ axis i) x q*coords i y+
        ∑ l, (d*mixedStressCovector tensor (InnerProductSpace.toDual ℝ X (axis l))
          (InnerProductSpace.toDual ℝ X (axis i)) q)*fderiv ℝ (coords i) y (axis l)) := by
  intro x axis coords raw
  let changeVar : X → X := fun v ↦ d⁻¹ • (v-c)
  let column := fun v i ↦ coords i (changeVar v)
  let diagonal : X→L[ℝ] X := d⁻¹ • ContinuousLinearMap.id ℝ X
  have nozero := hd.ne'
  have fix : changeVar x=y := by simp [changeVar,x,smul_smul,nozero]
  have smoothCoord (i:Fin n) : ContDiff ℝ ∞ (coords i) :=
    (ContinuousLinearMap.apply ℝ ℝ (axis i)).contDiff.comp a.smooth'
  have varD : HasFDerivAt changeVar diagonal x := by
    have affine := ((hasFDerivAt_id x).sub_const c).const_smul d⁻¹
    simpa only [changeVar,diagonal] using affine
  have derivative (i:Fin n) : HasFDerivAt (fun v ↦ column v i)
      ((fderiv ℝ (coords i) (changeVar x)).comp diagonal) x :=
    ((smoothCoord i).differentiable (by simp) _).hasFDerivAt.comp x varD
  have direction (i l:Fin n) : fderiv ℝ (fun v ↦ column v i) x (axis l) =
      d⁻¹*fderiv ℝ (coords i) y (axis l) := by
    rw [(derivative i).fderiv,ContinuousLinearMap.comp_apply,fix]
    simp only [diagonal,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  have realField : raw=primaryRealCovector column := by
    funext v
    change (InnerProductSpace.toDual ℝ X).symm (a (changeVar v)) =
      ∑ i, column v i • axis i
    have equal := congrArg (InnerProductSpace.toDual ℝ X).symm
      (primaryDerivative_coordinates (a (changeVar v)))
    simpa only [column,coords,axis,map_sum,map_smul,LinearIsometryEquiv.symm_apply_apply] using equal
  rw [realField,homogeneousStress_coordinates tensor G column x
    (fun i ↦ (derivative i).differentiableAt) q,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq_i : column x i=coords i y := by simp only [column,fix]
  rw [eq_i,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [direction]
    field_simp [nozero]
    <;> ring

#print axioms ordinary_complement_strain_offset_coordinate


/-- Pay the two sorts of coefficients in the exact complementary strain.
The connection has price d²/b, and a derivative of the offset profile
costs only d. No derivative of the inverse oscillator is used here. -/
theorem measured_ordinary_complement_strain_coefficients
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (G:X→Y) (c:X) (d b bχ:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (clip:(d:ℝ)≤(bχ:ℝ)) (J:ℕ)
    {O I Z:Set X} (op:IsOpen O) (sub:Z⊆O)
    (χ κ:X→ℝ) (Cχ Cκ H F:ℝ) (q:VG) (Π:X→VG→L[ℝ] VG)
    (gate:ForcingJet J bχ univ univ χ Cχ) (inside:tsupport χ⊆I)
    (extension:ForcingJet J b O Z κ Cκ) (tail:tsupport κ⊆Z)
    (flat:∀ x∈I,κ x=1) (proj:ForcingJet J b O Z Π H) :
    let x := fun v:X ↦ c+(d:ℝ) • v
    let axis := EuclideanSpace.basisFun (Fin n) ℝ
    let S := fun (i:Fin n) ↦ homogeneousStress tensor G (fun _ ↦ axis i)
    let mixed := fun (l i:Fin n) ↦ mixedStressCovector tensor (InnerProductSpace.toDual ℝ X (axis l))
      (InnerProductSpace.toDual ℝ X (axis i))
    (∀ i,ForcingJet J b O Z (S i) (F/(b:ℝ))) →
    let hp := ‖q‖*((2:ℝ)^J*Cκ*H)
    let hs := (2:ℝ)^J*Cκ*(F/(b:ℝ))
    (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ univ univ
      (fun v ↦ (d:ℝ)^2*χ (x v)*S i (x v) (Π (x v) q))
      ((d:ℝ)^2*((2:ℝ)^J*Cχ*((2:ℝ)^J*hs*hp)))) ∧
    ∀ l i, ForcingJet J ⟨1,zero_lt_one⟩ univ univ
      (fun v ↦ (d:ℝ)*χ (x v)*mixed l i (Π (x v) q))
      ((d:ℝ)*((2:ℝ)^J*Cχ*(‖mixed l i‖*hp))) := by
  intro x axis S mixed conn hp hs
  let eval : (VG→L[ℝ] VG)→L[ℝ] VG := ContinuousLinearMap.apply ℝ VG q
  have ev : ‖eval‖≤‖q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro A
    change ‖A q‖≤‖q‖*‖A‖
    exact (A.le_opNorm q).trans_eq (mul_comm _ _)
  let e : X → VG := fun v ↦ eval (κ (x v) • Π (x v))
  have pjet := ordinary_offset_normalize_jet c d b fit (ForcingJet.global_product op sub tail extension proj)
  have ejet : ForcingJet J ⟨1,zero_lt_one⟩ univ univ e hp :=
    (ForcingJet.linear isOpen_univ (Subset.refl _) eval pjet).increase
      (mul_le_mul_of_nonneg_right ev pjet.budget.2.1)
  have gate₀ := ordinary_offset_normalize_jet c d bχ clip gate
  have eq (v:X) (hit:x v∈tsupport χ) : e v=Π (x v) q := by
    simp only [e,flat _ (inside hit),one_smul]
    rfl
  constructor
  · intro i
    have sjet := ordinary_offset_normalize_jet c d b fit
      (ForcingJet.global_product op sub tail extension (conn i))
    have reads := ForcingJet.bilinear isOpen_univ (Subset.refl _)
      (ContinuousLinearMap.id ℝ (VG→L[ℝ] ℝ))
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=VG→L[ℝ] ℝ)) sjet ejet
    have keep := ForcingJet.product isOpen_univ (Subset.refl _) gate₀ reads
    have fixed := ForcingJet.scale isOpen_univ (Subset.refl _) ((d:ℝ)^2) keep
    rw [abs_of_nonneg (sq_nonneg (d:ℝ))] at fixed
    apply ForcingJet.congr isOpen_univ (Subset.refl _) fixed
    intro v _
    change (d:ℝ)^2*χ (x v)*S i (x v) (Π (x v) q) =
      (d:ℝ)^2*(χ (x v)*((κ (x v) • S i (x v)) (e v)))
    by_cases hit : x v∈tsupport χ
    · rw [flat _ (inside hit),one_smul,eq v hit]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hit,mul_zero,zero_mul]
  · intro l i
    have reads := ForcingJet.linear isOpen_univ (Subset.refl _) (mixed l i) ejet
    have keep := ForcingJet.product isOpen_univ (Subset.refl _) gate₀ reads
    have fixed := ForcingJet.scale isOpen_univ (Subset.refl _) (d:ℝ) keep
    rw [abs_of_nonneg d.property.le] at fixed
    apply ForcingJet.congr isOpen_univ (Subset.refl _) fixed
    intro v _
    change (d:ℝ)*χ (x v)*mixed l i (Π (x v) q) =
      (d:ℝ)*(χ (x v)*mixed l i (e v))
    by_cases hit : x v∈tsupport χ
    · rw [eq v hit]; ring
    · simp only [image_eq_zero_of_notMem_tsupport hit,mul_zero,zero_mul]

#print axioms measured_ordinary_complement_strain_coefficients

/-- On the actual solved tape, identify the successor source and pay its
Taylor and complementary projection contributions at the same node. The
explicit native remainder still contains the cutoff derivative and the
complementary strain; the statement does not hide those costs. -/
theorem exists_ordinary_double_tape_room_receipts
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (met:VG ≃L[ℝ] StrongDual ℝ VG)
    (positive:∀ u:VG,u≠0→0<met u u)
    (J:ℕ) (first:1≤J) (cG G₀ R₀ R_B V ν Fκ Cχ:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (cutNN:0≤Fκ) :
    ∃ K MP H F:ℝ,0≤K ∧ 0≤MP ∧ 0≤H ∧ 0≤F ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (stress:N₁.stress=tensor)
      (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (slot:Fin P.count) (c:X) (hcP:c∈P.window)
      (t:body (P.sheet slot) (P.arity slot)) (fixed:N₁.metric=fun _ ↦ met)
      (σpos:0<σ₁) (σunit:σ₁≤1) (b:OffsetPos) (F₀ E₀:ℝ)
      {O I:Set X} (op:IsOpen O) (hi:IsOpen I) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (visible:O⊆P.window)
      (κ:X→ℝ) (support:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (J+2) b O (closedBall c (b:ℝ)) κ Fκ)
      (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1)
      (right:‖(P.original slot).angular.right
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁ ∘ (chart.symm:X→M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)) O (closedBall c (b:ℝ)) b b
        (J+2) cG G₀ R₀ R_B F₀ E₀)
      (L:ℕ) (A B:ℕ→SchwartzMap X ℂ) (a z:ℕ→SchwartzMap X (StrongDual ℝ X))
      (χ:ℕ→X→ℝ) (bχ:OffsetPos) (gateFit:d≤(bχ:ℝ))
      (gate:∀ p, ForcingJet (J+1) bχ univ univ (χ p) Cχ)
      {I₀:Set X} (op₀:IsOpen I₀) (plateau:∀ p,∀ v∈I₀,χ p v=1)
      (innerGate:∀ p,tsupport (χ p)⊆I) (wideGate:∀ p,tsupport (χ p)⊆closedBall c (b:ℝ))
      (src:Fin (L+1+1)→SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)),
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original slot
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    (∀ (p:Fin (L+1)) y (q:(N₁.row c).ker),
      src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)) →
    ∀ (p:Fin (L+1)) (q:(N₁.row c).ker) (y:X) (k l:ℕ), k≤J → l≤J →
      let x := fun v : X ↦ c+d • v
      let pos := P.ordinaryOffsetSymbols slot c t q 1
      let neg := P.ordinaryOffsetSymbols slot c t q (-1)
      let rem₁ := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 (A p.val)
      let rem₂ := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 (B p.val)
      let rect := ordinarySchwartzRectangle n J (A p.val)+ordinarySchwartzRectangle n J (B p.val)
      let axis := EuclideanSpace.basisFun (Fin n) ℝ
      let read := fun i => mixedStressCovector tensor ξ (InnerProductSpace.toDual ℝ X (axis i))
      let drift := fun (g:SchwartzMap X (StrongDual ℝ X)) v =>
        χ p.val (x v) * mixedStressCovector tensor ξ (g v)
          (metricKernelProjection (N₁.metric (x v)) (N₁.row (x v)) q.val-q.val)
      let driftPrice := fun (g:SchwartzMap X (StrongDual ℝ X)) i =>
        (2:ℝ)^J*((max 1 (d/(bχ:ℝ)))^J*Cχ)*
          (‖read i‖*((2:ℝ)^J*MP*(d/(b:ℝ))*‖axis i‖*∑ s ∈ Finset.range (J+1),
            (SchwartzMap.seminorm ℝ k s g+SchwartzMap.seminorm ℝ (k+1) s g)))
      src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
          (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val) ∧
        (ContDiffAt ℝ ∞ (fun v ↦ (χ p.val (x v):ℂ)*(rem₁ v+rem₂ v)) y ∧
          (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ (χ p.val (x v):ℂ)*(rem₁ v+rem₂ v)) y‖≤
          (2:ℝ)^l*Cχ*((d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^J*(K*‖q.val‖)*rect)) ∧
        (∀ g : SchwartzMap X (StrongDual ℝ X), ‖y‖^k*‖iteratedFDeriv ℝ l (drift g) y‖ ≤
          (∑ i, driftPrice g i)*‖q.val‖) ∧
        (∀ i : Fin 2,
          let f := fun v : X ↦ d*mixedStressCovector tensor (fderiv ℝ (χ p.val) (x v))
            (β i) (metricKernelProjection (N₁.metric (x v)) (N₁.row (x v)) q.val)
          let rate := (2:ℝ)^(2*J)*Cχ*Fκ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖*
            ‖β i‖*‖q.val‖*(d/(bχ:ℝ))
          ForcingJet J ⟨1,zero_lt_one⟩ univ univ f rate ∧
          (x y∈I₀ → iteratedFDeriv ℝ l f y=0) ∧
          ∀ (pTail:ℕ) (T:ℝ), 0≤T → (x y∉I₀ → 1≤T*(1+‖y‖)^pTail) →
            ∀ g : SchwartzMap X ℂ,
              let bill := (2:ℝ)^(k+pTail)*((Finset.Iic (k+pTail,J)).sup (schwartzSeminormFamily ℂ X ℂ)) g
              (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ f v • g v) y‖≤(2:ℝ)^l*rate*T*bill) ∧
        let Π := fun v ↦ metricKernelProjection (N₁.metric v) (N₁.row v)
        let S := fun (i:Fin n) ↦ homogeneousStress tensor G (fun _ ↦ axis i)
        let mix := fun (l i:Fin n) ↦ mixedStressCovector tensor (InnerProductSpace.toDual ℝ X (axis l))
          (InnerProductSpace.toDual ℝ X (axis i))
        let ca := fun (i:Fin n) v ↦ d^2*χ p.val (x v)*S i (x v) (Π (x v) q.val)
        let cb := fun (l i:Fin n) v ↦ d*χ p.val (x v)*mix l i (Π (x v) q.val)
        let pp := ‖q.val‖*((2:ℝ)^J*Fκ*H)
        let sp := (2:ℝ)^J*Fκ*(F/(b:ℝ))
        (∀ i,ForcingJet J ⟨1,zero_lt_one⟩ univ univ (ca i)
          (d^2*((2:ℝ)^J*Cχ*((2:ℝ)^J*sp*pp)))) ∧
        (∀ l i,ForcingJet J ⟨1,zero_lt_one⟩ univ univ (cb l i)
          (d*((2:ℝ)^J*Cχ*(‖mix l i‖*pp)))) ∧
        let cc := fun (i:Fin n) v ↦ d*mixedStressCovector tensor (fderiv ℝ (χ p.val) (x v))
          (InnerProductSpace.toDual ℝ X (axis i)) (Π (x v) q.val)
        (∀ i : Fin n,
          let rate := (2:ℝ)^(2*J)*Cχ*Fκ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖*
            ‖InnerProductSpace.toDual ℝ X (axis i)‖*‖q.val‖*(d/(bχ:ℝ))
          ForcingJet J ⟨1,zero_lt_one⟩ univ univ (cc i) rate ∧
          ∀ v:X,x v∈I₀→∀ j:ℕ,iteratedFDeriv ℝ j (cc i) v=0) ∧
        ∀ g : SchwartzMap X (StrongDual ℝ X),
          let coord := fun (i:Fin n) v ↦ g v (axis i)
          let field := fun v ↦ (InnerProductSpace.toDual ℝ X).symm (g (d⁻¹ • (v-c)))
          ((fun v ↦ d^2*χ p.val (x v)*homogeneousStress N₁.stress G field (x v) (Π (x v) q.val)) =
            fun v ↦ ∑ i, (ca i v*coord i v+∑ l, cb l i v*fderiv ℝ (coord i) v (axis l))) ∧
          ((fun v ↦ d^2*mixedStressCovector N₁.stress (fderiv ℝ (χ p.val) (x v)) (g v) (Π (x v) q.val)) =
            fun v ↦ d*∑ i, cc i v*coord i v) ∧
          let price := fun pTail:ℕ ↦ (2:ℝ)^(k+pTail)*((Finset.Iic (k+pTail,J+1)).sup
            (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) g
          (∀ i, (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ ca i v*coord i v) y‖≤
            (2:ℝ)^l*(d^2*((2:ℝ)^J*Cχ*((2:ℝ)^J*sp*pp)))*(‖axis i‖*price 0)) ∧
          (∀ l₀ i, (1+‖y‖)^k*‖iteratedFDeriv ℝ l
              (fun v ↦ cb l₀ i v*fderiv ℝ (coord i) v (axis l₀)) y‖≤
            (2:ℝ)^l*(d*((2:ℝ)^J*Cχ*(‖mix l₀ i‖*pp)))*(‖axis l₀‖*(‖axis i‖*price 0))) ∧
          ∀ (i:Fin n) (pTail:ℕ) (T:ℝ), 0≤T → (x y∉I₀ → 1≤T*(1+‖y‖)^pTail) →
            (1+‖y‖)^k*‖iteratedFDeriv ℝ l (fun v ↦ cc i v*coord i v) y‖≤
              (2:ℝ)^l*((2:ℝ)^(2*J)*Cχ*Fκ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖*
                ‖InnerProductSpace.toDual ℝ X (axis i)‖*‖q.val‖*(d/(bχ:ℝ)))*T*(‖axis i‖*price pTail) := by
  obtain ⟨K,H,D,kn,hn,dn,taylor⟩ := exists_ordinary_offset_wide_room_of_geometry
    (M:=M) (dim₀:=dim₀) tensor met positive J cG G₀ R₀ R_B V ν Fκ imm g0 r0 v0 ν0 cutNN
  obtain ⟨MP,mn,complement⟩ := exists_material_ordinary_complement_rectangle
    (M:=M) (qFrame:=dim₀) tensor met positive R₀ R_B r0 J first
  obtain ⟨F,fn,charge⟩ := PhysicalSourceRowGeometry.constant_stress_jets_from_position
    (k:=dim₀) tensor J cG G₀ imm g0
  refine ⟨K,MP,H,F,kn,mn,hn,fn,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress std slot c hcP t fixed σpos σunit b F₀ E₀ O I
    op hi hc inside visible κ support flat cut d hd fit small right frequency geo
    L A B a z χ bχ gateFit gate I₀ op₀ plateau innerGate wideGate src G field pt ξ β readback
    p q y k l hk hl x pos neg rem₁ rem₂ rect axis read drift driftPrice
  have value := readback p y q
  have lowGate : ForcingJet J bχ univ univ (χ p.val) Cχ :=
    ⟨(gate p.val).smooth,(gate p.val).smooth.of_le (by simp),(gate p.val).budget.2.1,
      fun k hk v hv ↦ (gate p.val).budget.2.2 k (hk.trans (Nat.le_succ _)) v hv⟩
  have buy₀ := taylor P stress slot c t q fixed σpos σunit b F₀ E₀ op hi hc inside
    (fun v hv ↦ P.inDomain (visible hv)) κ support flat cut d hd fit small right frequency geo
  have cutLow : ForcingJet J b O (closedBall c (b:ℝ)) κ Fκ :=
    ⟨cut.smooth,cut.smooth.of_le (by simp),cut.budget.2.1,
      fun k hk v hv ↦ cut.budget.2.2 k (by omega) v hv⟩
  refine ⟨value,?_,?_,?_,?_⟩
  · have buy := buy₀.2.2
    let D := (d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)
    have dNN : 0≤D := by dsimp only [D]; positivity
    have rectNN : 0≤rect := by
      change 0≤ordinarySchwartzRectangle n J (A p.val)+ordinarySchwartzRectangle n J (B p.val)
      unfold ordinarySchwartzRectangle
      exact add_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _))
        (mul_nonneg (by positivity) (apply_nonneg _ _))
    have Kq := mul_nonneg kn (norm_nonneg q.val)
    apply charged_double_taylor_cut_rectangle c d hd.le J (χ p.val) bχ gateFit Cχ _ ?_
      lowGate (innerGate p.val) rem₁ rem₂ k y ?_ l hl
    · exact mul_nonneg (mul_nonneg (mul_nonneg dNN (by positivity)) Kq) rectNN
    · intro hit
      have now := buy (A p.val) (B p.val) k hk l hl y hit
      refine ⟨now.1,now.2.1,?_⟩
      intro s hs
      have raw := (buy (A p.val) (B p.val) k hk s hs y hit).2.2
      exact raw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs) dNN) Kq) rectNN)
  · intro g
    exact complement P stress b O (closedBall c (b:ℝ)) b cG G₀ F₀ E₀ op
      (convex_closedBall c _) inside visible (fun v _ ↦ congrFun fixed v) small
      (geo.lower (show J≤J+2 by omega)) slot c (mem_closedBall_self b.property.le) t d hd fit
      (χ p.val) bχ Cχ lowGate (wideGate p.val) g k q y l hl
  · intro i f rate
    have paid := measured_ordinary_cut_covector_jet tensor c ⟨d,hd⟩ b bχ fit gateFit J
      op op₀ inside (χ p.val) κ Cχ Fκ H (β i) q.val
      (fun v ↦ metricKernelProjection (N₁.metric v) (N₁.row v))
      (gate p.val) (plateau p.val) (innerGate p.val) cutLow support flat buy₀.1
    refine ⟨paid.1,fun hit ↦ paid.2 y hit l,?_⟩
    intro pTail T tNN tail g
    exact charged_cut_profile_tail_rectangle J pTail k l hl y g f rate T paid.1
      tNN (x y∈I₀) (fun hit i _ ↦ paid.2 y hit i) tail
  · intro Π S mix ca cb pp sp
    have scene : ∀ i, ForcingJet J b O (closedBall c (b:ℝ)) (S i) (F/(b:ℝ)) := by
      intro i
      have original := charge b σ₁ σpos σunit G N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)) O (closedBall c (b:ℝ)) op inside
        R₀ R_B F₀ E₀ (geo.lower (Nat.le_succ _)) (axis i)
      have ones : ‖axis i‖=1 := axis.orthonormal.norm_eq_one i
      rw [ones,mul_one] at original
      exact original
    have paid := measured_ordinary_complement_strain_coefficients tensor G c ⟨d,hd⟩ b bχ
      fit gateFit J op inside (χ p.val) κ Cχ Fκ H F q.val Π lowGate
      (innerGate p.val) cutLow support flat buy₀.1 scene
    intro cc
    have cutAxis (i:Fin n) := measured_ordinary_cut_covector_jet tensor c ⟨d,hd⟩ b bχ fit gateFit J
      op op₀ inside (χ p.val) κ Cχ Fκ H (InnerProductSpace.toDual ℝ X (axis i)) q.val Π
      (gate p.val) (plateau p.val) (innerGate p.val) cutLow support flat buy₀.1
    refine ⟨paid.1,paid.2,fun i ↦ cutAxis i,?_⟩
    · intro g coord lift
      refine ⟨?_,?_,?_⟩
      · funext v
        have expand := ordinary_complement_strain_offset_coordinate tensor G c d hd g v (Π (x v) q.val)
        rw [stress]
        calc
          _ = χ p.val (x v)*(d^2*homogeneousStress tensor G lift (x v) (Π (x v) q.val)) := by ring
          _ = _ := by
            rw [expand,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [mul_add,Finset.mul_sum]
            congr 1
            · dsimp only [ca,S]
              ring
            · apply Finset.sum_congr rfl
              intro l _
              dsimp only [cb,mix]
              ring
      · funext v
        let vq := Π (x v) q.val
        let ℓ := fderiv ℝ (χ p.val) (x v)
        have readSum : mixedStressCovector tensor ℓ (g v) vq =
            ∑ i, mixedStressCovector tensor ℓ (InnerProductSpace.toDual ℝ X (axis i)) vq*coord i v := by
          have expand := congrArg (fun θ : StrongDual ℝ X ↦
            ℓ (contractionKernelCovectorOperator tensor.toLinearMap θ vq)) (primaryDerivative_coordinates (g v))
          simpa only [axis,coord,mixedStressCovector_apply,map_sum,map_smul,Finset.sum_apply,
            ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm] using expand
        change d^2*mixedStressCovector N₁.stress ℓ (g v) vq = _
        rw [stress,readSum,Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [cc,ℓ,vq]
        ring
      · intro price
        refine ⟨?_,?_,?_⟩
        · intro i
          have h := ordinary_complement_profile_products J 0 k l hl y (axis i) (0:X) g
            (ca i) _ 1 (paid.1 i) zero_le_one False (fun no ↦ False.elim no) (by simp)
          simpa only [price,Nat.add_zero,mul_one] using h.1
        · intro l₀ i
          have h := ordinary_complement_profile_products J 0 k l hl y (axis i) (axis l₀) g
            (cb l₀ i) _ 1 (paid.2 l₀ i) zero_le_one False (fun no ↦ False.elim no) (by simp)
          simpa only [price,Nat.add_zero,mul_one] using h.2
        · intro i pTail T tNN htail
          exact (ordinary_complement_profile_products J pTail k l hl y (axis i) (0:X) g
            (cc i) _ T (cutAxis i).1 tNN (x y∈I₀)
            (fun hit j _ ↦ (cutAxis i).2 y hit j) htail).1

#print axioms exists_ordinary_double_tape_room_receipts


private def OrdinaryPaidAt {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (y:X) (l:ℕ) (W C:ℝ) (f:X→V) : Prop :=
  ContDiffAt ℝ l f y ∧ W*‖iteratedFDeriv ℝ l f y‖≤C

private theorem ordinaryPaid_add {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y:X} {l:ℕ} {W C D:ℝ} {f g:X→V} (wn:0≤W)
    (a:OrdinaryPaidAt y l W C f) (b:OrdinaryPaidAt y l W D g) :
    OrdinaryPaidAt y l W (C+D) (fun v ↦ f v+g v) := by
  refine ⟨a.1.add b.1,?_⟩
  change W*‖iteratedFDeriv ℝ l (f+g) y‖≤C+D
  rw [iteratedFDeriv_add_apply a.1 b.1]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) wn).trans
    (by rw [mul_add]; exact add_le_add a.2 b.2)

private theorem ordinaryPaid_sum {V I:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y:X} {l:ℕ} {W:ℝ} (wn:0≤W)
    (s:Finset I) (cost:I→ℝ) (f:I→X→V)
    (paid:∀ i∈s,OrdinaryPaidAt y l W (cost i) (f i)) :
    OrdinaryPaidAt y l W (∑ i∈s,cost i) (fun v ↦ ∑ i∈s,f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have z := (ForcingJet.zero (N:=l) (ell:=⟨1,zero_lt_one⟩) (U:=(univ:Set X))
      (Z:=univ) (V:=V)).budget.2.2 l le_rfl y (mem_univ _)
    refine ⟨contDiffAt_const,?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos wn (by simpa only [one_pow,one_mul] using z)
  | insert i s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact ordinaryPaid_add wn (paid i (Finset.mem_insert_self _ _))
      (ih fun z hz ↦ paid z (Finset.mem_insert_of_mem hz))

private theorem ordinaryPaid_linear {V U:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {y:X} {l:ℕ} {W C:ℝ} {f:X→V} (wn:0≤W) (L:V→L[ℝ] U)
    (a:OrdinaryPaidAt y l W C f) : OrdinaryPaidAt y l W (‖L‖*C) (L ∘ f) := by
  refine ⟨L.contDiff.contDiffAt.comp y a.1,?_⟩
  rw [L.iteratedFDeriv_comp_left a.1 le_rfl]
  exact (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) wn).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a.2 (norm_nonneg _))

private theorem ordinaryPaid_complex_scale {y:X} {l:ℕ} {W C:ℝ}
    {f:X→ℂ} (wn:0≤W) (z:ℂ) (a:OrdinaryPaidAt y l W C f) :
    OrdinaryPaidAt y l W (‖z‖*C) (fun v ↦ z*f v) := by
  have eq : (fun v ↦ z*f v) = z • f := rfl
  rw [eq]
  refine ⟨a.1.const_smul z,?_⟩
  rw [iteratedFDeriv_const_smul_apply' a.1,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left a.2 (norm_nonneg _)

private theorem ordinaryPaid_real_scale {y:X} {l:ℕ} {W C:ℝ}
    {f:X→ℝ} (wn:0≤W) (z:ℂ) (a:OrdinaryPaidAt y l W C f) :
    OrdinaryPaidAt y l W ((‖z‖*‖Complex.ofRealCLM‖)*C) (fun v ↦ z*(f v:ℂ)) := by
  have out := ordinaryPaid_complex_scale wn z (ordinaryPaid_linear wn Complex.ofRealCLM a)
  simpa only [mul_assoc,Function.comp_apply,Complex.ofRealCLM_apply] using out

private theorem ordinaryPaid_bound {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y:X} {l:ℕ} {W C D:ℝ} {f:X→V} (a:OrdinaryPaidAt y l W C f) (b:C≤D) :
    OrdinaryPaidAt y l W D f :=
  ⟨a.1,a.2.trans b⟩

/-- A uniform estimate on the original kernel tests pays the operator
Schwartz seminorm of that literal tape. In particular no kernel basis,
new representative, or sum over tests is inserted. -/
private theorem ordinary_dual_tape_seminorm_unweighted
    {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (src:SchwartzMap X (K→L[ℝ] ℂ)) (k l:ℕ) (C:ℝ) (nn:0≤C)
    (beta:∀ (y:X) (q:K),
      ‖y‖^k*‖iteratedFDeriv ℝ l (fun v ↦ src v q) y‖≤C*‖q‖) :
    SchwartzMap.seminorm ℝ k l src≤C := by
  apply SchwartzMap.seminorm_le_bound ℝ k l src nn
  intro y
  let w := ‖y‖^k
  by_cases hz : w=0
  · change w*‖iteratedFDeriv ℝ l (src:X→K→L[ℝ] ℂ) y‖≤C
    simpa only [hz,zero_mul] using nn
  have wp : 0<w := lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hz)
  have sm : ContDiffAt ℝ l (src:X→K→L[ℝ] ℂ) y := src.smooth'.contDiffAt.of_le (by simp)
  have bd : ‖iteratedFDeriv ℝ l (src:X→K→L[ℝ] ℂ) y‖≤C/w := by
    apply ContinuousMultilinearMap.opNorm_le_bound (div_nonneg nn wp.le)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    let eval : (K→L[ℝ] ℂ)→L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ q
    have read : iteratedFDeriv ℝ l (src:X→K→L[ℝ] ℂ) y v q =
        iteratedFDeriv ℝ l (fun z ↦ src z q) y v := by
      change eval.compContinuousMultilinearMap (iteratedFDeriv ℝ l (src:X→K→L[ℝ] ℂ) y) v =
        iteratedFDeriv ℝ l (eval ∘ (src:X→K→L[ℝ] ℂ)) y v
      rw [eval.iteratedFDeriv_comp_left sm le_rfl]
    have bound : ‖iteratedFDeriv ℝ l (fun z ↦ src z q) y‖≤(C/w)*‖q‖ := by
      calc
        _ ≤ (C*‖q‖)/w := (le_div_iff₀ wp).2 (by simpa only [w,mul_comm] using beta y q)
        _ = _ := by ring
    rw [read]
    exact ((iteratedFDeriv ℝ l (fun z ↦ src z q) y).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left bd wp.le).trans_eq (by field_simp [wp.ne'])



private def ordinaryTapeComplexPrice (k l:ℕ) (f:SchwartzMap X ℂ) : ℝ :=
  (2:ℝ)^k*((Finset.Iic (k,l)).sup (schwartzSeminormFamily ℂ X ℂ)) f

private def ordinaryTapeRealPrice (k l:ℕ) (f:SchwartzMap X (StrongDual ℝ X)) : ℝ :=
  (2:ℝ)^k*((Finset.Iic (k,l)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) f

private def ordinaryTapeDriftPrice (k J:ℕ) (f:SchwartzMap X (StrongDual ℝ X)) : ℝ :=
  ∑ i ∈ Finset.range (J+1), (SchwartzMap.seminorm ℝ k i f+SchwartzMap.seminorm ℝ (k+1) i f)

private theorem ordinaryTapeComplexPrice_nn (k l:ℕ) (f:SchwartzMap X ℂ) :
    0≤ordinaryTapeComplexPrice k l f := mul_nonneg (by positivity) (apply_nonneg _ _)

private theorem ordinaryTapeRealPrice_nn (k l:ℕ) (f:SchwartzMap X (StrongDual ℝ X)) :
    0≤ordinaryTapeRealPrice k l f := mul_nonneg (by positivity) (apply_nonneg _ _)

private theorem ordinaryTapeDriftPrice_nn (k J:ℕ) (f:SchwartzMap X (StrongDual ℝ X)) :
    0≤ordinaryTapeDriftPrice k J f :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

/-- The spatial amplitude is differentiated at its own wide scale.
The actual physical cutoff provides the compact zero germ; no second
cutoff or extra wide `Π` reserve is required. -/
theorem first_material_covector_price
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (c:X) (d b w:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (gateFit:(d:ℝ)≤(w:ℝ)) (J:ℕ)
    {O Z:Set X} (op:IsOpen O) (inside:Z⊆O)
    (α χ:X→ℝ) (A Cχ H:ℝ)
    (β:StrongDual ℝ X) (q:VG) (Π:X→VG→L[ℝ] VG)
    (amp:ForcingJet (J+1) b univ univ α A)
    (gate:ForcingJet J w univ univ χ Cχ)
    (support:tsupport χ⊆Z) (proj:ForcingJet J b O Z Π H) :
    let x := fun y:X ↦ c+(d:ℝ) • y
    let value := fun y:X ↦ χ (x y)*((d:ℝ)*mixedStressCovector tensor (fderiv ℝ α (x y)) β (Π (x y) q))
    let C := (2:ℝ)^(2*J)*A*Cχ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ value (C*((d:ℝ)/(b:ℝ))*‖β‖*‖q‖) := by
  intro x value C
  let T := contractionKernelCovectorOperator tensor.toLinearMap
  let eval : (VG→L[ℝ] VG)→L[ℝ] VG := ContinuousLinearMap.apply ℝ VG q
  let E := (T β).comp eval
  have eNorm : ‖E‖≤(‖T‖*‖β‖)*‖q‖ := by
    have ev : ‖eval‖≤‖q‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro B
      change ‖B q‖≤‖q‖*‖B‖
      exact (B.le_opNorm q).trans_eq (mul_comm _ _)
    exact ((T β).opNorm_comp_le eval).trans
      (mul_le_mul (T.le_opNorm β) ev (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f:X→V} {z:OffsetPos} {B:ℝ} (width:(d:ℝ)≤(z:ℝ)) (pay:ForcingJet J z O Z f B) :
      ForcingJet J d O Z f B := by
    refine ⟨pay.smooth,pay.budget.1,pay.budget.2.1,?_⟩
    intro k hk v hv
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le width _) (norm_nonneg _)).trans
      (pay.budget.2.2 k hk v hv)
  have sg : ForcingJet J b univ univ (fderiv ℝ α) (A/(b:ℝ)) := by
    apply ForcingJet.derivative isOpen_univ amp.smooth
      (div_nonneg amp.budget.2.1 b.property.le)
    intro k hk y _
    apply (le_div_iff₀ b.property).2
    calc
      _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) α y‖ := by
        rw [norm_iteratedFDeriv_fderiv,pow_succ]; ring
      _ ≤ _ := amp.budget.2.2 (k+1) (by omega) y (mem_univ _)
  have derivative : ForcingJet J d O Z (fderiv ℝ α) (A/(b:ℝ)) :=
    lower fit ⟨sg.smooth.mono (subset_univ _),sg.budget.1.mono (subset_univ _),sg.budget.2.1,
      fun k hk v _ ↦ sg.budget.2.2 k hk v (mem_univ _)⟩
  have χJet : ForcingJet J d O Z χ Cχ :=
    lower gateFit ⟨gate.smooth.mono (subset_univ _),gate.budget.1.mono (subset_univ _),gate.budget.2.1,
      fun k hk v _ ↦ gate.budget.2.2 k hk v (mem_univ _)⟩
  have col := ForcingJet.linear op inside E (lower fit proj)
  have pair := ForcingJet.bilinear op inside
    (ContinuousLinearMap.id ℝ (X→L[ℝ] ℝ))
    (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=X→L[ℝ] ℝ)) derivative col
  have compact := ForcingJet.global_product op inside support χJet (ForcingJet.scale op inside (d:ℝ) pair)
  have zoom := ordinary_offset_normalize_jet c d d le_rfl compact
  have localCost : (2:ℝ)^J*Cχ*(|(d:ℝ)|*((2:ℝ)^J*(A/(b:ℝ))*(‖E‖*H)))≤
      C*((d:ℝ)/(b:ℝ))*‖β‖*‖q‖ := by
    rw [abs_of_nonneg d.property.le]
    have aNN := amp.budget.2.1
    have cNN := gate.budget.2.1
    calc
      _ ≤ (2:ℝ)^J*Cχ*((d:ℝ)*((2:ℝ)^J*(A/(b:ℝ))*(((‖T‖*‖β‖)*‖q‖)*H))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right eNorm proj.budget.2.1) (by positivity)) d.property.le)
          (by positivity)
      _ = _ := by dsimp only [C,T]; rw [two_mul,pow_add]; ring
  refine ForcingJet.congr isOpen_univ (Subset.refl _) (zoom.increase localCost) ?_
  intro y _
  rfl

/-- Pay all four real-resolved columns of the actual first spatial
product.  The complex profiles and the complementary section are the
same objects as in the unweighted native output. No extra moment is
used: the amplitude variation costs d/b in the wide room. -/
theorem first_material_cross_rectangle
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (c:X) (d b w:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (gateFit:(d:ℝ)≤(w:ℝ)) (small:(d:ℝ)≤1) (J:ℕ)
    {O Z:Set X} (op:IsOpen O) (inside:Z⊆O)
    (α χ:X→ℝ) (A Cχ H V:ℝ) (vNN:0≤V)
    (β:Fin 2→StrongDual ℝ X) (right:‖β‖≤V) (q:VG)
    (Π:X→VG→L[ℝ] VG)
    (amp:ForcingJet (J+1) b univ univ α A) (gate:ForcingJet J w univ univ χ Cχ)
    (support:tsupport χ⊆Z) (proj:ForcingJet J b O Z Π H)
    (A₀ B₀:SchwartzMap X ℂ) (a₀ b₀:SchwartzMap X (StrongDual ℝ X))
    (k l:ℕ) (hl:l≤J) (y:X) :
    let x := fun y:X ↦ c+(d:ℝ) • y
    let F := fun (v:X) (r:StrongDual ℝ X) ↦
      (mixedStressCovector tensor (fderiv ℝ α (x v)) r (Π (x v) q):ℂ)
    let cross := fun v:X ↦ (χ (x v):ℂ) *
      ((d:ℂ)*(A₀ v*(F v (β 0)+Complex.I*F v (β 1))+
          B₀ v*(F v (β 0)-Complex.I*F v (β 1)))+
        (d:ℂ)^2*(F v (a₀ v)+Complex.I*F v (b₀ v)))
    let C := (2:ℝ)^(3*J)*A*Cχ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖
    let cost := 2*V*(ordinaryTapeComplexPrice k J A₀+ordinaryTapeComplexPrice k J B₀)+
      (n:ℝ)*‖Complex.ofRealCLM‖*(ordinaryTapeRealPrice k (J+1) a₀+ordinaryTapeRealPrice k (J+1) b₀)
    ContDiffAt ℝ l cross y ∧
      (1+‖y‖)^k*‖iteratedFDeriv ℝ l cross y‖≤C*((d:ℝ)/(b:ℝ))*cost*‖q‖ := by
  intro x F cross C cost
  let W := (1+‖y‖)^k
  have wn : 0≤W := by dsimp only [W]; positivity
  let rawFee := (2:ℝ)^(2*J)*A*Cχ*H*‖contractionKernelCovectorOperator tensor.toLinearMap‖
  let scale := (d:ℝ)/(b:ℝ)
  let E := (2:ℝ)^J*rawFee*scale*‖q‖
  have dNN : 0≤rawFee := by
    dsimp only [rawFee]
    have an := amp.budget.2.1
    have cn := gate.budget.2.1
    have hn := proj.budget.2.1
    positivity
  have ep : 0≤E := by
    dsimp only [E,scale]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) dNN)
      (div_nonneg d.property.le b.property.le)) (norm_nonneg _)
  have orderFee : (2:ℝ)^l≤(2:ℝ)^J := pow_le_pow_right₀ (by norm_num) hl
  let g := fun (r:StrongDual ℝ X) (v:X) ↦
    χ (x v)*((d:ℝ)*mixedStressCovector tensor (fderiv ℝ α (x v)) r (Π (x v) q))
  have jet (r:StrongDual ℝ X) : ForcingJet J ⟨1,zero_lt_one⟩ univ univ (g r)
      (rawFee*scale*‖r‖*‖q‖) :=
    first_material_covector_price tensor c d b w fit gateFit J op inside α χ A Cχ H r q Π
      amp gate support proj
  have complexPrice (r:StrongDual ℝ X) (f:SchwartzMap X ℂ) :
      OrdinaryPaidAt y l W (E*‖r‖*ordinaryTapeComplexPrice k J f) (fun v ⇒ g r v • f v) := by
    have jet₀ := jet r
    have bound := charged_cut_profile_tail_rectangle J 0 k l hl y f (g r) _ 1 jet₀
      zero_le_one False (fun h ⇒ False.elim h) (by simp)
    refine ⟨(((contDiffOn_univ.mp jet₀.smooth).contDiffAt).smul f.smooth'.contDiffAt).of_le
      (by simp),?_⟩
    simp only [Nat.add_zero,mul_one] at bound
    apply bound.trans
    calc
      _ ≤ (2:ℝ)^J*(rawFee*scale*‖r‖*‖q‖)*ordinaryTapeComplexPrice k J f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right orderFee jet₀.budget.2.1)
          (ordinaryTapeComplexPrice_nn _ _ _)
      _ = _ := by dsimp only [E]; ring
  have complexFixed (j:Fin 2) (f:SchwartzMap X ℂ) :
      OrdinaryPaidAt y l W (E*V*ordinaryTapeComplexPrice k J f) (fun v ⇒ g (β j) v • f v) :=
    ordinaryPaid_bound (complexPrice (β j) f) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm β j).trans right) ep)
      (ordinaryTapeComplexPrice_nn _ _ _))
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have en (j:Fin n) : ‖e j‖=1 := e.orthonormal.norm_eq_one j
  have dual (j:Fin n) : ‖InnerProductSpace.toDual ℝ X (e j)‖=1 := by
    rw [LinearIsometryEquiv.norm_map,en]
  let real := fun (f:SchwartzMap X (StrongDual ℝ X)) (v:X) ⇒
    ∑ j:Fin n,g (InnerProductSpace.toDual ℝ X (e j)) v * f v (e j)
  have realPrice (f:SchwartzMap X (StrongDual ℝ X)) :
      OrdinaryPaidAt y l W ((n:ℝ)*E*ordinaryTapeRealPrice k (J+1) f) (real f) := by
    have each (j:Fin n) : OrdinaryPaidAt y l W (E*ordinaryTapeRealPrice k (J+1) f)
        (fun v ⇒ g (InnerProductSpace.toDual ℝ X (e j)) v * f v (e j)) := by
      let r := InnerProductSpace.toDual ℝ X (e j)
      have jet₀ := jet r
      have coords := (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp f.smooth'
      have bound := (ordinary_complement_profile_products J 0 k l hl y (e j) (0:X) f
        (g r) _ 1 jet₀ zero_le_one False (fun h ⇒ False.elim h) (by simp)).1
      refine ⟨(((contDiffOn_univ.mp jet₀.smooth).mul coords).contDiffAt).of_le (by simp),?_⟩
      simp only [Nat.add_zero,en,mul_one,one_mul] at bound
      apply bound.trans
      calc
        _ ≤ (2:ℝ)^J*(rawFee*scale*‖r‖*‖q‖)*ordinaryTapeRealPrice k (J+1) f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right orderFee jet₀.budget.2.1)
            (ordinaryTapeRealPrice_nn _ _ _)
        _ = _ := by dsimp only [E,r]; rw [dual]; ring
    convert ordinaryPaid_sum wn Finset.univ
      (fun _ : Fin n ⇒ E*ordinaryTapeRealPrice k (J+1) f) _ (fun j _ ⇒ each j) using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have aPaid := ordinaryPaid_add wn (complexFixed 0 A₀)
    (ordinaryPaid_complex_scale wn Complex.I (complexFixed 1 A₀))
  have bPaid := ordinaryPaid_add wn (complexFixed 0 B₀)
    (ordinaryPaid_complex_scale wn (-Complex.I) (complexFixed 1 B₀))
  have ca := ordinaryPaid_real_scale wn (d:ℂ) (realPrice a₀)
  have cb := ordinaryPaid_real_scale wn ((d:ℂ)*Complex.I) (realPrice b₀)
  have all := ordinaryPaid_add wn (ordinaryPaid_add wn aPaid bPaid) (ordinaryPaid_add wn ca cb)
  have unfoldCoord (f:SchwartzMap X (StrongDual ℝ X)) (v:X) :
      real f v=χ (x v)*((d:ℝ)*mixedStressCovector tensor (fderiv ℝ α (x v)) (f v) (Π (x v) q)) := by
    have expand := congrArg (fun θ:StrongDual ℝ X ↦
      fderiv ℝ α (x v) (contractionKernelCovectorOperator tensor.toLinearMap θ (Π (x v) q)))
      (primaryDerivative_coordinates (f v))
    have xs : mixedStressCovector tensor (fderiv ℝ α (x v)) (f v) (Π (x v) q) =
        ∑ j:Fin n,mixedStressCovector tensor (fderiv ℝ α (x v))
          (InnerProductSpace.toDual ℝ X (e j)) (Π (x v) q)*f v (e j) := by
      simpa only [e,mixedStressCovector_apply,map_sum,map_smul,Finset.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm] using expand
    rw [xs,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [g]
    ring
  have eq : (fun v:X ⇒ (g (β 0) v • A₀ v+Complex.I*(g (β 1) v • A₀ v))+
      (g (β 0) v • B₀ v+(-Complex.I)*(g (β 1) v • B₀ v))+
        ((d:ℂ)*(real a₀ v:ℂ)+((d:ℂ)*Complex.I)*(real b₀ v:ℂ))) = cross := by
    funext v
    rw [unfoldCoord,unfoldCoord]
    dsimp only [g,F,cross]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [eq] at all
  refine ⟨all.1,all.2.trans ?_⟩
  simp only [Complex.norm_I,norm_neg,one_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg d.property.le,mul_one]
  have realPrice : 0≤(n:ℝ)*E*ordinaryTapeRealPrice k (J+1) a₀+
      (n:ℝ)*E*ordinaryTapeRealPrice k (J+1) b₀ :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) ep) (ordinaryTapeRealPrice_nn _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) ep) (ordinaryTapeRealPrice_nn _ _ _))
  calc
    _ = 2*(E*V)*(ordinaryTapeComplexPrice k J A₀+ordinaryTapeComplexPrice k J B₀)+
        (d:ℝ)*(‖Complex.ofRealCLM‖*((n:ℝ)*E*ordinaryTapeRealPrice k (J+1) a₀+
          (n:ℝ)*E*ordinaryTapeRealPrice k (J+1) b₀)) := by ring
    _ ≤ 2*(E*V)*(ordinaryTapeComplexPrice k J A₀+ordinaryTapeComplexPrice k J B₀)+
        ‖Complex.ofRealCLM‖*((n:ℝ)*E*ordinaryTapeRealPrice k (J+1) a₀+
          (n:ℝ)*E*ordinaryTapeRealPrice k (J+1) b₀) :=
      add_le_add_left (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) realPrice) small) _
    _ = _ := by
      dsimp only [E,rawFee,C,cost,scale]
      rw [show 3*J=J+2*J by omega,pow_add]
      ring

#print axioms first_material_cross_rectangle

/-- Promote the scalar product and cross receipt to the actual outgoing
Schwartz tape. The unweighted output is computed from the very same four
profiles and frozen solve; this lemma neither chooses a new profile nor
asks for a stronger input norm at the selected node. -/
theorem first_material_outgoing_seminorm
    {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (c:X) (d b:OffsetPos) (fit:(d:ℝ)≤(b:ℝ)) (J k l:ℕ) (hl:l≤J)
    (α:X→ℝ) (A:ℝ) (amp:ForcingJet J b univ univ α A)
    (plain actual:SchwartzMap X (K→L[ℝ] ℂ))
    (cross:K→X→ℂ) (bill:ℝ) (billNN:0≤bill)
    (same:∀ y q,actual y q=(α (c+(d:ℝ) • y):ℂ)*plain y q-cross q y)
    (paid:∀ y q,ContDiffAt ℝ l (cross q) y ∧
      (1+‖y‖)^k*‖iteratedFDeriv ℝ l (cross q) y‖≤bill*‖q‖) :
    let rect := (2:ℝ)^k*((Finset.Iic (k,J)).sup (schwartzSeminormFamily ℝ X (K→L[ℝ] ℂ))) plain
    SchwartzMap.seminorm ℝ k l actual≤(2:ℝ)^J*A*rect+bill := by
  intro rect
  have αJet := ordinary_offset_normalize_jet c d b fit amp
  have αNN := amp.budget.2.1
  have rectNN : 0≤rect := mul_nonneg (by positivity) (apply_nonneg _ _)
  have qNN : 0≤(2:ℝ)^J*A*rect := mul_nonneg (mul_nonneg (by positivity) αNN) rectNN
  apply ordinary_dual_tape_seminorm_unweighted actual k l _ (add_nonneg qNN billNN)
  intro y q
  let W := (1+‖y‖)^k
  have wNN : 0≤W := by dsimp only [W]; positivity
  let f := fun v:X ⇒ plain v q
  let α' := fun v:X ⇒ α (c+(d:ℝ) • v)
  have smooth : ContDiffAt ℝ ∞ f y :=
    plain.smooth'.contDiffAt.clm_apply contDiffAt_const
  have each (j:ℕ) (hj:j≤J) : W*‖iteratedFDeriv ℝ j f y‖≤‖q‖*rect := by
    have comp := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=q) (n:=j) (x:=y)
      plain.smooth'.contDiffAt (by simp)
    have bound := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(k,J)) le_rfl hj plain y
    calc
      _ ≤ W*(‖iteratedFDeriv ℝ j (plain:X→K→L[ℝ] ℂ) y‖*‖q‖) :=
        mul_le_mul_of_nonneg_left comp wNN
      _ = ‖q‖*(W*‖iteratedFDeriv ℝ j (plain:X→K→L[ℝ] ℂ) y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (norm_nonneg _)
  have high := ordinary_weighted_paid_smul J 0 k l hl y f smooth α' A 1 (‖q‖*rect)
    αJet zero_le_one (mul_nonneg (norm_nonneg _) rectNN) False (fun h ⇒ False.elim h)
    (by simp) (fun j jJ ⇒ by simpa only [Nat.add_zero] using each j jJ)
  simp only [one_mul] at high
  have mulBound : W*‖iteratedFDeriv ℝ l (fun v ⇒ α' v • f v) y‖≤((2:ℝ)^J*A*rect)*‖q‖ := by
    apply high.trans
    calc
      _ ≤ (2:ℝ)^J*A*(‖q‖*rect) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) αNN)
          (mul_nonneg (norm_nonneg _) rectNN)
      _ = _ := by ring
  have mulSmooth : ContDiffAt ℝ l (fun v ⇒ α' v • f v) y :=
    (((contDiffOn_univ.mp αJet.smooth).contDiffAt).smul smooth).of_le (by simp)
  have eq : (fun v:X ⇒ actual v q) = fun v ⇒ α' v • f v-cross q v := by
    funext v
    simpa only [α',f,Complex.real_smul] using same v q
  have hp := paid y q
  rw [eq,iteratedFDeriv_sub_apply mulSmooth hp.1]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg y) (by linarith) k) (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) wNN).trans
  rw [mul_add,add_mul]
  exact add_le_add mulBound hp.2

#print axioms first_material_outgoing_seminorm


/-- A single bought constant pays the complete physical successor on the
same solved signed tape. The cutoff derivative is paid by the original
plateau and its extra moment, not by changing the return width. -/
theorem exists_ordinary_double_tape_one_step
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (met:VG ≃L[ℝ] StrongDual ℝ VG)
    (positive:∀ u:VG,u≠0→0<met u u)
    (J:ℕ) (first:1≤J) (cG G₀ R₀ R_B V ν Fκ Cχ:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (cutNN:0≤Fκ) (χNN:0≤Cχ) :
    ∃ C:ℝ,0≤C ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (stress:N₁.stress=tensor)
      (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (slot:Fin P.count) (c:X) (hcP:c∈P.window)
      (t:body (P.sheet slot) (P.arity slot)) (fixed:N₁.metric=fun _ ↦ met)
      (σpos:0<σ₁) (σunit:σ₁≤1) (b:OffsetPos) (F₀ E₀:ℝ)
      {O I:Set X} (op:IsOpen O) (hi:IsOpen I) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (visible:O⊆P.window)
      (κ:X→ℝ) (support:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (J+2) b O (closedBall c (b:ℝ)) κ Fκ)
      (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1)
      (right:‖(P.original slot).angular.right
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁ ∘ (chart.symm:X→M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)) O (closedBall c (b:ℝ)) b b
        (J+2) cG G₀ R₀ R_B F₀ E₀)
      (L:ℕ) (A B:ℕ→SchwartzMap X ℂ) (a z:ℕ→SchwartzMap X (StrongDual ℝ X))
      (χ:ℕ→X→ℝ) (bχ:OffsetPos) (gateFit:d≤(bχ:ℝ))
      (gate:∀ p, ForcingJet (J+1) bχ univ univ (χ p) Cχ)
      {I₀:Set X} (op₀:IsOpen I₀) (plateau:∀ p,∀ v∈I₀,χ p v=1)
      (innerGate:∀ p,tsupport (χ p)⊆I) (wideGate:∀ p,tsupport (χ p)⊆closedBall c (b:ℝ))
      (src:Fin (L+1+1)→SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)),
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original slot
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    (∀ (p:Fin (L+1)) y (q:(N₁.row c).ker),
      src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)) →
    ∀ (p:Fin (L+1)) (k l pTail:ℕ) (T:ℝ),
      k≤J → l≤J → 0≤T →
      (∀ v:X,c+d • v∉I₀→1≤T*(1+‖v‖)^pTail) →
      let wideAB := ordinarySchwartzRectangle n J (A p.val)+ordinarySchwartzRectangle n J (B p.val)
      let wideC := ordinaryTapeRealPrice k (J+1) (a p.val)+ordinaryTapeRealPrice k (J+1) (z p.val)
      let driftC := ordinaryTapeDriftPrice k J (a p.val)+ordinaryTapeDriftPrice k J (z p.val)
      let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A p.val)+ordinaryTapeComplexPrice (k+pTail) J (B p.val)
      let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a p.val)+ordinaryTapeRealPrice (k+pTail) (J+1) (z p.val)
      SchwartzMap.seminorm ℝ k l (src p.succ)≤C*((d/b)*(wideAB+wideC+driftC)+T*(tailAB+tailC)) := by
  obtain ⟨K,MP,H,F,kn,mn,hn,fn,book⟩ := exists_ordinary_double_tape_room_receipts
    (M:=M) (dim₀:=dim₀) tensor met positive J first cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 cutNN
  let Q := ‖contractionKernelCovectorOperator tensor.toLinearMap‖
  let R := ‖Complex.ofRealCLM‖
  let j0 := (2:ℝ)^J
  let j2 := (2:ℝ)^(2*J)
  let p0 := j0*Fκ*H
  let a0 := j0*Cχ*((n+2:ℕ):ℝ)*3*j0*K
  let a1 := j0*j2*Cχ*Fκ*H*Q*V
  let c0 := j0*R*j0*Cχ*(j0*(j0*Fκ*F)*p0)
  let c1 := j0*R*j0*Cχ*(Q*p0)
  let c2 := 2*R*(j0*Cχ*(ν*Q*(j0*MP)))
  let c3 := j0*R*j2*Cχ*Fκ*H*Q
  let C := a0+(a1+a1)+(n:ℝ)*(c0+n*c1+c2+c3)
  have nQ : 0≤Q := norm_nonneg _
  have nR : 0≤R := norm_nonneg _
  have np0 : 0≤p0 := by dsimp only [p0,j0]; positivity
  have na0 : 0≤a0 := by dsimp only [a0,j0]; positivity
  have na1 : 0≤a1 := by dsimp only [a1,j0,j2]; positivity
  have nc0 : 0≤c0 := by dsimp only [c0,j0]; positivity
  have nc1 : 0≤c1 := by dsimp only [c1,j0]; positivity
  have nc2 : 0≤c2 := by dsimp only [c2,j0]; positivity
  have nc3 : 0≤c3 := by dsimp only [c3,j0,j2]; positivity
  have cn : 0≤C := by dsimp only [C]; positivity
  refine ⟨C,cn,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress std slot c hcP t fixed σpos σunit b F₀ E₀ O I
    op hi hc inside visible κ support flat cut d hd fit small right frequency geo
    L A B a z χ bχ gateFit gate I₀ op₀ plateau innerGate wideGate src G field pt ξ β readback
    p k l pTail T hk hl tn tail wideAB wideC driftC tailAB tailC
  let x := fun v:X ↦ c+d • v
  let Π := fun v ↦ metricKernelProjection (N₁.metric v) (N₁.row v)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have en (i:Fin n) : ‖e i‖=1 := e.orthonormal.norm_eq_one i
  have dn : 0≤d/(b:ℝ) := div_nonneg hd.le b.property.le
  have d₁ : d≤1 := fit.trans small
  have ratio : d/(bχ:ℝ)≤1 := (div_le_one bχ.property).2 gateFit
  have jle : (2:ℝ)^l≤j0 := pow_le_pow_right₀ (by norm_num) hl
  have axisV (i:Fin 2) : ‖β i‖≤V := (norm_le_pi_norm β i).trans right
  have αcap (i:Fin n) : ‖InnerProductSpace.toDual ℝ X (e i)‖=1 := by rw [LinearIsometryEquiv.norm_map,en]
  have nwAB : 0≤wideAB := add_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) (mul_nonneg (by positivity) (apply_nonneg _ _))
  have nwC : 0≤wideC := add_nonneg (ordinaryTapeRealPrice_nn _ _ _) (ordinaryTapeRealPrice_nn _ _ _)
  have ndC : 0≤driftC := add_nonneg (ordinaryTapeDriftPrice_nn _ _ _) (ordinaryTapeDriftPrice_nn _ _ _)
  have ntAB : 0≤tailAB := add_nonneg (ordinaryTapeComplexPrice_nn _ _ _) (ordinaryTapeComplexPrice_nn _ _ _)
  have ntC : 0≤tailC := add_nonneg (ordinaryTapeRealPrice_nn _ _ _) (ordinaryTapeRealPrice_nn _ _ _)
  have totalNN : 0≤C*((d/b)*(wideAB+wideC+driftC)+T*(tailAB+tailC)) :=
    mul_nonneg cn (add_nonneg (mul_nonneg dn (add_nonneg (add_nonneg nwAB nwC) ndC))
      (mul_nonneg tn (add_nonneg ntAB ntC)))
  apply ordinary_dual_tape_seminorm_unweighted (src p.succ) k l _ totalNN
  intro y q
  let W := ‖y‖^k
  have wn : 0≤W := pow_nonneg (norm_nonneg _) _
  have wup : W≤(1+‖y‖)^k :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  let qn := ‖q.val‖
  have qNN : 0≤qn := norm_nonneg _
  have receipts := book P stress std slot c hcP t fixed σpos σunit b F₀ E₀ op hi hc inside visible
    κ support flat cut d hd fit small right frequency geo L A B a z χ bχ gateFit gate op₀ plateau
    innerGate wideGate src readback p q y k l hk hl
  obtain ⟨realized,priceAB,priceDrift,priceCut,priceCA,priceCB,priceCC,priceColumns⟩ := receipts
  let rem := fun (sign:ℝ) (f:SchwartzMap X ℂ) ↦
    let s := P.ordinaryOffsetSymbols slot c t q sign
    ordinaryOffsetRemainder d 2 c s.1 s.2.1 s.2.2 f
  let Taylor := fun v:X ↦ (χ p.val (x v):ℂ)*(rem 1 (A p.val) v+rem (-1) (B p.val) v)
  let cutCol := fun (i:Fin 2) (v:X) ↦
    d*mixedStressCovector tensor (fderiv ℝ (χ p.val) (x v)) (β i) (Π (x v) q.val)
  let cutRate := fun i:Fin 2 ↦ j2*Cχ*Fκ*H*Q*‖β i‖*qn*(d/(bχ:ℝ))
  let drift := fun (g:SchwartzMap X (StrongDual ℝ X)) v ↦
    χ p.val (x v)*mixedStressCovector tensor ξ (g v) (Π (x v) q.val-q.val)
  let mix := fun l₀ i:Fin n ↦ mixedStressCovector tensor (InnerProductSpace.toDual ℝ X (e l₀))
    (InnerProductSpace.toDual ℝ X (e i))
  let S := fun (i:Fin n) ↦ homogeneousStress tensor G (fun _ ↦ e i)
  let ca := fun (i:Fin n) v ↦ d^2*χ p.val (x v)*S i (x v) (Π (x v) q.val)
  let cb := fun (l₀ i:Fin n) v ↦ d*χ p.val (x v)*mix l₀ i (Π (x v) q.val)
  let cc := fun (i:Fin n) v ↦ d*mixedStressCovector tensor (fderiv ℝ (χ p.val) (x v))
    (InnerProductSpace.toDual ℝ X (e i)) (Π (x v) q.val)
  let caRate := d^2*(j0*Cχ*(j0*(j0*Fκ*(F/(b:ℝ)))*(qn*p0)))
  let cbRate := fun l₀ i ↦ d*(j0*Cχ*(‖mix l₀ i‖*(qn*p0)))
  let ccRate := fun i ↦ j2*Cχ*Fκ*H*Q*‖InnerProductSpace.toDual ℝ X (e i)‖*qn*(d/(bχ:ℝ))
  let coords := fun (g:SchwartzMap X (StrongDual ℝ X)) (i:Fin n) v ↦ g v (e i)
  let strain := fun (g:SchwartzMap X (StrongDual ℝ X)) v ↦
    ∑ i, (ca i v*coords g i v+∑ l₀, cb l₀ i v*fderiv ℝ (coords g i) v (e l₀))
  let collar := fun (g:SchwartzMap X (StrongDual ℝ X)) v ↦
    ∑ i, cc i v*coords g i v
  have cχReg : ContDiff ℝ ∞ (fun v ↦ χ p.val (x v)) :=
    (contDiffOn_univ.mp (gate p.val).smooth).comp (contDiff_const.add (contDiff_id.const_smul _))
  have coordsReg (g:SchwartzMap X (StrongDual ℝ X)) (i:Fin n) : ContDiff ℝ ∞ (coords g i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp g.smooth'
  have smoothΠ : ContDiffOn ℝ ∞ Π N₁.domain := contDiffOn_metricKernelProjection
    N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto
  have driftReg (g:SchwartzMap X (StrongDual ℝ X)) : ContDiffAt ℝ l (drift g) y := by
    by_cases hit : x y∈tsupport (χ p.val)
    · have atY : x y∈N₁.domain := P.inDomain (visible (inside (wideGate p.val hit)))
      have mapReg : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul _)
      have pr := (smoothΠ.contDiffAt (N₁.openDomain.mem_nhds atY)).comp y mapReg.contDiffAt
      let L₁ : StrongDual ℝ X→L[ℝ] StrongDual ℝ VG :=
        ((ContinuousLinearMap.compL ℝ VG X ℝ) ξ).comp
          (contractionKernelCovectorOperator tensor.toLinearMap)
      have mark := L₁.contDiff.contDiffAt.comp y g.smooth'.contDiffAt
      have qr := (pr.clm_apply (contDiffAt_const (c:=q.val))).sub contDiffAt_const
      exact (cχReg.contDiffAt.mul (mark.clm_apply qr)).of_le (by simp)
    · have cts : Continuous x := continuous_const.add (continuous_id.const_smul _)
      have theZero := (notMem_tsupport_iff_eventuallyEq.mp hit).comp_tendsto cts.continuousAt
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      exact theZero.mono fun v hv ↦ by simp only [drift,show χ p.val (x v)=0 from hv,zero_mul]
  have basicRead (i:Fin n) :
      ‖mixedStressCovector tensor ξ (InnerProductSpace.toDual ℝ X (e i))‖ ≤ ν*Q := by
    have h := measured_mixed_covector_norm tensor ξ (InnerProductSpace.toDual ℝ X (e i))
    rw [αcap i,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right frequency nQ)
  have mixNN (i₀ i:Fin n) : ‖mix i₀ i‖≤Q := by
    have h := measured_mixed_covector_norm tensor (InnerProductSpace.toDual ℝ X (e i₀))
      (InnerProductSpace.toDual ℝ X (e i))
    simpa only [mix,Q,αcap,mul_one,one_mul] using h
  have TaylorPaid : OrdinaryPaidAt y l W (a0*(d/b)*wideAB*qn) Taylor := by
    refine ⟨priceAB.1.of_le (by simp),?_⟩
    apply (mul_le_mul_of_nonneg_right wup (norm_nonneg _)).trans
    apply priceAB.2.trans
    dsimp only [a0]
    calc
      _ ≤ j0*Cχ*((d/b)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^J*(K*‖q.val‖)*wideAB) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right jle χNN)
          (by positivity)
      _ = _ := by norm_num [j0,qn,abs_of_nonneg]; ring
  have cutColPaid (i:Fin 2) (f:SchwartzMap X ℂ) :
      OrdinaryPaidAt y l W (a1*T*ordinaryTapeComplexPrice (k+pTail) J f*qn)
        (fun v ↦ cutCol i v • f v) := by
    have ci : ForcingJet J ⟨1,zero_lt_one⟩ univ univ (cutCol i) (cutRate i) := (priceCut i).1
    have raw := (priceCut i).2.2 pTail T tn (tail y) f
    have ccNN : 0≤ordinaryTapeComplexPrice (k+pTail) J f := ordinaryTapeComplexPrice_nn _ _ _
    have cCap : cutRate i≤(j2*Cχ*Fκ*H*Q*V)*qn := by
      dsimp only [cutRate]
      exact (mul_le_of_le_one_right (by positivity) ratio).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (axisV i) (by positivity)) qNN)
    refine ⟨(((contDiffOn_univ.mp ci.smooth).contDiffAt).smul f.smooth'.contDiffAt).of_le (by simp),?_⟩
    apply (mul_le_mul_of_nonneg_right wup (norm_nonneg _)).trans
    apply raw.trans
    calc
      _ ≤ j0*((j2*Cχ*Fκ*H*Q*V)*qn)*T*ordinaryTapeComplexPrice (k+pTail) J f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul jle cCap ci.budget.2.1 (by positivity)) tn) ccNN
      _ = _ := by dsimp only [a1]; ring
  have paidDrift (g:SchwartzMap X (StrongDual ℝ X)) :
      OrdinaryPaidAt y l W ((n:ℝ)*(j0*Cχ*(ν*Q*(j0*MP)))*(d/b)*ordinaryTapeDriftPrice k J g*qn)
        (drift g) := by
    refine ⟨driftReg g,(priceDrift g).trans ?_⟩
    have thin : max 1 (d/(bχ:ℝ))=1 := max_eq_left ratio
    have nn : 0≤ordinaryTapeDriftPrice k J g := ordinaryTapeDriftPrice_nn _ _ _
    let temp := j0*Cχ*(ν*Q*(j0*MP))*(d/b)*ordinaryTapeDriftPrice k J g
    have each (i:Fin n) :
        j0*((max 1 (d/(bχ:ℝ)))^J*Cχ)*
          (‖mixedStressCovector tensor ξ (InnerProductSpace.toDual ℝ X (e i))‖*
            (j0*MP*(d/(b:ℝ))*‖e i‖*ordinaryTapeDriftPrice k J g))≤temp := by
      simp only [thin,one_pow,one_mul,en,mul_one]
      calc
        _ ≤ j0*Cχ*((ν*Q)*(j0*MP*(d/(b:ℝ))*ordinaryTapeDriftPrice k J g)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (basicRead i)
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) mn) dn) nn)) (by positivity)
        _ = _ := by dsimp only [temp]; ring
    exact (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ each i) qNN).trans_eq (by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp only [temp]
        ring)
  let c0r := j0*j0*Cχ*(j0*(j0*Fκ*F)*p0)
  let c1r := j0*j0*Cχ*(Q*p0)
  let c3r := j0*j2*Cχ*Fκ*H*Q
  have nc0r : 0≤c0r := by dsimp only [c0r,j0]; positivity
  have nc1r : 0≤c1r := by dsimp only [c1r,j0]; positivity
  have nc3r : 0≤c3r := by dsimp only [c3r,j0,j2]; positivity
  have dWide : d≤d/(b:ℝ) := (le_div_iff₀ b.property).2 (mul_le_of_le_one_right hd.le small)
  have sqWide : d^2/(b:ℝ)≤d/(b:ℝ) := div_le_div_of_nonneg_right
    (by simpa only [pow_two] using mul_le_of_le_one_right hd.le d₁) b.property.le
  have caCap : caRate≤(d/b)*(j0*Cχ*(j0*(j0*Fκ*F)*p0))*qn := by
    calc
      caRate = (d^2/b)*(j0*Cχ*(j0*(j0*Fκ*F)*p0))*qn := by dsimp only [caRate]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sqWide (by positivity)) qNN
  have cbCap (l₀ i:Fin n) : cbRate l₀ i≤(d/b)*(j0*Cχ*(Q*p0))*qn := by
    calc
      cbRate l₀ i = d*(j0*Cχ*(‖mix l₀ i‖*p0))*qn := by dsimp only [cbRate]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul dWide (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mixNN l₀ i) np0) (by positivity))
          (by positivity) dn) qNN
  have ccCap (i:Fin n) : ccRate i≤(j2*Cχ*Fκ*H*Q)*qn := by
    dsimp only [ccRate]
    rw [αcap,mul_one]
    exact mul_le_of_le_one_right (by positivity) ratio
  have strainPaid (g:SchwartzMap X (StrongDual ℝ X)) :
      OrdinaryPaidAt y l W ((n:ℝ)*(c0r+n*c1r)*(d/b)*ordinaryTapeRealPrice k (J+1) g*qn) (strain g) := by
    let fee := ordinaryTapeRealPrice k (J+1) g
    have feeNN : 0≤fee := ordinaryTapeRealPrice_nn _ _ _
    have cols := (priceColumns g).2.2
    have one (i:Fin n) : OrdinaryPaidAt y l W (c0r*(d/b)*fee*qn) (fun v ↦ ca i v*coords g i v) := by
      refine ⟨(((contDiffOn_univ.mp (priceCA i).smooth).mul (coordsReg g i)).contDiffAt).of_le
        (by simp),?_⟩
      apply (mul_le_mul_of_nonneg_right wup (norm_nonneg _)).trans
      apply (cols.1 i).trans
      simp only [en,one_mul,Nat.add_zero]
      change (2:ℝ)^l*caRate*fee≤_
      calc
        _ ≤ j0*((d/b)*(j0*Cχ*(j0*(j0*Fκ*F)*p0))*qn)*fee :=
          mul_le_mul_of_nonneg_right (mul_le_mul jle caCap (priceCA i).budget.2.1 (by positivity)) feeNN
        _ = _ := by dsimp only [c0r]; ring
    have two (l₀ i:Fin n) : OrdinaryPaidAt y l W (c1r*(d/b)*fee*qn)
        (fun v ↦ cb l₀ i v*fderiv ℝ (coords g i) v (e l₀)) := by
      have ds : ContDiff ℝ ∞ (fun v ↦ fderiv ℝ (coords g i) v (e l₀)) :=
        ((coordsReg g i).fderiv_right (by simp)).clm_apply contDiff_const
      refine ⟨(((contDiffOn_univ.mp (priceCB l₀ i).smooth).mul ds).contDiffAt).of_le
        (by simp),?_⟩
      apply (mul_le_mul_of_nonneg_right wup (norm_nonneg _)).trans
      apply (cols.2.1 l₀ i).trans
      simp only [en,one_mul,Nat.add_zero]
      change (2:ℝ)^l*cbRate l₀ i*fee≤_
      calc
        _ ≤ j0*((d/b)*(j0*Cχ*(Q*p0))*qn)*fee :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul jle (cbCap l₀ i) (priceCB l₀ i).budget.2.1 (by positivity)) feeNN
        _ = _ := by dsimp only [c1r]; ring
    have all := ordinaryPaid_sum wn (Finset.univ:Finset (Fin n)) (fun _ ↦
        c0r*(d/b)*fee*qn + ∑ _ : Fin n,c1r*(d/b)*fee*qn)
      (fun i v ↦ ca i v*coords g i v+∑ l₀, cb l₀ i v*fderiv ℝ (coords g i) v (e l₀))
      (fun i _ ↦ ordinaryPaid_add wn (one i)
        (ordinaryPaid_sum wn Finset.univ _ _ (fun l₀ _ ↦ two l₀ i)))
    convert all using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [fee]
    ring
  have collarPaid (g:SchwartzMap X (StrongDual ℝ X)) :
      OrdinaryPaidAt y l W ((n:ℝ)*c3r*T*ordinaryTapeRealPrice (k+pTail) (J+1) g*qn) (collar g) := by
    let fee := ordinaryTapeRealPrice (k+pTail) (J+1) g
    have feeNN : 0≤fee := ordinaryTapeRealPrice_nn _ _ _
    have each (i:Fin n) : OrdinaryPaidAt y l W (c3r*T*fee*qn) (fun v ↦ cc i v*coords g i v) := by
      refine ⟨(((contDiffOn_univ.mp (priceCC i).1.smooth).mul (coordsReg g i)).contDiffAt).of_le
        (by simp),?_⟩
      apply (mul_le_mul_of_nonneg_right wup (norm_nonneg _)).trans
      apply ((priceColumns g).2.2.2.2 i pTail T tn (tail y)).trans
      simp only [en,one_mul]
      change (2:ℝ)^l*ccRate i*T*fee≤_
      calc
        _ ≤ j0*((j2*Cχ*Fκ*H*Q)*qn)*T*fee :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul jle (ccCap i) (priceCC i).1.budget.2.1 (by positivity)) tn) feeNN
        _ = _ := by dsimp only [c3r]; ring
    have all := ordinaryPaid_sum wn (Finset.univ:Finset (Fin n)) (fun _ ↦ c3r*T*fee*qn)
      (fun i v ↦ cc i v*coords g i v) (fun i _ ↦ each i)
    convert all using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [fee]
    ring
  let CutAB := fun v:X ↦
    (cutCol 0 v • A p.val v+Complex.I*(cutCol 1 v • A p.val v))+
      (cutCol 0 v • B p.val v+(-Complex.I)*(cutCol 1 v • B p.val v))
  have cutABPaid : OrdinaryPaidAt y l W ((a1+a1)*T*tailAB*qn) CutAB := by
    have hA := ordinaryPaid_add wn (cutColPaid 0 (A p.val))
      (ordinaryPaid_complex_scale wn Complex.I (cutColPaid 1 (A p.val)))
    have hB := ordinaryPaid_add wn (cutColPaid 0 (B p.val))
      (ordinaryPaid_complex_scale wn (-Complex.I) (cutColPaid 1 (B p.val)))
    have both := ordinaryPaid_add wn hA hB
    simp only [Complex.norm_I,norm_neg,one_mul] at both
    convert both using 1
    dsimp only [tailAB]
    ring
  let comp := fun (r s m:ℂ) (g:SchwartzMap X (StrongDual ℝ X)) v ↦
    r*(drift g v:ℂ)+s*(strain g v:ℂ)+m*(collar g v:ℂ)
  have compPaid (r s m:ℂ) (hr:‖r‖≤2) (hs:‖s‖≤1) (hm:‖m‖≤1)
      (g:SchwartzMap X (StrongDual ℝ X)) :
      OrdinaryPaidAt y l W
        ((n:ℝ)*((d/b)*((c0+n*c1)*ordinaryTapeRealPrice k (J+1) g+c2*ordinaryTapeDriftPrice k J g)
          +T*c3*ordinaryTapeRealPrice (k+pTail) (J+1) g)*qn)
        (comp r s m g) := by
    have fd := ordinaryPaid_real_scale wn r (paidDrift g)
    have fs := ordinaryPaid_real_scale wn s (strainPaid g)
    have fc := ordinaryPaid_real_scale wn m (collarPaid g)
    have both := ordinaryPaid_add wn (ordinaryPaid_add wn fd fs) fc
    apply ordinaryPaid_bound both
    have rid : ‖r‖*R≤2*R := mul_le_mul_of_nonneg_right hr nR
    have sid : ‖s‖*R≤R := mul_le_of_le_one_left nR hs
    have mid : ‖m‖*R≤R := mul_le_of_le_one_left nR hm
    calc
      _ ≤ (2*R)*((n:ℝ)*(j0*Cχ*(ν*Q*(j0*MP)))*(d/b)*ordinaryTapeDriftPrice k J g*qn)+
          R*((n:ℝ)*(c0r+n*c1r)*(d/b)*ordinaryTapeRealPrice k (J+1) g*qn)+
          R*((n:ℝ)*c3r*T*ordinaryTapeRealPrice (k+pTail) (J+1) g*qn) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right rid (by have := ordinaryTapeDriftPrice_nn k J g; positivity))
          (mul_le_mul_of_nonneg_right sid (by have := ordinaryTapeRealPrice_nn k (J+1) g; positivity)))
          (mul_le_mul_of_nonneg_right mid (by have := ordinaryTapeRealPrice_nn (k+pTail) (J+1) g; positivity))
      _ = _ := by dsimp only [c0,c1,c2,c3,c0r,c1r,c3r]; ring
  have termA := compPaid (Complex.I*2) 1 (d:ℂ)
    (by rw [norm_mul,Complex.norm_I,one_mul]; norm_num) (by simp)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.le] using d₁) (a p.val)
  have termB := compPaid (-2) Complex.I (Complex.I*(d:ℂ))
    (by rw [norm_neg]; norm_num) (by simp)
    (by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.le]; exact d₁)
    (z p.val)
  let full := fun v ↦ Taylor v+CutAB v+comp (Complex.I*2) 1 (d:ℂ) (a p.val) v+
    comp (-2) Complex.I (Complex.I*(d:ℂ)) (z p.val) v
  have fullPaid := ordinaryPaid_add wn (ordinaryPaid_add wn (ordinaryPaid_add wn TaylorPaid cutABPaid) termA) termB

  let nativeCut := fun (sign:ℝ) (v:X) ↦
    (mixedStressCovector N₁.stress (fderiv ℝ (χ p.val) (x v)) (β 0) (Π (x v) q.val):ℂ)+
      Complex.I*(sign:ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ (χ p.val) (x v)) (β 1) (Π (x v) q.val):ℂ)
  let up := fun (g:SchwartzMap X (StrongDual ℝ X)) v ↦
    (InnerProductSpace.toDual ℝ X).symm (g (d⁻¹ • (v-c)))
  let nativeComp := fun (g:SchwartzMap X (StrongDual ℝ X)) (v:X) ↦
    (χ p.val (x v):ℂ)*(Complex.I*2)*(mixedStressCovector N₁.stress ξ (g v) (Π (x v) q.val-q.val):ℂ) +
    (d:ℂ)^2*((χ p.val (x v):ℂ)*(homogeneousStress N₁.stress G (up g) (x v) (Π (x v) q.val):ℂ)+
      (mixedStressCovector N₁.stress (fderiv ℝ (χ p.val) (x v)) (g v) (Π (x v) q.val):ℂ))
  have cutEq (v:X) :
      (d:ℂ)*(A p.val v*nativeCut 1 v+B p.val v*nativeCut (-1) v)=CutAB v := by
    simp only [nativeCut,CutAB,cutCol,stress,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_one, mul_one]
    ring
  have compEq (g:SchwartzMap X (StrongDual ℝ X)) (v:X) :
      nativeComp g v=(Complex.I*2)*(drift g v:ℂ)+(strain g v:ℂ)+(d:ℂ)*(collar g v:ℂ) := by
    have sa : d^2*χ p.val (x v)*homogeneousStress N₁.stress G (up g) (x v) (Π (x v) q.val)=strain g v :=
      congrFun (priceColumns g).1 v
    have ca : d^2*mixedStressCovector N₁.stress (fderiv ℝ (χ p.val) (x v)) (g v) (Π (x v) q.val)=
        d*collar g v := congrFun (priceColumns g).2.1 v
    rw [←Complex.ofReal_mul,←ca,←sa]
    simp only [nativeComp,drift,stress,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have nativeEq (v:X) :
      P.ordinaryDoubleKernelRemainder slot c v t q d (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)=full v := by
    change Taylor v+(d:ℂ)*(A p.val v*nativeCut 1 v+B p.val v*nativeCut (-1) v)+
      nativeComp (a p.val) v+Complex.I*nativeComp (z p.val) v=_
    rw [cutEq,compEq,compEq]
    dsimp only [full,comp]
    linear_combination ((2:ℂ)*(drift (z p.val) v:ℂ))*Complex.I_mul_I
  have read := readback p
  have eq : (fun v ↦ src p.succ v q) = fun v ↦ -full v := by
    funext v
    rw [read v q,nativeEq v]
  rw [eq]
  have final := ordinaryPaid_complex_scale wn (-1:ℂ) fullPaid
  simp only [norm_neg,norm_one,one_mul,neg_one_mul] at final
  apply final.2.trans
  have partNN : 0≤(n:ℝ)*(c0+n*c1+c2+c3) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg nc0 (mul_nonneg (by positivity) nc1)) nc2) nc3)
  have a0le : a0≤C := by dsimp only [C]; linarith
  have a1le : a1+a1≤C := by dsimp only [C]; linarith
  have c0le : (n:ℝ)*(c0+n*c1)≤C := by
    dsimp only [C]
    linarith only [na0,na1,mul_nonneg (show 0≤(n:ℝ) by positivity) (add_nonneg nc2 nc3)]
  have c2le : (n:ℝ)*c2≤C := by
    dsimp only [C]
    linarith only [na0,na1,mul_nonneg (show 0≤(n:ℝ) by positivity)
      (add_nonneg (add_nonneg nc0 (mul_nonneg (by positivity) nc1)) nc3)]
  have c3le : (n:ℝ)*c3≤C := by
    dsimp only [C]
    linarith only [na0,na1,mul_nonneg (show 0≤(n:ℝ) by positivity)
      (add_nonneg (add_nonneg nc0 (mul_nonneg (by positivity) nc1)) nc2)]
  calc
    _ = ((d/b)*(a0*wideAB+((n:ℝ)*(c0+n*c1))*wideC+((n:ℝ)*c2)*driftC)+
        T*((a1+a1)*tailAB+((n:ℝ)*c3)*tailC))*qn := by dsimp only [wideC,driftC,tailC]; ring
    _ ≤ ((d/b)*(C*wideAB+C*wideC+C*driftC)+T*(C*tailAB+C*tailC))*qn :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_right a0le nwAB)
            (mul_le_mul_of_nonneg_right c0le nwC)) (mul_le_mul_of_nonneg_right c2le ndC)) dn)
          (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right a1le ntAB)
            (mul_le_mul_of_nonneg_right c3le ntC)) tn)) qNN
    _ = _ := by change _ = C*((d/b)*(wideAB+wideC+driftC)+T*(tailAB+tailC))*qn; ring

#print axioms exists_ordinary_double_tape_one_step

/-- Low-order visits contract in the wide room, while a separate high
rectangle pays the collar. The high rectangle never spends the extra
collar moment recursively. -/
theorem ordinary_finite_tape_two_prices
    (N:ℕ) (ρ U T:ℝ) (p:ℕ→ℝ) (q:ℕ→ℝ)
    (ρn:0≤ρ) (ρ₁:ρ≤1) (U₁:1≤U) (Tn:0≤T) (q₀:0≤q 0)
    (high:∀ j<N,q (j+1)≤U*q j)
    (low:∀ j<N,p (j+1)≤ρ*p j+T*q j) :
    p N≤ρ^N*p 0+(N:ℝ)*T*U^N*q 0 := by
  have u0 := zero_le_one.trans U₁
  have controls (j:ℕ) (hj:j≤N) : q j≤U^j*q 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        q (j+1) ≤ U*q j := high j (by omega)
        _ ≤ U*(U^j*q 0) := mul_le_mul_of_nonneg_left (ih (by omega)) u0
        _ = U^(j+1)*q 0 := by rw [pow_succ]; ring
  have bill (j:ℕ) (hj:j≤N) : p j≤ρ^j*p 0+(j:ℝ)*T*U^j*q 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ ρ*p j+T*q j := low j (by omega)
        _ ≤ ρ*(ρ^j*p 0+(j:ℝ)*T*U^j*q 0)+T*(U^j*q 0) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) ρn)
            (mul_le_mul_of_nonneg_left (controls j (by omega)) Tn)
        _ = ρ^(j+1)*p 0+(ρ*(j:ℝ)+1)*(T*U^j*q 0) := by rw [pow_succ]; ring
        _ ≤ ρ^(j+1)*p 0+((j:ℝ)+1)*(T*U^(j+1)*q 0) := by
          apply add_le_add_left
          exact mul_le_mul
            (add_le_add_right (mul_le_of_le_one_left (by positivity) ρ₁) _)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ U₁ (Nat.le_succ _)) Tn) q₀)
            (by positivity) (by positivity)
        _ = _ := by rw [Nat.cast_succ]
  exact bill N le_rfl

/-- In the finite tape estimate, early constants are absorbed once, but
the true repeated spectral fee changes the power by N η. -/
theorem ordinary_finite_tape_exponent
    (N:ℕ) {h:ℝ} (hp:0<h) (h₁:h≤1) (γ η λ ρ U T M A B tailPower:ℝ)
    (ρn:0≤ρ) (ρ₁:ρ≤1) (U₁:1≤U) (Tn:0≤T)
    (Mn:0≤M) (An:0≤A) (Bn:0≤B)
    (wide:ρ≤h^γ) (inverse:U≤B*h^(-η)) (thin:T≤A*h^tailPower)
    (p q:ℕ→ℝ) (q₀:0≤q 0) (p₀:p 0≤M*h^(-λ)) (h₀:q 0≤M*h^(-λ))
    (high:∀ j<N,q (j+1)≤U*q j)
    (low:∀ j<N,p (j+1)≤ρ*p j+T*q j) :
    p N≤M*h^(γ*(N:ℝ)-λ)+(N:ℝ)*A*B^N*M*h^(tailPower-(N:ℝ)*η-λ) := by
  have u0 := zero_le_one.trans U₁
  have early := ordinary_finite_tape_two_prices N ρ U T p q ρn ρ₁ U₁ Tn q₀ high low
  have fwd : ρ^N≤h^(γ*(N:ℝ)) := by
    calc
      _ ≤ (h^γ)^N := pow_le_pow_left₀ ρn wide N
      _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have rev : U^N≤B^N*h^(-(N:ℝ)*η) := by
    have z := pow_le_pow_left₀ u0 inverse N
    rw [mul_pow] at z
    calc
      _≤_ := z
      _=_ := by
        congr 1
        rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
        congr 1
        ring
  apply early.trans
  calc
    _ ≤ h^(γ*(N:ℝ))*(M*h^(-λ))+
        (N:ℝ)*(A*h^tailPower)*(B^N*h^(-(N:ℝ)*η))*(M*h^(-λ)) := by
      refine add_le_add ?_ ?_
      · apply (mul_le_mul_of_nonneg_left p₀ (pow_nonneg ρn _)).trans
        exact mul_le_mul_of_nonneg_right fwd (mul_nonneg Mn (Real.rpow_nonneg hp.le _))
      · have nN : 0≤(N:ℝ) := by positivity
        have qt : 0≤M*h^(-λ) := mul_nonneg Mn (Real.rpow_nonneg hp.le _)
        have us : 0≤B^N*h^(-(N:ℝ)*η) := mul_nonneg (pow_nonneg Bn _) (Real.rpow_nonneg hp.le _)
        have th := thin
        have nn : 0≤(N:ℝ)*T*U^N := mul_nonneg (mul_nonneg nN Tn) (pow_nonneg u0 _)
        apply (mul_le_mul_of_nonneg_left h₀ nn).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left th nN) rev (pow_nonneg u0 _)
            (mul_nonneg nN (mul_nonneg An (Real.rpow_nonneg hp.le _)))) qt
    _ = _ := by
      have fwdEq : h^(γ*(N:ℝ)-λ)=h^(γ*(N:ℝ))*h^(-λ) := by
        rw [sub_eq_add_neg,Real.rpow_add hp]
      have revEq : h^(tailPower-(N:ℝ)*η-λ)=h^tailPower*h^(-(N:ℝ)*η)*h^(-λ) := by
        rw [show tailPower-(N:ℝ)*η-λ=tailPower+(-(N:ℝ)*η)+(-λ) by ring,
          Real.rpow_add hp,Real.rpow_add hp]
      rw [fwdEq,revEq]
      ring

#print axioms ordinary_finite_tape_two_prices
#print axioms ordinary_finite_tape_exponent

/-- On the actual W1 width, the same early coefficient and sampled
spectral fee leave the native visit power. This is the sharper gate needed
at that visit count; the weaker E/1400 gate is not used here. -/
theorem native_ordinary_tape_wide_gate {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {h d b B ρ:ℝ} (hp:0<h) (h₁:h≤1)
    (ηsmall:par.η<blockExponent stage/400000)
    (bn:0≤B) (db:d≤2*h^(blockExponent stage/2))
    (bw:b=(33:ℝ)/128*h^(blockExponent stage/2-blockExponent stage/640))
    (raw:ρ≤B*(1+(h^par.η)⁻¹)*(d/b))
    (early:16*B*h^(blockExponent stage/5120-par.η)≤1) :
    ρ≤h^(7*blockExponent stage/5120) := by
  let E := blockExponent stage
  have Epos : 0<E := blockExponent_pos stage
  have bp : 0<b := by rw [bw]; positivity
  have delta : 0<E/5120-par.η := by dsimp only [E] at *; linarith
  have width : d/b≤8*h^(E/640) := by
    apply (div_le_iff₀ bp).2
    rw [bw]
    calc
      _ ≤ 2*h^(E/2) := db
      _ ≤ (8*(33:ℝ)/128)*h^(E/2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp.le _)
      _ = _ := by
        change (8*(33:ℝ)/128)*h^(E/2) = 8*h^(E/640)*((33:ℝ)/128*h^(E/2-E/640))
        have split : h^(E/2)=h^(E/640)*h^(E/2-E/640) := by
          rw [←Real.rpow_add hp]
          congr 1 <;> ring
        rw [split]
        ring
  have inv₁ : 1≤h^(-par.η) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h₁
      (neg_nonpos.mpr par.eta_pos.le)
  have loss : 1+(h^par.η)⁻¹≤2*h^(-par.η) := by
    rw [←Real.rpow_neg hp.le]
    linarith
  calc
    ρ ≤ B*(1+(h^par.η)⁻¹)*(d/b) := raw
    _ ≤ (B*(2*h^(-par.η)))*(8*h^(E/640)) := by
      by_cases hd : 0≤d/b
      · exact mul_le_mul (mul_le_mul_of_nonneg_left loss bn) width hd (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hd)).trans (by positivity)
    _ = (16*B*h^(E/5120-par.η))*h^(7*E/5120) := by
      have main : h^(-par.η)*h^(E/640)=h^(E/5120-par.η)*h^(7*E/5120) := by
        rw [←Real.rpow_add hp,←Real.rpow_add hp]
        congr 1
        ring
      calc
        _ = (16*B)*(h^(-par.η)*h^(E/640)) := by ring
        _ = _ := by rw [main]; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) early


/-- The strengthened native wide-room gate is an early amplitude threshold,
not a subsequent choice after reading the measured row. -/
theorem native_ordinary_tape_wide_cap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (ηsmall:par.η<blockExponent stage/400000) (B:ℝ) (bn:0≤B) :
    ∃ cap:OffsetPos,∀ h:ℝ,0<h→h≤(cap:ℝ)→
      16*B*h^(blockExponent stage/5120-par.η)≤1 := by
  let E := blockExponent stage
  let δ := E/5120-par.η
  let C := max 1 (16*B)
  have Epos : 0<E := blockExponent_pos stage
  have dp : 0<δ := by dsimp only [δ,E] at *; linarith
  have cp : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  let cap : OffsetPos := ⟨(C⁻¹)^δ⁻¹,Real.rpow_pos_of_pos (inv_pos.mpr cp) _⟩
  refine ⟨cap,?_⟩
  intro h hp enter
  have enabled := Real.rpow_le_rpow hp.le enter dp.le
  have eq : (cap:ℝ)^δ=C⁻¹ := by
    change ((C⁻¹)^δ⁻¹)^δ=C⁻¹
    rw [←Real.rpow_mul (inv_nonneg.mpr cp.le),inv_mul_cancel₀ dp.ne',Real.rpow_one]
  calc
    _ ≤ C*h^δ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _ ≤ C*(cap:ℝ)^δ := mul_le_mul_of_nonneg_left enabled cp.le
    _ = _ := by rw [eq,mul_inv_cancel₀ cp.ne']

#print axioms native_ordinary_tape_wide_cap

/-- Apply the two-price finite tape estimate to the literal native W1
visit count. The analytic initial norm is paid on the prescribed
vacuum; its complex scale stays as an exact exterior multiplier. -/
theorem native_ordinary_tape_terminal_price
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h) (h₁:h≤1)
    (ρ U T M A B:ℝ) (scale:ℂ)
    (ρn:0≤ρ) (ρ₁:ρ≤1) (U₁:1≤U) (Tn:0≤T)
    (Mn:0≤M) (An:0≤A) (Bn:0≤B) :
    let N := 2*nativeGridFeedbackDepth n stage+2
    let γ := 7*blockExponent stage/5120
    ρ≤h^γ → U≤B*h^(-par.η) → T≤A*h^(6+(N:ℝ)*par.η) →
    ∀ (p q:ℕ→ℝ),0≤q 0 → p 0≤M*‖scale‖ → q 0≤M*‖scale‖ →
      (∀ j<N,q (j+1)≤U*q j) → (∀ j<N,p (j+1)≤ρ*p j+T*q j) →
      p N≤(M*‖scale‖)*(1+(N:ℝ)*A*B^N)*h^(3:ℝ) := by
  intro N γ wide inverse thin p q q₀ p₀ h₀ high low
  let d := nativeGridFeedbackDepth n stage
  have depth : 4<((d+1:ℕ):ℝ)*physicalFeedbackMargin stage :=
    (nativeGridFeedbackDepth_spec n stage).1
  have atLeast : 3≤γ*(N:ℝ) := by
    have h : γ*(N:ℝ)=(875/1024:ℝ)*((d+1:ℕ):ℝ)*physicalFeedbackMargin stage := by
      dsimp only [γ,N,d,physicalFeedbackMargin]
      push_cast
      ring
    rw [h]
    linarith only [depth]
  let S := M*‖scale‖
  have sn : 0≤S := mul_nonneg Mn (norm_nonneg _)
  have initP : p 0≤S*h^(-(0:ℝ)) := by simpa only [neg_zero,Real.rpow_zero,mul_one] using p₀
  have initQ : q 0≤S*h^(-(0:ℝ)) := by simpa only [neg_zero,Real.rpow_zero,mul_one] using h₀
  have spent := ordinary_finite_tape_exponent N hp h₁ γ par.η 0 ρ U T S A B
    (6+(N:ℝ)*par.η) ρn ρ₁ U₁ Tn sn An Bn wide inverse thin p q q₀ initP initQ high low
  apply spent.trans
  rw [sub_zero,show (6+(N:ℝ)*par.η)-(N:ℝ)*par.η-0=6 by ring]
  calc
    _ ≤ S*h^(3:ℝ)+(N:ℝ)*A*B^N*S*h^(3:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp h₁ atLeast) sn)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp h₁ (by norm_num)) (by positivity))
    _ = _ := by dsimp only [S]; ring

theorem native_ordinary_tape_physical_scale (d₀:OffsetPos) :
    ‖-Complex.I*((d₀:ℝ):ℂ)^3/4‖=(d₀:ℝ)^3/4 := by
  rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d₀.property.le]
  norm_num

/-- The remaining factor of h pays the final prescribed unit price. The
threshold is early and does not depend on the selected vacuum scale. -/
theorem native_ordinary_tape_h2_gate (C budget : ℝ) (cn:0≤C) (pos:0<budget) :
    ∃ cap:OffsetPos,∀ (h:ℝ) (scale:ℂ),0<h→h≤(cap:ℝ)→
      C*‖scale‖*h^(3:ℝ)≤budget*‖scale‖*h^(2:ℝ) := by
  have one : 0<1+C := by linarith
  let cap : OffsetPos := ⟨min 1 (budget/(1+C)),lt_min zero_lt_one (div_pos pos one)⟩
  refine ⟨cap,?_⟩
  intro h scale hp hl
  have paid : h*(1+C)≤budget := (le_div_iff₀ one).mp (hl.trans (min_le_right _ _))
  have charge : h*C≤budget := (mul_le_mul_of_nonneg_left (by linarith) hp.le).trans paid
  calc
    _ = (h*C)*(‖scale‖*h^(2:ℝ)) := by
      rw [show (3:ℝ)=1+2 by norm_num,Real.rpow_add hp,Real.rpow_one]
      ring
    _ ≤ budget*(‖scale‖*h^(2:ℝ)) := mul_le_mul_of_nonneg_right charge
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le _))
    _ = _ := by ring

#print axioms native_ordinary_tape_h2_gate

#print axioms native_ordinary_tape_wide_gate
#print axioms native_ordinary_tape_terminal_price
#print axioms native_ordinary_tape_physical_scale

open CriticalEmbedding.Feedback.PhysicalBand

/-- The response asks for the original two-row inverse at every scalar
action input as well as at every observed output. No new slot is chosen. -/
def ordinaryNativeProfileRequest (inverse action : ℕ→ℕ→Finset (ℕ×ℕ)) (r:ℕ) :
    Finset (ℕ×ℕ) :=
  let out := Finset.Iic (r,r+1)
  let envelopes := out ∪ out.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
  out ∪ envelopes.biUnion (fun p:ℕ×ℕ ↦ inverse p.1 p.2)

def ordinaryNativeProfileSourceOrder (inverse action : ℕ→ℕ→Finset (ℕ×ℕ)) (r:ℕ) : ℕ :=
  let req := ordinaryNativeProfileRequest inverse action r
  max 1 (max (req.sup Prod.fst) (req.sup Prod.snd))

/-- Pad the actual source requests by precisely the two extra weights
and the derivative needed by the spatial remainder. The old history
order recursion then adds the bought collar moments. -/
def ordinaryNativeProfileLadder (inverse action : ℕ→ℕ→Finset (ℕ×ℕ)) (r:ℕ) :
    Finset (ℕ×ℕ) :=
  let J := ordinaryNativeProfileSourceOrder inverse action r
  insert (J+2,J+1) (ordinaryNativeProfileRequest inverse action r)

theorem ordinary_native_source_order_of_mem
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) {r k l:ℕ}
    (hit:(k,l)∈ordinaryNativeProfileRequest inverse action r) :
    k≤ordinaryNativeProfileSourceOrder inverse action r ∧
      l≤ordinaryNativeProfileSourceOrder inverse action r := by
  exact ⟨((Finset.le_sup (f:=Prod.fst) hit).trans (le_max_left _ _)).trans (le_max_right _ _),
    ((Finset.le_sup (f:=Prod.snd) hit).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

theorem ordinary_native_profile_ladder_paid
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) (moments base visits:ℕ) :
    let request := ordinaryNativeProfileLadder inverse action
    let grade := fun p ↦ historyProfileOrder request moments base (visits-p)
    let need := historyProfileOrder request moments base (visits+1)
    (∀ p,grade p≤need) ∧
    ∀ p<visits,
      ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+moments≤grade p := by
  intro request grade need
  have rules := history_profile_chain request moments base visits
  have mono : Monotone (historyProfileOrder request moments base) := by
    apply monotone_nat_of_le_succ
    intro i
    exact (Nat.le_succ _).trans (history_profile_step request moments base i).1
  refine ⟨fun p ↦ mono (by omega : visits-p≤visits+1),?_⟩
  intro p hp
  have buy := (rules.2.2.1 p hp).1
  let J := ordinaryNativeProfileSourceOrder inverse action (grade (p+1))
  have goalMem : (J+2,J+1)∈historyProfileRectangle request (grade (p+1)) := by
    apply Finset.mem_union_left
    exact Finset.mem_insert_self _ _
  have row : J+2≤(historyProfileRectangle request (grade (p+1))).sup Prod.fst :=
    Finset.le_sup (f:=Prod.fst) goalMem
  exact (Nat.add_le_add_right row moments).trans buy

private theorem ordinary_native_profile_sup
    {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝕜:Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (f:SchwartzMap X F) (w l:ℕ) (C:ℝ) (nn:0≤C)
    (paid:∀ k≤w,∀ j≤l, SchwartzMap.seminorm 𝕜 k j f≤C) :
    ((Finset.Iic (w,l)).sup (schwartzSeminormFamily 𝕜 X F)) f≤C := by
  classical
  apply Seminorm.finset_sup_apply_le nn
  intro p hp
  have le := Finset.mem_Iic.mp hp
  exact paid p.1 le.1 p.2 le.2

/-- All original four-profile rectangles imply the complete bill used
by the one-step estimate. The collar needs only the prepaid additional
moment at the preceding rung. -/
theorem ordinary_native_profile_return_rectangles
    {grade J k pTail:ℕ} {C:ℝ}
    {A B:SchwartzMap X ℂ} {a b:SchwartzMap X (StrongDual ℝ X)}
    (paid:∀ w≤grade,RegisteredProfileCosts grade w A B a b C)
    (hgrade:J+2+pTail≤grade) (hk:k≤J) :
    let wideAB := ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B
    let wideC := ordinaryTapeRealPrice k (J+1) a+ordinaryTapeRealPrice k (J+1) b
    let driftC := ordinaryTapeDriftPrice k J a+ordinaryTapeDriftPrice k J b
    let tailAB := ordinaryTapeComplexPrice (k+pTail) J A+ordinaryTapeComplexPrice (k+pTail) J B
    let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) a+ordinaryTapeRealPrice (k+pTail) (J+1) b
    wideAB+wideC+driftC ≤ (4*(2:ℝ)^grade+4*(J+1))*C ∧
    tailAB+tailC ≤ (4*(2:ℝ)^grade)*C := by
  intro wideAB wideC driftC tailAB tailC
  have nn : 0≤C := (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) A).trans
    ((paid 0 (Nat.zero_le _)).2 0 (Nat.zero_le _)).2.1
  have prices (w l:ℕ) (hw:w≤grade) (hl:l≤grade+1) := (paid w hw).2 l hl
  have ra (w l:ℕ) (hw:w≤grade) (hl:l≤grade+1) :
      ((Finset.Iic (w,l)).sup (schwartzSeminormFamily ℂ X ℂ)) A≤C :=
    ordinary_native_profile_sup A w l C nn
      (fun k hk j hj ↦ (prices k j (hk.trans hw) (hj.trans hl)).2.1)
  have rb (w l:ℕ) (hw:w≤grade) (hl:l≤grade+1) :
      ((Finset.Iic (w,l)).sup (schwartzSeminormFamily ℂ X ℂ)) B≤C :=
    ordinary_native_profile_sup B w l C nn
      (fun k hk j hj ↦ (prices k j (hk.trans hw) (hj.trans hl)).2.2.1)
  have ca (w l:ℕ) (hw:w≤grade) (hl:l≤grade+1) :
      ordinaryTapeRealPrice w l a≤(2:ℝ)^grade*C := by
    unfold ordinaryTapeRealPrice
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hw)
      (ordinary_native_profile_sup a w l C nn
        (fun k hk j hj ↦ (prices k j (hk.trans hw) (hj.trans hl)).2.2.2.1))
      (apply_nonneg _ _) (by positivity)
  have cb (w l:ℕ) (hw:w≤grade) (hl:l≤grade+1) :
      ordinaryTapeRealPrice w l b≤(2:ℝ)^grade*C := by
    unfold ordinaryTapeRealPrice
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hw)
      (ordinary_native_profile_sup b w l C nn
        (fun k hk j hj ↦ (prices k j (hk.trans hw) (hj.trans hl)).2.2.2.2))
      (apply_nonneg _ _) (by positivity)
  have sab : wideAB≤(2:ℝ)^grade*C+(2:ℝ)^grade*C := by
    exact add_le_add
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show J+2≤grade by omega))
        (ra (J+2) (J+1) (by omega) (by omega)) (apply_nonneg _ _) (by positivity))
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show J+2≤grade by omega))
        (rb (J+2) (J+1) (by omega) (by omega)) (apply_nonneg _ _) (by positivity))
  have sc : wideC≤(2:ℝ)^grade*C+(2:ℝ)^grade*C :=
    add_le_add (ca k (J+1) (by omega) (by omega)) (cb k (J+1) (by omega) (by omega))
  have sd : driftC≤((J+1:ℕ):ℝ)*(4*C) := by
    unfold driftC ordinaryTapeDriftPrice
    rw [←Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ Finset.range (J+1), (4*C) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have lJ := Finset.mem_range.mp hl
        have one := prices k l (by omega) (by omega)
        have two := prices (k+1) l (by omega) (by omega)
        linarith only [one.2.2.2.1,one.2.2.2.2,two.2.2.2.1,two.2.2.2.2]
      _ = _ := by simp
  have tab : tailAB≤(2:ℝ)^grade*C+(2:ℝ)^grade*C := by
    dsimp only [tailAB,ordinaryTapeComplexPrice]
    exact add_le_add
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show k+pTail≤grade by omega))
        (ra (k+pTail) J (by omega) (by omega)) (apply_nonneg _ _) (by positivity))
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show k+pTail≤grade by omega))
        (rb (k+pTail) J (by omega) (by omega)) (apply_nonneg _ _) (by positivity))
  have tc : tailC≤(2:ℝ)^grade*C+(2:ℝ)^grade*C :=
    add_le_add (ca (k+pTail) (J+1) (by omega) (by omega)) (cb (k+pTail) (J+1) (by omega) (by omega))
  exact ⟨(add_le_add (add_le_add sab sc) sd).trans_eq (by push_cast; ring),
    (add_le_add tab tc).trans_eq (by ring)⟩


/-- Price every visit using its actual next-source estimate. The first material
visit is allowed its different remainder, with the same profile budget.
 'response' is the linear
input-to-profile payment for the measured canonical inverse; it is only
spent after the preceding source has been paid. The last artificial
source grade is bookkeeping and selects no field. -/
theorem ordinary_native_tape_all_profile_costs_from_returns
    {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ))
    (L:ℕ) (Lpos:0<L) (grade:ℕ→ℕ)
    (h η gain initial d:ℝ) (hp:0<h) (hd:0<d) (init:0≤initial)
    (fee solution:Fin L→ℝ) (sn:∀ i,0≤solution i) (fpay:∀ i,solution i≤fee i)
    (src:Fin (L+1)→SchwartzMap X (K→L[ℝ] ℂ)) (zero:src 0=0)
    (A B:ℕ→SchwartzMap X ℂ) (a b:ℕ→SchwartzMap X (StrongDual ℝ X))
    (start:∀ w≤grade 0,RegisteredProfileCosts (grade 0) w (A 0) (B 0) (a 0) (b 0)
      (solution ⟨0,Lpos⟩*h^(-η)*(d^3*initial)))
    (response:∀ (i:Fin L), i.val≠0 → ∀ V:ℝ,0≤V →
      (∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
        SchwartzMap.seminorm ℝ k l (src i.castSucc)≤V) →
      ∀ w≤grade i.val, RegisteredProfileCosts (grade i.val) w (A i.val) (B i.val) (a i.val) (b i.val)
        (solution i*h^(-η)*V))
    (returns:∀ (i:Fin L) k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade (i.val+1)) →
      ∀ budget:ℝ,0≤budget →
      (∀ w≤grade i.val,RegisteredProfileCosts (grade i.val) w
        (A i.val) (B i.val) (a i.val) (b i.val) budget) →
      SchwartzMap.seminorm ℝ k l (src i.succ)≤h^gain*budget) :
    let vals := registeredFineValues fee h η gain initial
    (∀ j : Fin (L+1),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade j.val) →
      SchwartzMap.seminorm ℝ k l (src j)≤d^3*vals j.val) ∧
    ∀ p : Fin L,∀ w≤grade p.val,
      RegisteredProfileCosts (grade p.val) w (A p.val) (B p.val) (a p.val) (b p.val)
        (solution p*h^(-η)*(d^3*vals p.val)) := by
  intro vals
  have feeNN (p:Fin L) : 0≤fee p := (sn p).trans (fpay p)
  have valsNN (j:ℕ) (hj:j≤L) : 0≤vals j := by
    obtain ⟨one,price⟩ := registered_fine_prefix fee feeNN h η gain initial init j hj
    change registeredFineValues fee h η gain initial j = _ at price
    rw [price]
    exact mul_nonneg one (pow_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
      (Real.rpow_nonneg hp.le _)) _)
  have startBill : ∀ p:Fin L, (∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade p.val) →
      SchwartzMap.seminorm ℝ k l (src p.castSucc)≤d^3*vals p.val) →
      ∀ w≤grade p.val,RegisteredProfileCosts (grade p.val) w (A p.val) (B p.val) (a p.val) (b p.val)
        (solution p*h^(-η)*(d^3*vals p.val)) := by
    intro i paid
    by_cases ini : i.val=0
    · have eq : i=⟨0,Lpos⟩ := Fin.ext ini
      rw [eq]
      exact start
    · exact response i ini _ (mul_nonneg (pow_nonneg hd.le _) (valsNN _ i.isLt.le)) paid
  have indexed : ∀ j:ℕ,∀ hj:j≤L,∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade j) →
      SchwartzMap.seminorm ℝ k l (src ⟨j,Nat.lt_succ_of_le hj⟩)≤d^3*vals j := by
    intro j
    induction j with
    | zero =>
      intro jzero k l _
      rw [show (⟨0,Nat.lt_succ_of_le jzero⟩:Fin (L+1))=0 from Fin.ext rfl,zero,map_zero]
      exact mul_nonneg (pow_nonneg hd.le _) init
    | succ j ih =>
      intro hj k l hit
      let i : Fin L := ⟨j,by omega⟩
      let price := solution i*h^(-η)*(d^3*vals j)
      have priceNN : 0≤price := mul_nonneg
        (mul_nonneg (sn i) (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg hd.le _) (valsNN j (by omega)))
      have paid := startBill i (fun k l hk ↦ ih (by omega) k l hk)
      have next := returns i k l hit price priceNN paid
      change SchwartzMap.seminorm ℝ k l (src i.succ)≤d^3*vals (j+1)
      apply next.trans
      show h^gain*price≤d^3*vals (j+1)
      have advance := registered_fine_values_succ fee h η gain initial i
      change vals (j+1)=fee i*h^(-η)*h^gain*vals j at advance
      rw [advance]
      calc
        _ = solution i*(h^gain*h^(-η)*(d^3*vals j)) := by dsimp only [price]; ring
        _ ≤ fee i*(h^gain*h^(-η)*(d^3*vals j)) :=
          mul_le_mul_of_nonneg_right (fpay i) (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _))
            (mul_nonneg (pow_nonneg hd.le _) (valsNN j (by omega))))
        _ = _ := by ring
  exact ⟨fun j ↦ indexed j.val (Nat.le_of_lt_succ j.isLt),
    fun p ↦ startBill p (fun k l hit ↦ indexed p.val p.isLt.le k l hit)⟩


/-- Apply one bought geometric return to the entire rectangular profile
budget. This helper is used for ordinary later visits and for the plain
proxy of the same first material profile. -/
theorem ordinary_native_profile_return_consumes_step
    {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ))
    (L:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (hgrades:∀ p≤L,grade p≤need)
    (ladder:∀ p<L,ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p)
    (h gain d wideWidth T C:ℝ) (hd:0<d) (wp:0<wideWidth) (tn:0≤T) (cn:0≤C)
    (src:Fin (L+1)→SchwartzMap X (K→L[ℝ] ℂ))
    (A B:ℕ→SchwartzMap X ℂ) (a b:ℕ→SchwartzMap X (StrongDual ℝ X))
    (step:∀ (i:Fin L) (J k l:ℕ), 1≤J → J≤need → k≤J → l≤J →
      let wideAB := ordinarySchwartzRectangle n J (A i.val)+ordinarySchwartzRectangle n J (B i.val)
      let wideC := ordinaryTapeRealPrice k (J+1) (a i.val)+ordinaryTapeRealPrice k (J+1) (b i.val)
      let driftC := ordinaryTapeDriftPrice k J (a i.val)+ordinaryTapeDriftPrice k J (b i.val)
      let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A i.val)+ordinaryTapeComplexPrice (k+pTail) J (B i.val)
      let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a i.val)+ordinaryTapeRealPrice (k+pTail) (J+1) (b i.val)
      SchwartzMap.seminorm ℝ k l (src i.succ)≤C*((d/wideWidth)*(wideAB+wideC+driftC)+T*(tailAB+tailC)))
    (entry:C*(4*(2:ℝ)^need+4*((need+1:ℕ):ℝ))*(d/wideWidth+T)≤h^gain) :
    ∀ (i:Fin L) k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade (i.val+1)) →
      ∀ budget:ℝ,0≤budget →
      (∀ w≤grade i.val,RegisteredProfileCosts (grade i.val) w (A i.val) (B i.val) (a i.val) (b i.val) budget) →
      SchwartzMap.seminorm ℝ k l (src i.succ)≤h^gain*budget := by
  intro i k l hit budget bNN paid
  let J := ordinaryNativeProfileSourceOrder inverse action (grade (i.val+1))
  have sum : J+2+pTail≤grade i.val := ladder i.val i.isLt
  have jn : J≤need := (show J≤grade i.val by omega).trans (hgrades _ i.isLt.le)
  have jone : 1≤J := le_max_left _ _
  obtain ⟨hk,hl⟩ := ordinary_native_source_order_of_mem inverse action hit
  have exactPrice := step i J k l jone jn hk hl
  have all := ordinary_native_profile_return_rectangles paid sum hk
  let a₀ : ℝ := 4*(2:ℝ)^need+4*((need+1:ℕ):ℝ)
  have ab : (4*(2:ℝ)^grade i.val+4*(J+1))*budget≤a₀*budget := by
    apply mul_le_mul_of_nonneg_right _ bNN
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hgrades _ i.isLt.le)) (by norm_num))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ jn) (by norm_num))
  have tail : (4*(2:ℝ)^grade i.val)*budget≤a₀*budget := by
    apply mul_le_mul_of_nonneg_right _ bNN
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hgrades _ i.isLt.le)) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ C*((d/wideWidth)*(a₀*budget)+T*(a₀*budget)) := exactPrice.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (all.1.trans ab) (div_nonneg hd.le wp.le))
          (mul_le_mul_of_nonneg_left (all.2.trans tail) tn)) cn)
    _ = (C*a₀*(d/wideWidth+T))*budget := by ring
    _ ≤ h^gain*budget := mul_le_mul_of_nonneg_right entry bNN

/-- Price every visit on the same native tape. 'response' is the linear
input-to-profile payment for the measured canonical inverse; it is only
spent after the preceding source has been paid. The last artificial
source grade is bookkeeping and selects no field. -/
theorem ordinary_native_tape_all_profile_costs
    {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ))
    (L:ℕ) (Lpos:0<L) (grade:ℕ→ℕ) (need pTail:ℕ)
    (hgrades:∀ p≤L,grade p≤need)
    (ladder:∀ p<L,ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p)
    (h η gain initial d wideWidth T C:ℝ)
    (hp:0<h) (hd:0<d) (wp:0<wideWidth) (tn:0≤T) (cn:0≤C) (init:0≤initial)
    (fee solution:Fin L→ℝ) (sn:∀ i,0≤solution i) (fpay:∀ i,solution i≤fee i)
    (src:Fin (L+1)→SchwartzMap X (K→L[ℝ] ℂ)) (zero:src 0=0)
    (A B:ℕ→SchwartzMap X ℂ) (a b:ℕ→SchwartzMap X (StrongDual ℝ X))
    (start:∀ w≤grade 0,RegisteredProfileCosts (grade 0) w (A 0) (B 0) (a 0) (b 0)
      (solution ⟨0,Lpos⟩*h^(-η)*(d^3*initial)))
    (response:∀ (i:Fin L), i.val≠0 → ∀ V:ℝ,0≤V →
      (∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
        SchwartzMap.seminorm ℝ k l (src i.castSucc)≤V) →
      ∀ w≤grade i.val, RegisteredProfileCosts (grade i.val) w (A i.val) (B i.val) (a i.val) (b i.val)
        (solution i*h^(-η)*V))
    (step:∀ (i:Fin L) (J k l:ℕ), 1≤J → J≤need → k≤J → l≤J →
      let wideAB := ordinarySchwartzRectangle n J (A i.val)+ordinarySchwartzRectangle n J (B i.val)
      let wideC := ordinaryTapeRealPrice k (J+1) (a i.val)+ordinaryTapeRealPrice k (J+1) (b i.val)
      let driftC := ordinaryTapeDriftPrice k J (a i.val)+ordinaryTapeDriftPrice k J (b i.val)
      let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A i.val)+ordinaryTapeComplexPrice (k+pTail) J (B i.val)
      let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a i.val)+ordinaryTapeRealPrice (k+pTail) (J+1) (b i.val)
      SchwartzMap.seminorm ℝ k l (src i.succ)≤C*((d/wideWidth)*(wideAB+wideC+driftC)+T*(tailAB+tailC)))
    (entry:C*(4*(2:ℝ)^need+4*((need+1:ℕ):ℝ))*(d/wideWidth+T)≤h^gain) :
    let vals := registeredFineValues fee h η gain initial
    (∀ j : Fin (L+1),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade j.val) →
      SchwartzMap.seminorm ℝ k l (src j)≤d^3*vals j.val) ∧
    ∀ p : Fin L,∀ w≤grade p.val,
      RegisteredProfileCosts (grade p.val) w (A p.val) (B p.val) (a p.val) (b p.val)
        (solution p*h^(-η)*(d^3*vals p.val)) := by
  refine ordinary_native_tape_all_profile_costs_from_returns inverse action L Lpos grade h η gain initial d
    hp hd init fee solution sn fpay src zero A B a b start response ?_
  exact ordinary_native_profile_return_consumes_step inverse action L grade need pTail hgrades ladder
    h gain d wideWidth T C hd wp tn cn src A B a b step entry

#print axioms ordinary_native_profile_ladder_paid
#print axioms ordinary_native_tape_all_profile_costs

/-- All constants in this response price are read before selecting a
Gaussian slot. The Cartesian action only adds first-order profile
requests; the complementary section spends no second spectral inverse. -/
def ordinaryNativeProfileResponseFee
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost actionCost:ℕ→ℕ→ℝ)
    (marks lossCap colCap sectionCap:ℝ) (r:ℕ) : ℝ :=
  let out := Finset.Iic (r,r+1)
  let envelopes := out ∪ out.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
  let ab := 4*marks*lossCap*(1+∑ p∈envelopes,abCost p.1 p.2)
  let row := colCap*(1+∑ p∈out,actionCost p.1 p.2)
  ((r+2:ℕ):ℝ)*(ab+sectionCap*(1+2*row*ab))

/-- Spend the sampled left rows and the literal complementary section at
one visit. This is the response input of the all-visits induction. -/
theorem MaterialHaarRoom.native_ordinary_profile_response
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:X)
    (t:body (P.sheet j) (P.arity j))
    (source:SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ))
    (A B:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X))
    (tests:Fin 2→(N₁.row c).ker)
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost actionCost:ℕ→ℕ→ℝ)
    (abNN:∀ k l,0≤abCost k l) (acNN:∀ k l,0≤actionCost k l)
    (h η marks loss lossCap colCap sectionCap V:ℝ) (hp:0<h) (h1:h≤1) (ηn:0≤η)
    (lm:0≤lossCap) (lcol:0≤colCap) (ls:0≤sectionCap) (vn:0≤V)
    (left:∀ i,‖tests i‖≤marks) (lossPick:loss≤lossCap*(1+(h^η)⁻¹))
    (r:ℕ)
    (sourcePaid:∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action r →
      SchwartzMap.seminorm ℝ k l source≤V)
    (abPaid:∀ k l,SchwartzMap.seminorm ℂ k l A+SchwartzMap.seminorm ℂ k l B≤
      abCost k l*loss*∑ i:Fin 2,((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
        (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) source))
    (actionPaid:∀ k l,SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 A B)≤
      actionCost k l*colCap*(((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) A+
        ((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) B))
    (complementPaid:∀ k l (E:ℝ),
      SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 A B)≤E →
      SchwartzMap.seminorm ℝ k l a+SchwartzMap.seminorm ℝ k l b≤
        sectionCap*(SchwartzMap.seminorm ℝ k l source+E)) :
    ∀ w≤r,RegisteredProfileCosts r w A B a b
      (ordinaryNativeProfileResponseFee inverse action abCost actionCost marks lossCap colCap sectionCap r *
        h^(-η)*V) := by
  classical
  let out := Finset.Iic (r,r+1)
  let envelopes := out ∪ out.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
  let ab := 4*marks*lossCap*(1+∑ p∈envelopes,abCost p.1 p.2)
  let row := colCap*(1+∑ p∈out,actionCost p.1 p.2)
  let price := (ab+sectionCap*(1+2*row*ab))*h^(-η)*V
  have marksNN : 0≤marks := (norm_nonneg _).trans (left 0)
  have inv : 1≤h^(-η) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1 (neg_nonpos.mpr ηn)
  have lossBound : loss≤2*lossCap*h^(-η) := by
    apply lossPick.trans
    rw [←Real.rpow_neg hp.le]
    nlinarith only [mul_nonneg lm (sub_nonneg.mpr inv)]
  have nab : 0≤ab := by
    dsimp only [ab]
    positivity
  have nr : 0≤row := by
    dsimp only [row]
    positivity
  have np : 0≤price := by dsimp only [price]; positivity
  have read (k l:ℕ) (inside:(k,l)∈envelopes) (i:Fin 2) :
      ((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
        (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) source)≤marks*V := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg marksNN vn)
    intro q hq
    let eval : ((N₁.row c).ker→L[ℝ] ℂ)→L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (tests i)
    have normEval : ‖eval‖≤marks := by
      apply ContinuousLinearMap.opNorm_le_bound _ marksNN
      intro F
      exact (F.le_opNorm (tests i)).trans
        ((mul_le_mul_of_nonneg_left (left i) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have req : q∈ordinaryNativeProfileRequest inverse action r := by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨(k,l),inside,hq⟩
    exact (schwartz_seminorm_postcompCLM_le eval source q.1 q.2).trans
      (mul_le_mul normEval (sourcePaid q.1 q.2 req) (apply_nonneg _ _) marksNN)
  have abBound (k l:ℕ) (inside:(k,l)∈envelopes) :
      SchwartzMap.seminorm ℂ k l A+SchwartzMap.seminorm ℂ k l B≤ab*h^(-η)*V := by
    let R := ∑ i:Fin 2,((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
        (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) source)
    have r0 : 0≤R := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have testBound : R≤2*(marks*V) := by
      have bnd := Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 2))) (fun i _ ↦ read k l inside i)
      simpa [R,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul] using bnd
    have costBound : abCost k l≤1+∑ p∈envelopes,abCost p.1 p.2 :=
      (Finset.single_le_sum (f:=fun p:ℕ×ℕ ↦ abCost p.1 p.2)
        (fun p _ ↦ abNN p.1 p.2) inside).trans (le_add_of_nonneg_left (by norm_num))
    apply (abPaid k l).trans
    change abCost k l*loss*R≤_
    calc
      _ ≤ abCost k l*(2*lossCap*h^(-η))*R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lossBound (abNN _ _)) r0
      _ ≤ (1+∑ p∈envelopes,abCost p.1 p.2)*(2*lossCap*h^(-η))*(2*(marks*V)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right costBound (by positivity)) testBound r0 (by positivity)
      _ = _ := by dsimp only [ab]; ring
  have final (k l:ℕ) (inside:(k,l)∈out) :
      (SchwartzMap.seminorm ℂ k l A+SchwartzMap.seminorm ℂ k l B)+
        (SchwartzMap.seminorm ℝ k l a+SchwartzMap.seminorm ℝ k l b)≤price := by
    have qab := abBound k l (Finset.mem_union_left _ inside)
    have boundS : SchwartzMap.seminorm ℝ k l source≤V :=
      sourcePaid k l (Finset.mem_union_left _ inside)
    have opAB (q:ℕ×ℕ) (hq:q∈action k l) :
        SchwartzMap.seminorm ℂ q.1 q.2 A+SchwartzMap.seminorm ℂ q.1 q.2 B≤ab*h^(-η)*V :=
      abBound q.1 q.2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(k,l),inside,hq⟩))
    have Arect : ((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) A≤ab*h^(-η)*V := by
      apply Seminorm.finset_sup_apply_le (by positivity)
      exact fun q hq ↦ (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ q.1 q.2) B)).trans
        (opAB q hq)
    have Brect : ((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) B≤ab*h^(-η)*V := by
      apply Seminorm.finset_sup_apply_le (by positivity)
      exact fun q hq ↦ (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ q.1 q.2) A)).trans
        (opAB q hq)
    have actBound : actionCost k l*colCap≤row :=
      (mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (f:=fun p:ℕ×ℕ ↦ actionCost p.1 p.2)
          (fun p _ ↦ acNN p.1 p.2) inside).trans (le_add_of_nonneg_left (by norm_num))) lcol).trans_eq
        (by dsimp only [row]; ring)
    have ans : SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 A B)≤
        2*row*(ab*h^(-η)*V) := (actionPaid k l).trans
      ((mul_le_mul actBound (add_le_add Arect Brect)
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) nr).trans_eq (by ring))
    have comp := complementPaid k l _ ans
    have boundV : V≤h^(-η)*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right inv vn
    apply (add_le_add qab comp).trans
    have sum : SchwartzMap.seminorm ℝ k l source+2*row*(ab*h^(-η)*V) ≤
        (1+2*row*ab)*h^(-η)*V :=
      (add_le_add (boundS.trans boundV) le_rfl).trans_eq (by ring)
    calc
      _ ≤ ab*h^(-η)*V+sectionCap*((1+2*row*ab)*h^(-η)*V) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left sum ls)
      _ = _ := by dsimp only [price]; ring
  intro w hw
  have rowCost (l:ℕ) (hl:l≤r+1) := final w l (Finset.mem_Iic.mpr ⟨hw,hl⟩)
  let amount := fun l ↦ (SchwartzMap.seminorm ℂ w l A+SchwartzMap.seminorm ℂ w l B)+
    (SchwartzMap.seminorm ℝ w l a+SchwartzMap.seminorm ℝ w l b)
  have sumCost : (∑l ∈ Finset.range (r+2),amount l)≤((r+2:ℕ):ℝ)*price := by
    exact (Finset.sum_le_sum (fun l hl ↦ rowCost l (by have := Finset.mem_range.mp hl; omega))).trans_eq
      (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  have every (l:ℕ) (hl:l≤r+1) : amount l≤((r+2:ℕ):ℝ)*price := by
    exact (rowCost l hl).trans (le_mul_of_one_le_left np (by exact_mod_cast (show 1≤r+2 from by omega)))
  refine ⟨sumCost,?_⟩
  intro l hl
  have e := every l hl
  have nA := apply_nonneg (SchwartzMap.seminorm ℂ w l) A
  have nB := apply_nonneg (SchwartzMap.seminorm ℂ w l) B
  have na := apply_nonneg (SchwartzMap.seminorm ℝ w l) a
  have nb := apply_nonneg (SchwartzMap.seminorm ℝ w l) b
  exact ⟨e,(by dsimp only [amount] at e; linarith),
    (by dsimp only [amount] at e; linarith),
    (by dsimp only [amount] at e; linarith),(by dsimp only [amount] at e; linarith)⟩

#print axioms MaterialHaarRoom.native_ordinary_profile_response

/-- The high moment on the original collar makes its return as small as
the wide room factor. The single early threshold absorbs the finite
operator constants; the actual inverse factor remains in the visit fee. -/
theorem native_ordinary_profile_return_gate {stage:ℕ}
    (C A:ℝ) (need:ℕ) (cn:0≤C) (an:0≤A) :
    ∃ cap:OffsetPos,∀ (h d b T:ℝ),0<h→h≤(cap:ℝ)→
      d/b≤8*h^(blockExponent stage/640)→T≤A*h^(blockExponent stage/640)→
      C*(4*(2:ℝ)^need+4*((need+1:ℕ):ℝ))*(d/b+T)≤h^(7*blockExponent stage/5120) := by
  let E := blockExponent stage
  let Q := 4*(2:ℝ)^need+4*((need+1:ℕ):ℝ)
  let L := max 1 (C*Q*(8+A))
  have ep : 0<E/5120 := div_pos (blockExponent_pos stage) (by norm_num)
  have lp : 0<L := zero_lt_one.trans_le (le_max_left _ _)
  let cap : OffsetPos := ⟨(L⁻¹)^(E/5120)⁻¹,Real.rpow_pos_of_pos (inv_pos.mpr lp) _⟩
  refine ⟨cap,?_⟩
  intro h d b T hp enter wide tail
  have eq : (cap:ℝ)^(E/5120)=L⁻¹ := by
    change ((L⁻¹)^(E/5120)⁻¹)^(E/5120)=L⁻¹
    rw [←Real.rpow_mul (inv_nonneg.mpr lp.le),inv_mul_cancel₀ ep.ne',Real.rpow_one]
  have hb := Real.rpow_le_rpow hp.le enter ep.le
  have capPay : C*Q*(8+A)*h^(E/5120)≤1 := by
    calc
      _ ≤ L*h^(E/5120) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ L*(cap:ℝ)^(E/5120) := mul_le_mul_of_nonneg_left hb lp.le
      _ = _ := by rw [eq,mul_inv_cancel₀ lp.ne']
  calc
    _ ≤ C*Q*(8*h^(E/640)+A*h^(E/640)) :=
      mul_le_mul_of_nonneg_left (add_le_add wide tail) (by dsimp only [Q]; positivity)
    _ = (C*Q*(8+A)*h^(E/5120))*h^(7*E/5120) := by
      have powers : h^(E/640)=h^(E/5120)*h^(7*E/5120) := by
        rw [←Real.rpow_add hp]
        congr 1 <;> ring
      rw [powers]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) capPay

/-- Take the true initial field and all canonical responses on one
material tape, and produce every bill consumed by PlacedReturn. The
per-visit solution and fee are fixed from finite bounds before h. -/
theorem MaterialHaarRoom.exists_native_registered_profiles_from_returns
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost actionCost:ℕ→ℕ→ℝ)
    (abNN:∀ k l,0≤abCost k l) (actionNN:∀ k l,0≤actionCost k l)
    (marks lossCap colCap sectionCap:ℝ) (marksNN:0≤marks) (lm:0≤lossCap) (lc:0≤colCap) (ls:0≤sectionCap)
    (L:ℕ) (pos:0<L) (grade:ℕ→ℕ) :
    let out₀ := Finset.Iic (grade 0,grade 0+1)
    let env₀ := out₀ ∪ out₀.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
    ∃ (fee solution:Fin L→ℝ), (∀ i,0≤solution i ∧ solution i≤fee i) ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:X)
      (t:body (P.sheet j) (P.arity j))
      (tests:Fin 2→(N₁.row c).ker) (testPaid:∀ i,‖tests i‖≤marks)
      (h η gain initial d loss:ℝ)
      (hp:0<h) (h1:h≤1) (ηn:0≤η) (hd:0<d) (init:0≤initial)
      (lossPick:loss≤lossCap*(1+(h^η)⁻¹))
      (src:Fin (L+1)→SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)) (zero:src 0=0)
      (A B:ℕ→SchwartzMap X ℂ) (a b:ℕ→SchwartzMap X (StrongDual ℝ X))
      (vacuum:∀ k l,(k,l)∈env₀→
        SchwartzMap.seminorm ℂ k l (A 0)+SchwartzMap.seminorm ℂ k l (B 0)≤d^3*initial)
      (measure:∀ (i:Fin L),i.val≠0→∀ k l,
        SchwartzMap.seminorm ℂ k l (A i.val)+SchwartzMap.seminorm ℂ k l (B i.val)≤
        abCost k l*loss*∑ r:Fin 2,((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
          (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests r)) (src i.castSucc)))
      (actionPaid:∀ (i:Fin L) k l,
        SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A i.val) (B i.val))≤
        actionCost k l*colCap*
          (((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val)+
            ((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) (B i.val)))
      (complementPaid:∀ (i:Fin L) k l (E:ℝ),
        SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A i.val) (B i.val))≤E →
        SchwartzMap.seminorm ℝ k l (a i.val)+SchwartzMap.seminorm ℝ k l (b i.val)≤
          sectionCap*(SchwartzMap.seminorm ℝ k l (src i.castSucc)+E))
      (returns:∀ (i:Fin L) k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade (i.val+1)) →
        ∀ budget:ℝ,0≤budget →
        (∀ w≤grade i.val,RegisteredProfileCosts (grade i.val) w
          (A i.val) (B i.val) (a i.val) (b i.val) budget) →
        SchwartzMap.seminorm ℝ k l (src i.succ)≤h^gain*budget),
    let vals := registeredFineValues fee h η gain initial
    (∀ i : Fin (L+1),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
      SchwartzMap.seminorm ℝ k l (src i)≤d^3*vals i.val) ∧
    ∀ i:Fin L,∀ w≤grade i.val,RegisteredProfileCosts (grade i.val) w
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h^(-η)*(d^3*vals i.val)) := by
  classical
  intro out₀ env₀
  let F := ordinaryNativeProfileResponseFee inverse action abCost actionCost marks lossCap colCap sectionCap
  have fn (r:ℕ) : 0≤F r := by dsimp only [F,ordinaryNativeProfileResponseFee]; positivity
  let r₀ := colCap*(1+∑ p∈out₀,actionCost p.1 p.2)
  have rNN : 0≤r₀ := by dsimp only [r₀]; positivity
  let B₀ := ((grade 0+2:ℕ):ℝ)*(1+sectionCap*(2*r₀))
  have bNN : 0≤B₀ := by dsimp only [B₀]; positivity
  let S := 1+B₀+∑ i:Fin L,F (grade i.val)
  have sNN : 0≤S := add_nonneg (add_nonneg (by norm_num) bNN) (Finset.sum_nonneg fun _ _ ↦ fn _)
  have sStart : B₀≤S := by
    dsimp only [S]
    linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun (i:Fin L) _ ↦ fn (grade i.val))]
  have sLater (i:Fin L) : F (grade i.val)≤S :=
    (Finset.single_le_sum (f:=fun i:Fin L ↦ F (grade i.val))
      (fun i _ ↦ fn _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (add_nonneg (by norm_num) bNN))
  refine ⟨fun _ ↦ S,fun _ ↦ S,fun _ ↦ ⟨sNN,le_rfl⟩,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j c t tests testPaid h η gain initial d loss
    hp h1 ηn hd init lossPick src zero A B a b vacuum measure actionPaid complementPaid returns
  let X₀ := d^3*initial
  have nx0 : 0≤X₀ := mul_nonneg (pow_nonneg hd.le _) init
  have ih : 1≤h^(-η) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1 (neg_nonpos.mpr ηn)
  have boot (w:ℕ) (hw:w≤grade 0) :
      RegisteredProfileCosts (grade 0) w (A 0) (B 0) (a 0) (b 0) (S*h^(-η)*X₀) := by
    let i₀ : Fin L := ⟨0,pos⟩
    have pzero : src i₀.castSucc=0 := by
      have e : i₀.castSucc=(0:Fin (L+1)) := Fin.ext rfl
      rw [e,zero]
    let amount := fun l ↦ (SchwartzMap.seminorm ℂ w l (A 0)+SchwartzMap.seminorm ℂ w l (B 0))+
      (SchwartzMap.seminorm ℝ w l (a 0)+SchwartzMap.seminorm ℝ w l (b 0))
    have per (l:ℕ) (hl:l≤grade 0+1) : amount l≤(1+sectionCap*(2*r₀))*X₀ := by
      have loc : (w,l)∈out₀ := Finset.mem_Iic.mpr ⟨hw,hl⟩
      have vacc := vacuum w l (Finset.mem_union_left _ loc)
      have both (q:ℕ×ℕ) (hq:q∈action w l) :
          SchwartzMap.seminorm ℂ q.1 q.2 (A 0)+SchwartzMap.seminorm ℂ q.1 q.2 (B 0)≤X₀ :=
        vacuum q.1 q.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(w,l),loc,hq⟩))
      have Arect : ((action w l).sup (schwartzSeminormFamily ℂ X ℂ)) (A 0)≤X₀ := by
        apply Seminorm.finset_sup_apply_le nx0
        exact fun q hq ↦ (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ q.1 q.2) (B 0))).trans
          (both q hq)
      have Brect : ((action w l).sup (schwartzSeminormFamily ℂ X ℂ)) (B 0)≤X₀ := by
        apply Seminorm.finset_sup_apply_le nx0
        exact fun q hq ↦ (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ q.1 q.2) (A 0))).trans
          (both q hq)
      have cost : actionCost w l*colCap≤r₀ :=
        (mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (f:=fun p:ℕ×ℕ ↦ actionCost p.1 p.2)
            (fun p _ ↦ actionNN p.1 p.2) loc).trans (le_add_of_nonneg_left (by norm_num))) lc).trans_eq
          (by dsimp only [r₀]; ring)
      have action₀ : SchwartzMap.seminorm ℝ w l (P.ordinaryKernelAction j c t 2 (A 0) (B 0))≤2*r₀*X₀ :=
        (actionPaid i₀ w l).trans ((mul_le_mul cost (add_le_add Arect Brect)
          (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) rNN).trans_eq (by ring))
      have comp := complementPaid i₀ w l _ action₀
      rw [pzero,map_zero,zero_add] at comp
      exact (add_le_add vacc comp).trans_eq (by ring)
    have sum : (∑l∈Finset.range (grade 0+2), amount l)≤B₀*X₀ :=
      (Finset.sum_le_sum (fun l hl ↦ per l (by have := Finset.mem_range.mp hl; omega))).trans_eq
        (by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,B₀]; ring)
    have bill : B₀*X₀≤S*h^(-η)*X₀ := mul_le_mul_of_nonneg_right
      ((sStart).trans (le_mul_of_one_le_right sNN ih)) nx0
    refine ⟨sum.trans bill,?_⟩
    intro l hl
    have total : amount l≤S*h^(-η)*X₀ := (per l hl).trans
      ((by dsimp only [B₀]; rw [mul_assoc]; apply le_mul_of_one_le_left
        (by positivity)
        (by exact_mod_cast (show 1≤grade 0+2 from by omega))).trans bill)
    have nA := apply_nonneg (SchwartzMap.seminorm ℂ w l) (A 0)
    have nB := apply_nonneg (SchwartzMap.seminorm ℂ w l) (B 0)
    have na := apply_nonneg (SchwartzMap.seminorm ℝ w l) (a 0)
    have nb := apply_nonneg (SchwartzMap.seminorm ℝ w l) (b 0)
    exact ⟨total,(by dsimp only [amount] at total; linarith),
      (by dsimp only [amount] at total; linarith),
      (by dsimp only [amount] at total; linarith),(by dsimp only [amount] at total; linarith)⟩
  apply ordinary_native_tape_all_profile_costs_from_returns inverse action L pos grade h η gain initial
    d hp hd init _ _ (fun _ ↦ sNN) (fun _ ↦ le_rfl) src zero A B a b boot ?_ returns
  intro i nz V vn paid w hw
  have actual := P.native_ordinary_profile_response j c t (src i.castSucc) (A i.val) (B i.val)
    (a i.val) (b i.val) tests inverse action abCost actionCost abNN actionNN
    h η marks loss lossCap colCap sectionCap V hp h1 ηn lm lc ls vn testPaid lossPick (grade i.val)
    paid (measure i nz) (actionPaid i) (complementPaid i) w hw
  exact actual.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sLater i) (Real.rpow_nonneg hp.le _)) vn)

/-- Take the true initial field and all canonical responses on one
material tape, and produce every bill consumed by PlacedReturn. The
per-visit solution and fee are fixed from finite bounds before h. -/
theorem MaterialHaarRoom.exists_native_registered_profiles
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost actionCost:ℕ→ℕ→ℝ)
    (abNN:∀ k l,0≤abCost k l) (actionNN:∀ k l,0≤actionCost k l)
    (marks lossCap colCap sectionCap:ℝ) (marksNN:0≤marks) (lm:0≤lossCap) (lc:0≤colCap) (ls:0≤sectionCap)
    (L:ℕ) (pos:0<L) (grade:ℕ→ℕ) (need pTail:ℕ)
    (hgrades:∀ p≤L,grade p≤need)
    (ladder:∀ p<L,ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p) :
    let out₀ := Finset.Iic (grade 0,grade 0+1)
    let env₀ := out₀ ∪ out₀.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
    ∃ (fee solution:Fin L→ℝ), (∀ i,0≤solution i ∧ solution i≤fee i) ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:X)
      (t:body (P.sheet j) (P.arity j))
      (tests:Fin 2→(N₁.row c).ker) (testPaid:∀ i,‖tests i‖≤marks)
      (h η gain initial d wideWidth T C loss:ℝ)
      (hp:0<h) (h1:h≤1) (ηn:0≤η) (hd:0<d) (wp:0<wideWidth)
      (tn:0≤T) (cn:0≤C) (init:0≤initial)
      (lossPick:loss≤lossCap*(1+(h^η)⁻¹))
      (src:Fin (L+1)→SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)) (zero:src 0=0)
      (A B:ℕ→SchwartzMap X ℂ) (a b:ℕ→SchwartzMap X (StrongDual ℝ X))
      (vacuum:∀ k l,(k,l)∈env₀→
        SchwartzMap.seminorm ℂ k l (A 0)+SchwartzMap.seminorm ℂ k l (B 0)≤d^3*initial)
      (measure:∀ (i:Fin L),i.val≠0→∀ k l,
        SchwartzMap.seminorm ℂ k l (A i.val)+SchwartzMap.seminorm ℂ k l (B i.val)≤
        abCost k l*loss*∑ r:Fin 2,((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
          (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests r)) (src i.castSucc)))
      (actionPaid:∀ (i:Fin L) k l,
        SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A i.val) (B i.val))≤
        actionCost k l*colCap*
          (((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val)+
            ((action k l).sup (schwartzSeminormFamily ℂ X ℂ)) (B i.val)))
      (complementPaid:∀ (i:Fin L) k l (E:ℝ),
        SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A i.val) (B i.val))≤E →
        SchwartzMap.seminorm ℝ k l (a i.val)+SchwartzMap.seminorm ℝ k l (b i.val)≤
          sectionCap*(SchwartzMap.seminorm ℝ k l (src i.castSucc)+E))
      (step:∀ (i:Fin L) (J k l:ℕ),1≤J→J≤need→k≤J→l≤J→
        let wideAB := ordinarySchwartzRectangle n J (A i.val)+ordinarySchwartzRectangle n J (B i.val)
        let wideC := ordinaryTapeRealPrice k (J+1) (a i.val)+ordinaryTapeRealPrice k (J+1) (b i.val)
        let driftC := ordinaryTapeDriftPrice k J (a i.val)+ordinaryTapeDriftPrice k J (b i.val)
        let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A i.val)+ordinaryTapeComplexPrice (k+pTail) J (B i.val)
        let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a i.val)+ordinaryTapeRealPrice (k+pTail) (J+1) (b i.val)
        SchwartzMap.seminorm ℝ k l (src i.succ)≤C*((d/wideWidth)*(wideAB+wideC+driftC)+T*(tailAB+tailC)))
      (entry:C*(4*(2:ℝ)^need+4*((need+1:ℕ):ℝ))*(d/wideWidth+T)≤h^gain),
    let vals := registeredFineValues fee h η gain initial
    (∀ i : Fin (L+1),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
      SchwartzMap.seminorm ℝ k l (src i)≤d^3*vals i.val) ∧
    ∀ i:Fin L,∀ w≤grade i.val,RegisteredProfileCosts (grade i.val) w
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h^(-η)*(d^3*vals i.val)) := by
  intro out₀ env₀
  obtain ⟨fee,solution,paid,use⟩ := MaterialHaarRoom.exists_native_registered_profiles_from_returns
    (M:=M) (VG:=VG) (dim₀:=dim₀) inverse action abCost actionCost abNN actionNN marks lossCap colCap sectionCap
    marksNN lm lc ls L pos grade
  refine ⟨fee,solution,paid,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j c t tests testPaid h η gain initial d wideWidth T C loss
    hp h1 ηn hd wp tn cn init lossPick src zero A B a b vacuum measure actionPaid complementPaid step entry
  refine use P j c t tests testPaid h η gain initial d loss hp h1 ηn hd init lossPick src zero A B a b
    vacuum measure actionPaid complementPaid ?_
  exact ordinary_native_profile_return_consumes_step inverse action L grade need pTail hgrades ladder
    h gain d wideWidth T C hd wp tn cn src A B a b step entry

#print axioms native_ordinary_profile_return_gate
#print axioms MaterialHaarRoom.exists_native_registered_profiles

/-- Choose one geometric one-step price for the entire prepaid sequence
of profile orders, not a new coefficient at each measured visit. -/
theorem exists_ordinary_double_tape_one_step_uniform
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (met:VG ≃L[ℝ] StrongDual ℝ VG)
    (positive:∀ u:VG,u≠0→0<met u u)
    (need:ℕ) (cG G₀ R₀ R_B V ν Fκ Cχ:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (cutNN:0≤Fκ) (χNN:0≤Cχ) :
    ∃ C:ℝ,0≤C ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (stress:N₁.stress=tensor)
      (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (slot:Fin P.count) (c:X) (hcP:c∈P.window)
      (t:body (P.sheet slot) (P.arity slot)) (fixed:N₁.metric=fun _ ↦ met)
      (σpos:0<σ₁) (σunit:σ₁≤1) (b:OffsetPos) (F₀ E₀:ℝ)
      {O I:Set X} (op:IsOpen O) (hi:IsOpen I) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (visible:O⊆P.window)
      (κ:X→ℝ) (support:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (need+2) b O (closedBall c (b:ℝ)) κ Fκ)
      (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1)
      (right:‖(P.original slot).angular.right
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁ ∘ (chart.symm:X→M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)) O (closedBall c (b:ℝ)) b b
        (need+2) cG G₀ R₀ R_B F₀ E₀)
      (L:ℕ) (A B:ℕ→SchwartzMap X ℂ) (a z:ℕ→SchwartzMap X (StrongDual ℝ X))
      (χ:ℕ→X→ℝ) (bχ:OffsetPos) (gateFit:d≤(bχ:ℝ))
      (gate:∀ p, ForcingJet (need+1) bχ univ univ (χ p) Cχ)
      {I₀:Set X} (op₀:IsOpen I₀) (plateau:∀ p,∀ v∈I₀,χ p v=1)
      (innerGate:∀ p,tsupport (χ p)⊆I) (wideGate:∀ p,tsupport (χ p)⊆closedBall c (b:ℝ))
      (src:Fin (L+1+1)→SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)),
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original slot
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    (∀ (p:Fin (L+1)) y (q:(N₁.row c).ker),
      src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)) →
    ∀ (p:Fin (L+1)) (J k l pTail:ℕ) (T:ℝ),
      1≤J → J≤need → k≤J → l≤J → 0≤T →
      (∀ v:X,c+d • v∉I₀→1≤T*(1+‖v‖)^pTail) →
      let wideAB := ordinarySchwartzRectangle n J (A p.val)+ordinarySchwartzRectangle n J (B p.val)
      let wideC := ordinaryTapeRealPrice k (J+1) (a p.val)+ordinaryTapeRealPrice k (J+1) (z p.val)
      let driftC := ordinaryTapeDriftPrice k J (a p.val)+ordinaryTapeDriftPrice k J (z p.val)
      let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A p.val)+ordinaryTapeComplexPrice (k+pTail) J (B p.val)
      let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a p.val)+ordinaryTapeRealPrice (k+pTail) (J+1) (z p.val)
      SchwartzMap.seminorm ℝ k l (src p.succ)≤C*((d/b)*(wideAB+wideC+driftC)+T*(tailAB+tailC)) := by
  classical
  let Cₛ : ℕ→ℝ := fun J ↦ if first:1≤J then
    (exists_ordinary_double_tape_one_step (M:=M) (dim₀:=dim₀) tensor met positive J first
      cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 cutNN χNN).choose else 0
  have Cnon (J:ℕ) : 0≤Cₛ J := by
    by_cases one : 1≤J
    · simpa only [Cₛ,dif_pos one] using
        (exists_ordinary_double_tape_one_step (M:=M) (dim₀:=dim₀) tensor met positive J one
          cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 cutNN χNN).choose_spec.1
    · simp only [Cₛ,dif_neg one,le_rfl]
  let C : ℝ := ∑ J∈Finset.range (need+1),Cₛ J
  refine ⟨C,Finset.sum_nonneg (fun J _ ↦ Cnon J),?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress std slot c hcP t fixed σpos σunit b F₀ E₀ O I
    op hi hc inside visible κ support flat cut d hd fit small right frequency geo
    L A B a z χ bχ gateFit gate I₀ op₀ plateau innerGate wideGate src G field pt ξ β readback
    p J k l pTail T one high hk hl tn tail wideAB wideC driftC tailAB tailC
  have lowCut : ForcingJet (J+2) b O (closedBall c (b:ℝ)) κ Fκ :=
    ⟨cut.smooth,cut.smooth.of_le (by simp),cut.budget.2.1,
      fun i hi x hx ↦ cut.budget.2.2 i (by omega) x hx⟩
  have lowGate (i:ℕ) : ForcingJet (J+1) bχ univ univ (χ i) Cχ :=
    ⟨(gate i).smooth,(gate i).smooth.of_le (by simp),(gate i).budget.2.1,
      fun k hk x hx ↦ (gate i).budget.2.2 k (by omega) x hx⟩
  have oneStep := (exists_ordinary_double_tape_one_step (M:=M) (dim₀:=dim₀)
    tensor met positive J one cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 cutNN χNN).choose_spec.2
  have bought := oneStep P stress std slot c hcP t fixed σpos σunit b F₀ E₀ op hi hc inside visible
    κ support flat lowCut d hd fit small right frequency (geo.lower (by omega)) L A B a z χ bχ
    gateFit lowGate op₀ plateau innerGate wideGate src readback p k l pTail T hk hl tn tail
  have enable : Cₛ J≤C := Finset.single_le_sum (fun s _ ↦ Cnon s) (Finset.mem_range.mpr (by omega))
  have AB : 0≤wideAB := add_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) (mul_nonneg (by positivity) (apply_nonneg _ _))
  have wideNN : 0≤(d/b)*(wideAB+wideC+driftC) := mul_nonneg (div_nonneg hd.le b.property.le)
    (add_nonneg (add_nonneg AB
      (add_nonneg (ordinaryTapeRealPrice_nn _ _ _) (ordinaryTapeRealPrice_nn _ _ _)))
      (add_nonneg (ordinaryTapeDriftPrice_nn _ _ _) (ordinaryTapeDriftPrice_nn _ _ _)))
  have tailNN : 0≤T*(tailAB+tailC) := mul_nonneg tn
    (add_nonneg (add_nonneg (ordinaryTapeComplexPrice_nn _ _ _) (ordinaryTapeComplexPrice_nn _ _ _))
      (add_nonneg (ordinaryTapeRealPrice_nn _ _ _) (ordinaryTapeRealPrice_nn _ _ _)))
  have needBuy := mul_le_mul_of_nonneg_right enable (add_nonneg wideNN tailNN)
  exact bought.trans (by simpa only [Cₛ,dif_pos one] using needBuy)

#print axioms exists_ordinary_double_tape_one_step_uniform


/-- Attach the wide-room return estimates to the native tape receipt of the
selected point. This is the handoff used by the original retained radial
trace: no second angular source, inverse, or family of profiles is chosen. -/
theorem MaterialHaarRoom.exists_wide_w1_profile_callback_of_tape
    (stress : VG ≃ₗ[ℝ] SymmetricSquare X) (met : VG ≃L[ℝ] StrongDual ℝ VG)
    (positive : ∀ q:VG,q≠0→0<met q q)
    (inverse:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost:ℕ→ℕ→ℝ) (abNN:∀ k l,0≤abCost k l)
    (sectionFee:ℝ) (sectionNN:0≤sectionFee)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ (action : ℕ→ℕ→Finset (ℕ×ℕ)),
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (ℓ : ℕ) (grade : ℕ→ℕ) (need pTail : ℕ)
      (hgrades : ∀ p≤ℓ+1, grade p≤need)
      (ladder : ∀ p<ℓ+1, ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p)
      (moments : blockExponent stage/640 ≤ (pTail:ℝ)*par.β)
      (cG G₀ R₀ R_B V ν marks lossCap : ℝ)
      (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (mk0:0≤marks) (ls0:0≤lossCap),
    ∃ (initial : ℝ) (fee solution : Fin (ℓ+1)→ℝ) (enter : OffsetPos),
      0≤initial ∧ (∀ p,0≤solution p ∧ solution p≤fee p) ∧
      ∀ {idx : Type*} [Fintype idx] {Host:Type*}
        {law : Host→∀k,Measure (NativeMarkSource 96 k)} {body : Host→∀k,Set (NativeMarkSource 96 k)}
        (site : MixedPhysicalSite Key idx n M) (i : idx) (yc : X)
        (N : NormalMeanChart VG dim₀ site.reference (site.chart i) site.σ)
        (P : MaterialHaarRoom law body N yc)
        (stressAt : N.stress=stress) (fixed : N.metric=fun _↦met)
        (std : P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        (h1 : site.amplitude≤1) (henter : site.amplitude≤(enter:ℝ)) (σpos : 0<site.σ) (σunit : site.σ≤1)
        (d u : OffsetPos) (uUnit : (u:ℝ)≤1)
        (clock : (d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
        (width : (u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
        (visible : Metric.ball yc (8*(u:ℝ)) ⊆ P.window)
        (j : Fin P.count) (c : X) (hc : c ∈ P.window) (hc4 : c ∈ Metric.closedBall yc (4*(u:ℝ)))
        (t : body (P.sheet j) (P.arity j)),
      let field := P.original j
      let pt := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency pt
      let h := site.amplitude
      let ε := h^par.η
      let b := registeredPrimaryWidth d
      let O := Metric.ball yc (8*(u:ℝ))
      let χ := historyFineMask ℓ c d (h^par.β)
      let H₀ := field.angular.hessian pt
      let Q := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      let K := (N.row c).ker
      let physics := field.angular.physical pt (field.inside c hc t)
      let tests := fun r:Fin 2 ↦ (⟨field.angular.left pt r,(physics.2.1 r).1⟩ : K)
      let pair := nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
        ξ (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight H₀) pair.1
      let loss := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*
        (1+(2*(|spectralMinus (gramCross U) (gramDet U)|*ε))⁻¹)
      (∀ r,‖tests r‖≤marks) → loss≤lossCap*(1+ε⁻¹) →
      ‖field.angular.right pt‖≤V → ‖ξ‖≤ν →
      P.PolynomialGaussianBounds P.samplingRadius floor cap →
      (let T := mixedStressRangeSection N.stress (N.row c) ξ
       ‖T‖ ≤ sectionFee ∧ MaterialOrdinaryKernelSeriesVisitAt inverse abCost P j c hc t ε (some T)) →
      ∀ (F₀ E₀ : ℝ),
      PhysicalSourceRowGeometry stress site.σ (site.reference∘((site.chart i).symm:X→M))
        N.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀))
        O (Metric.closedBall c (u:ℝ)) u u (need+2) cG G₀ R₀ R_B F₀ E₀ →
      ∃ (src : Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ))
        (A B : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X)),
        src 0=0 ∧ B 0=0 ∧
        (∀ y, A 0 y=registeredPrimaryScale b *
          (physicalSchwartzChirp 2 0 chirp y*(Real.exp (-Q y y):ℂ))) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          src p.succ y q = -P.ordinaryDoubleKernelRemainder j c y t q b
            (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          let x := c+(b:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
            (fun _ : Unit ↦ fun v ↦ ξ (v-c)) (fun _ : Unit ↦ (b:ℝ)^2)
          let columns := ordinaryReturnCovectors c b (field.angular.right pt) phase
            (A p.val) (B p.val) (a p.val) (z p.val)
          let G := site.reference∘((site.chart i).symm:X→M)
          (homogeneousStress N.stress G (fun v ↦ χ p.val v • (columns v).1) x κ : ℂ)+
            Complex.I*(homogeneousStress N.stress G (fun v ↦ χ p.val v • (columns v).2) x κ : ℂ) =
              phase x*((χ p.val x : ℂ)*src p.castSucc y q-src p.succ y q)) ∧
        let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
        (∀ i : Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
          SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*vals i.val) ∧
        ∀ p:Fin (ℓ+1),∀ j≤grade p.val,
          RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (z p.val)
            (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val)) := by
  classical
  obtain ⟨action,actionCost,actionNN,actionAt⟩ :=
    exists_material_ordinary_kernel_action_rectangle (n:=n) (M:=M) (Vg:=VG) (qFrame:=dim₀)
  obtain ⟨vac,vaNN,vacAt⟩ := exists_material_ordinary_vacuum_seminorm_price (n:=n) floor cap lower upper
  refine ⟨action,?_⟩
  intro stage par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks lossCap imm g0 r0 v0 ν0 mk0 ls0
  let R := Finset.Iic (grade 0, grade 0+1)
  let Env := R ∪ R.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
  let initial : ℝ := ∑ p∈Env, vac p.1 p.2
  have init : 0≤initial := Finset.sum_nonneg (fun p _ ↦ vaNN p.1 p.2)
  let sectionCap := (sectionFee/2)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  have secNN : 0≤sectionCap :=
    mul_nonneg (div_nonneg sectionNN (by norm_num)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨Cχ,Cκ,cχ,cκ,cutoffs⟩ := history_fine_native_tape_gates n ℓ need
  have cnκ : 0≤Cκ := zero_le_one.trans cκ
  obtain ⟨C,cn,oneStep⟩ := exists_ordinary_double_tape_one_step_uniform (M:=M) (dim₀:=dim₀) stress met
    positive need cG G₀ R₀ R_B V ν Cκ Cχ imm g0 r0 v0 ν0 cnκ (zero_le_one.trans cχ)
  obtain ⟨_,_,D,_,_,Dnn,projAt⟩ := exists_ordinary_offset_wide_room_of_geometry (M:=M) (dim₀:=dim₀)
    stress met positive need cG G₀ R₀ R_B V ν Cκ imm g0 r0 v0 ν0 cnκ
  let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let colCap := (2*‖Complex.ofRealCLM‖*‖contractionKernelCovectorOperator stress.toLinearMap‖*V)*
    ((∑ i,‖(basis.coord i).toContinuousLinearMap‖)+2*ν*D*(∑ i,‖basis i‖))
  have colNN : 0≤colCap := by
    dsimp only [colCap]
    exact mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  obtain ⟨fee,solution,paid,profiles⟩ := MaterialHaarRoom.exists_native_registered_profiles
    (M:=M) (VG:=VG) (dim₀:=dim₀) inverse action abCost actionCost abNN actionNN marks lossCap colCap
    sectionCap mk0 ls0 colNN secNN (ℓ+1) (Nat.zero_lt_succ _) grade need pTail hgrades ladder
  obtain ⟨capχ,roomFit⟩ := native_history_wide_clearance par
  obtain ⟨capR,rawGate⟩ := native_ordinary_profile_return_gate (stage:=stage) C ((4:ℝ)^pTail) need cn
    (by positivity)
  let enter : OffsetPos := ⟨min (capχ:ℝ) capR,lt_min capχ.property capR.property⟩
  refine ⟨initial,fee,solution,enter,init,paid,?_⟩
  intro idx fi Host law body site i yc N P stressAt fixed std h1 he σpos σunit d u uUnit clock width visible
    j c hc hc4 t field pt ξ h ε b O χ H₀ Q chirp K physics tests pair U loss
    testPaid lossPaid right freq gauss tape F₀ E₀ geo
  let mark := P.sheetPolynomial j 1 pt 0
  have damp : mark.damping=Q := by simp [mark,MaterialHaarRoom.sheetPolynomial,Q,H₀,field,pt]
  have chirpEq : mark.chirp=chirp := by simp [mark,MaterialHaarRoom.sheetPolynomial,chirp,H₀,field,pt]
  have shape := gauss c hc j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have floorQ : ∀ y:X,floor*‖y‖^2≤Q y y := by rw [←damp]; exact shape.1
  have topQ : ‖Q‖≤cap := by
    rw [←damp]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans shape.2
  have topChirp : ‖chirp‖≤cap := by
    rw [←chirpEq]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans shape.2
  have symm : H₀.transpose=H₀ := physics.2.2.1
  have defn : (phaseImaginaryWeight H₀).PosDef := physics.2.2.2.2.1
  have hp : 0<h := site.positive
  have bp : 0<h^par.β := Real.rpow_pos_of_pos hp _
  have β1 : h^par.β≤1 := Real.rpow_le_one hp.le h1 par.beta_pos.le
  have ep : 0<ε := Real.rpow_pos_of_pos hp _
  have hχ : h≤(capχ:ℝ) := he.trans (min_le_left _ _)
  have hR : h≤(capR:ℝ) := he.trans (min_le_right _ _)
  have b2 : (b:ℝ)≤2*(d:ℝ) := by
    change (registeredPrimaryWidth d:ℝ)≤2*(d:ℝ)
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have sqrtClock : Real.sqrt (h^blockExponent stage)=h^(blockExponent stage/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1
    ring
  have pointBound : (b:ℝ)≤2*h^(blockExponent stage/2) :=
    b2.trans (mul_le_mul_of_nonneg_left (clock.trans_eq sqrtClock) (by norm_num))
  have narrow := roomFit h b u hp hχ pointBound width
  have bu : (b:ℝ)≤(u:ℝ) :=
    ((le_div_iff₀ bp).mpr (mul_le_of_le_one_right b.property.le β1)).trans
      (narrow.trans (by linarith only [u.property]))
  have gainWidth : (b:ℝ)/(u:ℝ)≤8*h^(blockExponent stage/640) := by
    apply (div_le_iff₀ u.property).2
    rw [width]
    have hpow : h^(blockExponent stage/640)*h^(blockExponent stage/2-blockExponent stage/640)=
        h^(blockExponent stage/2) := by
      rw [←Real.rpow_add hp]; congr 1 <;> ring
    have r : (8*h^(blockExponent stage/640))*(33*h^(blockExponent stage/2-blockExponent stage/640)/128)=
        (33/16:ℝ)*h^(blockExponent stage/2) := by
      rw [←hpow]; ring
    rw [r]
    exact pointBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp.le _))
  have inside : Metric.closedBall c (u:ℝ)⊆O := by
    intro x hx
    have x1 := Metric.mem_closedBall.mp hx
    have c1 := Metric.mem_closedBall.mp hc4
    exact Metric.mem_ball.mpr ((dist_triangle x c yc).trans_lt (by linarith only [x1,c1,u.property]))
  have op : IsOpen O := Metric.isOpen_ball
  let I := Metric.ball c ((u:ℝ)/4)
  let I₀ := Metric.ball c ((b:ℝ)*((1/4:ℝ)*(h^par.β)⁻¹))
  obtain ⟨κ,hi,hi₀,cI,supp,wide1,cut,χjets,_,χin,χwide,flat⟩ :=
    cutoffs c d u hp h1 par.beta_pos.le narrow
  have cutLocal : ForcingJet (need+2) u O (Metric.closedBall c (u:ℝ)) κ Cκ :=
    ⟨cut.smooth.mono subset_univ,(cut.smooth.of_le (by simp)).mono subset_univ,cnκ,
      fun k hk x hx ↦ cut.budget.2.2 k hk x trivial⟩
  have good : c∈Metric.closedBall c (u:ℝ) := Metric.mem_closedBall_self u.property.le
  obtain ⟨_,jetD,_⟩ := projAt P stressAt j c t (0:K) fixed σpos σunit u F₀ E₀ op hi cI inside
    (visible.trans P.inDomain) κ supp wide1 cutLocal b b.property bu uUnit right freq geo
  have dp : ‖fderiv ℝ (fun x ↦ metricKernelProjection (N.metric x) (N.row x)) c‖≤D := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      using jetD.budget.2.2 0 (Nat.zero_le _) c good
  have colPaid : P.ordinary_action_column_cost j c t≤colCap := by
    simpa only [stressAt,colCap,basis] using P.ordinary_action_columns_from_projection
      j c hc t std V ν D right freq dp
  obtain ⟨secBound,realTape⟩ := tape
  obtain ⟨packed,_,_,_,_,_,_,_,_,_⟩ := (history_fine_masks n ℓ need).choose_spec.2
    (fun _ ↦ need) (fun _ ↦ le_rfl) c d (h^par.β) bp β1
  obtain ⟨src,A,B,a,z,srcZero,zero,start,_,ab,evolves,readback,recipe,_⟩ :=
    realTape ℓ b (registeredPrimaryScale b) O op (visible.trans P.inDomain) geo.smooth geo.immersion
      χ (fun p ↦ contDiffOn_univ.mp (χjets p).smooth) packed (fun p ↦ (χwide p).trans inside)
  let T := (4:ℝ)^pTail*h^((pTail:ℝ)*par.β)
  have tn : 0≤T := by dsimp only [T]; positivity
  obtain ⟨_,_,tail⟩ := history_fine_native_tail ℓ pTail c d hp h1 par.beta_pos.le
  have tSmall : T≤(4:ℝ)^pTail*h^(blockExponent stage/640) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp h1 moments) (by positivity)
  have entry := rawGate h b u T hp hR gainWidth tSmall
  have measuring (p:Fin (ℓ+1)) (nz:p.val≠0) (k l:ℕ) :=
    ab p nz k l
  have ac (p:Fin (ℓ+1)) (k l:ℕ) :
      SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A p.val) (B p.val))≤
        actionCost k l*colCap*((action k l).sup (schwartzSeminormFamily ℂ X ℂ) (A p.val)+
          (action k l).sup (schwartzSeminormFamily ℂ X ℂ) (B p.val)) :=
    (actionAt P j c t (A p.val) (B p.val) k l).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left colPaid (actionNN k l)) (by positivity))
  have realPiece (p:Fin (ℓ+1)) (k l:ℕ) (E₀:ℝ)
      (pay:SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A p.val) (B p.val))≤E₀) :
      SchwartzMap.seminorm ℝ k l (a p.val)+SchwartzMap.seminorm ℝ k l (z p.val)≤
        sectionCap*(SchwartzMap.seminorm ℝ k l (src p.castSucc)+E₀) := by
    let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    have opNorm (g:ℂ→L[ℝ] ℝ) :
        ‖(ContinuousLinearMap.compL ℝ K ℂ ℝ) g‖≤‖g‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
        (fun f ↦ ContinuousLinearMap.opNorm_comp_le g f)
    have nn : 0≤SchwartzMap.seminorm ℝ k l (src p.castSucc)+E₀ :=
      add_nonneg (apply_nonneg _ _) ((apply_nonneg _ _).trans pay)
    have value := P.ordinary_kernel_recipe_input_action_price j c t _ (src p.castSucc)
      (A p.val) (B p.val) (a p.val) (z p.val) secBound (recipe p) k l pay
    exact value.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (opNorm Complex.imCLM) (opNorm Complex.reCLM)) (by positivity)) nn)
  have allPaid := profiles P j c t tests testPaid h par.η (7*(blockExponent stage/5120)) initial
    b u T C loss hp h1 par.eta_pos.le b.property u.property tn cn init lossPaid src srcZero
    A B a z (by
      intro k l within
      have v := vacAt H₀ symm defn floorQ topQ topChirp (registeredPrimaryScale b) (A 0) start k l
      have c₀ : vac k l≤initial :=
        Finset.single_le_sum (fun p _ ↦ vaNN p.1 p.2) within
      rw [zero,map_zero,add_zero] at ⊢
      apply v.trans
      have norm : ‖registeredPrimaryScale b‖=(b:ℝ)^3/4 := native_ordinary_tape_physical_scale b
      rw [norm]
      exact (mul_le_mul_of_nonneg_left c₀ (by positivity)).trans (by
        rw [div_mul_eq_mul_div]; exact div_le_self (by positivity) (by norm_num)))
    (by
      intro p nz k l
      simpa only [loss,mul_assoc] using measuring p nz k l)
    ac realPiece (by
      intro p J k l first high hk hl
      exact oneStep P stressAt std j c hc t fixed σpos σunit u F₀ E₀ op hi cI inside visible
        κ supp wide1 cutLocal b b.property bu uUnit right freq geo ℓ A B a z χ b le_rfl χjets
        hi₀ flat χin χwide src readback p J k l pTail T first high hk hl tn tail)
    (by simpa only [mul_div_assoc] using entry)
  exact ⟨src,A,B,a,z,srcZero,zero,start,readback,evolves,allPaid⟩

#print axioms MaterialHaarRoom.exists_wide_w1_profile_callback_of_tape


/-- Same-slot priced callback for the original W1 room placement. The upstream
marked tube fixes the two-row inverse and its complementary section before the
grade ladder. At the booked mark the positive and negative columns are solved
once, on the physical history mask, and the very same four profiles are priced
at every visit. -/
theorem NativeMarkedCell.exists_wide_w1_profile_callback
    {A₀ P₀ J₀ ι₀ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [CompleteSpace A₀]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    [NormedAddCommGroup J₀] [NormedSpace ℝ J₀] [FiniteDimensional ℝ J₀]
    [Fintype ι₀] [DecidableEq ι₀]
    (cell : NativeMarkedCell 96 A₀ P₀ X VG (E dim₀) (Fin n))
    (stress : VG ≃ₗ[ℝ] SymmetricSquare X) (met : VG ≃L[ℝ] StrongDual ℝ VG)
    (positive : ∀ q:VG,q≠0→0<met q q)
    {C₀ : VG →L[ℝ] E dim₀} {D₀ : X →L[ℝ] VG →L[ℝ] E dim₀}
    (native : NativeCubicCenter 96 stress met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ D₀ P₀ J₀ ι₀)
    {μ : Measure (NativeMarkSource 96 cell.d)} {S : Set (NativeMarkSource 96 cell.d)}
    {H : Set (A₀ × ((VG →L[ℝ] E dim₀) × (X →L[ℝ] VG →L[ℝ] E dim₀)))}
    (hH : IsCompact H) (hS : IsCompact S)
    (works : ∀ w ∈ H, cell.works stress met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis native μ S w)
    (smooth : cell.smoothOnGuard) (onto : ∀ w ∈ H, Function.Surjective w.2.1)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 cell.scale)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ (inverse action : ℕ→ℕ→Finset (ℕ×ℕ)),
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (ℓ : ℕ) (grade : ℕ→ℕ) (need pTail : ℕ)
      (hgrades : ∀ p≤ℓ+1, grade p≤need)
      (ladder : ∀ p<ℓ+1, ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p)
      (moments : blockExponent stage/640 ≤ (pTail:ℝ)*par.β)
      (cG G₀ R₀ R_B V ν marks lossCap : ℝ)
      (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (mk0:0≤marks) (ls0:0≤lossCap),
    ∃ (initial : ℝ) (fee solution : Fin (ℓ+1)→ℝ) (enter : OffsetPos),
      0≤initial ∧ (∀ p,0≤solution p ∧ solution p≤fee p) ∧
      ∀ {idx : Type*} [Fintype idx] {Host:Type*}
        {law : Host→∀k,Measure (NativeMarkSource 96 k)} {body : Host→∀k,Set (NativeMarkSource 96 k)}
        (site : MixedPhysicalSite Key idx n M) (i : idx) (yc : X)
        (N : NormalMeanChart VG dim₀ site.reference (site.chart i) site.σ)
        (P : MaterialHaarRoom law body N yc)
        (stressAt : N.stress=stress) (fixed : N.metric=fun _↦met)
        (std : P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (adj : P.samplingRadius≤ρ)
        (h1 : site.amplitude≤1) (henter : site.amplitude≤(enter:ℝ)) (σpos : 0<site.σ) (σunit : site.σ≤1)
        (d u : OffsetPos) (uUnit : (u:ℝ)≤1)
        (clock : (d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
        (width : (u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
        (visible : Metric.ball yc (8*(u:ℝ)) ⊆ P.window)
        (j : Fin P.count) (c : X) (hc : c ∈ P.window) (hc4 : c ∈ Metric.closedBall yc (4*(u:ℝ)))
        (stem : A₀) (node : body (P.sheet j) (P.arity j) → S)
        (t : body (P.sheet j) (P.arity j)) (α : ℝ) (ha : 1≤α),
      let w := (stem,(N.row c,fderiv ℝ N.row c))
      let point := (w,cell.sectionPoint w+P.samplingRadius • (node t).val)
      let field := P.original j
      let pt := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency pt
      let h := site.amplitude
      let ε := h^par.η
      let b := registeredPrimaryWidth d
      let O := Metric.ball yc (8*(u:ℝ))
      let χ := historyFineMask ℓ c d (h^par.β)
      let H₀ := field.angular.hessian pt
      let Q := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      let K := (N.row c).ker
      let physics := field.angular.physical pt (field.inside c hc t)
      let tests := fun r:Fin 2 ↦ (⟨field.angular.left pt r,(physics.2.1 r).1⟩ : K)
      let pair := nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
        ξ (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight H₀) pair.1
      let loss := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*
        (1+(2*(|spectralMinus (gramCross U) (gramDet U)|*ε))⁻¹)
      w∈H → ξ=α • native.chart (1,cell.angle point) →
      SpectralSeparated (P.fieldRatio j c t) ε →
      (∀ r,‖tests r‖≤marks) → loss≤lossCap*(1+ε⁻¹) →
      ‖field.angular.right pt‖≤V → ‖ξ‖≤ν →
      P.PolynomialGaussianBounds P.samplingRadius floor cap →
      H₀.transpose=H₀ → (phaseImaginaryWeight H₀).PosDef →
      (∀ y:X,floor*‖y‖^2≤Q y y) → ‖Q‖≤cap → ‖chirp‖≤cap →
      ∀ (F₀ E₀ : ℝ),
      PhysicalSourceRowGeometry stress site.σ (site.reference∘((site.chart i).symm:X→M))
        N.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀))
        O (Metric.closedBall c (u:ℝ)) u u (need+2) cG G₀ R₀ R_B F₀ E₀ →
      ∃ (src : Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ))
        (A B : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X)),
        src 0=0 ∧ B 0=0 ∧
        (∀ y, A 0 y=registeredPrimaryScale b *
          (physicalSchwartzChirp 2 0 chirp y*(Real.exp (-Q y y):ℂ))) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          src p.succ y q = -P.ordinaryDoubleKernelRemainder j c y t q b
            (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          let x := c+(b:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
            (fun _ : Unit ↦ fun v ↦ ξ (v-c)) (fun _ : Unit ↦ (b:ℝ)^2)
          let columns := ordinaryReturnCovectors c b (field.angular.right pt) phase
            (A p.val) (B p.val) (a p.val) (z p.val)
          let G := site.reference∘((site.chart i).symm:X→M)
          (homogeneousStress N.stress G (fun v ↦ χ p.val v • (columns v).1) x κ : ℂ)+
            Complex.I*(homogeneousStress N.stress G (fun v ↦ χ p.val v • (columns v).2) x κ : ℂ) =
              phase x*((χ p.val x : ℂ)*src p.castSucc y q-src p.succ y q)) ∧
        let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
        (∀ i : Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
          SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*vals i.val) ∧
        ∀ p:Fin (ℓ+1),∀ j≤grade p.val,
          RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (z p.val)
            (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val)) := by
  obtain ⟨inverse,sectionFee,spos,buyTape⟩ :=
    cell.material_ordinary_kernel_series_on_tube (M:=M) stress met
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis native hH hS works smooth onto hρ
  obtain ⟨abCost,abNN,tapeAt⟩ := buyTape floor cap lower upper
  obtain ⟨action,buy⟩ := MaterialHaarRoom.exists_wide_w1_profile_callback_of_tape (M:=M) (dim₀:=dim₀)
    stress met positive inverse abCost abNN sectionFee spos.le floor cap lower upper
  refine ⟨inverse,action,?_⟩
  intro stage par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks lossCap imm g0 r0 v0 ν0 mk0 ls0
  obtain ⟨initial,fee,solution,enter,init,paid,assemble⟩ :=
    buy par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks lossCap imm g0 r0 v0 ν0 mk0 ls0
  refine ⟨initial,fee,solution,enter,init,paid,?_⟩
  intro idx fi Host law body site i yc N P stressAt fixed std adj h1 he σpos σunit d u uUnit clock width visible
    j c hc hc4 stem node t α ha w point field pt ξ h ε b O χ H₀ Q chirp K physics tests pair U loss hw read
    sep testPaid lossPaid right freq gauss _ _ _ _ _ F₀ E₀ geo
  have ep : 0<ε := Real.rpow_pos_of_pos site.positive _
  obtain ⟨sec,realTape⟩ := tapeAt P std stressAt adj j c hc stem node t α ha hw read ep sep gauss
  have secBound : ‖mixedStressRangeSection N.stress (N.row c) ξ‖≤sectionFee :=
    sec.trans (mul_le_of_le_one_left spos.le (inv_le_one_of_one_le₀ ha))
  exact assemble site i yc N P stressAt fixed std h1 he σpos σunit d u uUnit clock width visible
    j c hc hc4 t testPaid lossPaid right freq gauss ⟨secBound,realTape⟩ F₀ E₀ geo

#print axioms NativeMarkedCell.exists_wide_w1_profile_callback


/-- Multiplication by the material amplitude changes both the returned
position and its first derivative. The second term is the actual derivative
of the amplitude, not an evaluation at the center of the cell. -/
theorem ForcingEnvelopePrices.materialAmplitudeProduct
    (J : ℕ) (d w : OffsetPos) (fit : (d:ℝ)≤(w:ℝ))
    {O Z : Set X} (op : IsOpen O) (seen : Z⊆O)
    (λ C A B : ℝ) (λpos : 0<λ) (a : X→ℝ) (f g : X→Y)
    (amp : ForcingJet (J+1) w O Z a C)
    (env : ForcingEnvelopePrices J d O Z λ f g A B) :
    ForcingEnvelopePrices J d O Z λ (fun z ↦ a z • f z) (fun z ↦ a z • g z)
      ((2:ℝ)^J*C*A) ((2:ℝ)^J*C*(B+(λ/(w:ℝ))*A)) := by
  have cn := amp.budget.2.1
  have aJet : ForcingJet J d O Z a C := by
    have h := amp.change_width (Nat.le_succ J) (Subset.rfl : O⊆O) (Subset.rfl : Z⊆Z)
    simpa only [max_eq_left ((div_le_one w.property).2 fit),one_pow,one_mul] using h
  have daWide : ForcingJet J w O Z (fderiv ℝ a) (C/(w:ℝ)) := by
    refine ForcingJet.derivative op amp.smooth (div_nonneg cn w.property.le) ?_
    intro k hk x hx
    apply (le_div_iff₀ w.property).2
    rw [mul_right_comm,←pow_succ]
    exact amp.budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  have da : ForcingJet J d O Z (fderiv ℝ a) (C/(w:ℝ)) := by
    have h := daWide.change_width (le_rfl : J≤J) (Subset.rfl : O⊆O) (Subset.rfl : Z⊆Z)
    simpa only [max_eq_left ((div_le_one w.property).2 fit),one_pow,one_mul] using h
  let rank := ContinuousLinearMap.smulRightL ℝ X Y
  have rank1 : ‖rank‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro l
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖l u • v‖≤1*‖l‖*‖v‖*‖u‖
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (l.le_opNorm u) (norm_nonneg v)).trans_eq (by ring)
  have mulAmp (p:X→Y) (small:ForcingJet J d O Z (λ⁻¹ • p) A) :
      ForcingJet J d O Z (λ⁻¹ • (fun z ↦ a z • p z)) ((2:ℝ)^J*C*A) :=
    ForcingJet.congr op seen (ForcingJet.product op seen aJet small) (fun z _ ↦ by
      change λ⁻¹ • (a z • p z)=a z • (λ⁻¹ • p z)
      rw [smul_comm])
  have deriv (p:X→Y) (smooth:ContDiffOn ℝ ∞ p O) (small:ForcingJet J d O Z (λ⁻¹ • p) A)
      (dp₀:∀ k≤J,∀ z∈Z,(d:ℝ)^k*‖iteratedFDeriv ℝ (k+1) p z‖≤B) :
      ForcingJet J d O Z (fderiv ℝ (fun z ↦ a z • p z)) ((2:ℝ)^J*C*(B+(λ/(w:ℝ))*A)) := by
    have bJet : ForcingJet J d O Z p (λ*A) := by
      have h := ForcingJet.scale op seen λ small
      simpa only [abs_of_pos λpos,smul_smul,mul_inv_cancel₀ λpos.ne',one_smul] using h
    have dp := ForcingJet.derivative op smooth env.derivative_nonneg dp₀
    have base := ForcingJet.product op seen aJet dp
    have cross := ForcingJet.bilinear op seen rank rank1 da bJet
    have both := ForcingJet.add op seen base cross
    have paid : (2:ℝ)^J*C*B+(2:ℝ)^J*(C/(w:ℝ))*(λ*A)=(2:ℝ)^J*C*(B+(λ/(w:ℝ))*A) := by ring
    rw [paid] at both
    exact ForcingJet.congr op seen both (fun z hz ↦ by
      have ha := (amp.smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
      have hp := (smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
      have leib := (ha.hasFDerivAt.smul hp.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ a z • p z) z =
        a z • fderiv ℝ p z+(fderiv ℝ a z).smulRight (p z)
      first | exact leib | simpa only [add_comm] using leib)
  have fp := amp.smooth.smul env.smoothReal
  have gp := amp.smooth.smul env.smoothImag
  have fPaid := deriv f env.smoothReal env.amplitudeReal env.derivativeReal
  have gPaid := deriv g env.smoothImag env.amplitudeImag env.derivativeImag
  refine ⟨fp,gp,mulAmp f env.amplitudeReal,mulAmp g env.amplitudeImag,fPaid.budget.2.1,?_,?_⟩
  · intro k hk x hx
    simpa only [norm_iteratedFDeriv_fderiv] using fPaid.budget.2.2 k hk x hx
  · intro k hk x hx
    simpa only [norm_iteratedFDeriv_fderiv] using gPaid.budget.2.2 k hk x hx

#print axioms ForcingEnvelopePrices.materialAmplitudeProduct

/-- Apply the derivative rule to the *actual* amplitude of the original
charged room, on the observation window priced before its angular draw.
Its full space derivative produces a width-ratio charge. -/
theorem ReachedGaussianPartition.return_amplitude_envelope
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L, Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L, Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (J : ℕ) (d w : OffsetPos) (fit : (d:ℝ)≤(w:ℝ))
    (bumps : E₀.PhysicalBumps R w) (unit : (site.scale:ℝ)≤1)
    {O Z : Set X} (op : IsOpen O) (sub : Z⊆O)
    (ownerWindow : O⊆(site.chart (owner i.val)).target)
    (paidWindow : Z⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (λ A B : ℝ) (λpos : 0<λ) (f g : X→Y)
    (env : ForcingEnvelopePrices J d O Z λ f g A B) :
    let α := E₀.amplitude R i ∘ ((site.chart (owner i.val)).symm : X→M)
    let C := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    ForcingEnvelopePrices J d O Z λ (fun z ↦ α z • f z) (fun z ↦ α z • g z)
      ((2:ℝ)^J*C*A) ((2:ℝ)^J*C*(B+(λ/(w:ℝ))*A)) := by
  intro α C
  let e := site.chart (owner i.val)
  let β := materialChartPart e (E₀.amplitude R i)
  have eqn : EqOn α β O := fun z hz ↦ (materialChartPart_on_target e _ (ownerWindow hz)).symm
  have smooth : ContDiffOn ℝ ∞ α O :=
    (((E₀.amplitude_data R).2.2.1 i).1.contDiffOn).congr eqn
  obtain ⟨hw,bought⟩ := E₀.physical_amplitude_observer R w bumps unit (J+1) (owner i.val) Z paidWindow
  have exactWidth : (⟨(w:ℝ),hw⟩ : OffsetPos)=w := Subtype.ext rfl
  have jet : ForcingJet (J+1) w O Z α C := by
    have bound := bought i
    rw [exactWidth] at bound
    exact ⟨smooth,smooth.of_le (by simp),bound.1,bound.2⟩
  exact ForcingEnvelopePrices.materialAmplitudeProduct J d w fit op sub λ C A B λpos α f g jet env

#print axioms ReachedGaussianPartition.return_amplitude_envelope


/-- Only the prescribed initial field carries the installed spatial
amplitude. Later visits compensate the preceding outgoing field directly;
in particular they must not divide by the amplitude at a zero of its bump. -/
def firstMaterialHistoryMask (α : X→ℝ) (χ : ℕ→X→ℝ) (p : ℕ) : X→ℝ :=
  if p=0 then fun z ↦ α z * χ 0 z else χ p

/-- The next original cutoff still covers the outgoing field of the
weighted initial visit. No regularity or positivity of the amplitude
off the original support is used for this inclusion. -/
theorem first_material_history_mask_receipts
    (α : X→ℝ) (χ : ℕ→X→ℝ) {O : Set X}
    (smooth : ContDiff ℝ ∞ α) (reg : ∀ p,ContDiff ℝ ∞ (χ p))
    (compact : ∀ p,HasCompactSupport (χ p)) (held : ∀ p,tsupport (χ p)⊆O)
    (ℓ : ℕ) (nested : ∀ p<ℓ,∀ z∈tsupport (χ p), χ (p+1) z=1) :
    let ξ := firstMaterialHistoryMask α χ
    (∀ p,tsupport (ξ p)⊆tsupport (χ p)) ∧
    (∀ p,ContDiff ℝ ∞ (ξ p)) ∧ (∀ p,HasCompactSupport (ξ p)) ∧
    (∀ p,tsupport (ξ p)⊆O) ∧
    (∀ p<ℓ,∀ z∈tsupport (ξ p),ξ (p+1) z=1) := by
  intro ξ
  have support (p:ℕ) : tsupport (ξ p)⊆tsupport (χ p) := by
    by_cases zero:p=0
    · subst p
      apply closure_mono
      intro x h
      exact fun hx ↦ h (by
        change firstMaterialHistoryMask α χ 0 x=0
        simp only [firstMaterialHistoryMask,if_pos rfl,show χ 0 x=0 from hx,mul_zero])
    · simpa only [ξ,firstMaterialHistoryMask,if_neg zero] using (Subset.rfl : tsupport (χ p)⊆tsupport (χ p))
  refine ⟨support,?_,fun p ↦ (show IsCompact (tsupport (χ p)) from compact p).of_isClosed_subset (isClosed_tsupport _) (support p),
    fun p ↦ (support p).trans (held p),?_⟩
  · intro p
    by_cases zero:p=0
    · subst p
      simpa only [ξ,firstMaterialHistoryMask,if_pos rfl] using smooth.mul (reg 0)
    · simpa only [ξ,firstMaterialHistoryMask,if_neg zero] using reg p
  · intro p hp z hz
    simpa only [ξ,firstMaterialHistoryMask,if_neg (Nat.succ_ne_zero p)] using nested p hp z (support p hz)

/-- The startup commutator is the literal derivative of the original
material multiplier in the remainder. It is paid once: the thin-cutoff
part has already been included in the first summand. -/
theorem MaterialHaarRoom.ordinary_double_kernel_first_material_remainder
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N yc) (j:Fin P.count) (c y:X)
    (t:body (P.sheet j) (P.arity j)) (q:(N.row c).ker) (d:ℝ)
    (A B:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X))
    (α χ:X→ℝ)
    (ha:DifferentiableAt ℝ α (c+d • y)) (hχ:DifferentiableAt ℝ χ (c+d • y)) :
    let x := c+d • y
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let β := field.angular.right pt
    let k := metricKernelProjection (N.metric x) (N.row x) q.val
    let form := fun v:StrongDual ℝ X ↦
      (mixedStressCovector N.stress (fderiv ℝ α x) v k:ℂ)
    let cross := (d:ℂ) * (A y*(form (β 0)+Complex.I*form (β 1))+
      B y*(form (β 0)-Complex.I*form (β 1)))+
      (d:ℂ)^2*(form (a y)+Complex.I*form (b y))
    P.ordinaryDoubleKernelRemainder j c y t q d A B a b (fun z ↦ α z*χ z) =
      (α x:ℂ)*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ+(χ x:ℂ)*cross := by
  intro x field pt β k form cross
  have mulD : fderiv ℝ (fun z:X ↦ α z*χ z) x =
      α x • fderiv ℝ χ x+χ x • fderiv ℝ α x := by
    have eq := (ha.hasFDerivAt.mul hχ.hasFDerivAt).fderiv
    first | exact eq | simpa only [add_comm] using eq
  simp only [MaterialHaarRoom.ordinaryDoubleKernelRemainder,mulD, mixedStressCovector_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one,
    form,cross,field,pt,β,k,x]
  ring

#print axioms first_material_history_mask_receipts
#print axioms MaterialHaarRoom.ordinary_double_kernel_first_material_remainder


/-- Run the actual native range-section tape with the material amplitude in
visit zero. The first outgoing Schwartz field, not a postprocessed
velocity, contains the amplitude commutator. Later visits use the booked
native spectrum and the same section to solve that field on the same node. -/
theorem ReachedGaussianPartition.first_material_return_tape
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (order nVisits need p : ℕ) (C : ℝ) (jac : ℝ)
    (j : Fin (R i.val).packet.count) (c : ↥(R i.val).active) (d : OffsetPos)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l : Fin atoms.count)
    (unit : site.amplitude≤1)
    (std : (R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (inverse : ℕ→ℕ→Finset (ℕ×ℕ)) (abCost : ℕ→ℕ→ℝ) {O : Set X}
    (op : IsOpen O) (visible : O ⊆ (R i.val).packet.window) :
    let P := (R i.val).packet
    let N := (R i.val).normal
    let G := site.reference∘((site.chart (owner i.val)).symm:X→M)
    let hc := (R i.val).subset c.property
    let t := P.key j (atoms.point l)
    let field := P.original j
    let pt := (c.val,field.offset c.val+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let H := field.angular.hessian pt
    let Q := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let B := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let h := site.amplitude
    let ε := h^par.η
    let b := registeredPrimaryWidth d
    let K := (N.row c.val).ker
    let physics := field.angular.physical pt (field.inside c.val hc t)
    let test := fun r:Fin 2 ↦ (⟨field.angular.left pt r,(physics.2.1 r).1⟩ : K)
    let pair := nativePhysicalPair N.stress (N.metric c.val) P.basis (N.row c.val) (fderiv ℝ N.row c.val)
      ξ β (field.angular.left pt)
    let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    let cost := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*
      (1+(2*(|spectralMinus (gramCross U) (gramDet U)|*ε))⁻¹)
    let α := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let χ := historyFineMask nVisits c.val d (h^par.β)
    let weighted := firstMaterialHistoryMask α χ
    let T := mixedStressRangeSection N.stress (N.row c.val) ξ
    let mass := Real.sqrt (atoms.weight l)*
      Real.sqrt (jac*(P.density j:ℝ)*max 0 (E₀.actualStrength R order p C i j d c.val))
    (∀ p,tsupport (χ p)⊆O)→ContDiffOn ℝ ∞ G O→(∀x∈O,Function.Injective (fderiv ℝ G x)) →
    MaterialOrdinaryKernelSeriesVisitAt inverse abCost P j c.val hc t ε (some T) →
    ‖(mass:ℂ)*registeredPrimaryScale b‖=mass*(b:ℝ)^3/4 ∧
    (∀ p<nVisits,∀z∈tsupport (weighted p),weighted (p+1) z=1) ∧
    ∃ (src : Fin (nVisits+2)→SchwartzMap X (K→L[ℝ]ℂ))
      (A D : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X))
      (plain : SchwartzMap X (K→L[ℝ]ℂ)),
      (∀ y q,plain y q= -P.ordinaryDoubleKernelRemainder j c.val y t q b (A 0) (D 0) (a 0) (z 0) (χ 0)) ∧
      src 0=0 ∧ D 0=0 ∧
      (∀ y,A 0 y=registeredPrimaryScale b *
        (physicalSchwartzChirp 2 0 B y*(Real.exp (-Q y y):ℂ))) ∧
      (∀ p:Fin (nVisits+1), p.val≠0→∀ k l,
        SchwartzMap.seminorm ℂ k l (A p.val)+SchwartzMap.seminorm ℂ k l (D p.val)≤
        abCost k l*cost*∑ s:Fin 2,((inverse k l).sup (schwartzSeminormFamily ℂ X ℂ))
          (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (test s)) (src p.castSucc))) ∧
      (∀ p:Fin (nVisits+1),P.OrdinaryKernelRecipe j c.val t T (src p.castSucc)
        (A p.val) (D p.val) (a p.val) (z p.val)) ∧
      (∀ p:Fin (nVisits+1),tsupport (src p.succ : X→K→L[ℝ]ℂ)⊆
        (fun y:X ↦ c.val+(b:ℝ) • y) ⁻¹' tsupport (χ p.val)) ∧
      (∀ p:Fin (nVisits+1),∀ y q,
        src p.succ y q = -P.ordinaryDoubleKernelRemainder j c.val y t q b
          (A p.val) (D p.val) (a p.val) (z p.val) (weighted p.val)) ∧
      (∀ y:X,∀ q:K,
        (∑ p : Fin (nVisits+1),((weighted p.val (c.val+(b:ℝ) • y):ℝ):ℂ)*src p.castSucc y q-src p.succ y q) =
          -src (Fin.last (nVisits+1)) y q) ∧
      (∀ p:Fin (nVisits+1),∀ y q,
        let x := c.val+(b:ℝ) • y
        let k := metricKernelProjection (N.metric x) (N.row x) q.val
        let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
          (fun _ : Unit ↦ fun z ↦ ξ (z-c.val)) (fun _ : Unit ↦ (b:ℝ)^2)
        let v := ordinaryReturnCovectors c.val b β phase (A p.val) (D p.val) (a p.val) (z p.val)
        (homogeneousStress N.stress G (fun y ↦ weighted p.val y • (v y).1) x k : ℂ)+
          Complex.I*(homogeneousStress N.stress G (fun y ↦ weighted p.val y • (v y).2) x k : ℂ) =
          phase x*((weighted p.val x:ℂ)*src p.castSucc y q-src p.succ y q)) ∧
      (∀ y:X,∀ q:K,
        let x := c.val+(b:ℝ) • y
        let k := metricKernelProjection (N.metric x) (N.row x) q.val
        let F := fun v:StrongDual ℝ X ↦ (mixedStressCovector N.stress (fderiv ℝ α x) v k:ℂ)
        let cross := ((b:ℝ):ℂ) * (A 0 y*(F (β 0)+Complex.I*F (β 1)))+
          ((b:ℝ):ℂ)^2*(F (a 0 y)+Complex.I*F (z 0 y))
        src (0:Fin (nVisits+1)).succ y q =
          -(α x:ℂ)*P.ordinaryDoubleKernelRemainder j c.val y t q b (A 0) (D 0) (a 0) (z 0) (χ 0) -
            (χ 0 x:ℂ)*cross) := by
  intro P N G hc t field pt ξ β H Q B h ε b K physics test pair U cost α χ weighted T mass held regG imm series
  have hp : 0<h := site.positive
  have bp := Real.rpow_pos_of_pos hp par.β
  have bs := Real.rpow_le_one hp.le unit par.beta_pos.le
  have regA : ContDiff ℝ ∞ α := ((E₀.amplitude_data R).2.2.1 i).1
  obtain ⟨compact,_,_,reg,_,nested,_,_⟩ :=
    (history_fine_masks n nVisits need).choose_spec.2 (fun _↦need) (fun _↦le_rfl) c.val d (h^par.β) bp bs
  obtain ⟨support,regWeighted,compactWeighted,heldWeighted,nestedWeighted⟩ :=
    first_material_history_mask_receipts α χ regA reg compact held nVisits nested
  obtain ⟨src,A,D,a,z,zero,negative,initial,kept,priced,evolves,readback,recipe,solved⟩ :=
    series nVisits b (registeredPrimaryScale b) O op (visible.trans P.inDomain) regG imm
      weighted regWeighted compactWeighted heldWeighted
  have firstSolved (y : X) (q : K) :
      P.ordinaryKernelAction j c.val t 2 (A 0) (D 0) y q+
        Complex.I*2*((mixedStressPencil N.stress (N.row c.val) ξ (a 0 y) q : ℂ)+
          Complex.I*(mixedStressPencil N.stress (N.row c.val) ξ (z 0 y) q : ℂ))=0 := by
    have eq : (0:Fin (nVisits+1)).castSucc=(0:Fin (nVisits+2)) := Fin.ext rfl
    simpa only [Fin.val_zero,eq,zero,SchwartzMap.zero_apply,ContinuousLinearMap.zero_apply] using
      solved (0:Fin (nVisits+1)) y q
  obtain ⟨plain,_,plainRead⟩ := P.ordinary_zero_input_residual_read std j c.val hc t b (A 0) (D 0)
    (a 0) (z 0) (χ 0) (reg 0) (compact 0) O op (visible.trans P.inDomain) (held 0) regG imm firstSolved
  have nonnegative : 0≤mass := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_,nestedWeighted,src,A,D,a,z,plain,plainRead,zero,negative,initial,?_,recipe,
    fun p ↦ (kept p).trans (Set.preimage_mono (support p.val)),readback,?_,evolves,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonnegative,
      show ‖registeredPrimaryScale b‖=(b:ℝ)^3/4 from native_ordinary_tape_physical_scale b]
    ring
  · intro p nz k l
    simpa only [cost,mul_assoc] using priced p nz k l
  · intro y q
    have paidInput (p:Fin (nVisits+1)) :
        (weighted p.val (c.val+(b:ℝ) • y):ℂ)*src p.castSucc y q=src p.castSucc y q := by
      by_cases atZero : p.val=0
      · have eq : p.castSucc=(0:Fin (nVisits+2)) := Fin.ext atZero
        rw [eq,zero]
        simp
      · by_cases nz : src p.castSucc y q=0
        · simp only [nz,mul_zero]
        have ppos : 0<p.val := Nat.pos_of_ne_zero atZero
        let prev : Fin (nVisits+1) := ⟨p.val-1,by omega⟩
        have eq : prev.succ=p.castSucc := Fin.ext (by dsimp only [prev]; omega)
        have point : y∈tsupport (src p.castSucc : X→K→L[ℝ]ℂ) :=
          subset_tsupport _ (fun fail ↦ nz (by
            change src p.castSucc y=0 at fail
            rw [fail,ContinuousLinearMap.zero_apply]))
        have touch := kept prev (by simpa only [eq] using point)
        have value := nestedWeighted prev.val (by dsimp only [prev]; omega)
          (c.val+(b:ℝ) • y) touch
        have idx : prev.val+1=p.val := by dsimp only [prev]; omega
        rw [idx,value,Complex.ofReal_one,one_mul]
    simp only [Finset.sum_sub_distrib,paidInput]
    have endSum := Fin.sum_univ_castSucc (fun r:Fin (nVisits+2) ↦ src r y q)
    have startSum := Fin.sum_univ_succ (fun r:Fin (nVisits+2) ↦ src r y q)
    simp only [zero,SchwartzMap.zero_apply,ContinuousLinearMap.zero_apply,zero_add] at startSum
    linear_combination startSum-endSum
  · intro y q x k F cross
    have write := readback (0:Fin (nVisits+1)) y q
    have algebra := P.ordinary_double_kernel_first_material_remainder j c.val y t q b (A 0) (D 0) (a 0) (z 0)
      α (χ 0) (regA.differentiable (by simp) _) ((reg 0).differentiable (by simp) _)
    have zD : D 0 y=0 := by rw [negative]; rfl
    simpa only [Fin.val_zero,weighted,firstMaterialHistoryMask,if_pos rfl,algebra,zD,zero_mul,add_zero,neg_add_rev,
      sub_eq_add_neg,add_comm,neg_mul] using write

#print axioms ReachedGaussianPartition.first_material_return_tape


/-- The material amplitude commutes with the tangential part of an ordinary
slot, but not with its normal coefficient. The correction is precisely the
right section applied to the original product-rule covector. -/
theorem registeredSlotVector_first_material
    (j : VG≃ₗ[ℝ]SymmetricSquare X) (met : VG≃L[ℝ]StrongDual ℝ VG)
    (μ : ℝ) (G : X→Y) (frame : X→E dim₀→L[ℝ]Y)
    (strength : X→E dim₀→L[ℝ]E dim₀) (α : X→ℝ) (cut : X→X) (x : X)
    (ha : DifferentiableAt ℝ α x) (hc : DifferentiableAt ℝ cut x) :
    let row := physicalMaterialShapeRow j μ G frame strength x
    let correction := frame x (strength x ((InnerProductSpace.toDual ℝ (E dim₀)).symm
      (metricRowCoefficient met row (cutoffStress j α cut x))))
    registeredSlotVector j met μ G frame strength (fun v ↦ α v • cut v) 0 x =
      α x • registeredSlotVector j met μ G frame strength cut 0 x+correction := by
  intro row correction
  have add (r s : StrongDual ℝ VG) :
      metricRowCoefficient met row (r+s)=metricRowCoefficient met row r+metricRowCoefficient met row s := by
    ext u
    simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply]
  have scale (t : ℝ) (r : StrongDual ℝ VG) :
      metricRowCoefficient met row (t • r)=t • metricRowCoefficient met row r := by
    ext u
    simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
  have stress := homogeneousStress_cutoff j G α cut ha hc
  simp only [registeredSlotVector,Pi.zero_apply,smul_zero,sub_zero,show physicalMaterialShapeRow
    j μ G frame strength x=row from rfl,stress,add,scale,map_add,map_smul,smul_smul,smul_add,correction]
  rw [mul_comm μ (α x)]
  abel

/-- Buy the first-position discrepancy for the actual weighted projection.
The full row inverse and derivative of the wide amplitude are both used;
the resulting position price is of order d^4/w, not d^2. -/
theorem registeredSlotVector_first_material_price
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {h : ℝ}
    (hp : 0<h) (unit : h≤1) (angle : par.η<blockExponent stage/400000)
    (d w : OffsetPos) (short : (registeredPrimaryWidth d:ℝ)≤1)
    (ratio : (registeredPrimaryWidth d:ℝ)/(w:ℝ)≤8*h^(blockExponent stage/640))
    (j : VG≃ₗ[ℝ]SymmetricSquare X) (met : VG≃L[ℝ]StrongDual ℝ VG)
    (μ : ℝ) (G : X→Y) (frame : X→E dim₀→L[ℝ]Y)
    (α : X→ℝ) (cut : X→X) (x : X)
    (ha : DifferentiableAt ℝ α x) (hc : DifferentiableAt ℝ cut x)
    (Frame Inv Amplitude Profile : ℝ) (nn : 0≤Frame) (iv : 0≤Inv) (an : 0≤Amplitude)
    (pn : 0≤Profile) (fr : ‖frame x‖≤Frame)
    (da : ‖fderiv ℝ α x‖≤Amplitude/(w:ℝ))
    (slots : ‖cut x‖≤Profile*((registeredPrimaryWidth d:ℝ)^4*h^(-par.η))) :
    let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)
    let row := physicalMaterialShapeRow j μ G frame ident x
    ‖metricRowRightInverse met row‖≤Inv →
    ‖registeredSlotVector j met μ G frame ident (fun y ↦ α y • cut y) 0 x -
      α x • registeredSlotVector j met μ G frame ident cut 0 x‖ ≤
      (16*Frame*Inv*‖contractionKernelCovectorOperator j.toLinearMap‖*Amplitude*Profile)*
        (d:ℝ)^2*h^(blockExponent stage/1024) := by
  intro ident row inverse
  let contract := contractionKernelCovectorOperator j.toLinearMap
  let b := registeredPrimaryWidth d
  let C := Frame*Inv*‖contract‖*Amplitude*Profile
  have nonnegative : 0≤C := by dsimp only [C]; positivity
  have product := registeredSlotVector_first_material j met μ G frame ident α cut x ha hc
  rw [product,add_sub_cancel_left]
  let f := cutoffStress j α cut x
  have force : ‖f‖≤(Amplitude/(w:ℝ))*(‖contract‖*(Profile*((b:ℝ)^4*h^(-par.η)))) := by
    change ‖cutoffStress j α cut x‖≤_
    rw [cutoffStress_eq_mixed]
    let q := InnerProductSpace.toDual ℝ X (cut x)
    change ‖(fderiv ℝ α x).comp (contract q)‖≤_
    have qn : ‖q‖≤Profile*((b:ℝ)^4*h^(-par.η)) := by simpa only [q,LinearIsometryEquiv.norm_map] using slots
    have col := (contract.le_opNorm q).trans (mul_le_mul_of_nonneg_left qn (norm_nonneg _))
    exact ((fderiv ℝ α x).opNorm_comp_le _).trans
      (mul_le_mul da col (norm_nonneg _) (div_nonneg an w.property.le))
  have coeff : ‖metricRowCoefficient met row f‖≤
      ((Amplitude/(w:ℝ))*(‖contract‖*(Profile*((b:ℝ)^4*h^(-par.η)))))*Inv := by
    change ‖f.comp (metricRowRightInverse met row)‖≤_
    exact (f.opNorm_comp_le _).trans
      (mul_le_mul force inverse (norm_nonneg _) ((norm_nonneg _).trans force))
  have price := (frame x).le_opNorm ((InnerProductSpace.toDual ℝ (E dim₀)).symm (metricRowCoefficient met row f))
  rw [LinearIsometryEquiv.norm_map] at price
  change ‖frame x ((InnerProductSpace.toDual ℝ (E dim₀)).symm (metricRowCoefficient met row f))‖≤_
  apply price.trans
  have mulPrice := mul_le_mul fr coeff (norm_nonneg _) nn
  have order : blockExponent stage/1024≤blockExponent stage/640-par.η := by
    linarith only [angle,blockExponent_pos stage]
  have hg : h^(blockExponent stage/640)*h^(-par.η)≤h^(blockExponent stage/1024) := by
    rw [←Real.rpow_add hp,show blockExponent stage/640 + -par.η=blockExponent stage/640-par.η by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hp unit order
  have b2 : (b:ℝ)^2=2*(d:ℝ)^2 := registeredPrimaryWidth_sq d
  calc
    _ ≤ Frame * (((Amplitude/(w:ℝ))*(‖contract‖*(Profile*((b:ℝ)^4*h^(-par.η)))))*Inv) := mulPrice
    _ = C*((b:ℝ)^2*((b:ℝ)*((b:ℝ)/(w:ℝ)))*h^(-par.η)) := by dsimp only [C]; ring
    _ ≤ C*((b:ℝ)^2*(8*h^(blockExponent stage/640))*h^(-par.η)) := by
      have gap := (mul_le_of_le_one_left (div_nonneg b.property.le w.property.le) short).trans ratio
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left gap (sq_nonneg _)) (Real.rpow_nonneg hp.le _)) nonnegative
    _ ≤ 16*C*(d:ℝ)^2*h^(blockExponent stage/1024) := by
      rw [b2]
      calc
        _ = (16*C*(d:ℝ)^2)*(h^(blockExponent stage/640)*h^(-par.η)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by dsimp only [C,contract]; ring

#print axioms registeredSlotVector_first_material
#print axioms registeredSlotVector_first_material_price


private theorem slowPair_material_scalar
    {J : ℕ} {d : OffsetPos} {c : X} {ξ : StrongDual ℝ X} {O : Set X}
    (op : IsOpen O) {F H : X→Y} {K C : ℝ}
    (a : X→ℝ) (amp : ForcingJet (J+1) d O O a C) (exactPair : SlowPair J d c ξ O F H K) :
    SlowPair J d c ξ O (fun z ↦ a z • F z) (fun z ↦ a z • H z) ((2:ℝ)^(J+1)*C*K) := by
  obtain ⟨f,g,fr,fi,read⟩ := exactPair
  have fr' := ForcingJet.product op Subset.rfl amp fr
  have fi' := ForcingJet.product op Subset.rfl amp fi
  have fee : (2:ℝ)^(J+1)*C*((d:ℝ)^2*K)=(d:ℝ)^2*((2:ℝ)^(J+1)*C*K) := by ring
  rw [fee] at fr' fi'
  refine ⟨fun z ↦ a z • f z,fun z ↦ a z • g z,fr',fi',?_⟩
  intro x hx
  obtain ⟨rf,rf'⟩ := read x hx
  rw [rf,rf',smul_add,smul_add]
  refine ⟨?_,?_⟩ <;>
    congr 1 <;> exact smul_comm (a x) _ _

/-- Use the actual W1 replacement and its actual predecessor in the
existing gram-change consumer. The old atom and only visit zero carry the
same spatial amplitude. The already placed weighted representative has
the true normal-projection defect in addition to the weighted plain
position; its own slow envelope is the one used in the Gram estimate. -/
theorem ReachedGaussianPartition.paid_material_return_gram
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (angle : par.η<blockExponent stage/400000) {x : ℝ}
    (band : x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (order p J ℓ : ℕ) (C : ℝ) (jac : ℝ)
    (j : Fin (R i.val).packet.count) (c : ↥(R i.val).active)
    (d w : OffsetPos) (width : (d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
    (short : (registeredPrimaryWidth d:ℝ)≤1) (fit : (registeredPrimaryWidth d:ℝ)≤(w:ℝ))
    (bumps : E₀.PhysicalBumps R w) (scaleSmall : (site.scale:ℝ)≤1) (unit : site.amplitude≤1)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l : Fin atoms.count)
    (fee solution : Fin (ℓ+1)→ℝ) (feeNN : ∀ p,0≤fee p) (solNN : ∀ p,0≤solution p)
    (initial P₀ nominal firstCost projectionCost freq : ℝ)
    (init : 0≤initial) (p0 : 0≤P₀) (f0 : 0≤firstCost) (pr0 : 0≤projectionCost)
    (magnitude:ℝ) (nonnegative:0≤magnitude)
    {W V : QuarticWeight n M} (iw : Fin W.count) (iv : Fin V.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField iw)) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField iv))
    (S : Set M) (closed : IsClosed S) (own : S ⊆ (site.chart (owner i.val)).source)
    (old : tsupport (W.realField iw)⊆S ∧ tsupport (W.imagField iw)⊆S)
    (new : tsupport (V.realField iv)⊆S ∧ tsupport (V.imagField iv)⊆S)
    {O : Set X} (op : IsOpen O) (incl : (site.chart (owner i.val)) '' S⊆O)
    (target : O⊆(site.chart (owner i.val)).target)
    (observed : O⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (F H : ℕ→M→Y) (plainF plainH : M→Y) (defectR defectI : X→Y) :
    let h := site.amplitude
    let b := registeredPrimaryWidth d
    let e := site.chart (owner i.val)
    let P := (R i.val).packet
    let G := E₀.gaussian R order i
    let powered := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let θ := atoms.point l
    let orig := (powered.plan j).family d c.val
    let ξ := ((powered.menu j).mark θ ((d:ℝ),c.val)).frequency
    let α := E₀.amplitude R i
    let mag := magnitude
    let pack := fun (f:ℕ→M→Y) p y ↦ mag • f p y
    let k := 8*(J+1)
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale := (2:ℝ)^(k+1)*(mag*(max 1 amp))
    let output := matchedVelocityPrice k
      (max (scale*nominal) (revisitBase par fee solution initial (scale*P₀)))
      (2*revisitBase par fee solution initial (scale*P₀)+mag*(firstCost+projectionCost)) freq
    ‖ξ‖≤freq →
    (∀ y, W.realField iw y=(mag*α y) • orig.realPosition θ y) →
    (∀ y, W.imagField iw y=(mag*α y) • orig.imagPosition θ y) →
    V.realField iv=∑ a∈Finset.range (ℓ+1),pack F a →
    V.imagField iv=∑ a∈Finset.range (ℓ+1),pack H a →
    SlowPair k b c.val ξ O (orig.realPosition θ ∘ (e.symm:X→M))
      (orig.imagPosition θ ∘ (e.symm:X→M)) (nominal*h^(-par.η)) →
    (∀ q:Fin (ℓ+1),SlowPair k b c.val ξ O (F q.val∘(e.symm:X→M)) (H q.val∘(e.symm:X→M))
      (P₀*revisitBill par fee solution h initial q)) →
    (∀ z∈e '' S,
      F 0 (e.symm z)=α (e.symm z) • plainF (e.symm z)+defectR z ∧
      H 0 (e.symm z)=α (e.symm z) • plainH (e.symm z)+defectI z ∧
      ‖plainF (e.symm z)-orig.realPosition θ (e.symm z)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm z)-orig.imagPosition θ (e.symm z)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖defectR z‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖defectI z‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) →
    ForcingJet J b e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=V) iw iv))
      (visitOrderMass J output*h^incomingExponent par) := by
  classical
  intro h b e P G powered θ orig ξ α mag pack k amp scale output hf real imag Fsum Hsum oldPair visits entrance
  let q : X→ℝ := α ∘ (e.symm : X→M)
  have magNN : 0≤mag := nonnegative
  have Cnn : 0≤max 1 amp := zero_le_one.trans (le_max_left _ _)
  have scaleNN : 0≤scale := mul_nonneg (by positivity) (mul_nonneg magNN Cnn)
  let chartCut := materialChartPart e α
  have same : EqOn q chartCut O := fun z hz ↦ (materialChartPart_on_target e α (target hz)).symm
  have sm : ContDiffOn ℝ ∞ q O := (((E₀.amplitude_data R).2.2.1 i).1.contDiffOn).congr same
  obtain ⟨hw,bought⟩ := E₀.physical_amplitude_observer R w bumps scaleSmall (k+1) (owner i.val) O observed
  have exactWidth : (⟨(w:ℝ),hw⟩ : OffsetPos)=w := Subtype.ext rfl
  have qJet : ForcingJet (k+1) b O O q (max 1 amp) := by
    have bound := bought i
    rw [exactWidth] at bound
    have wide : ForcingJet (k+1) w O O q amp :=
      ⟨sm,sm.of_le (by simp),bound.1,bound.2⟩
    have narrow := wide.change_width (le_rfl : k+1≤k+1) (Subset.rfl : O⊆O) (Subset.rfl : O⊆O)
    have out : ForcingJet (k+1) b O O q amp := by
      simpa only [b,max_eq_left ((div_le_one w.property).2 fit),one_pow,one_mul] using narrow
    exact out.increase (le_max_right _ _)
  have firstAmp : ForcingJet (k+1) b O O (fun x ↦ mag*q x) (mag*(max 1 amp)) := by
    simpa only [smul_eq_mul,abs_of_nonneg magNN] using ForcingJet.scale op Subset.rfl mag qJet
  have otherAmp : ForcingJet (k+1) b O O (fun _ ↦ mag) (mag*(max 1 amp)) := by
    apply (ForcingJet.const (N:=k+1) (ell:=b) (U:=O) (Z:=O) mag).increase
    rw [Real.norm_of_nonneg magNN]
    exact le_mul_of_one_le_right magNN (le_max_left _ _)
  have oldWeighted : SlowSlot k b c.val ξ e O W iw ((scale*nominal)*h^(-par.η)) := by
    obtain ⟨A,B,pa,pb,field⟩ := slowPair_material_scalar op _ firstAmp oldPair
    refine ⟨A,B,?_,?_,?_⟩
    · simpa only [scale,mul_assoc] using pa
    · simpa only [scale,mul_assoc] using pb
    · intro z hz
      simpa only [Function.comp_apply,real,imag,q] using field z hz
  have adjusted (q₀:Fin (ℓ+1)) :
      SlowPair k b c.val ξ O (pack F q₀.val∘(e.symm:X→M)) (pack H q₀.val∘(e.symm:X→M))
        ((scale*P₀)*revisitBill par fee solution h initial q₀) := by
    simpa only [pack,Function.comp_apply,scale,mul_assoc] using
      slowPair_material_scalar op _ otherAmp (visits q₀)
  have first (z:X) (hz:z∈e '' S) :
      ‖pack F 0 (e.symm z)-W.realField iw (e.symm z)‖≤
        (mag*(firstCost+projectionCost))*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖pack H 0 (e.symm z)-W.imagField iw (e.symm z)‖≤
        (mag*(firstCost+projectionCost))*(d:ℝ)^2*h^(blockExponent stage/1024) := by
    have αle := ((E₀.amplitude_data R).1 i).2.1 (e.symm z)
    have point (v u : Y) (p0 : ‖v‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024))
        (p1 : ‖u‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) :
        ‖mag • (α (e.symm z) • v+u)‖≤(mag*(firstCost+projectionCost))*(d:ℝ)^2*h^(blockExponent stage/1024) := by
      have shrink : ‖α (e.symm z) • v‖≤‖v‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg αle.1]
        exact mul_le_of_le_one_left (norm_nonneg _) αle.2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg magNN]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (shrink.trans p0) p1))
        magNN).trans_eq (by ring)
    obtain ⟨fr,fi,dr,di,pr,pi⟩ := entrance z hz
    rw [real,imag]
    refine ⟨?_,?_⟩
    · change ‖mag • F 0 (e.symm z)-(mag*α (e.symm z)) • orig.realPosition θ (e.symm z)‖≤_
      rw [fr,←smul_smul,←smul_sub,add_sub_right_comm,←smul_sub]
      exact point _ _ dr pr
    · change ‖mag • H 0 (e.symm z)-(mag*α (e.symm z)) • orig.imagPosition θ (e.symm z)‖≤_
      rw [fi,←smul_smul,←smul_sub,add_sub_right_comm,←smul_sub]
      exact point _ _ di pi
  have atlas : e∈maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  exact PhysicalBand.matched_visits par angle J fee solution feeNN solNN initial
    (scale*P₀) (scale*nominal) (mag*(firstCost+projectionCost)) init (mul_nonneg scaleNN p0)
    (mul_nonneg magNN (add_nonneg f0 pr0))
    site.positive unit d width short c.val ξ hf e atlas iw iv sw sv S closed own old new O op incl target
    (pack F) (pack H) Fsum Hsum oldWeighted adjusted first

#print axioms ReachedGaussianPartition.paid_material_return_gram



/-- The derivative of the original first material amplitude remains in the
paid cutoff; the later masks are the untouched registered masks. Read the
slow pair of each actual placed visit, not of a new pair of fields. -/
theorem ReachedGaussianPartition.paid_material_return_slow_pairs
    {ℓ:ℕ} {L:Type*} [Fintype L] {Hh:L→Type*} {site:MixedPhysicalSite Key L n M}
    {owner:M→L} {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (partition:ReachedGaussianPartition R) (i:↥partition.labels)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (J ord need:ℕ) (velocityOrder:J+2≤ord)
    (grade:ℕ→ℕ) (high:∀ p,J+1≤grade p) (bounded:∀ p≤ℓ+1,grade p≤need)
    (order:ℕ) (j:Fin (R i.val).packet.count) (c:↥(R i.val).active)
    (atoms:OriginalAngularAtoms (partition.gaussian R order i).law₀) (l:Fin atoms.count)
    (d u:OffsetPos) (fit:(registeredPrimaryWidth d:ℝ)≤u) (short:(registeredPrimaryWidth d:ℝ)≤1)
    (bumps:partition.PhysicalBumps R u) (smallScale:(site.scale:ℝ)≤1)
    (fee solution:Fin (ℓ+1)→ℝ) (initial:ℝ)
    (feeNN:∀ p,0≤fee p) (solutionNN:∀ p,0≤solution p) (init:0≤initial)
    (cG G₀ R₀ R_B F₀ E₁ τ Δ row invoice T V:ℝ) (cg:0<cG) (g0:0≤G₀) (roomWidth:(u:ℝ)≤2*τ)
    {O W:Set X} (op:IsOpen O) (inside:O⊆(R i.val).packet.window) (paidRoom:O⊆W)
    (rows:PurchasedNormalRowBounds (R i.val).normal met ord W τ row invoice)
    (A B:ℕ→SchwartzMap X ℂ) (a z:ℕ→SchwartzMap X (StrongDual ℝ X))
    (F H:ℕ→M→Y) :
    let P:=(R i.val).packet
    let N:=(R i.val).normal
    let e:=site.chart (owner i.val)
    let idn:=fun _ : X↦ContinuousLinearMap.id ℝ (E dim₀)
    let G:=site.reference∘(e.symm:X→M)
    let b:=registeredPrimaryWidth d
    let h:=site.amplitude
    let t:=P.key j (atoms.point l)
    let pt:=(c.val,(P.original j).offset c.val+P.samplingRadius • t.val)
    let ξ:=(P.original j).frequency pt
    let β:=(P.original j).angular.right pt
    let χ:=historyFineMask ℓ c.val d (h^par.β)
    let α:=materialChartPart e (partition.amplitude R i)
    let weight:=firstMaterialHistoryMask α χ
    let carrier:=doubleVisitPhase b c.val ξ
    let ampCost:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)
    let cutCost:= (history_fine_masks n ℓ need).choose*(max 1 ((2:ℝ)^(need+1)*ampCost))
    let lift:=registeredFineSlowLiftPrice stress dim₀ (J+1) cG G₀ cutCost T V row invoice
    let vals:=registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
    ‖ξ‖≤T → ‖β‖≤V →
    PhysicalSourceRowGeometry N.stress site.slope (site.G∘(e.symm:X→M))
      N.frame idn O O u Δ ord cG G₀ R₀ R_B F₀ E₁ →
    (∀ p:Fin (ℓ+1),∀ k≤grade p.val,
      RegisteredProfileCosts (grade p.val) k (A p.val) (B p.val) (a p.val) (z p.val)
        (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val))) →
    (∀ p:Fin (ℓ+1),RegisteredSlotRepresentatives N.stress (N.metric c.val) site.σ G N.frame idn e O
      (weight p.val) (ordinaryReturnCovectors c.val b β carrier (A p.val) (B p.val) (a p.val) (z p.val))
      carrier 0 0 (F p.val) (H p.val)) →
    ∀ p:Fin (ℓ+1),SlowPair J b c.val ξ O (F p.val∘(e.symm:X→M)) (H p.val∘(e.symm:X→M))
      (lift*revisitBill par fee solution h initial p) := by
  classical
  intro P N e idn G b h t pt ξ β χ α weight carrier ampCost cutCost lift vals freq right geo profile placed p
  have hp:0<h := site.positive
  have h1:h≤1 := site.small
  have bp := Real.rpow_pos_of_pos hp par.β
  have β1 := Real.rpow_le_one hp.le h1 par.beta_pos.le
  obtain ⟨_,_,_,_,allCut,_⟩ := (history_fine_masks n ℓ need).choose_spec.2
    (fun k↦min (grade k) need) (fun _↦min_le_right _ _) c.val d (h^par.β) bp β1
  have raw : ForcingJet (grade p.val+1) b O O (χ p.val) (history_fine_masks n ℓ need).choose := by
    simpa only [min_eq_left (bounded _ p.isLt.le)] using allCut p.val O
  obtain ⟨uPos,_,amp⟩ := partition.owner_amplitude_forcing_jet R (u:ℝ) bumps smallScale (need+1) i
  have sameWidth : (⟨(u:ℝ),uPos⟩ : OffsetPos)=u := Subtype.ext rfl
  rw [sameWidth] at amp
  have ampAt (k:ℕ) (hk:k≤need+1) : ForcingJet k b O O α ampCost := by
    have shrunk:=amp.change_width hk (subset_univ O) (subset_univ O)
    simpa only [max_eq_left ((div_le_one u.property).2 fit),one_pow,one_mul] using shrunk
  have χnn:0≤(history_fine_masks n ℓ need).choose:=zero_le_one.trans (history_fine_masks n ℓ need).choose_spec.1
  have χat : ForcingJet (grade p.val+1) b O O (weight p.val) cutCost := by
    by_cases zero:p.val=0
    · have mulPay := ForcingJet.product op Subset.rfl (ampAt (grade p.val+1) (Nat.succ_le_succ (bounded _ p.isLt.le))) raw
      apply ForcingJet.increase _ (show (2:ℝ)^(grade p.val+1)*ampCost*(history_fine_masks n ℓ need).choose≤cutCost from ?_)
      · simpa only [weight,firstMaterialHistoryMask,if_pos zero,smul_eq_mul] using mulPay
      · dsimp only [cutCost]
        rw [mul_comm ((2:ℝ)^(grade p.val+1)*ampCost)]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (bounded _))) amp.budget.2.1).trans
          (le_max_right _ _)) χnn
    · have out := raw.increase
        (show (history_fine_masks n ℓ need).choose≤cutCost from
          le_mul_of_one_le_right χnn (le_max_left _ _))
      simpa only [weight,firstMaterialHistoryMask,if_neg zero] using out
  have bn : 0≤revisitBill par fee solution h initial p := by
    change 0≤solution p*h^(-par.η)*vals p.val
    have prefix := registered_fine_prefix fee feeNN h par.η (7*(blockExponent stage/5120)) initial init
      p.val p.isLt.le
    rw [show vals p.val=_ from prefix.2]
    exact mul_nonneg (mul_nonneg (solutionNN p) (Real.rpow_nonneg hp.le _))
      (mul_nonneg prefix.1 (pow_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)) _))
  have few (q:X) (_:q∈O) : (Finset.univ.filter fun _ : Unit=>q∈tsupport (weight p.val)).card≤1 :=
    (Finset.card_le_univ _).trans_eq Fintype.card_unique
  have paid:= layer_slow_envelopes (J:=J) (site:=site) (o:=owner i.val) (h₀:=h) (η:=par.η)
    (d₀:=b) (freq:=T) (Bβ:=V) (Cχ:=cutCost) (ord:=ord) (mesh:=b)
    N stress met c.val (P.inDomain ((R i.val).subset c.property)) (R i.val).tensor_eq
    (congrFun (R i.val).metric_eq c.val) geo op Subset.rfl Subset.rfl
    (inside.trans P.inDomain) paidRoom (by omega) le_rfl fit short roomWidth cg g0 rows β ξ right freq
    (fun _ : Unit↦A) (fun _↦B) (fun _↦a) (fun _↦z) (fun _↦weight)
    grade solution vals p (high _) (fun _↦χat) (fun _↦profile p)
    (fun _↦F p.val) (fun _↦H p.val) 1 1 (by norm_num) few bn (fun _↦placed p)
  simpa [revisitBill,vals,lift] using paid

#print axioms ReachedGaussianPartition.paid_material_return_slow_pairs

/-- Place the weighted first visit and the later unweighted visits of the
same executed tape. Only the plain first position is also read, on the
same profiles and the same projection, to account for the change of its
normal coefficient in the Gram comparison. -/
theorem ReachedGaussianPartition.place_first_material_return
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (order nVisits need ord : ℕ) (unit : site.amplitude≤1)
    (j : Fin (R i.val).packet.count) (c : ↥(R i.val).active) (d : OffsetPos)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l : Fin atoms.count)
    (A D : ℕ→SchwartzMap X ℂ) (a b : ℕ→SchwartzMap X (StrongDual ℝ X))
    (O K : Set X) (op : IsOpen O) (obs : O⊆(R i.val).packet.window)
    (compact : IsCompact K) (buffer : K⊆O) :
    let P := (R i.val).packet
    let N := (R i.val).normal
    let e := site.chart (owner i.val)
    let G := site.reference∘(e.symm:X→M)
    let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)
    let t := P.key j (atoms.point l)
    let pt := (c.val,(P.original j).offset c.val+P.samplingRadius • t.val)
    let ξ := (P.original j).frequency pt
    let β := (P.original j).angular.right pt
    let w := registeredPrimaryWidth d
    let α := materialChartPart e (E₀.amplitude R i)
    let χ := historyFineMask nVisits c.val d (site.amplitude^par.β)
    let weighted := firstMaterialHistoryMask α χ
    let carrier := doubleVisitPhase w c.val ξ
    (∀ p,tsupport (χ p)⊆K) →
    ∀ {Z:Set X} {scale drift cG G₀ R₀ R_B F₀ E₁ : ℝ},
      PhysicalSourceRowGeometry N.stress site.σ G N.frame ident O Z scale drift ord cG G₀ R₀ R_B F₀ E₁ →
    ∃ (F H : ℕ→M→Y) (plainF plainH : M→Y),
    (∀ p : Fin (nVisits+1), ContMDiff IM 𝓘(ℝ,Y) ∞ (F p.val) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (H p.val) ∧ tsupport (F p.val)⊆e.symm '' K ∧
      tsupport (H p.val)⊆e.symm '' K ∧
      RegisteredSlotRepresentatives N.stress (N.metric c.val) site.σ G N.frame ident e O (weighted p.val)
        (ordinaryReturnCovectors c.val w β carrier (A p.val) (D p.val) (a p.val) (b p.val))
        carrier 0 0 (F p.val) (H p.val)) ∧
    (ContMDiff IM 𝓘(ℝ,Y) ∞ plainF ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ plainH ∧
      tsupport plainF⊆e.symm '' K ∧ tsupport plainH⊆e.symm '' K ∧
      RegisteredSlotRepresentatives N.stress (N.metric c.val) site.σ G N.frame ident e O (χ 0)
        (ordinaryReturnCovectors c.val w β carrier (A 0) (D 0) (a 0) (b 0)) carrier 0 0 plainF plainH) ∧
    ∀ z∈O,
      let row := physicalMaterialShapeRow N.stress site.σ G N.frame ident z
      let cov := ordinaryReturnCovectors c.val w β carrier (A 0) (D 0) (a 0) (b 0)
      let proj := fun T : StrongDual ℝ VG ↦ N.frame z
        ((InnerProductSpace.toDual ℝ (E dim₀)).symm (metricRowCoefficient (N.metric c.val) row T))
      F 0 (e.symm z)=α z • plainF (e.symm z)+proj (cutoffStress N.stress α (fun y ↦ χ 0 y • (cov y).1) z) ∧
      H 0 (e.symm z)=α z • plainH (e.symm z)+proj (cutoffStress N.stress α (fun y ↦ χ 0 y • (cov y).2) z) := by
  classical
  intro P N e G ident t pt ξ β w α χ weighted carrier held Z scale drift cG G₀ R₀ R_B F₀ E₁ geo
  have hc := P.inDomain ((R i.val).subset c.property)
  have regA : ContDiff ℝ ∞ α := ((E₀.amplitude_data R).2.2.1 i).1
  have bp := Real.rpow_pos_of_pos site.positive par.β
  have bs := Real.rpow_le_one site.positive.le unit par.beta_pos.le
  obtain ⟨compactχ,_,_,reg,_,nested,_,_⟩ :=
    (history_fine_masks n nVisits need).choose_spec.2 (fun _↦need) (fun _↦le_rfl) c.val d
      (site.amplitude^par.β) bp bs
  obtain ⟨support,regWeighted,_,_,_⟩ := first_material_history_mask_receipts α χ
    regA reg compactχ held nVisits nested
  obtain ⟨F,H,_,_,_,_,placed⟩ := history_registered_placement_at_geometry_with_strain
    (ℓ:=nVisits) (I:=Unit) site (owner i.val) N c.val hc O K op (obs.trans P.inDomain) compact
    buffer d ξ β (fun _↦weighted) 1 (fun _↦A) (fun _↦D) (fun _↦a) (fun _↦b)
    (fun _ p ↦ ⟨(regWeighted p.val).contDiffOn,(support p.val).trans (held p.val)⟩) geo
  obtain ⟨P₀,Q₀,_,_,_,_,plain⟩ := history_registered_placement_at_geometry
    (ℓ:=0) (I:=Unit) site (owner i.val) N c.val hc O K op (obs.trans P.inDomain) compact
    buffer d ξ β (fun _ _↦χ 0) 1 (fun _ _↦A 0) (fun _ _↦D 0) (fun _ _↦a 0) (fun _ _↦b 0)
    (fun _ _ ↦ ⟨(reg 0).contDiffOn,held 0⟩) geo
  refine ⟨F (),H (),P₀ () 0,Q₀ () 0,placed (),plain () 0,?_⟩
  intro z hz row cov proj
  have w0 := (placed () (0:Fin (nVisits+1))).2.2.2.2.1
  have p0 := (plain () (0:Fin (0+1))).2.2.2.2
  have ang := (history_carrier_smooth d c.val ξ).contDiffOn
  have parts := ordinaryReturnCovectors_smooth c.val w β carrier (A 0) (D 0) (a 0) (b 0) ang
  have cut₁ : DifferentiableAt ℝ (fun y ↦ χ 0 y • (cov y).1) z :=
    (((reg 0).contDiffOn.smul parts.1).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  have cut₂ : DifferentiableAt ℝ (fun y ↦ χ 0 y • (cov y).2) z :=
    (((reg 0).contDiffOn.smul parts.2).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  have a₁ := registeredSlotVector_first_material N.stress (N.metric c.val) site.σ G N.frame ident
    α (fun y ↦ χ 0 y • (cov y).1) z (regA.differentiable (by simp) z) cut₁
  have a₂ := registeredSlotVector_first_material N.stress (N.metric c.val) site.σ G N.frame ident
    α (fun y ↦ χ 0 y • (cov y).2) z (regA.differentiable (by simp) z) cut₂
  constructor
  · have wf := w0.1 hz
    have pf := p0.1 hz
    change F () 0 (e.symm z)=_ at wf
    change P₀ () 0 (e.symm z)=_ at pf
    rw [wf,pf]
    simpa only [weighted,firstMaterialHistoryMask,if_pos rfl,mul_smul,Fin.val_zero,
      Pi.zero_apply,smul_zero,sub_zero,proj,ident,ContinuousLinearMap.id_apply] using a₁
  · have wf := w0.2 hz
    have pf := p0.2 hz
    change H () 0 (e.symm z)=_ at wf
    change Q₀ () 0 (e.symm z)=_ at pf
    rw [wf,pf]
    simpa only [weighted,firstMaterialHistoryMask,if_pos rfl,mul_smul,Fin.val_zero,
      Pi.zero_apply,smul_zero,zero_add,proj,ident,ContinuousLinearMap.id_apply] using a₂

#print axioms ReachedGaussianPartition.place_first_material_return

/-- Charge the actual first outgoing native residual, at the unchanged
node and with all four profiles from its one frozen solve. The reference
field is a second read of those profiles, using the old cutoff, not a
second solution. -/
theorem MaterialHaarRoom.first_material_actual_outgoing_price
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N yc) (j:Fin P.count) (c:X)
    (t:body (P.sheet j) (P.arity j)) (d b w:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (gateFit:(d:ℝ)≤(w:ℝ)) (short:(d:ℝ)≤1)
    (J k l:ℕ) (hl:l≤J) {O Z:Set X} (op:IsOpen O) (inside:Z⊆O)
    (α χ:X→ℝ) (ampFee cutFee projFee V:ℝ) (nonneg:0≤V)
    (amp:ForcingJet (J+1) b univ univ α ampFee)
    (gate:ForcingJet J w univ univ χ cutFee) (support:tsupport χ⊆Z)
    (proj:ForcingJet J b O Z (fun x↦metricKernelProjection (N.metric x) (N.row x)) projFee)
    (A B:SchwartzMap X ℂ) (a b₀:SchwartzMap X (StrongDual ℝ X))
    (plain actual:SchwartzMap X ((N.row c).ker→L[ℝ]ℂ))
    (readPlain:∀ y q,plain y q= -P.ordinaryDoubleKernelRemainder j c y t q d A B a b₀ χ)
    (readActual:∀ y q,actual y q= -P.ordinaryDoubleKernelRemainder j c y t q d A B a b₀
      (fun x↦α x*χ x)) :
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let β := field.angular.right pt
    let C := (2:ℝ)^(3*J)*ampFee*cutFee*projFee*‖contractionKernelCovectorOperator N.stress.toLinearMap‖
    let cost := 2*V*(ordinaryTapeComplexPrice k J A+ordinaryTapeComplexPrice k J B)+
      (n:ℝ)*‖Complex.ofRealCLM‖*(ordinaryTapeRealPrice k (J+1) a+ordinaryTapeRealPrice k (J+1) b₀)
    let rect := (2:ℝ)^k*((Finset.Iic (k,J)).sup (schwartzSeminormFamily ℝ X ((N.row c).ker→L[ℝ]ℂ))) plain
    ‖β‖≤V →
    SchwartzMap.seminorm ℝ k l actual≤(2:ℝ)^J*ampFee*rect+C*((d:ℝ)/(b:ℝ))*cost := by
  intro field pt β C cost rect right
  let Π := fun x ↦ metricKernelProjection (N.metric x) (N.row x)
  let x := fun y:X ↦ c+(d:ℝ) • y
  let F := fun (q:(N.row c).ker) (v:X) (r:StrongDual ℝ X) ↦
    (mixedStressCovector N.stress (fderiv ℝ α (x v)) r (Π (x v) q.val):ℂ)
  let cross := fun (q:(N.row c).ker) (v:X) ↦ (χ (x v):ℂ) *
    ((d:ℂ)*(A v*(F q v (β 0)+Complex.I*F q v (β 1))+
      B v*(F q v (β 0)-Complex.I*F q v (β 1)))+
      (d:ℂ)^2*(F q v (a v)+Complex.I*F q v (b₀ v)))
  have billNN : 0≤C*((d:ℝ)/(b:ℝ))*cost := by
    have aNN := amp.budget.2.1
    have cNN := gate.budget.2.1
    have pNN := proj.budget.2.1
    have dNN := div_nonneg d.property.le b.property.le
    have nA := ordinaryTapeComplexPrice_nn k J A
    have nB := ordinaryTapeComplexPrice_nn k J B
    have na := ordinaryTapeRealPrice_nn k (J+1) a
    have nb := ordinaryTapeRealPrice_nn k (J+1) b₀
    dsimp only [C,cost]
    positivity
  have lower : ForcingJet J b univ univ α ampFee := by
    simpa only [max_eq_left (le_refl (1:ℝ)),div_self b.property.ne',one_pow,one_mul] using
      amp.change_width (v:=b) (Nat.le_succ J) Subset.rfl Subset.rfl
  have same (y:X) (q:(N.row c).ker) : actual y q=(α (x y):ℂ)*plain y q-cross q y := by
    have av := (contDiffOn_univ.mp amp.smooth).differentiable (by simp) (x y)
    have cv := (contDiffOn_univ.mp gate.smooth).differentiable (by simp) (x y)
    have h := P.ordinary_double_kernel_first_material_remainder j c y t q d A B a b₀ α χ av cv
    rw [readActual y q,readPlain y q,h]
    dsimp only [x,cross,F,Π,β,pt,field]
    ring
  apply first_material_outgoing_seminorm c d b fit J k l hl α ampFee lower plain actual cross
    (C*((d:ℝ)/(b:ℝ))*cost) billNN same
  intro y q
  exact first_material_cross_rectangle N.stress c d b w fit gateFit short J op inside α χ
    ampFee cutFee projFee V nonneg β right q.val Π amp gate support proj A B a b₀ k l hl y

#print axioms MaterialHaarRoom.first_material_actual_outgoing_price

/-- The original physical first cutoff times either covector has width
power four. Remove the carrier only while reading the prepaid order-zero
envelopes and rotate the two *same* covectors back at the same point. -/
theorem first_material_raw_covector_position
    (c : X) (d : OffsetPos) (β : Fin 2→StrongDual ℝ X) (χ : X→ℝ)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (phase : X→ℂ) {grade : ℕ} {w : OffsetPos} {O : Set X} {V Cχ bill : ℝ}
    (op : IsOpen O) (fits : (d:ℝ)≤(w:ℝ)) (small : (d:ℝ)≤1) (right : ‖β‖≤V)
    (gate : ForcingJet (grade+1) w O O χ Cχ)
    (profiles : RegisteredProfileCosts grade 0 A B a b ((d:ℝ)^3*bill))
    (x : X) (hx : x∈O) (unit : ‖phase x‖≤1) :
    let cov := ordinaryReturnCovectors c d β phase A B a b
    let price := (‖Complex.reCLM‖+‖Complex.imCLM‖)*
      (registeredFineGatedPrice 0 Cχ ‖(1:ℂ)‖ V*(d:ℝ)^4*bill)
    ‖χ x • (cov x).1‖ ≤ price ∧ ‖χ x • (cov x).2‖ ≤ price := by
  intro cov price
  let slow := ordinaryReturnCovectors c d β (fun _ ↦ 1) A B a b
  let C := registeredFineGatedPrice 0 Cχ ‖(1:ℂ)‖ V*(d:ℝ)^4*bill
  obtain ⟨_,pr,pi⟩ := registered_fine_slow_cov c d β χ A B a b
    (J:=0) op (Nat.zero_le _) fits small right gate profiles
  have real : ‖χ x • (slow x).1‖≤C := by
    simpa only [slow,C,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      pr.budget.2.2 0 (by omega) x hx
  have imag : ‖χ x • (slow x).2‖≤C := by
    simpa only [slow,C,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      pi.budget.2.2 0 (by omega) x hx
  have cNN : 0≤C := (norm_nonneg _).trans real
  have re : |(phase x).re|≤‖Complex.reCLM‖ := by
    have raw := (Complex.reCLM.le_opNorm (phase x)).trans
      (mul_le_of_le_one_right (norm_nonneg _) unit)
    simpa only [Complex.reCLM_apply,Real.norm_eq_abs] using raw
  have im : |(phase x).im|≤‖Complex.imCLM‖ := by
    have raw := (Complex.imCLM.le_opNorm (phase x)).trans
      (mul_le_of_le_one_right (norm_nonneg _) unit)
    simpa only [Complex.imCLM_apply,Real.norm_eq_abs] using raw
  have rotate : cov x=((phase x).re • (slow x).1+(-(phase x).im) • (slow x).2,
      (phase x).im • (slow x).1+(phase x).re • (slow x).2) := by
    let y := (d:ℝ)⁻¹ • (x-c)
    exact registered_harmonic_profile_rotation (d:ℝ) (phase x) (A y) (B y) β (a y) (b y)
  have both (r s R S : ℝ) (u v : X) (hr : |r|≤R) (hs : |s|≤S)
      (hu : ‖u‖≤C) (hv : ‖v‖≤C) :
      ‖r • u+s • v‖≤(R+S)*C := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
    exact add_le_add (mul_le_mul hr hu (norm_nonneg _) ((abs_nonneg _).trans hr))
      (mul_le_mul hs hv (norm_nonneg _) ((abs_nonneg _).trans hs))
  constructor
  · have eq : χ x • (cov x).1=(phase x).re • (χ x • (slow x).1)+
        (-(phase x).im) • (χ x • (slow x).2) := by rw [rotate]; module
    rw [eq]
    exact both _ _ _ _ _ _ re (by simpa only [abs_neg] using im) real imag
  · have eq : χ x • (cov x).2=(phase x).im • (χ x • (slow x).1)+
        (phase x).re • (χ x • (slow x).2) := by rw [rotate]; module
    rw [eq]
    simpa only [add_comm ‖Complex.imCLM‖ ‖Complex.reCLM‖] using
      both _ _ _ _ _ _ im re real imag

#print axioms first_material_raw_covector_position
/-- The single-profile view of the ordinary successor price. This is
used both on the exact plain proxy at the first visit and on the actual
later visit, without a fictitious all-visit unweighted tape. -/
theorem exists_ordinary_double_tape_one_step_at_profile
    (tensor:VG ≃ₗ[ℝ] SymmetricSquare X) (met:VG ≃L[ℝ] StrongDual ℝ VG)
    (positive:∀ u:VG,u≠0→0<met u u)
    (need:ℕ) (cG G₀ R₀ R_B V ν Fκ Cχ:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (cutNN:0≤Fκ) (χNN:0≤Cχ) :
    ∃ C:ℝ,0≤C ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N₁:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N₁ yc) (stress:N₁.stress=tensor)
      (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (slot:Fin P.count) (c:X) (hcP:c∈P.window)
      (t:body (P.sheet slot) (P.arity slot)) (fixed:N₁.metric=fun _ ↦ met)
      (σpos:0<σ₁) (σunit:σ₁≤1) (b:OffsetPos) (F₀ E₀:ℝ)
      {O I:Set X} (op:IsOpen O) (hi:IsOpen I) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (visible:O⊆P.window)
      (κ:X→ℝ) (support:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (need+2) b O (closedBall c (b:ℝ)) κ Fκ)
      (d:ℝ) (hd:0<d) (fit:d≤(b:ℝ)) (small:(b:ℝ)≤1)
      (right:‖(P.original slot).angular.right
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency
        (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁ ∘ (chart.symm:X→M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀)) O (closedBall c (b:ℝ)) b b
        (need+2) cG G₀ R₀ R_B F₀ E₀)
      (A B:SchwartzMap X ℂ) (a z:SchwartzMap X (StrongDual ℝ X))
      (χ:X→ℝ) (bχ:OffsetPos) (gateFit:d≤(bχ:ℝ))
      (gate:ForcingJet (need+1) bχ univ univ χ Cχ)
      {I₀:Set X} (op₀:IsOpen I₀) (plateau:∀ v∈I₀,χ v=1)
      (innerGate:tsupport χ⊆I) (wideGate:tsupport χ⊆closedBall c (b:ℝ))
      (src:SchwartzMap X ((N₁.row c).ker→L[ℝ] ℂ)),
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original slot
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    (∀ y (q:(N₁.row c).ker),
      src y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A) (B) (a) (z) (χ)) →
    ∀ (J k l pTail:ℕ) (T:ℝ),
      1≤J → J≤need → k≤J → l≤J → 0≤T →
      (∀ v:X,c+d • v∉I₀→1≤T*(1+‖v‖)^pTail) →
      let wideAB := ordinarySchwartzRectangle n J (A)+ordinarySchwartzRectangle n J (B)
      let wideC := ordinaryTapeRealPrice k (J+1) (a)+ordinaryTapeRealPrice k (J+1) (z)
      let driftC := ordinaryTapeDriftPrice k J (a)+ordinaryTapeDriftPrice k J (z)
      let tailAB := ordinaryTapeComplexPrice (k+pTail) J (A)+ordinaryTapeComplexPrice (k+pTail) J (B)
      let tailC := ordinaryTapeRealPrice (k+pTail) (J+1) (a)+ordinaryTapeRealPrice (k+pTail) (J+1) (z)
      SchwartzMap.seminorm ℝ k l src≤C*((d/b)*(wideAB+wideC+driftC)+T*(tailAB+tailC)) := by
  obtain ⟨C,nn,use⟩ := exists_ordinary_double_tape_one_step_uniform (M:=M) (dim₀:=dim₀)
    tensor met positive need cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 cutNN χNN
  refine ⟨C,nn,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress std slot c hcP t fixed σpos σunit b F₀ E₀ O I
    op hi hc inside visible κ support flat cut d hd fit small right frequency geo
    A B a z χ bχ gateFit gate I₀ op₀ plateau innerGate wideGate src G field pt ξ β read
    J k l pTail T first high hk hl tn tail
  exact use P stress std slot c hcP t fixed σpos σunit b F₀ E₀ op hi hc inside visible κ support flat cut
    d hd fit small right frequency geo 0 (fun _↦A) (fun _↦B) (fun _↦a) (fun _↦z) (fun _↦χ)
    bχ gateFit (fun _↦gate) op₀ (fun _↦plateau) (fun _↦innerGate) (fun _↦wideGate)
    (fun _↦src) (fun _↦read) (0:Fin (0+1)) J k l pTail T first high hk hl tn tail

#print axioms exists_ordinary_double_tape_one_step_at_profile


/-- The additional startup cost on the original wide room, before choosing
the node. The real and imaginary derivative slots are both included. -/
def first_material_return_cost (need:ℕ) (tensor:VG≃ₗ[ℝ]SymmetricSquare X)
    (amplitude mask projector right : ℝ) : ℝ :=
  (2:ℝ)^(3*need)*amplitude*mask*projector*‖contractionKernelCovectorOperator tensor.toLinearMap‖*
    (2*right+(n:ℝ)*‖Complex.ofRealCLM‖)

/-- Price the very first outgoing field of the material tape by reading the
plain residual of the same four profiles. The cutoff commutator is charged
only on the actual thin support. No second angular or kernel solve occurs. -/
theorem MaterialHaarRoom.first_material_return_profile_charge
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
    {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N:NormalMeanChart VG dim₀ F₁ chart σ₁}
    {yc:X} (P:MaterialHaarRoom law body N yc) (j:Fin P.count) (c:X)
    (t:body (P.sheet j) (P.arity j)) (d b w:OffsetPos)
    (fit:(d:ℝ)≤(b:ℝ)) (gateFit:(d:ℝ)≤(w:ℝ)) (small:(d:ℝ)≤1)
    (grade need J k l:ℕ) (jG:J+2≤grade) (gN:grade≤need) (kJ:k≤J) (lJ:l≤J)
    {O Z:Set X} (op:IsOpen O) (inside:Z⊆O)
    (α χ:X→ℝ) (A Cχ H V Cplain T budget:ℝ)
    (vNN:0≤V) (pNN:0≤Cplain) (tNN:0≤T) (bNN:0≤budget)
    (amp:ForcingJet (need+1) b univ univ α A) (gate:ForcingJet J w univ univ χ Cχ)
    (support:tsupport χ⊆Z)
    (proj:ForcingJet J b O Z (fun x ↦ metricKernelProjection (N.metric x) (N.row x)) H)
    (A₀ B₀:SchwartzMap X ℂ) (a₀ b₀:SchwartzMap X (StrongDual ℝ X))
    (paid:∀ j≤grade,RegisteredProfileCosts grade j A₀ B₀ a₀ b₀ budget)
    (plain actual:SchwartzMap X ((N.row c).ker→L[ℝ] ℂ)) :
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let R := 4*(2:ℝ)^need+4*((need+1:ℕ):ℝ)
    ‖field.angular.right pt‖≤V →
    (∀ y q,plain y q = -P.ordinaryDoubleKernelRemainder j c y t q d A₀ B₀ a₀ b₀ χ) →
    (∀ y q,actual y q = -P.ordinaryDoubleKernelRemainder j c y t q d A₀ B₀ a₀ b₀
      (fun x ↦ α x*χ x)) →
    (∀ k'≤k,∀ l'≤J,SchwartzMap.seminorm ℝ k' l' plain≤Cplain*((d:ℝ)/b+T)*R*budget) →
    SchwartzMap.seminorm ℝ k l actual≤
      ((2:ℝ)^(2*need)*A*Cplain+first_material_return_cost need N.stress A Cχ H V)*
        ((d:ℝ)/b+T)*R*budget := by
  intro field pt R right plainRead read plainPaid
  let β := field.angular.right pt
  let Π := fun x ↦ metricKernelProjection (N.metric x) (N.row x)
  let D := (2:ℝ)^(3*need)*A*Cχ*H*‖contractionKernelCovectorOperator N.stress.toLinearMap‖
  let B := 2*V+(n:ℝ)*‖Complex.ofRealCLM‖
  have an := amp.budget.2.1
  have cn := gate.budget.2.1
  have hn := proj.budget.2.1
  have dN : 0≤D := by dsimp only [D]; positivity
  have bn : 0≤B := by dsimp only [B]; positivity
  have jN : J≤need := by omega
  have d0 : 0≤(d:ℝ)/(b:ℝ) := div_nonneg d.property.le b.property.le
  have amp' : ForcingJet (J+1) b univ univ α A :=
    ⟨amp.smooth,amp.smooth.of_le (by simp),an,fun p hp x hx ↦ amp.budget.2.2 p (by omega) x hx⟩
  have raw := P.first_material_actual_outgoing_price j c t d b w fit gateFit small J k l lJ op inside
    α χ A Cχ H V vNN amp' gate support proj A₀ B₀ a₀ b₀ plain actual plainRead read right
  apply raw.trans
  have plainNN := mul_nonneg (mul_nonneg (mul_nonneg pNN (add_nonneg d0 tNN)) (by positivity : 0≤R)) bNN
  have rect : ((Finset.Iic (k,J)).sup (schwartzSeminormFamily ℝ X ((N.row c).ker→L[ℝ]ℂ))) plain≤
      Cplain*((d:ℝ)/b+T)*R*budget := by
    apply Seminorm.finset_sup_apply_le plainNN
    intro q hq
    rcases Finset.mem_Iic.mp hq with ⟨f,g⟩
    exact plainPaid q.1 f q.2 g
  have powBound : (2:ℝ)^J*(2:ℝ)^k≤(2:ℝ)^(2*need) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have first : (2:ℝ)^J*A*((2:ℝ)^k*
      ((Finset.Iic (k,J)).sup (schwartzSeminormFamily ℝ X ((N.row c).ker→L[ℝ]ℂ))) plain)≤
      (2:ℝ)^(2*need)*A*(Cplain*((d:ℝ)/b+T)*R*budget) := by
    calc
      _ = ((2:ℝ)^J*(2:ℝ)^k)*A*
        ((Finset.Iic (k,J)).sup (schwartzSeminormFamily ℝ X ((N.row c).ker→L[ℝ]ℂ))) plain := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right powBound an) rect (apply_nonneg _ _) (by positivity)
  let X₀ := ordinaryTapeComplexPrice k J A₀+ordinaryTapeComplexPrice k J B₀
  let Y₀ := ordinaryTapeRealPrice k (J+1) a₀+ordinaryTapeRealPrice k (J+1) b₀
  have xNN : 0≤X₀ := add_nonneg (ordinaryTapeComplexPrice_nn _ _ _) (ordinaryTapeComplexPrice_nn _ _ _)
  have yNN : 0≤Y₀ := add_nonneg (ordinaryTapeRealPrice_nn _ _ _) (ordinaryTapeRealPrice_nn _ _ _)
  have sum : X₀+Y₀≤R*budget := by
    have paid' := (ordinary_native_profile_return_rectangles (J:=J) (k:=k) (pTail:=0) paid (by omega) kJ).2
    have rowPrice : X₀+Y₀≤(4*(2:ℝ)^grade)*budget := by simpa only [Nat.add_zero,X₀,Y₀] using paid'
    apply rowPrice.trans
    apply mul_le_mul_of_nonneg_right _ bNN
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gN) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  have fee : (2:ℝ)^(3*J)*A*Cχ*H*‖contractionKernelCovectorOperator N.stress.toLinearMap‖≤D := by
    have main : (2:ℝ)^(3*J)≤(2:ℝ)^(3*need) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right main an) cn) hn) (norm_nonneg _)
  have bracket : 2*V*X₀+(n:ℝ)*‖Complex.ofRealCLM‖*Y₀≤B*(R*budget) := by
    dsimp only [B]
    have expand := mul_le_mul_of_nonneg_left sum bn
    apply le_trans _ expand
    nlinarith only [mul_nonneg (by positivity : 0≤(n:ℝ)*‖Complex.ofRealCLM‖) xNN,
      mul_nonneg (by positivity : 0≤2*V) yNN]
  have plainPrice := mul_le_mul (mul_le_mul_of_nonneg_right fee d0) bracket
    (by positivity : 0≤2*V*X₀+(n:ℝ)*‖Complex.ofRealCLM‖*Y₀) (mul_nonneg dN d0)
  have cross : D*((d:ℝ)/b)*(B*(R*budget))≤(D*B)*(((d:ℝ)/b+T)*R*budget) := by
    rw [show D*((d:ℝ)/b)*(B*(R*budget))=(D*B)*(((d:ℝ)/b)*R*budget) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right tNN) (by positivity : 0≤R)) bNN) (mul_nonneg dN bn)
  exact (add_le_add first (plainPrice.trans cross)).trans_eq (by dsimp only [D,B,first_material_return_cost]; ring)

#print axioms MaterialHaarRoom.first_material_return_profile_charge


/-- Pay the true first-material successor and the ordinary later successors
with one constant obtained before amplitude and angular choice. The plain
proxy is the zero-input evaluation of the same first four profiles. -/
theorem exists_paid_first_material_returns
    (tensor:VG≃ₗ[ℝ]SymmetricSquare X) (met:VG≃L[ℝ]StrongDual ℝ VG)
    (positive:∀ q:VG,q≠0→0<met q q) (need pTail:ℕ)
    (cG G₀ R₀ R_B V ν Fκ Cχ αCost:ℝ)
    (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν)
    (κ0:0≤Fκ) (χ0:0≤Cχ) (α0:0≤αCost) :
    ∃ C:ℝ,0≤C ∧
    ∀ {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
      {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Y}
      {chart:OpenPartialHomeomorph M X} {σ₁:ℝ} {N:NormalMeanChart VG dim₀ F₁ chart σ₁}
      {yc:X} (P:MaterialHaarRoom law body N yc) (stress:N.stress=tensor)
      (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (slot:Fin P.count) (c:X) (hcP:c∈P.window) (t:body (P.sheet slot) (P.arity slot))
      (fixed:N.metric=fun _↦met) (σpos:0<σ₁) (σunit:σ₁≤1)
      (d b:OffsetPos) (fit:(d:ℝ)≤(b:ℝ)) (bUnit:(b:ℝ)≤1)
      (F₀ E₀:ℝ) {O I I₀:Set X} (op:IsOpen O) (hi:IsOpen I) (hi₀:IsOpen I₀) (hc:c∈I)
      (inside:closedBall c (b:ℝ)⊆O) (visible:O⊆P.window)
      (κ:X→ℝ) (supp:tsupport κ⊆closedBall c (b:ℝ))
      (flat:∀x∈I,κ x=1) (cut:ForcingJet (need+2) b O (closedBall c (b:ℝ)) κ Fκ)
      (right:‖(P.original slot).angular.right (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤V)
      (frequency:‖(P.original slot).frequency (c,(P.original slot).offset c+P.samplingRadius • t.val)‖≤ν)
      (geo:PhysicalSourceRowGeometry tensor σ₁ (F₁∘(chart.symm:X→M))
        N.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀))
        O (closedBall c (b:ℝ)) b b (need+2) cG G₀ R₀ R_B F₀ E₀)
      (α:X→ℝ) (amp:ForcingJet (need+1) b univ univ α αCost)
      (χ:ℕ→X→ℝ) (gate:∀ p,ForcingJet (need+1) d univ univ (χ p) Cχ)
      (plateau:∀ p,∀ y∈I₀,χ p y=1) (inner:∀ p,tsupport (χ p)⊆I)
      (wide:∀ p,tsupport (χ p)⊆closedBall c (b:ℝ)) (T:ℝ) (tNN:0≤T)
      (tail:∀ y:X,c+(d:ℝ)•y∉I₀→1≤T*(1+‖y‖)^pTail)
      (ℓ:ℕ) (A B:ℕ→SchwartzMap X ℂ) (a z:ℕ→SchwartzMap X (StrongDual ℝ X))
      (src:Fin (ℓ+2)→SchwartzMap X ((N.row c).ker→L[ℝ]ℂ))
      (plain:SchwartzMap X ((N.row c).ker→L[ℝ]ℂ))
      (pRead:∀ y q,plain y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A 0) (B 0) (a 0) (z 0) (χ 0))
      (read:∀ (p:Fin (ℓ+1)) y q,src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A p.val) (B p.val) (a p.val) (z p.val) (firstMaterialHistoryMask α χ p.val)),
    ∀ (p:Fin (ℓ+1)) (grade J k l:ℕ),1≤J→J≤need→k≤J→l≤J→J+2+pTail≤grade→grade≤need→
      ∀ budget:ℝ,0≤budget →
      (∀ s≤grade,RegisteredProfileCosts grade s (A p.val) (B p.val) (a p.val) (z p.val) budget) →
      SchwartzMap.seminorm ℝ k l (src p.succ)≤
        C*(4*(2:ℝ)^need+4*((need+1:ℕ):ℝ))*((d:ℝ)/b+T)*budget := by
  obtain ⟨K,kN,oneStep⟩ := exists_ordinary_double_tape_one_step_at_profile
    (M:=M) (dim₀:=dim₀) tensor met positive need cG G₀ R₀ R_B V ν Fκ Cχ imm g0 r0 v0 ν0 κ0 χ0
  obtain ⟨_,Proj,_,_,pN,_,geometry⟩ := exists_ordinary_offset_wide_room_of_geometry
    (M:=M) (dim₀:=dim₀) tensor met positive need cG G₀ R₀ R_B V ν Fκ imm g0 r0 v0 ν0 κ0
  let Added := (2:ℝ)^(2*need)*αCost*K+first_material_return_cost need tensor αCost Cχ Proj V
  have addNN : 0≤Added := by dsimp only [Added,first_material_return_cost]; positivity
  let C := K+Added
  refine ⟨C,add_nonneg kN addNN,?_⟩
  intro Host law body F₁ chart σ₁ N yc P stress std slot c hcP t fixed σpos σunit d b fit bUnit
    F₀ E₀ O I I₀ op hi hi₀ hc inside visible κ supp flat cut right frequency geo α amp χ gate
    plateau inner wide T tNN tail ℓ A B a z src plain pRead read p grade J k l jone jNeed kJ lJ atGrade gradeNeed budget bNN profiles
  let R := 4*(2:ℝ)^need+4*((need+1:ℕ):ℝ)
  have rNN : 0≤R := by dsimp only [R]; positivity
  have dNN : 0≤(d:ℝ)/b := div_nonneg d.property.le b.property.le
  have localPrice (v:ℕ) (output:SchwartzMap X ((N.row c).ker→L[ℝ]ℂ))
      (read:∀ y q,output y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A v) (B v) (a v) (z v) (χ v))
      (pay:∀ s≤grade,RegisteredProfileCosts grade s (A v) (B v) (a v) (z v) budget)
      (j₀ l₀ : ℕ) (h₁:j₀≤J) (h₂:l₀≤J) :
      SchwartzMap.seminorm ℝ j₀ l₀ output≤K*((d:ℝ)/b+T)*R*budget := by
    have raw := oneStep P stress std slot c hcP t fixed σpos σunit b F₀ E₀ op hi hc inside visible κ
      supp flat cut d d.property fit bUnit right frequency geo (A v) (B v) (a v) (z v) (χ v)
      d le_rfl (gate v) hi₀ (plateau v) (inner v) (wide v) output read J j₀ l₀ pTail T jone jNeed h₁ h₂ tNN tail
    have receipts := ordinary_native_profile_return_rectangles pay atGrade h₁
    have widePaid : (4*(2:ℝ)^grade+4*(J+1))*budget≤R*budget := by
      apply mul_le_mul_of_nonneg_right _ bNN
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gradeNeed) (by norm_num))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ jNeed) (by norm_num))
    have thinPaid : (4*(2:ℝ)^grade)*budget≤R*budget := by
      apply mul_le_mul_of_nonneg_right _ bNN
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gradeNeed) (by norm_num)).trans
        (le_add_of_nonneg_right (by positivity))
    apply raw.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (receipts.1.trans widePaid) dNN)
      (mul_le_mul_of_nonneg_left (receipts.2.trans thinPaid) tNN)) kN).trans_eq (by ring)
  by_cases zero : p.val=0
  · obtain ⟨proj,_,_⟩ := geometry P stress slot c t (0:(N.row c).ker) fixed σpos σunit b F₀ E₀
      op hi hc inside (visible.trans P.inDomain) κ supp flat cut d d.property fit bUnit right frequency geo
    have proj' : ForcingJet J b O (closedBall c (b:ℝ))
        (fun x↦metricKernelProjection (N.metric x) (N.row x)) Proj :=
      ⟨proj.smooth,proj.smooth.of_le (by simp),pN,
        fun i hi x hx ↦ proj.budget.2.2 i (hi.trans jNeed) x hx⟩
    have χ' : ForcingJet J d univ univ (χ 0) Cχ :=
      ⟨(gate 0).smooth,(gate 0).smooth.of_le (by simp),χ0,
        fun i hi x hx ↦ (gate 0).budget.2.2 i (by omega) x hx⟩
    have paid : ∀ s≤grade,RegisteredProfileCosts grade s (A 0) (B 0) (a 0) (z 0) budget := by
      simpa only [zero] using profiles
    have rawRead : ∀ y q,src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A 0) (B 0) (a 0) (z 0) (fun x↦α x*χ 0 x) := by
      intro y q
      simpa only [firstMaterialHistoryMask,zero,if_pos rfl] using read p y q
    have first := P.first_material_return_profile_charge slot c t d b d fit le_rfl
      (fit.trans bUnit) grade need J k l (by omega) gradeNeed kJ lJ op inside α (χ 0) αCost Cχ Proj V
      K T budget v0 kN tNN bNN amp χ' (wide 0) proj' (A 0) (B 0) (a 0) (z 0) paid plain
      (src p.succ) right pRead rawRead (fun j hj l hl ↦ localPrice 0 plain pRead paid j l (hj.trans kJ) hl)
    have up : Added≤C := le_add_of_nonneg_left kN
    apply first.trans
    calc
      _ = Added*((d:ℝ)/b+T)*(R*budget) := by ring
      _ ≤ C*((d:ℝ)/b+T)*(R*budget) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up (add_nonneg dNN tNN)) (mul_nonneg rNN bNN)
      _ = _ := by ring
  · have r : ∀ y q,src p.succ y q = -P.ordinaryDoubleKernelRemainder slot c y t q d
        (A p.val) (B p.val) (a p.val) (z p.val) (χ p.val) := by
      intro y q
      simpa only [firstMaterialHistoryMask,if_neg zero] using read p y q
    have bound := localPrice p.val (src p.succ) r profiles k l kJ lJ
    have up : K≤C := le_add_of_nonneg_right addNN
    apply bound.trans
    calc
      _ = K*((d:ℝ)/b+T)*(R*budget) := by ring
      _ ≤ C*((d:ℝ)/b+T)*(R*budget) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up (add_nonneg dNN tNN)) (mul_nonneg rNN bNN)
      _ = _ := by ring

#print axioms exists_paid_first_material_returns



/-- Fix the source rectangle before buying any room or observer. The
choice here is the native Schwartz right inverse's own rectangle. -/
noncomputable def ordinaryEarlyInverseRequest (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ) : ℕ→ℕ→Finset (ℕ×ℕ) :=
  (exists_material_ordinary_kernel_uniform_series_mode (n:=n) (M:=M) (Vg:=Vg) (qFrame:=dim) true).choose

/-- The derivative/coordinate action's actual rectangle. It is chosen
before any physical node, frequency, row metric or native width. -/
noncomputable def ordinaryEarlyActionRequest (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ) : ℕ→ℕ→Finset (ℕ×ℕ) :=
  (exists_material_ordinary_kernel_action_rectangle (n:=n) (M:=M) (Vg:=Vg) (qFrame:=dim)).choose

/-- The actual wide W1 profile payment with the material amplitude in
the initial residual. The same canonical tape supplies all the emitted
Schwartz fields and every registered visit's profile bill. -/
theorem ReachedGaussianPartition.exists_wide_w1_material_profile_callback
    (stress : VG ≃ₗ[ℝ] SymmetricSquare X) (met : VG ≃L[ℝ] StrongDual ℝ VG)
    (positive : ∀ q:VG,q≠0→0<met q q)
    (inverse:ℕ→ℕ→Finset (ℕ×ℕ)) (abCost:ℕ→ℕ→ℝ) (abNN:∀ k l,0≤abCost k l)
    (sectionFee:ℝ) (sectionNN:0≤sectionFee) (αCost:ℕ→ℝ) (αNN:∀ J,0≤αCost J)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let action := ordinaryEarlyActionRequest (n:=n) (M:=M) VG dim₀
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (ℓ : ℕ) (grade : ℕ→ℕ) (need pTail : ℕ)
      (hgrades : ∀ p≤ℓ+1, grade p≤need)
      (ladder : ∀ p<ℓ+1, ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p)
      (moments : blockExponent stage/640 ≤ (pTail:ℝ)*par.β)
      (cG G₀ R₀ R_B V ν marks lossCap : ℝ)
      (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (v0:0≤V) (ν0:0≤ν) (mk0:0≤marks) (ls0:0≤lossCap),
    ∃ (initial : ℝ) (fee solution : Fin (ℓ+1)→ℝ) (enter : OffsetPos),
      0≤initial ∧ (∀ p,0≤solution p ∧ solution p≤fee p) ∧
      ∀ {idx : Type*} [Fintype idx] {Host:idx→Type*}
        {law : ∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
        {body : ∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
        (site : MixedPhysicalSite Key idx n M) (owner:M→idx)
        (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
        (partition:ReachedGaussianPartition R)
        (h1 : site.amplitude≤1) (henter : site.amplitude≤(enter:ℝ))
        (σpos : 0<site.σ) (σunit : site.σ≤1)
        (d u : OffsetPos) (uUnit : (u:ℝ)≤1)
        (clock : (d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
        (width : (u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
        (roomWidth:∀ x:M,(R x).radius=32*(u:ℝ))
        (bumps:partition.PhysicalBumps R u) (siteSmall:(site.scale:ℝ)≤1)
        (i : ↥partition.labels) (order : ℕ) (step : OffsetPos)
        (slot : Fin (Fintype.card (partition.chargedGridIndex R i step)))
        (atoms : OriginalAngularAtoms (partition.gaussian R order i).law₀)
        (l : Fin atoms.count),
      let P := (R i.val).packet
      let N := (R i.val).normal
      let yc := (R i.val).center
      let key := (Fintype.equivFin (partition.chargedGridIndex R i step)).symm slot
      let j := key.1
      let c := physicalLatticeSite (step:ℝ) key.2.val
      let t := P.key j (atoms.point l)
      let α := materialChartPart (site.chart (owner i.val)) (partition.amplitude R i)
      let hc : c∈P.window := (R i.val).subset ((partition.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)).1
      let field := P.original j
      let pt := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency pt
      let h := site.amplitude
      let ε := h^par.η
      let b := registeredPrimaryWidth d
      let O := Metric.ball yc (8*(u:ℝ))
      let χ := historyFineMask ℓ c d (h^par.β)
      let weighted := firstMaterialHistoryMask α χ
      let H₀ := field.angular.hessian pt
      let Q := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      let K := (N.row c).ker
      let physics := field.angular.physical pt (field.inside c hc t)
      let tests := fun r:Fin 2 ↦ (⟨field.angular.left pt r,(physics.2.1 r).1⟩ : K)
      let pair := nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
        ξ (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight H₀) pair.1
      let loss := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*
        (1+(2*(|spectralMinus (gramCross U) (gramDet U)|*ε))⁻¹)
      P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
      c∈Metric.closedBall yc (6*(u:ℝ)) →
      (∀ r,‖tests r‖≤marks) → loss≤lossCap*(1+ε⁻¹) →
      ‖field.angular.right pt‖≤V → ‖ξ‖≤ν →
      P.PolynomialGaussianBounds P.samplingRadius floor cap →
      (let T := mixedStressRangeSection N.stress (N.row c) ξ
       ‖T‖ ≤ sectionFee ∧ MaterialOrdinaryKernelSeriesVisitAt inverse abCost P j c hc t ε (some T)) →
      materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1) →
      ∀ (F₀ E₀ : ℝ),
      PhysicalSourceRowGeometry stress site.σ (site.reference∘((site.chart (owner i.val)).symm:X→M))
        N.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (E dim₀))
        O (Metric.closedBall c (u:ℝ)) u u (need+2) cG G₀ R₀ R_B F₀ E₀ →
      ∃ (src : Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ))
        (A B : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X)),
        src 0=0 ∧ B 0=0 ∧
        (∀ y, A 0 y=registeredPrimaryScale b *
          (physicalSchwartzChirp 2 0 chirp y*(Real.exp (-Q y y):ℂ))) ∧
        (∀ p:Fin (ℓ+1),
          tsupport (src p.succ : X→K→L[ℝ]ℂ) ⊆
            (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (weighted p.val)) ∧
        (∀ p<ℓ,∀ x∈tsupport (weighted p),weighted (p+1) x=1) ∧
        (b:ℝ)≤(u:ℝ) ∧ (b:ℝ)≤1 ∧
        (b:ℝ)/(h^par.β)≤(u:ℝ)/8 ∧ (b:ℝ)/(u:ℝ)≤8*h^(blockExponent stage/640) ∧
        (∀ p,tsupport (χ p)⊆Metric.closedBall c (u:ℝ)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          src p.succ y q = -P.ordinaryDoubleKernelRemainder j c y t q b
            (A p.val) (B p.val) (a p.val) (z p.val) (weighted p.val)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          let x := c+(b:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
            (fun _ : Unit ↦ fun v ↦ ξ (v-c)) (fun _ : Unit ↦ (b:ℝ)^2)
          let columns := ordinaryReturnCovectors c b (field.angular.right pt) phase
            (A p.val) (B p.val) (a p.val) (z p.val)
          let G := site.reference∘((site.chart (owner i.val)).symm:X→M)
          (homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).1) x κ : ℂ)+
            Complex.I*(homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).2) x κ : ℂ) =
              phase x*((weighted p.val x : ℂ)*src p.castSucc y q-src p.succ y q)) ∧
        let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
        (∀ i : Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
          SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*vals i.val) ∧
        ∀ p:Fin (ℓ+1),∀ j≤grade p.val,
          RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (z p.val)
            (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val)) := by
  classical
  intro action
  obtain ⟨actionCost,actionNN,actionAt⟩ :=
    (exists_material_ordinary_kernel_action_rectangle (n:=n) (M:=M) (Vg:=VG) (qFrame:=dim₀)).choose_spec
  obtain ⟨vac,vaNN,vacAt⟩ := exists_material_ordinary_vacuum_seminorm_price (n:=n) floor cap lower upper
  intro stage par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks lossCap imm g0 r0 v0 ν0 mk0 ls0
  let R := Finset.Iic (grade 0, grade 0+1)
  let Env := R ∪ R.biUnion (fun p:ℕ×ℕ ↦ action p.1 p.2)
  let initial : ℝ := ∑ p∈Env, vac p.1 p.2
  have init : 0≤initial := Finset.sum_nonneg (fun p _ ↦ vaNN p.1 p.2)
  let sectionCap := (sectionFee/2)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  have secNN : 0≤sectionCap := mul_nonneg (div_nonneg sectionNN (by norm_num))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨Cχ,Cκ,cχ,cκ,cutoffs⟩ := history_fine_native_tape_gates n ℓ need
  have cnκ : 0≤Cκ := zero_le_one.trans cκ
  obtain ⟨C,cn,oneStep⟩ := exists_paid_first_material_returns (M:=M) (dim₀:=dim₀) stress met
    positive need pTail cG G₀ R₀ R_B V ν Cκ Cχ (αCost (need+1)) imm g0 r0 v0 ν0 cnκ (zero_le_one.trans cχ) (αNN (need+1))
  obtain ⟨_,_,D,_,_,Dnn,projAt⟩ := exists_ordinary_offset_wide_room_of_geometry (M:=M) (dim₀:=dim₀)
    stress met positive need cG G₀ R₀ R_B V ν Cκ imm g0 r0 v0 ν0 cnκ
  let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let colCap := (2*‖Complex.ofRealCLM‖*‖contractionKernelCovectorOperator stress.toLinearMap‖*V)*
    ((∑ i,‖(basis.coord i).toContinuousLinearMap‖)+2*ν*D*(∑ i,‖basis i‖))
  have colNN : 0≤colCap := by
    dsimp only [colCap]
    exact mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  obtain ⟨fee,solution,paid,profiles⟩ := MaterialHaarRoom.exists_native_registered_profiles_from_returns
    (M:=M) (VG:=VG) (dim₀:=dim₀) inverse action abCost actionCost abNN actionNN marks lossCap colCap
    sectionCap mk0 ls0 colNN secNN (ℓ+1) (Nat.zero_lt_succ _) grade
  obtain ⟨capχ,roomFit⟩ := native_history_wide_clearance par
  obtain ⟨capR,rawGate⟩ := native_ordinary_profile_return_gate (stage:=stage) C ((4:ℝ)^pTail) need cn
    (by positivity)
  let enter : OffsetPos := ⟨min (capχ:ℝ) capR,lt_min capχ.property capR.property⟩
  refine ⟨initial,fee,solution,enter,init,paid,?_⟩
  intro idx fi Host law body radius site owner R partition h1 he σpos σunit d u uUnit clock width roomWidth
    bumps siteSmall i order step slot atoms l P N yc key j c t α hc field pt ξ h ε b O χ weighted H₀ Q chirp K
    physics tests pair U loss std hc6 testPaid lossPaid right freq gauss tape ampCost F₀ E₀ geo
  have stressAt : N.stress=stress := (R i.val).tensor_eq
  have fixed : N.metric=fun _↦met := (R i.val).metric_eq
  have visible : O⊆P.window := by
    intro y hy
    apply (R i.val).subset
    apply Metric.mem_ball.mpr
    rw [roomWidth]
    exact (Metric.mem_ball.mp hy).trans (by linarith only [u.property])
  obtain ⟨uPos,_,originalAmp⟩ := partition.owner_amplitude_forcing_jet R (u:ℝ) bumps siteSmall (need+1) i
  have sameWidth : (⟨(u:ℝ),uPos⟩ : OffsetPos)=u := Subtype.ext rfl
  rw [sameWidth] at originalAmp
  have amp : ForcingJet (need+1) u univ univ α (αCost (need+1)) :=
    ⟨originalAmp.smooth,originalAmp.smooth.of_le (by simp),originalAmp.budget.2.1.trans ampCost,
      fun k hk y hy ↦ (originalAmp.budget.2.2 k hk y hy).trans ampCost⟩
  let mark := P.sheetPolynomial j 1 pt 0
  have damp : mark.damping=Q := by simp [mark,MaterialHaarRoom.sheetPolynomial,Q,H₀,field,pt]
  have chirpEq : mark.chirp=chirp := by simp [mark,MaterialHaarRoom.sheetPolynomial,chirp,H₀,field,pt]
  have shape := gauss c hc j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have floorQ : ∀ y:X,floor*‖y‖^2≤Q y y := by rw [←damp]; exact shape.1
  have topQ : ‖Q‖≤cap := by
    rw [←damp]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans shape.2
  have topChirp : ‖chirp‖≤cap := by
    rw [←chirpEq]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans shape.2
  have symm : H₀.transpose=H₀ := physics.2.2.1
  have defn : (phaseImaginaryWeight H₀).PosDef := physics.2.2.2.2.1
  have hp : 0<h := site.positive
  have bp : 0<h^par.β := Real.rpow_pos_of_pos hp _
  have β1 : h^par.β≤1 := Real.rpow_le_one hp.le h1 par.beta_pos.le
  have ep : 0<ε := Real.rpow_pos_of_pos hp _
  have hχ : h≤(capχ:ℝ) := he.trans (min_le_left _ _)
  have hR : h≤(capR:ℝ) := he.trans (min_le_right _ _)
  have b2 : (b:ℝ)≤2*(d:ℝ) := by
    change (registeredPrimaryWidth d:ℝ)≤2*(d:ℝ)
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have sqrtClock : Real.sqrt (h^blockExponent stage)=h^(blockExponent stage/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1
    ring
  have pointBound : (b:ℝ)≤2*h^(blockExponent stage/2) :=
    b2.trans (mul_le_mul_of_nonneg_left (clock.trans_eq sqrtClock) (by norm_num))
  have narrow := roomFit h b u hp hχ pointBound width
  have bu : (b:ℝ)≤(u:ℝ) :=
    ((le_div_iff₀ bp).mpr (mul_le_of_le_one_right b.property.le β1)).trans
      (narrow.trans (by linarith only [u.property]))
  have gainWidth : (b:ℝ)/(u:ℝ)≤8*h^(blockExponent stage/640) := by
    apply (div_le_iff₀ u.property).2
    rw [width]
    have hpow : h^(blockExponent stage/640)*h^(blockExponent stage/2-blockExponent stage/640)=
        h^(blockExponent stage/2) := by
      rw [←Real.rpow_add hp]; congr 1 <;> ring
    have r : (8*h^(blockExponent stage/640))*(33*h^(blockExponent stage/2-blockExponent stage/640)/128)=
        (33/16:ℝ)*h^(blockExponent stage/2) := by
      rw [←hpow]; ring
    rw [r]
    exact pointBound.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp.le _))
  have inside : Metric.closedBall c (u:ℝ)⊆O := by
    intro x hx
    have x1 := Metric.mem_closedBall.mp hx
    have c1 := Metric.mem_closedBall.mp hc6
    exact Metric.mem_ball.mpr ((dist_triangle x c yc).trans_lt (by linarith only [x1,c1,u.property]))
  have op : IsOpen O := Metric.isOpen_ball
  let I := Metric.ball c ((u:ℝ)/4)
  let I₀ := Metric.ball c ((b:ℝ)*((1/4:ℝ)*(h^par.β)⁻¹))
  obtain ⟨κ,hi,hi₀,cI,supp,wide1,cut,χjets,χin,χwide,flat⟩ :=
    cutoffs c d u hp h1 par.beta_pos.le narrow
  have cutLocal : ForcingJet (need+2) u O (Metric.closedBall c (u:ℝ)) κ Cκ :=
    ⟨cut.smooth.mono subset_univ,(cut.smooth.of_le (by simp)).mono subset_univ,cnκ,
      fun k hk x hx ↦ cut.budget.2.2 k hk x trivial⟩
  have good : c∈Metric.closedBall c (u:ℝ) := Metric.mem_closedBall_self u.property.le
  obtain ⟨_,jetD,_⟩ := projAt P stressAt j c t (0:K) fixed σpos σunit u F₀ E₀ op hi cI inside
    (visible.trans P.inDomain) κ supp wide1 cutLocal b b.property bu uUnit right freq geo
  have dp : ‖fderiv ℝ (fun x ↦ metricKernelProjection (N.metric x) (N.row x)) c‖≤D := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      using jetD.budget.2.2 0 (Nat.zero_le _) c good
  have colPaid : P.ordinary_action_column_cost j c t≤colCap := by
    simpa only [stressAt,colCap,basis] using P.ordinary_action_columns_from_projection
      j c hc t std V ν D right freq dp
  obtain ⟨secBound,realTape⟩ := tape
  obtain ⟨packed,_,_,reg,_,nested,_,_,_,_⟩ := (history_fine_masks n ℓ need).choose_spec.2
    (fun _ ↦ need) (fun _ ↦ le_rfl) c d (h^par.β) bp β1
  have held (p:ℕ) : tsupport (χ p)⊆O := (χwide p).trans inside
  obtain ⟨_,regW,compW,heldW,nestedW⟩ := first_material_history_mask_receipts α χ
    (contDiffOn_univ.mp amp.smooth) reg packed held ℓ nested
  obtain ⟨src,A,B,a,z,srcZero,zero,start,srcSupport,ab,evolves,readback,recipe,solved⟩ :=
    realTape ℓ b (registeredPrimaryScale b) O op (visible.trans P.inDomain) geo.smooth geo.immersion
      weighted regW compW heldW
  obtain ⟨plain,_,plainRead⟩ := P.ordinary_zero_input_residual_read std j c hc t b (A 0) (B 0) (a 0) (z 0)
    (χ 0) (reg 0) (packed 0) O op (visible.trans P.inDomain) (held 0) geo.smooth geo.immersion (by
      intro y q
      have eq : (0:Fin (ℓ+1)).castSucc=(0:Fin (ℓ+2)) := Fin.ext rfl
      simpa only [Fin.val_zero,eq,srcZero,SchwartzMap.zero_apply,ContinuousLinearMap.zero_apply] using
        solved (0:Fin (ℓ+1)) y q)
  let T := (4:ℝ)^pTail*h^((pTail:ℝ)*par.β)
  have tn : 0≤T := by dsimp only [T]; positivity
  obtain ⟨_,_,tail⟩ := history_fine_native_tail ℓ pTail c d hp h1 par.beta_pos.le
  have tSmall : T≤(4:ℝ)^pTail*h^(blockExponent stage/640) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp h1 moments) (by positivity)
  have entry := rawGate h b u T hp hR gainWidth tSmall
  have measuring (p:Fin (ℓ+1)) (nz:p.val≠0) (k l:ℕ) :=
    ab p nz k l
  have ac (p:Fin (ℓ+1)) (k l:ℕ) :
      SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A p.val) (B p.val))≤
        actionCost k l*colCap*((action k l).sup (schwartzSeminormFamily ℂ X ℂ) (A p.val)+
          (action k l).sup (schwartzSeminormFamily ℂ X ℂ) (B p.val)) :=
    (actionAt P j c t (A p.val) (B p.val) k l).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left colPaid (actionNN k l)) (by positivity))
  have realPiece (p:Fin (ℓ+1)) (k l:ℕ) (E₀:ℝ)
      (pay:SchwartzMap.seminorm ℝ k l (P.ordinaryKernelAction j c t 2 (A p.val) (B p.val))≤E₀) :
      SchwartzMap.seminorm ℝ k l (a p.val)+SchwartzMap.seminorm ℝ k l (z p.val)≤
        sectionCap*(SchwartzMap.seminorm ℝ k l (src p.castSucc)+E₀) := by
    let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    have opNorm (g:ℂ→L[ℝ] ℝ) :
        ‖(ContinuousLinearMap.compL ℝ K ℂ ℝ) g‖≤‖g‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
        (fun f ↦ ContinuousLinearMap.opNorm_comp_le g f)
    have nn : 0≤SchwartzMap.seminorm ℝ k l (src p.castSucc)+E₀ :=
      add_nonneg (apply_nonneg _ _) ((apply_nonneg _ _).trans pay)
    have value := P.ordinary_kernel_recipe_input_action_price j c t _ (src p.castSucc)
      (A p.val) (B p.val) (a p.val) (z p.val) secBound (recipe p) k l pay
    exact value.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (opNorm Complex.imCLM) (opNorm Complex.reCLM)) (by positivity)) nn)
  have allPaid := profiles P j c t tests testPaid h par.η (7*(blockExponent stage/5120)) initial
    b loss hp h1 par.eta_pos.le b.property init lossPaid src srcZero
    A B a z (by
      intro k l within
      have v := vacAt H₀ symm defn floorQ topQ topChirp (registeredPrimaryScale b) (A 0) start k l
      have c₀ : vac k l≤initial :=
        Finset.single_le_sum (fun p _ ↦ vaNN p.1 p.2) within
      rw [zero,map_zero,add_zero] at ⊢
      apply v.trans
      have norm : ‖registeredPrimaryScale b‖=(b:ℝ)^3/4 := native_ordinary_tape_physical_scale b
      rw [norm]
      exact (mul_le_mul_of_nonneg_left c₀ (by positivity)).trans (by
        rw [div_mul_eq_mul_div]; exact div_le_self (by positivity) (by norm_num)))
    (by
      intro p nz k l
      simpa only [loss,mul_assoc] using measuring p nz k l)
    ac realPiece (by
      intro p k l hit budget bNN paid
      let J := ordinaryNativeProfileSourceOrder inverse action (grade (p.val+1))
      have step := ladder p.val p.isLt
      have high : J≤need := (show J≤grade p.val by omega).trans (hgrades _ p.isLt.le)
      obtain ⟨hk,hl⟩ := ordinary_native_source_order_of_mem inverse action hit
      have bill := oneStep P stressAt std j c hc t fixed σpos σunit b u bu uUnit F₀ E₀ op hi hi₀ cI
        inside visible κ supp wide1 cutLocal right freq geo α amp χ χjets flat χin χwide T tn tail
        ℓ A B a z src plain plainRead readback p (grade p.val) J k l
        (le_max_left _ _) high hk hl step (hgrades _ p.isLt.le) budget bNN paid
      refine bill.trans ?_
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_div_assoc] using entry) bNN)
  exact ⟨src,A,B,a,z,srcZero,zero,start,srcSupport,nestedW,bu,bu.trans uUnit,narrow,gainWidth,χwide,readback,evolves,allPaid⟩

#print axioms ReachedGaussianPartition.exists_wide_w1_material_profile_callback


/-- A far charged station is truly inactive, even though the common lattice
enumerates its address. The two original material positions and the first
weighted return mask vanish without deleting or resampling that address. -/
theorem ReachedGaussianPartition.far_charged_material_return_zero_from
    {idx:Type*} [Fintype idx] {Host:idx→Type*}
    {site:MixedPhysicalSite Key idx n M} {owner:M→idx}
    {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀) (i:↥E₀.labels) (order p ℓ:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (coarse:blockExponent stage≤x)
    (h1:site.amplitude≤1) (u:OffsetPos) (bumps:E₀.PhysicalBumps R u) (scaleSmall:(site.scale:ℝ)≤1)
    (j:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (admitted:E₀.admitsBand R order par x site.amplitude i j)
    (c:X) (live:c∈(E₀.equation R i).domain) (jac:ℝ)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let h:=site.amplitude
    let d:OffsetPos:=⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let b:=registeredPrimaryWidth d
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let χ:=historyFineMask ℓ c d (h^par.β)
    let U:=atoms.positions (E₀.chargedBandPrimaryAtExponent R first order p C par coarse i j d jac c)
    (b:ℝ)/(h^par.β)≤(u:ℝ)/8 →
    c∉Metric.closedBall (R i.val).center (6*(u:ℝ)) →
    (U.realPosition l=(0:M→Y)) ∧ (U.imagPosition l=(0:M→Y)) ∧
      firstMaterialHistoryMask α χ 0=(0:X→ℝ) := by
  classical
  intro h d b α χ U fit far
  let e:=site.chart (owner i.val)
  let yc:=(R i.val).center
  let ρ:=h^par.β
  have ρpos:0<ρ:=Real.rpow_pos_of_pos site.positive _
  obtain ⟨_,supportα,_⟩ := E₀.owner_amplitude_forcing_jet R (u:ℝ) bumps scaleSmall 0 i
  have source : tsupport (E₀.amplitude R i)⊆e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have farDist (z:X) (ht:z∈tsupport α) (hx:dist z c≤(u:ℝ)) : False := by
    apply far
    have a := Metric.mem_closedBall.mp (supportα ht)
    have b := dist_triangle c z yc
    rw [dist_comm c z] at b
    exact Metric.mem_closedBall.mpr (b.trans (by linarith only [hx,a,u.property]))
  let K:=E₀.chargedGridBody R order par (x:=x) site.positive i j c
  have placed := E₀.charged_grid_position_body_at_exponent R first order p C par coarse site.positive i j admitted c live jac atoms l
  have pre : tsupport (fun y:X↦physicalGroundCutoff n (ρ • y)) ⊆ {y|‖ρ • y‖≤2} := by
    apply closure_minimal _ (isClosed_le ((continuous_const_smul ρ).norm) continuous_const)
    intro y hy
    let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    have hit : ρ • y ∈ Function.support (bump : X→ℝ) := hy
    rw [bump.support_eq,Metric.mem_ball,dist_zero_right] at hit
    exact hit.le
  have nearK (z:X) (hz:z∈K) : dist z c≤(u:ℝ) := by
    have hK : z∈primaryCutoffBody (fun y:X↦physicalGroundCutoff n (ρ • y)) c d := by
      have hold : z∈primaryCutoffBody (fun y:X↦(R i.val).ground.cut (ρ • y)) c d := hz.1
      rwa [cut] at hold
    rw [primaryCutoffBody_offset] at hK
    have s : ρ*(d:ℝ)⁻¹*dist z c≤2 := by
      simpa only [GaussianPrimary.offset,norm_smul,Real.norm_eq_abs,abs_of_pos ρpos,
        abs_of_pos (inv_pos.mpr d.property),dist_eq_norm,mul_assoc] using pre hK
    have dB : (d:ℝ)≤(b:ℝ) := by
      apply (sq_le_sq₀ d.property.le b.property.le).mp
      rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
      linarith only [sq_nonneg (d:ℝ)]
    calc
      dist z c = ((d:ℝ)/ρ)*(ρ*(d:ℝ)⁻¹*dist z c) := by
        field_simp [ρpos.ne',d.property.ne'] <;> ring
      _ ≤ 2*((d:ℝ)/ρ) := by
        simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left s (div_nonneg d.property.le ρpos.le)
      _ ≤ 2*((b:ℝ)/ρ) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dB ρpos.le) (by norm_num)
      _ ≤ 2*((u:ℝ)/8) := mul_le_mul_of_nonneg_left fit (by norm_num)
      _ ≤ (u:ℝ) := by linarith only [u.property]
  have empty (z:X) (hz:z∈K) : False := by
    have hTarget : z∈e.target := placed.2.1 hz
    have ha : z∈tsupport α := by
      change z∈tsupport (materialChartPart e (E₀.amplitude R i))
      rw [materialChartPart_tsupport e _ source]
      exact ⟨e.symm z,hz.2,e.right_inv hTarget⟩
    exact farDist z ha (nearK z hz)
  have posZero (f:M→Y) (bound:tsupport f⊆e.symm '' K) : f=0 := by
    funext y
    by_contra active
    have hit : y∈tsupport f := subset_tsupport _ (show y∈Function.support f from active)
    obtain ⟨z,hz,_⟩ := bound hit
    exact empty z hz
  refine ⟨posZero _ placed.2.2.1,posZero _ placed.2.2.2.1,?_⟩
  obtain ⟨_,_,masks⟩ := history_fine_masks n ℓ 0
  have ρunit : ρ≤1 := Real.rpow_le_one site.positive.le h1 par.beta_pos.le
  have suppχ:= (masks (fun _↦0) (fun _↦le_rfl) c d ρ ρpos ρunit).2.1
  funext z
  by_cases ha : α z=0
  · simp [firstMaterialHistoryMask,ha]
  · have ha' : z∈tsupport α := subset_tsupport _ ha
    have hz : χ 0 z=0 := by
      by_contra live
      have hit : z∈tsupport (χ 0) := subset_tsupport _ live
      have hn := Metric.mem_ball.mp (suppχ 0 hit)
      exact farDist z ha' (hn.le.trans (by linarith only [fit,u.property]))
    simp [firstMaterialHistoryMask,hz]

#print axioms ReachedGaussianPartition.far_charged_material_return_zero

theorem ReachedGaussianPartition.far_charged_material_return_zero
    {idx:Type*} [Fintype idx] {Host:idx→Type*}
    {site:MixedPhysicalSite Key idx n M} {owner:M→idx}
    {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) (i:↥E₀.labels) (order p ℓ:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (h1:site.amplitude≤1) (u:OffsetPos) (bumps:E₀.PhysicalBumps R u) (scaleSmall:(site.scale:ℝ)≤1)
    (j:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (admitted:E₀.admitsBand R order par x site.amplitude i j)
    (c:X) (live:c∈(E₀.equation R i).domain) (jac:ℝ)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let h:=site.amplitude
    let d:OffsetPos:=⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let b:=registeredPrimaryWidth d
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let χ:=historyFineMask ℓ c d (h^par.β)
    let U:=atoms.positions (E₀.chargedBandPrimary R order p C par band i j d jac c)
    (b:ℝ)/(h^par.β)≤(u:ℝ)/8 →
    c∉Metric.closedBall (R i.val).center (6*(u:ℝ)) →
    (U.realPosition l=(0:M→Y)) ∧ (U.imagPosition l=(0:M→Y)) ∧
      firstMaterialHistoryMask α χ 0=(0:X→ℝ) := by
  classical
  intro h d b α χ U fit far
  let e:=site.chart (owner i.val)
  let yc:=(R i.val).center
  let ρ:=h^par.β
  have ρpos:0<ρ:=Real.rpow_pos_of_pos site.positive _
  obtain ⟨_,supportα,_⟩ := E₀.owner_amplitude_forcing_jet R (u:ℝ) bumps scaleSmall 0 i
  have source : tsupport (E₀.amplitude R i)⊆e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have farDist (z:X) (ht:z∈tsupport α) (hx:dist z c≤(u:ℝ)) : False := by
    apply far
    have a := Metric.mem_closedBall.mp (supportα ht)
    have b := dist_triangle c z yc
    rw [dist_comm c z] at b
    exact Metric.mem_closedBall.mpr (b.trans (by linarith only [hx,a,u.property]))
  let K:=E₀.chargedGridBody R order par (x:=x) site.positive i j c
  have placed := E₀.charged_grid_position_body R order p C par band site.positive i j admitted c live jac atoms l
  have pre : tsupport (fun y:X↦physicalGroundCutoff n (ρ • y)) ⊆ {y|‖ρ • y‖≤2} := by
    apply closure_minimal _ (isClosed_le ((continuous_const_smul ρ).norm) continuous_const)
    intro y hy
    let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    have hit : ρ • y ∈ Function.support (bump : X→ℝ) := hy
    rw [bump.support_eq,Metric.mem_ball,dist_zero_right] at hit
    exact hit.le
  have nearK (z:X) (hz:z∈K) : dist z c≤(u:ℝ) := by
    have hK : z∈primaryCutoffBody (fun y:X↦physicalGroundCutoff n (ρ • y)) c d := by
      have hold : z∈primaryCutoffBody (fun y:X↦(R i.val).ground.cut (ρ • y)) c d := hz.1
      rwa [cut] at hold
    rw [primaryCutoffBody_offset] at hK
    have s : ρ*(d:ℝ)⁻¹*dist z c≤2 := by
      simpa only [GaussianPrimary.offset,norm_smul,Real.norm_eq_abs,abs_of_pos ρpos,
        abs_of_pos (inv_pos.mpr d.property),dist_eq_norm,mul_assoc] using pre hK
    have dB : (d:ℝ)≤(b:ℝ) := by
      apply (sq_le_sq₀ d.property.le b.property.le).mp
      rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
      linarith only [sq_nonneg (d:ℝ)]
    calc
      dist z c = ((d:ℝ)/ρ)*(ρ*(d:ℝ)⁻¹*dist z c) := by
        field_simp [ρpos.ne',d.property.ne'] <;> ring
      _ ≤ 2*((d:ℝ)/ρ) := by
        simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left s (div_nonneg d.property.le ρpos.le)
      _ ≤ 2*((b:ℝ)/ρ) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dB ρpos.le) (by norm_num)
      _ ≤ 2*((u:ℝ)/8) := mul_le_mul_of_nonneg_left fit (by norm_num)
      _ ≤ (u:ℝ) := by linarith only [u.property]
  have empty (z:X) (hz:z∈K) : False := by
    have hTarget : z∈e.target := placed.2.1 hz
    have ha : z∈tsupport α := by
      change z∈tsupport (materialChartPart e (E₀.amplitude R i))
      rw [materialChartPart_tsupport e _ source]
      exact ⟨e.symm z,hz.2,e.right_inv hTarget⟩
    exact farDist z ha (nearK z hz)
  have posZero (f:M→Y) (bound:tsupport f⊆e.symm '' K) : f=0 := by
    funext y
    by_contra active
    have hit : y∈tsupport f := subset_tsupport _ (show y∈Function.support f from active)
    obtain ⟨z,hz,_⟩ := bound hit
    exact empty z hz
  refine ⟨posZero _ placed.2.2.1,posZero _ placed.2.2.2.1,?_⟩
  obtain ⟨_,_,masks⟩ := history_fine_masks n ℓ 0
  have ρunit : ρ≤1 := Real.rpow_le_one site.positive.le h1 par.beta_pos.le
  have suppχ:= (masks (fun _↦0) (fun _↦le_rfl) c d ρ ρpos ρunit).2.1
  funext z
  by_cases ha : α z=0
  · simp [firstMaterialHistoryMask,ha]
  · have ha' : z∈tsupport α := subset_tsupport _ ha
    have hz : χ 0 z=0 := by
      by_contra live
      have hit : z∈tsupport (χ 0) := subset_tsupport _ live
      have hn := Metric.mem_ball.mp (suppχ 0 hit)
      exact farDist z ha' (hn.le.trans (by linarith only [fit,u.property]))
    simp [firstMaterialHistoryMask,hz]

#print axioms ReachedGaussianPartition.far_charged_material_return_zero


/-- The same native startup column pays the old first-visit comparison.
Only its actual paid profile is used: the positive remainder visits are
not charged against this first-position bill. -/
theorem native_material_plain_startup_gain {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) (angle:par.η<blockExponent stage/400000)
    {ℓ:ℕ} (solution:Fin (ℓ+1)→ℝ) (initial:ℝ)
    (s0:0≤solution 0) (i0:0≤initial) :
    ∃ enter:OffsetPos,∀ h:ℝ,0<h→h≤(enter:ℝ)→
    ∀ d:OffsetPos,(d:ℝ)≤Real.sqrt (h^blockExponent stage)→
    let b:=registeredPrimaryWidth d
    let bill:=solution 0*h^(-par.η)*((b:ℝ)^3*initial)
    (b:ℝ)*bill≤(b:ℝ)^3*h^(blockExponent stage/1024) := by
  let E:=blockExponent stage
  let slack:=E/2-par.η-E/1024
  have ep:0<E:=blockExponent_pos stage
  have ss:0<slack:=by dsimp only [slack]; linarith only [ep,angle]
  let K:=max 1 (2*solution 0*initial)
  have kk:0<K:=zero_lt_one.trans_le (le_max_left _ _)
  let enter:OffsetPos:=⟨(K⁻¹)^slack⁻¹,Real.rpow_pos_of_pos (inv_pos.mpr kk) _⟩
  refine ⟨enter,?_⟩
  intro h hp small d width b bill
  have entry : (enter:ℝ)^slack=K⁻¹ := by
    change ((K⁻¹)^slack⁻¹)^slack=K⁻¹
    rw [←Real.rpow_mul (inv_nonneg.mpr kk.le),inv_mul_cancel₀ ss.ne',Real.rpow_one]
  have paid : (2*solution 0*initial)*h^slack≤1 := by
    calc
      _ ≤ K*h^slack := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ K*(enter:ℝ)^slack :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le small ss.le) kk.le
      _ = 1 := by rw [entry,mul_inv_cancel₀ kk.ne']
  have sqrtE : Real.sqrt (h^E)=h^(E/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1
    ring
  have b2: (b:ℝ)≤2*(d:ℝ) := by
    change (registeredPrimaryWidth d:ℝ)≤2*(d:ℝ)
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have size: (b:ℝ)≤2*h^(E/2) :=
    b2.trans (mul_le_mul_of_nonneg_left (width.trans_eq sqrtE) (by norm_num))
  have exponent : h^(E/2)*h^(-par.η)=h^slack*h^(E/1024) := by
    rw [←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1
    dsimp only [slack]
    ring
  have charge : (b:ℝ)*(solution 0*h^(-par.η)*initial)≤h^(E/1024) := by
    calc
      _ ≤ (2*h^(E/2))*(solution 0*h^(-par.η)*initial) :=
        mul_le_mul_of_nonneg_right size (by positivity)
      _ = ((2*solution 0*initial)*h^slack)*h^(E/1024) := by
        calc
          _ = (2*solution 0*initial)*(h^(E/2)*h^(-par.η)) := by ring
          _ = _ := by rw [exponent]; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) paid
  dsimp only [bill]
  calc
    _ = (b:ℝ)^3*((b:ℝ)*(solution 0*h^(-par.η)*initial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left charge (by positivity)

#print axioms native_material_plain_startup_gain


/-- Exact old position chart at a charged node. The selected growing plan is
read on the original angular point and retains its measured frequency,
ground covectors, damping and chirp. No nominal position is chosen. -/
theorem ReachedGaussianPartition.charged_plain_position_at_first_mark_at_exponent
    {idx:Type*} [Fintype idx] {Host:idx→Type*} {site:MixedPhysicalSite Key idx n M} {owner:M→idx}
    {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (partition:ReachedGaussianPartition R) (i:↥partition.labels) (order:ℕ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (coarse:blockExponent stage≤x)
    (j:Fin (R i.val).packet.count) (c:↥(R i.val).active)
    (atoms:OriginalAngularAtoms (partition.gaussian R order i).law₀) (l:Fin atoms.count)
    (admitted:partition.admitsBand R order par x site.amplitude i j) :
    let P:=(R i.val).packet
    let e:=site.chart (owner i.val)
    let d:OffsetPos:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ρ:OffsetPos:=⟨site.amplitude^par.β,Real.rpow_pos_of_pos site.positive _⟩
    let G:=partition.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius_above_coarse par coarse).1 (physical_band_radius_above_coarse par coarse).2.1
    let θ:=atoms.point l
    let t:=P.key j θ
    let field:=P.original j
    let pt:=(c.val,field.offset c.val+P.samplingRadius • t.val)
    let old:=(Q.plan j).family d c.val
    let mark:=P.sheetPolynomial j 1 pt (d:ℝ)
    let amp:=fun side:Bool↦mark.chartAmplitude (G.menu j).cutoff (G.menu j).coordinate (G.menu j).grade
      (G.menu j).multi true side ρ
    (G.menu j).mark θ ((d:ℝ),c.val)=mark ∧
    ∀ y∈e.target,
      old.realPosition θ (e.symm y)=GaussianPrimary.realPosition mark.frequency (amp false) (amp true) c.val d y ∧
      old.imagPosition θ (e.symm y)=GaussianPrimary.imagPosition mark.frequency (amp false) (amp true) c.val d y := by
  intro P e d ρ G Q θ t field pt old mark amp
  have sameMark : (G.menu j).mark θ ((d:ℝ),c.val)=mark := by
    change P.sheetPolynomial j ((R i.val).ground.gate c.val) pt (d:ℝ)=_
    rw [((R i.val).ground.plateau c.val (subset_closure c.property)).eq_of_nhds]
  refine ⟨sameMark,?_⟩
  let plan:=Q.plan j
  let E₁ := partition.unitPacket R order i j
  have width : (d:ℝ)≤plan.cap := by
    change (d:ℝ)≤powerPlanCap (G.plan j).tube.cap (2*par.β/x)
    rw [powerPlanCap_iff (G.plan j).tube.positive d.property
      (physical_band_radius_above_coarse par coarse).2.1,
      ((physical_band_radius_above_coarse par coarse).2.2 site.amplitude site.positive).2]
    exact ⟨admitted.2.1,admitted.2.2.1⟩
  have good : (d:ℝ)∈Ioc (0:ℝ) plan.cap := ⟨d.property,width⟩
  have cLive:c.val∈(partition.equation R i).domain := c.property
  have active:c.val∈plan.tube.centerWindow:=plan.tube.centers (subset_closure cLive)
  have hbuf : ((d:ℝ),c.val)∈E₁.buffer := by
    change ((d:ℝ),c.val)∈(partition.unitPacket R order i j).buffer
    rw [(partition.unitPacket_cylinder R order i j).1]
    exact cLive
  have hrad : Q.radius j d=(ρ:ℝ) :=
    ((physical_band_radius_above_coarse par coarse).2.2 site.amplitude site.positive).1
  have scale := plan.cutoffScale _ good
  rw [hrad] at scale
  have boxed := plan.tube.cutoff_body (G.menu j).cutoff subset_union_left c.val active d scale.1 scale.2
  have target (y:X) (hy:y∈primaryCutoffBody (fun z=> (G.menu j).cutoff ((ρ:ℝ)•z)) c.val d) :
      y∈e.target := (interior_subset (boxed hy)).1
  have window : e.symm '' primaryCutoffBody (fun z=> (G.menu j).cutoff ((ρ:ℝ)•z)) c.val d ⊆
      site.window (owner i.val) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (interior_subset (boxed hy)).2
  let coeff := powerGaussianCoefficients G (2*par.β/x)
    (physical_band_radius_above_coarse par coarse).1 (physical_band_radius_above_coarse par coarse).2.1 E₁
  have exactRoom := Q.growingMaterial_eq_selected coeff good active hbuf θ ρ hrad.symm
    (fun _ hy=>target _ hy) window
  have mk : E₁.raw (θ.val,((d:ℝ),c.val))=mark := (E₁.marks (d,c.val) hbuf θ).trans sameMark
  have family := plan.family_at (d:ℝ) good c.val active
  intro y hy
  rw [show old=FixedGaussianMaterial.family (plan.selected d good c.val active) from family,←exactRoom]
  let m := growingPrimary_material (E₁.raw (θ.val,((d:ℝ),c.val))) (G.menu j).cutoff
    (G.menu j).compactCutoff (G.menu j).regularCutoff (G.menu j).coordinate (G.menu j).grade (G.menu j).multi
    site (owner i.val) c.val d ρ target window
  have fields := growingPrimary_material_fields (E₁.raw (θ.val,((d:ℝ),c.val))) (G.menu j).cutoff
    (G.menu j).compactCutoff (G.menu j).regularCutoff (G.menu j).coordinate (G.menu j).grade (G.menu j).multi
    site (owner i.val) c.val d ρ target window
  change m.onManifold m.nativeReal (e.symm y)=_ ∧ m.onManifold m.nativeImag (e.symm y)=_
  rw [(m.real_spec.2.2 y hy).eq_of_nhds,(m.imag_spec.2.2 y hy).eq_of_nhds]
  change GaussianPrimary.realPosition (E₁.raw (θ.val,((d:ℝ),c.val))).frequency m.realShape m.imagShape c.val d y=_ ∧
    GaussianPrimary.imagPosition (E₁.raw (θ.val,((d:ℝ),c.val))).frequency m.realShape m.imagShape c.val d y=_
  rw [show m.realShape=_ from fields.1,show m.imagShape=_ from fields.2,mk]
  exact ⟨rfl,rfl⟩

theorem ReachedGaussianPartition.charged_plain_position_at_first_mark
    {idx:Type*} [Fintype idx] {Host:idx→Type*} {site:MixedPhysicalSite Key idx n M} {owner:M→idx}
    {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (partition:ReachedGaussianPartition R) (i:↥partition.labels) (order:ℕ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (j:Fin (R i.val).packet.count) (c:↥(R i.val).active)
    (atoms:OriginalAngularAtoms (partition.gaussian R order i).law₀) (l:Fin atoms.count)
    (admitted:partition.admitsBand R order par x site.amplitude i j) :
    let P:=(R i.val).packet
    let e:=site.chart (owner i.val)
    let d:OffsetPos:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ρ:OffsetPos:=⟨site.amplitude^par.β,Real.rpow_pos_of_pos site.positive _⟩
    let G:=partition.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let θ:=atoms.point l
    let t:=P.key j θ
    let field:=P.original j
    let pt:=(c.val,field.offset c.val+P.samplingRadius • t.val)
    let old:=(Q.plan j).family d c.val
    let mark:=P.sheetPolynomial j 1 pt (d:ℝ)
    let amp:=fun side:Bool↦mark.chartAmplitude (G.menu j).cutoff (G.menu j).coordinate (G.menu j).grade
      (G.menu j).multi true side ρ
    (G.menu j).mark θ ((d:ℝ),c.val)=mark ∧
    ∀ y∈e.target,
      old.realPosition θ (e.symm y)=GaussianPrimary.realPosition mark.frequency (amp false) (amp true) c.val d y ∧
      old.imagPosition θ (e.symm y)=GaussianPrimary.imagPosition mark.frequency (amp false) (amp true) c.val d y :=
  partition.charged_plain_position_at_first_mark_at_exponent R i order par
    (by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]) j c atoms l admitted


#print axioms ReachedGaussianPartition.charged_plain_position_at_first_mark


/-- Charge the plain first visit against the literal old growing Gaussian
position at its own node. The old matching theorem is used once, at Unit,
with constant material multiplier; the true nonconstant multiplier is
restored later by the measured projection correction. -/
set_option backward.isDefEq.respectTransparency false in
theorem ReachedGaussianPartition.paid_plain_first_position_match_at_exponent
    {idx:Type*} [Fintype idx] [DecidableEq idx] {Host:idx→Type*}
    {tensor:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (limit:OffsetPos)
    (ready:InitialMatchAt (M:=M) (S:=VG) (ι₀:=idx) (κ:=Key) par 2 limit dim₀ Unit)
    (ag:BufferedScalarAtlas idx n M) (win:MixedPriceGeometry ag) (centers:idx→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock) (metric:Reference.Draft.Metric n M)
    (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀) (p:PhysicalIterationState (n:=n) (M:=M))
    (phase:idx→Key→X→ℝ) (wave:idx→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (enter:p.amplitude≤(limit:ℝ)) :
    let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
      par.β par.beta_pos.le par.fine_width p phase wave
    ∀ {owner:M→idx}
      (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) tensor met (law (owner x)) (body (owner x)) radius x)
      (partition:ReachedGaussianPartition R) (i:↥partition.labels) (order ℓ grade need moments:ℕ)
      (moment:blockExponent stage/640≤(moments:ℝ)*par.β)
      (j:Fin (R i.val).packet.count) (c:↥(R i.val).active)
      (atoms:OriginalAngularAtoms (partition.gaussian R order i).law₀) (l:Fin atoms.count)
      {x:ℝ} (coarse:blockExponent stage≤x)
      (admitted:partition.admitsBand R order par x site.amplitude i j)
      (cutEq:(R i.val).ground.cut=physicalGroundCutoff n),
      let d : OffsetPos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ (u:OffsetPos)
      (uExact:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (oldWidth:(d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
      (narrow:(registeredPrimaryWidth d:ℝ)/site.amplitude^par.β≤(u:ℝ)/8)
      {O:Set X} (op:IsOpen O) (observed:O⊆site.obs (owner i.val))
      (room:O⊆(R i.val).packet.window)
      (scene:Metric.closedBall c.val (u:ℝ)⊆(R i.val).packet.window)
      (ord:ℕ) (low:1≤ord) (rowFee invFee B₀ floor cap:ℝ) (floorPos:0<floor)
      (rows:PurchasedNormalRowBounds (R i.val).normal met ord (R i.val).packet.window (128*(u:ℝ)) rowFee invFee)
      (oneB:1≤B₀) (invB:α₀⁻¹≤B₀) (gradB:α₀⁻¹*L₀≤B₀)
      (feeB:2*invFee*(1+rowFee)≤B₀) (capB:2*cap≤B₀) (χB:(history_fine_masks n ℓ need).choose≤B₀)
      (gaussian:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (A:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X))
      (plainF plainH:M→Y) (bill:ℝ) (billNN:0≤bill),
    let h:=site.amplitude
    let P:=(R i.val).packet
    let N:=(R i.val).normal
    let e:=site.chart (owner i.val)
    let w:=registeredPrimaryWidth d
    let G:=partition.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius_above_coarse par coarse).1 (physical_band_radius_above_coarse par coarse).2.1
    let θ:=atoms.point l
    let field:= P.original j
    let pt:=(c.val,field.offset c.val+P.samplingRadius • (P.key j θ).val)
    let m:=P.sheetPolynomial j 1 pt (d:ℝ)
    let β:=field.angular.right pt
    let ξ:=field.frequency pt
    let χ:=historyFineMask ℓ c.val d (h^par.β) 0
    let old:=(Q.plan j).family d c.val
    let carrier:=doubleVisitPhase w c.val ξ
    ‖ξ‖≤B₀ → ‖β‖≤B₀ →
    RegisteredProfileCosts grade 0 A 0 a b bill →
    (∀ y,A y=registeredPrimaryScale w*(physicalSchwartzChirp 2 0 m.chirp y*(Real.exp (-m.damping y y):ℂ))) →
    (w:ℝ)*bill≤(w:ℝ)^3*h^(blockExponent stage/1024) →
    RegisteredSlotRepresentatives N.stress (N.metric c.val) site.σ (site.reference∘(e.symm:X→M))
      N.frame (fun _ : X↦ContinuousLinearMap.id ℝ (E dim₀)) e O χ
      (ordinaryReturnCovectors c.val w β carrier A 0 a b) carrier 0 0 plainF plainH →
    let E₁:=symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B₀ (complementaryPrice B₀))
    let price:=positionGatePrice moments floor (1/4:ℝ) 1 E₁ B₀ B₀ B₀
    ∀ y∈O,
      ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤price*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤price*(d:ℝ)^2*h^(blockExponent stage/1024) := by
  classical
  intro site owner R partition i order ℓ grade need moments moment j c atoms l x coarse admitted
    cutEq d u uExact oldWidth narrow O op observed room scene ord low rowFee invFee B₀ floor cap floorPos rows
    oneB invB gradB feeB capB χB gaussian A a b plainF plainH bill billNN
    h P N e w G Q θ field pt m β ξ χ old carrier freq right profile vacuum budget placed E₁ price y hy
  let Z:=Metric.closedBall c.val (u:ℝ)
  have ρpos : 0<h^par.β:=Real.rpow_pos_of_pos site.positive _
  have ρunit : h^par.β≤1:=Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have dW : (d:ℝ)≤(w:ℝ) := by
    apply (sq_le_sq₀ d.property.le w.property.le).mp
    rw [show (w:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have cZ:c.val∈Z:=Metric.mem_closedBall_self u.property.le
  have tEq : 128*(u:ℝ)=33*h^(blockExponent stage/2-blockExponent stage/640) := by rw [uExact]; ring
  have actualMetric : N.metric c.val=met:=congrFun (R i.val).metric_eq c.val
  have localRows : PurchasedNormalRowBounds N (N.metric c.val) ord Z
      (33*h^(blockExponent stage/2-blockExponent stage/640)) rowFee invFee := by
    rw [actualMetric,←tEq]
    exact ⟨fun z hz↦rows.1 z (scene hz),fun v small W seen↦rows.2 v small W (seen.trans scene)⟩
  have oldHp : c.val∈P.window := (R i.val).subset c.property
  have mξ : m.frequency=ξ := by simp only [m,MaterialHaarRoom.sheetPolynomial,one_smul,ξ] <;> rfl
  have mβ0 : m.realCoeff 0=N.groundVector c.val m.frequency (β 0) := by
    simp only [m,MaterialHaarRoom.sheetPolynomial,one_smul] <;> rfl
  have mβ1 : m.imagCoeff 0=N.groundVector c.val m.frequency (β 1) := by
    simp only [m,MaterialHaarRoom.sheetPolynomial,one_smul] <;> rfl
  have priceMark:=gaussian c.val oldHp j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ (P.key j θ) (d:ℝ)
  have capTuple : max ‖m.frequency‖
      (max ‖m.damping‖ (max ‖m.chirp‖ (max ‖m.realCoeff 0‖ ‖m.imagCoeff 0‖))) ≤ cap := priceMark.2
  obtain ⟨_,cmp⟩ := max_le_iff.mp capTuple
  obtain ⟨hdamp,cmp⟩ := max_le_iff.mp cmp
  obtain ⟨hchirp,cmp⟩ := max_le_iff.mp cmp
  obtain ⟨hreal,himag⟩ := max_le_iff.mp cmp
  have shapeCap : ‖m.damping‖+‖m.chirp‖≤B₀ := (add_le_add hdamp hchirp).trans (by linarith only [capB])
  have groundCap : ‖m.realCoeff 0‖+‖m.imagCoeff 0‖≤B₀ := (add_le_add hreal himag).trans (by linarith only [capB])
  have dampPos (z:X) : 0≤m.damping z z := (mul_nonneg floorPos.le (sq_nonneg _)).trans (priceMark.1 z)
  have actualMoment : blockExponent stage/1024≤2*par.β*(moments:ℝ) := by
    nlinarith only [moment,blockExponent_pos stage]
  obtain ⟨_,_,support,reg,cuts,_,_,_,plateau,center⟩ :=
    (history_fine_masks n ℓ need).choose_spec.2 (fun _↦0) (fun _↦Nat.zero_le _) c.val d (h^par.β) ρpos ρunit
  have boundχ : WeightedJetBound 1 d {y} χ B₀ := by
    have atBase := cuts 0 univ
    have moved := atBase.change_width (v:=d) le_rfl (subset_univ univ) (subset_univ {y})
    have price := moved.increase (show (max 1 ((d:ℝ)/(w:ℝ)))^1*(history_fine_masks n ℓ need).choose≤B₀ from by
      simpa only [max_eq_left ((div_le_one w.property).2 dW),one_pow,one_mul] using χB)
    exact price.budget.2
  have hχ1 : χ c.val=1:=center
  have hitχ : c.val∈tsupport χ :=
    subset_tsupport _ (show c.val∈Function.support χ from hχ1.trans_ne one_ne_zero)
  have normOne : ∀ z:X,|(1:ℝ)|≤1 := fun _↦by norm_num
  let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
  have sameCut : (G.menu j).cutoff=(bump:X→ℝ) := cutEq
  have cutoffOne (z:X) : |(G.menu j).cutoff z|≤1 := by
    rw [sameCut,abs_of_nonneg bump.nonneg]
    exact bump.le_one
  have plateauCut : ∀ z:X,‖z‖<1→(G.menu j).cutoff z=1 := (R i.val).ground.unitCut
  have pref : ∀ v:OffsetPos,(v:ℝ)=33*h^(blockExponent stage/2-blockExponent stage/640)/128→
      ForcingJet 1 v univ univ (fun _ : X↦(1:ℝ)) B₀ := by
    intro v _
    exact (ForcingJet.const (N:=1) (ell:=v) (U:=univ) (Z:=univ) (1:ℝ)).increase (by simpa only [Real.norm_eq_abs,abs_one] using oneB)
  let bills : Fin (0+1)→ℝ:=fun _↦bill
  have bl : (w:ℝ)*bills 0+(∑ t:Fin (0+1) with 0<t.val,bills t)≤(w:ℝ)^3*h^(blockExponent stage/1024) := by
    have empty : (Finset.univ.filter fun t:Fin (0+1)↦0<t.val)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht0 : t.val = 0 := Nat.lt_one_iff.mp t.isLt
      exact (Nat.lt_irrefl 0) (by simpa only [ht0] using (Finset.mem_filter.mp ht).2)
    rw [empty,Finset.sum_empty,add_zero]
    exact budget
  have inTarget : O⊆e.target := fun z hz↦ N.inside (P.inDomain (room hz))
  have oldRead := (partition.charged_plain_position_at_first_mark_at_exponent R i order par coarse j c atoms l admitted).2
    y (inTarget hy)
  by_cases nearPoint : ‖y-c.val‖≤(d:ℝ)*(2/h^par.β)
  · have hyZ : y∈Z := by
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      calc
        ‖y-c.val‖ ≤ (d:ℝ)*(2/h^par.β) := nearPoint
        _ = 2*((d:ℝ)/h^par.β) := by ring
        _ ≤ 2*((w:ℝ)/h^par.β) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dW ρpos.le) (by norm_num)
        _ ≤ 2*((u:ℝ)/8) := mul_le_mul_of_nonneg_left narrow (by norm_num)
        _ ≤ (u:ℝ) := by linarith only [u.property]
    have out := ready ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos p
      phase wave analytic enter (owner i.val) c.val y d (observed hy) oldWidth nearPoint N Z scene (convex_closedBall _ _)
      cZ hyZ ord low rowFee invFee localRows B₀ oneB invB gradB feeB m β (mξ.symm ▸ freq)
      (fun j ↦ (norm_le_pi_norm _ j).trans right) dampPos shapeCap floor (1/4:ℝ) moments 1 floorPos
      (by norm_num) (by norm_num) actualMoment priceMark.1 groundCap mβ0 mβ1 (G.menu j).coordinate
      (fun _ : X↦1) (G.menu j).cutoff normOne cutoffOne plateauCut pref (fun _ : Unit↦χ)
      (fun _↦plainF) (fun _↦plainH) O Finset.univ hy (by simp) (fun _↦(reg 0).continuous)
      (fun _ z _ hz↦plateau z (by simpa only [Real.rpow_neg site.positive.le] using hz))
      (fun _↦⟨(),hitχ⟩) (fun _ out↦False.elim (out (Finset.mem_univ _)))
      (fun _ _↦⟨(reg 0).differentiable (by simp) y,boundχ,A,a,b,grade,0,bills,fun _↦billNN,profile,vacuum,
        (by simpa only [mξ,doubleVisitPhase] using placed),bl⟩)
    have ampRead (side:Bool) :
        m.chartAmplitude (G.menu j).cutoff (G.menu j).coordinate (G.menu j).grade (G.menu j).multi true side (h^par.β) =
        (fun z:X↦(G.menu j).cutoff (h^par.β • z) •
          m.chartAmplitude (fun v:X↦(G.menu j).cutoff (h^par.β • v)) (G.menu j).coordinate
            (fun _↦0) (fun _ _↦0) false side 0 z) := by
      funext z
      change relativeFactor (fun v↦m.damping v v) z •
        ((G.menu j).cutoff (h^par.β • z) • m.chirped (G.menu j).coordinate (fun _↦0) (fun _ _↦0) side z) =
        (G.menu j).cutoff (h^par.β • z) •
          (relativeFactor (fun v↦m.damping v v) z • m.chirped (G.menu j).coordinate (fun _↦0) (fun _ _↦0) side z)
      exact smul_comm _ _ _
    have gain : visitGain (fun _ : Unit↦χ) c.val 1=1 := by simp [visitGain,hχ1]
    rw [oldRead.1,oldRead.2,ampRead false,ampRead true]
    simpa [gain] using out
  · let offset := GaussianPrimary.offset c.val d y
    have beyond : 2<‖(h^par.β) • offset‖ := by
      by_contra close
      have close' : ((h^par.β)/(d:ℝ))*‖y-c.val‖≤2 := by
        simpa only [offset,GaussianPrimary.offset,norm_smul,Real.norm_eq_abs,abs_of_pos ρpos,
          abs_inv,abs_of_pos d.property,div_eq_mul_inv,mul_assoc] using le_of_not_gt close
      apply nearPoint
      calc
        ‖y-c.val‖ = ((d:ℝ)/(h^par.β))*(((h^par.β)/(d:ℝ))*‖y-c.val‖) := by
          field_simp [d.property.ne',ρpos.ne'] <;> ring
        _ ≤ ((d:ℝ)/(h^par.β))*2 :=
          mul_le_mul_of_nonneg_left close' (div_nonneg d.property.le ρpos.le)
        _ = (d:ℝ)*(2/h^par.β) := by ring
    have absent : (h^par.β) • offset ∉ Function.support (bump:X→ℝ) := by
      rw [bump.support_eq,Metric.mem_ball,dist_zero_right]
      exact not_lt.mpr beyond.le
    have cutOff : (G.menu j).cutoff ((h^par.β) • offset)=0 := by
      rw [sameCut]
      exact notMem_support.mp absent
    have away : y∉tsupport χ := by
      intro hit
      have hBody := support 0 hit
      rw [primaryCutoffBody_offset] at hBody
      have bound : tsupport (fun z:X↦physicalGroundCutoff n ((h^par.β) • z)) ⊆
          {z:X|‖(h^par.β) • z‖≤2} := by
        apply closure_minimal _ (isClosed_le ((continuous_const_smul (h^par.β)).norm) continuous_const)
        intro z hz
        have active : (h^par.β) • z ∈ Function.support (bump:X→ℝ) := hz
        rw [bump.support_eq,Metric.mem_ball,dist_zero_right] at active
        exact active.le
      exact (not_le.mpr beyond) (bound hBody)
    obtain ⟨absentF,absentH⟩ := slot_pair_off N.stress (N.metric c.val) site.σ
      (site.reference∘(e.symm:X→M)) N.frame (fun _ : X↦ContinuousLinearMap.id ℝ (E dim₀))
      e O χ _ carrier plainF plainH placed (op.mem_nhds hy) away
    have fp : plainF (e.symm y)=0 := absentF.eq_of_nhds
    have hp : plainH (e.symm y)=0 := absentH.eq_of_nhds
    have aa (side:Bool) :
        m.chartAmplitude (G.menu j).cutoff (G.menu j).coordinate (G.menu j).grade
          (G.menu j).multi true side (h^par.β) offset=0 := by
      simp only [GaussianPrimary.PolynomialMark.chartAmplitude,if_true,cutOff,zero_smul,smul_zero]
    have rp : old.realPosition θ (e.symm y)=0 := by
      rw [oldRead.1]
      simp [GaussianPrimary.realPosition, GaussianPrimary.positionAmplitude, ←show offset=GaussianPrimary.offset c.val d y from rfl, aa false, aa true]
    have ip : old.imagPosition θ (e.symm y)=0 := by
      rw [oldRead.2]
      simp [GaussianPrimary.imagPosition, GaussianPrimary.positionAmplitude, ←show offset=GaussianPrimary.offset c.val d y from rfl, aa false, aa true]
    have eNN : 0≤E₁ := by
      have mNN : 0≤max B₀ (complementaryPrice B₀) := (zero_le_one.trans oneB).trans (le_max_left _ _)
      dsimp only [E₁,symbolErrorCost]
      positivity
    have pNN : 0≤price := by
      have bNN : 0≤B₀:=zero_le_one.trans oneB
      dsimp only [price,positionGatePrice,gaussianCutPrice]
      positivity
    have value : 0≤price*(d:ℝ)^2*h^(blockExponent stage/1024) :=
      mul_nonneg (mul_nonneg pNN (sq_nonneg (d:ℝ))) (Real.rpow_nonneg site.positive.le _)
    rw [fp,hp,rp,ip]
    simpa only [sub_zero,norm_zero] using And.intro value value

#print axioms ReachedGaussianPartition.paid_plain_first_position_match


set_option backward.isDefEq.respectTransparency false in
theorem ReachedGaussianPartition.paid_plain_first_position_match
    {idx:Type*} [Fintype idx] [DecidableEq idx] {Host:idx→Type*}
    {tensor:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i,Host i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Host i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (limit:OffsetPos)
    (ready:InitialMatchAt (M:=M) (S:=VG) (ι₀:=idx) (κ:=Key) par 2 limit dim₀ Unit)
    (ag:BufferedScalarAtlas idx n M) (win:MixedPriceGeometry ag) (centers:idx→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock) (metric:Reference.Draft.Metric n M)
    (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀) (p:PhysicalIterationState (n:=n) (M:=M))
    (phase:idx→Key→X→ℝ) (wave:idx→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (enter:p.amplitude≤(limit:ℝ)) :
    let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
      par.β par.beta_pos.le par.fine_width p phase wave
    ∀ {owner:M→idx}
      (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) tensor met (law (owner x)) (body (owner x)) radius x)
      (partition:ReachedGaussianPartition R) (i:↥partition.labels) (order ℓ grade need moments:ℕ)
      (moment:blockExponent stage/640≤(moments:ℝ)*par.β)
      (j:Fin (R i.val).packet.count) (c:↥(R i.val).active)
      (atoms:OriginalAngularAtoms (partition.gaussian R order i).law₀) (l:Fin atoms.count)
      {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
      (admitted:partition.admitsBand R order par x site.amplitude i j)
      (cutEq:(R i.val).ground.cut=physicalGroundCutoff n),
      let d : OffsetPos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ (u:OffsetPos)
      (uExact:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (oldWidth:(d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
      (narrow:(registeredPrimaryWidth d:ℝ)/site.amplitude^par.β≤(u:ℝ)/8)
      {O:Set X} (op:IsOpen O) (observed:O⊆site.obs (owner i.val))
      (room:O⊆(R i.val).packet.window)
      (scene:Metric.closedBall c.val (u:ℝ)⊆(R i.val).packet.window)
      (ord:ℕ) (low:1≤ord) (rowFee invFee B₀ floor cap:ℝ) (floorPos:0<floor)
      (rows:PurchasedNormalRowBounds (R i.val).normal met ord (R i.val).packet.window (128*(u:ℝ)) rowFee invFee)
      (oneB:1≤B₀) (invB:α₀⁻¹≤B₀) (gradB:α₀⁻¹*L₀≤B₀)
      (feeB:2*invFee*(1+rowFee)≤B₀) (capB:2*cap≤B₀) (χB:(history_fine_masks n ℓ need).choose≤B₀)
      (gaussian:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (A:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X))
      (plainF plainH:M→Y) (bill:ℝ) (billNN:0≤bill),
    let h:=site.amplitude
    let P:=(R i.val).packet
    let N:=(R i.val).normal
    let e:=site.chart (owner i.val)
    let w:=registeredPrimaryWidth d
    let G:=partition.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let θ:=atoms.point l
    let field:= P.original j
    let pt:=(c.val,field.offset c.val+P.samplingRadius • (P.key j θ).val)
    let m:=P.sheetPolynomial j 1 pt (d:ℝ)
    let β:=field.angular.right pt
    let ξ:=field.frequency pt
    let χ:=historyFineMask ℓ c.val d (h^par.β) 0
    let old:=(Q.plan j).family d c.val
    let carrier:=doubleVisitPhase w c.val ξ
    ‖ξ‖≤B₀ → ‖β‖≤B₀ →
    RegisteredProfileCosts grade 0 A 0 a b bill →
    (∀ y,A y=registeredPrimaryScale w*(physicalSchwartzChirp 2 0 m.chirp y*(Real.exp (-m.damping y y):ℂ))) →
    (w:ℝ)*bill≤(w:ℝ)^3*h^(blockExponent stage/1024) →
    RegisteredSlotRepresentatives N.stress (N.metric c.val) site.σ (site.reference∘(e.symm:X→M))
      N.frame (fun _ : X↦ContinuousLinearMap.id ℝ (E dim₀)) e O χ
      (ordinaryReturnCovectors c.val w β carrier A 0 a b) carrier 0 0 plainF plainH →
    let E₁:=symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B₀ (complementaryPrice B₀))
    let price:=positionGatePrice moments floor (1/4:ℝ) 1 E₁ B₀ B₀ B₀
    ∀ y∈O,
      ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤price*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤price*(d:ℝ)^2*h^(blockExponent stage/1024) := by
  intro site owner R partition i order ℓ grade need moments moment j c atoms l x band admitted cutEq
  exact ReachedGaussianPartition.paid_plain_first_position_match_at_exponent par limit ready
    ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos p
    phase wave analytic enter R partition i order ℓ grade need moments moment j c atoms l
    (by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]) admitted cutEq


/-- The old unweighted position uses the exact same 2/d₀² clock as the
new return. This reads the ground profile tariff before multiplying by
the physical partition amplitude. -/
set_option backward.isDefEq.respectTransparency false in
theorem charged_gaussian_position_slow_pair
    (J : ℕ) (d : OffsetPos) (c : X) (ρ floor cap : ℝ) (floorPos : 0<floor)
    (speed : ρ∈Icc (0:ℝ) 1) (unit : (d:ℝ)≤1)
    (mk : PolynomialMark (Fin 1) n (criticalDim n)) (width : mk.width=(d:ℝ))
    (tuple : ‖(mk.frequency,(mk.damping,(mk.chirp,(mk.realCoeff 0,mk.imagCoeff 0))))‖≤cap)
    (damping : ∀ y:X,floor*‖y‖^2≤mk.damping y y)
    (U V : X→Y) (O:Set X)
    (read : ∀ y∈O,
      let menu:=groundParameterMenu n floor cap floorPos
      let A:=fun side:Bool↦mk.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true side ρ
      U y=GaussianPrimary.realPosition mk.frequency (A false) (A true) c d y ∧
      V y=GaussianPrimary.imagPosition mk.frequency (A false) (A true) c d y) :
    let menu:=groundParameterMenu n floor cap floorPos
    let K:ℝ:=(2:ℝ)^(J+1)*(menu.positionPrice (J+1):ℝ)
    SlowPair J (registeredPrimaryWidth d) c mk.frequency O U V K := by
  classical
  intro menu K
  let b:=registeredPrimaryWidth d
  let mk₀:={mk with weight:=0}
  let par:=normalizedGroundParameter 1 mk₀
  have inBounds : par∈menu.parameters := normalizedGroundParameter_mem 1 floor cap mk₀ one_pos
    (by change |mk.width|≤1; simpa only [width,abs_of_pos d.property] using unit)
    (by change |(0:ℝ)|≤1; norm_num) tuple damping
  have markEq : menu.mark par = mk₀ := by
    change parameterMark (normalizedGroundParameter 1 mk₀)=_
    simpa only [div_one] using normalizedGroundParameter_mark 1 mk₀
  have bound (side:Bool) := (menu.paid (J+1) speed inBounds (univ:Set X)).2 true side
  let A := fun side:Bool↦mk.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true side ρ
  let G := fun side:Bool↦growingPrimaryProfile mk menu.cutoff menu.coordinate menu.grade menu.powers true side ρ
  let F := fun side:Bool↦GaussianPrimary.positionAmplitude (A side) c d
  have bought (side:Bool) :
      ForcingJet (J+1) (⟨1,one_pos⟩:OffsetPos) univ univ (G side) (menu.positionPrice (J+1):ℝ) := by
    have field:=bound side
    rw [markEq] at field
    exact field
  have b2 : (b:ℝ)≤2*(d:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have squareWidth : (d:ℝ)^2≤(b:ℝ)^2 := by
    rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have price (side:Bool) : ForcingJet (J+1) b O O (F side) ((b:ℝ)^2*K) := by
    let affine:=fun y:X↦-(d:ℝ)⁻¹ • c+(d:ℝ)⁻¹ • y
    have formula : F side = fun y:X↦(d:ℝ)^2 • G side (affine y) := by
      funext y
      have eq : affine y = GaussianPrimary.offset c d y := by simp [affine,GaussianPrimary.offset,smul_sub,neg_smul,sub_eq_add_neg,add_comm]
      rw [eq]
      rfl
    rw [formula]
    have sm : ContDiff ℝ ∞ (G side) := contDiffOn_univ.mp (bought side).smooth
    have sm' : ContDiff ℝ ∞ (fun y:X↦(d:ℝ)^2 • G side (affine y)) :=
      (sm.comp (contDiff_const.add (contDiff_id.const_smul _))).const_smul _
    have nn : 0≤(menu.positionPrice (J+1):ℝ) := (bought side).budget.2.1
    refine ⟨sm'.contDiffOn,sm'.contDiffOn.of_le (by simp),by dsimp only [K]; positivity,?_⟩
    intro k hk y hy
    rw [iteratedFDeriv_const_smul_apply ((sm.comp
      (contDiff_const.add (contDiff_id.const_smul (d:ℝ)⁻¹))).contDiffAt.of_le (by simp)),
      Correction.Phase1.affine_material_source_jet isOpen_univ k (sm.contDiffOn.of_le (by simp))
        (-(d:ℝ)⁻¹ • c) (d:ℝ)⁻¹ y (mem_univ _),
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (d:ℝ)),abs_pow,
      abs_of_nonneg (inv_nonneg.mpr d.property.le)]
    have vc : ‖iteratedFDeriv ℝ k (G side) (affine y)‖≤(menu.positionPrice (J+1):ℝ) := by
      simpa only [one_pow,one_mul] using (bought side).budget.2.2 k hk (affine y) trivial
    have factor : ((b:ℝ)*(d:ℝ)⁻¹)^k≤(2:ℝ)^(J+1) := by
      have div : (b:ℝ)*(d:ℝ)⁻¹≤2 := by rw [←div_eq_mul_inv]; exact (div_le_iff₀ d.property).mpr b2
      exact (pow_le_pow_left₀ (by positivity) div k).trans (pow_le_pow_right₀ (by norm_num) hk)
    calc
      _ = (d:ℝ)^2*(((b:ℝ)*(d:ℝ)⁻¹)^k*‖iteratedFDeriv ℝ k (G side) (affine y)‖) := by
        rw [mul_pow]; ring
      _ ≤ (b:ℝ)^2*K := mul_le_mul squareWidth
        (mul_le_mul factor vc (norm_nonneg _) (by positivity)) (by positivity) (sq_nonneg _)
  have samePhase (y:X) :
      doubleVisitPhase b c mk.frequency y =
        Complex.exp (((GaussianPrimary.phase mk.frequency c y/(d:ℝ)^2:ℝ):ℂ)*Complex.I) := by
    unfold doubleVisitPhase
    rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp (Finsupp.single () (2:ℤ))
      (fun _ : Unit↦fun y↦mk.frequency (y-c)) (fun _ : Unit↦(b:ℝ)^2)) y]
    have arg : (2:ℝ)*(mk.frequency (y-c)/(b:ℝ)^2)=GaussianPrimary.phase mk.frequency c y/(d:ℝ)^2 := by
      rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
      dsimp only [GaussianPrimary.phase]
      field_simp [d.property.ne'] <;> ring
    simp [show (2:ℤ)≠0 by norm_num,arg,mul_div_assoc,mul_comm Complex.I]
  refine ⟨F false,F true,price false,price true,?_⟩
  intro y hy
  obtain ⟨re,im⟩:=read y hy
  rw [re,im,samePhase]
  constructor <;> ext j <;>
    simp [F,GaussianPrimary.realPosition,GaussianPrimary.imagPosition,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms charged_gaussian_position_slow_pair



/-- Scaling an already matched physical pair changes exactly its squared
mass. This is a field identity, including both derivatives of the actual
positions, not a bound on individual mode coefficients. -/
private theorem gram_change_of_slot_mass
    {W U W₀ U₀:QuarticWeight n M} (j:Fin W.count) (l:Fin U.count)
    (j₀:Fin W₀.count) (l₀:Fin U₀.count)
    (sw:ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su:ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (sw₀:ContMDiff IM 𝓘(ℝ,Y) ∞ (W₀.imagField j₀)) (su₀:ContMDiff IM 𝓘(ℝ,Y) ∞ (U₀.imagField l₀))
    (e:OpenPartialHomeomorph M X) (mass:ℝ) (nn:0≤mass)
    (r:W.realField j=mass • W₀.realField j₀) (s:W.imagField j=mass • W₀.imagField j₀)
    (t:U.realField l=mass • U₀.realField l₀) (v:U.imagField l=mass • U₀.imagField l₀) :
    chartTensorField e (gramChange (W:=W) (U:=U) j l) =
      mass^2 • chartTensorField e (gramChange (W:=W₀) (U:=U₀) j₀ l₀) := by
  have chart {F G:GlobalSamplingPrimary Unit n M}
      (real : (G.realPosition ())=mass • F.realPosition ())
      (imag : (G.imagPosition ())=mass • F.imagPosition ()) (x:X) :
      G.chartMean e () x=mass^2 • F.chartMean e () x := by
    let R := F.reweight (fun _=>mass^2)
    have sqrt : Real.sqrt (mass^2)=mass := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg nn]
    have readR : R.realPosition=G.realPosition := by
      funext u; cases u
      change Real.sqrt (mass^2) • F.realPosition ()=G.realPosition ()
      rw [sqrt,real]
    have readI : R.imagPosition=G.imagPosition := by
      funext u; cases u
      change Real.sqrt (mass^2) • F.imagPosition ()=G.imagPosition ()
      rw [sqrt,imag]
    have exactField {P Q:GlobalSamplingPrimary Unit n M}
        (hr:P.realPosition=Q.realPosition) (hi:P.imagPosition=Q.imagPosition) : P=Q := by
      cases P
      cases Q
      cases hr
      cases hi
      rfl
    have same : R=G := exactField readR readI
    rw [←same]
    exact F.chartMean_reweight (fun _=>mass^2) (fun _=>sq_nonneg mass) e () x
  rw [gram_change_formula,gram_change_formula]
  funext x
  have old := chart (F:=oneSlot W₀ j₀ sw₀) (G:=oneSlot W j sw) r s x
  have late := chart (F:=oneSlot U₀ l₀ su₀) (G:=oneSlot U l su) t v x
  change bandGram W j e x=mass^2 • bandGram W₀ j₀ e x at old
  change bandGram U l e x=mass^2 • bandGram U₀ l₀ e x at late
  simp only [Pi.sub_apply,Pi.smul_apply,late,old,smul_sub]


/-- The native relative cutoff lives at the thin radius used for counting
the charged nodes, independently of the wide inverse room. -/
private theorem charged_ground_thin_support (c : X) (d : OffsetPos) {ρ : ℝ} (positive : 0<ρ) :
    primaryCutoffBody (fun z:X↦physicalGroundCutoff n (ρ • z)) c d ⊆
      Metric.closedBall c (2*((d:ℝ)/ρ)) := by
  intro y hy
  rw [primaryCutoffBody_offset] at hy
  have cut : tsupport (fun z:X↦physicalGroundCutoff n (ρ • z)) ⊆ {z:X|‖ρ • z‖≤2} := by
    apply closure_minimal _ (isClosed_le ((continuous_const_smul ρ).norm) continuous_const)
    intro z hz
    let C₀ : ContDiffBump (0:X):=⟨1,2,one_pos,by norm_num⟩
    have hz' : ρ • z ∈ Function.support (C₀:X→ℝ) := hz
    rw [C₀.support_eq,Metric.mem_ball,dist_zero_right] at hz'
    exact hz'.le
  have normed : ρ*(d:ℝ)⁻¹*dist y c≤2 := by
    simpa only [GaussianPrimary.offset,norm_smul,Real.norm_eq_abs,abs_of_pos positive,
      abs_of_pos (inv_pos.mpr d.property),dist_eq_norm,mul_assoc] using cut hy
  apply Metric.mem_closedBall.mpr
  calc
    dist y c = ((d:ℝ)/ρ)*(ρ*(d:ℝ)⁻¹*dist y c) := by
      field_simp [positive.ne',d.property.ne'] <;> ring
    _ ≤ 2*((d:ℝ)/ρ) := by
      simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left normed (div_nonneg d.property.le positive.le)

/-- The original occupied atom and its replacement carry the same positive
mass. On their common compact body the actual Gram difference is paid from
the two priced startup comparisons and the retained slow visits. -/
set_option backward.isDefEq.respectTransparency false in
theorem ReachedGaussianPartition.charged_return_atom_gram_from
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (firstTarget : ReachedGaussianTarget R E₀) (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (angle : par.η<blockExponent stage/400000) {x : ℝ}
    (coarse : blockExponent stage≤x)
    (order p J ℓ : ℕ) (C : ℝ)
    (j : Fin (R i.val).packet.count) (c : ↥(R i.val).active)
    (u : OffsetPos) (bumps : E₀.PhysicalBumps R u) (scaleSmall : (site.scale:ℝ)≤1)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l : Fin atoms.count)
    (jac : ℝ) (jacNN : 0≤jac)
    (admitted:E₀.admitsBand R order par x site.amplitude i j)
    (cutEq:(R i.val).ground.cut=physicalGroundCutoff n)
    (fee solution : Fin (ℓ+1)→ℝ) (feeNN : ∀ p,0≤fee p) (solNN : ∀ p,0≤solution p)
    (initial P₀ nominal firstCost projectionCost freq : ℝ)
    (init : 0≤initial) (p0 : 0≤P₀) (nomNN:0≤nominal) (f0 : 0≤firstCost) (pr0 : 0≤projectionCost)
    {O : Set X} (op : IsOpen O) (observed : O⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (visible : O⊆(R i.val).packet.window) (inside : Metric.closedBall c.val (u:ℝ)⊆O)
    (F H : ℕ→M→Y) (plainF plainH : M→Y) :
    let h:=site.amplitude
    let e:=site.chart (owner i.val)
    let P:=(R i.val).packet
    let d:OffsetPos:=⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let b:=registeredPrimaryWidth d
    let K:=Metric.closedBall c.val (2*((d:ℝ)/(h^par.β)))
    let S₀:=e.symm '' K
    let ref:=E₀.gaussian R order i
    let Q:=powerGaussianFamily ref (2*par.β/x) (physical_band_radius_above_coarse par coarse).1 (physical_band_radius_above_coarse par coarse).2.1
    let θ:=atoms.point l
    let old:=(Q.plan j).family d c.val
    let ξ:=((Q.menu j).mark θ ((d:ℝ),c.val)).frequency
    let amp:=E₀.amplitude R i
    let mag:=Real.sqrt (atoms.weight l)*Real.sqrt
      (jac*(P.density j:ℝ)*max 0 (E₀.actualStrengthFrom R firstTarget order p C i j d c.val))
    let prim:=E₀.chargedBandPrimaryAtExponent R firstTarget order p C par coarse i j d jac c.val
    let W:=atoms.weightField prim (fun _↦(d:ℝ)^2)
    let k:=8*(J+1)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale:=(2:ℝ)^(k+1)*(max 1 A)
    let total := revisitBase par fee solution initial (scale*P₀)
    let cost := mag^2*(visitOrderMass J
      (matchedVelocityPrice k (max (scale*nominal) total) (2*total+(firstCost+projectionCost)) freq) *
      h^incomingExponent par)
    (d:ℝ)≤Real.sqrt (h^blockExponent stage) → (b:ℝ)≤1 →
    (b:ℝ)/(h^par.β)≤(u:ℝ)/8 → ‖ξ‖≤freq →
    (∀ q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F q.val) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (H q.val) ∧
      tsupport (F q.val)⊆S₀ ∧ tsupport (H q.val)⊆S₀) →
    SlowPair k b c.val ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal →
    (∀ q:Fin (ℓ+1),SlowPair k b c.val ξ O (F q.val∘(e.symm:X→M)) (H q.val∘(e.symm:X→M))
      (P₀*revisitBill par fee solution h initial q)) →
    (∀ y∈O,
      ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024)) →
    (∀ y∈O,
      ‖F 0 (e.symm y)-materialChartPart e amp y • plainF (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖H 0 (e.symm y)-materialChartPart e amp y • plainH (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) →
    ∃ (V:QuarticWeight n M) (a:Fin V.count),
      V.count=1 ∧ V.wavelength a=(d:ℝ)^2 ∧
      V.realField a=∑ t∈Finset.range (ℓ+1),mag • F t ∧
      V.imagField a=∑ t∈Finset.range (ℓ+1),mag • H t ∧
      tsupport (V.realField a)⊆S₀ ∧ tsupport (V.imagField a)⊆S₀ ∧
      ForcingJet J b e.target (e '' S₀) (chartTensorField e (gramChange (W:=W) (U:=V) l a)) cost := by
  classical
  intro h e P d b K S₀ ref Q θ old ξ amp mag prim W k A scale total cost width short narrow hf support nominalPaid visits first defect
  have dB : (d:ℝ)≤(b:ℝ) := by
    apply (sq_le_sq₀ d.property.le b.property.le).mp
    rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have fit : (b:ℝ)≤(u:ℝ) := by
    have ρp : 0<h^par.β:=Real.rpow_pos_of_pos site.positive _
    have ρ1 : h^par.β≤1:=Real.rpow_le_one site.positive.le site.small par.beta_pos.le
    exact ((le_div_iff₀ ρp).mpr (mul_le_of_le_one_right b.property.le ρ1)).trans
      (narrow.trans (by linarith only [u.property]))
  have ρpos : 0<h^par.β := Real.rpow_pos_of_pos site.positive _
  have compactIn : K⊆Metric.closedBall c.val (u:ℝ) := by
    apply Metric.closedBall_subset_closedBall
    calc
      2*((d:ℝ)/(h^par.β))≤2*((b:ℝ)/(h^par.β)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dB ρpos.le) (by norm_num)
      _ ≤ 2*((u:ℝ)/8) := mul_le_mul_of_nonneg_left narrow (by norm_num)
      _ ≤ (u:ℝ) := by linarith only [u.property]
  have held := compactIn.trans inside
  have target : O⊆e.target := fun y hy↦(R i.val).normal.inside (P.inDomain (visible hy))
  have closed : IsClosed S₀ :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono (held.trans target))).isClosed
  have owned : S₀⊆e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (target (held hy))
  have reads : e '' S₀ ⊆ O := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [e.right_inv (target (held hy))]
    exact held hy
  let B := E₀.chargedGridBody R order par (x:=x) site.positive i j c.val
  have original := E₀.charged_grid_position_body_at_exponent R firstTarget order p C par coarse
    site.positive i j admitted c.val c.property jac atoms l
  have thin : B⊆K := by
    intro y hy
    have raw : y∈primaryCutoffBody (fun z:X↦physicalGroundCutoff n ((h^par.β) • z)) c.val d := by
      have native : y∈primaryCutoffBody (fun z:X↦(R i.val).ground.cut ((h^par.β) • z)) c.val d := hy.1
      rwa [cutEq] at native
    exact charged_ground_thin_support c.val d ρpos raw
  have oldParts : tsupport (W.realField l)⊆S₀ ∧ tsupport (W.imagField l)⊆S₀ :=
    ⟨original.2.2.1.trans (image_mono thin),original.2.2.2.1.trans (image_mono thin)⟩
  let weightSum := fun (mass:ℝ) (f:ℕ→M→Y) ↦ ∑ t∈Finset.range (ℓ+1),mass • f t
  have ft (mass:ℝ) (f:ℕ→M→Y) (reg:∀ q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (f q.val)) :
      ContMDiff IM 𝓘(ℝ,Y) ∞ (weightSum mass f) := by
    have finite (s:Finset ℕ) (within:∀t∈s,t<ℓ+1) :
        ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ t∈s,mass • f t) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact contMDiff_const
      | insert t s miss ih =>
        rw [Finset.sum_insert miss]
        exact ((reg ⟨t,within t (Finset.mem_insert_self ..)⟩).const_smul mass).add
          (ih (fun a ha↦within a (Finset.mem_insert_of_mem ha)))
    exact finite _ (fun _ h↦Finset.mem_range.mp h)
  let V:QuarticWeight n M := ⟨1,0,fun _↦weightSum mag F,fun _↦weightSum mag H,contMDiff_const,
    fun _↦ft mag F (fun q↦(support q).1),fun _↦(d:ℝ)^2⟩
  let V₀:QuarticWeight n M := ⟨1,0,fun _↦weightSum 1 F,fun _↦weightSum 1 H,contMDiff_const,
    fun _↦ft 1 F (fun q↦(support q).1),fun _↦(d:ℝ)^2⟩
  let a:Fin V.count:=0
  let a₀:Fin V₀.count:=0
  have sup (mass:ℝ) (f:ℕ→M→Y) (held:∀ q:Fin (ℓ+1),tsupport (f q.val)⊆S₀) :
        tsupport (weightSum mass f)⊆S₀ := by
    apply closure_minimal _ closed
    intro y hy
    by_contra away
    apply hy
    change (∑ t∈Finset.range (ℓ+1),mass • f t) y=0
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    have off : f t y=0 := by
      by_contra hit
      exact away (held ⟨t,Finset.mem_range.mp ht⟩ (subset_tsupport _ hit))
    simp only [Pi.smul_apply,off,smul_zero]
  have exactPositions:=E₀.charged_primary_at_exponent_positions R firstTarget order p C par coarse i j d jac c.val atoms l
  have rep (y:M) : W.realField l y=(mag*amp y) • old.realPosition θ y := exactPositions.1 y
  have imp (y:M) : W.imagField l y=(mag*amp y) • old.imagPosition θ y := exactPositions.2 y
  have gap : 1≤h^(-par.η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr par.eta_pos.le)
  have oldLow : SlowPair k b c.val ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M))
      (nominal*h^(-par.η)) := nominalPaid.increase (le_mul_of_one_le_right nomNN gap)
  have ampReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ amp := ((E₀.amplitude_data R).1 i).1
  let W₀ : QuarticWeight n M :=
    ⟨1,0,fun _↦amp • old.realPosition θ,fun _↦amp • old.imagPosition θ,contMDiff_const,
      fun _↦ampReg.smul (old.realSmooth θ),fun _↦(d:ℝ)^2⟩
  let l₀:Fin W₀.count :=0
  have smOld : ContMDiff IM 𝓘(ℝ,Y) ∞ (W₀.imagField l₀) := ampReg.smul (old.imagSmooth θ)
  have mNN : 0≤mag := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have leading : W.realField l=mag • W₀.realField l₀ := by
    funext y
    simpa only [W₀,Pi.smul_apply,smul_smul] using rep y
  have leadingI : W.imagField l=mag • W₀.imagField l₀ := by
    funext y
    simpa only [W₀,Pi.smul_apply,smul_smul] using imp y
  have endField (f:ℕ→M→Y) : weightSum mag f=mag • weightSum 1 f := by
    simp only [weightSum,one_smul,Finset.smul_sum]
  have squareField := gram_change_of_slot_mass l a l₀ a₀ ((atoms.positions prim).imagSmooth l)
    (ft mag H (fun q↦(support q).2.1)) smOld (ft 1 H (fun q↦(support q).2.1)) e mag mNN
    leading leadingI (endField F) (endField H)
  refine ⟨V,a,rfl,rfl,rfl,rfl,sup mag F (fun q↦(support q).2.2.1),sup mag H (fun q↦(support q).2.2.2),?_⟩
  rw [squareField]
  by_cases zero : mag=0
  · simpa only [cost,zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_smul,zero_mul] using
      (ForcingJet.zero (n:=n) (N:=J) (ell:=b) (U:=e.target) (Z:=e '' S₀))
  have transfer (f g : M→Y) (eq : f=mag • g) (held:tsupport f⊆S₀) : tsupport g⊆S₀ := by
    apply closure_minimal _ closed
    intro y hy
    have fLive : f y≠0 := by
      rw [eq,Pi.smul_apply]
      exact smul_ne_zero zero hy
    exact held (subset_tsupport _ fLive)
  have normalized := E₀.paid_material_return_gram R i par angle band order p J ℓ C jac j c d u width short fit
    bumps scaleSmall site.small atoms l fee solution feeNN solNN initial P₀ nominal firstCost projectionCost freq init p0 f0 pr0
    1 zero_le_one l₀ a₀ smOld (ft 1 H (fun q↦(support q).2.1)) S₀ closed owned
    ⟨transfer _ _ leading oldParts.1,transfer _ _ leadingI oldParts.2⟩
    ⟨sup 1 F (fun q↦(support q).2.2.1),sup 1 H (fun q↦(support q).2.2.2)⟩ O op reads target observed
    F H plainF plainH (fun y↦F 0 (e.symm y)-amp (e.symm y) • plainF (e.symm y))
    (fun y↦H 0 (e.symm y)-amp (e.symm y) • plainH (e.symm y)) hf
    (fun y↦by simp only [W₀,Pi.smul_apply,one_mul]) (fun y↦by simp only [W₀,Pi.smul_apply,one_mul])
    rfl rfl oldLow visits (by
      intro y hy
      have hyO:=reads hy
      obtain ⟨r,i⟩:=first y hyO
      obtain ⟨dr,di⟩:=defect y hyO
      rw [materialChartPart_on_target e amp (target hyO)] at dr di
      exact ⟨by abel,by abel,r,i,dr,di⟩)
  have samples : e '' S₀⊆e.target := reads.trans target
  have final := ForcingJet.scale e.open_target samples (mag^2) normalized
  simpa only [cost,scale,total,one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg mag)] using final

#print axioms ReachedGaussianPartition.charged_return_atom_gram


theorem ReachedGaussianPartition.charged_return_atom_gram
    {L : Type*} [Fintype L] {Hh : L→Type*} {site : MixedPhysicalSite Key L n M}
    {owner : M→L} {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (angle : par.η<blockExponent stage/400000) {x : ℝ}
    (band : x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (order p J ℓ : ℕ) (C : ℝ)
    (j : Fin (R i.val).packet.count) (c : ↥(R i.val).active)
    (u : OffsetPos) (bumps : E₀.PhysicalBumps R u) (scaleSmall : (site.scale:ℝ)≤1)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l : Fin atoms.count)
    (jac : ℝ) (jacNN : 0≤jac)
    (admitted:E₀.admitsBand R order par x site.amplitude i j)
    (cutEq:(R i.val).ground.cut=physicalGroundCutoff n)
    (floor cap:ℝ) (floorPos:0<floor)
    (gaussian:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
    (fee solution : Fin (ℓ+1)→ℝ) (feeNN : ∀ p,0≤fee p) (solNN : ∀ p,0≤solution p)
    (initial P₀ nominal firstCost projectionCost freq : ℝ)
    (init : 0≤initial) (p0 : 0≤P₀) (nomNN:0≤nominal) (f0 : 0≤firstCost) (pr0 : 0≤projectionCost)
    {O : Set X} (op : IsOpen O) (observed : O⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (visible : O⊆(R i.val).packet.window) (inside : Metric.closedBall c.val (u:ℝ)⊆O)
    (F H : ℕ→M→Y) (plainF plainH : M→Y) :
    let h:=site.amplitude
    let e:=site.chart (owner i.val)
    let P:=(R i.val).packet
    let d:OffsetPos:=⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let b:=registeredPrimaryWidth d
    let K:=Metric.closedBall c.val (2*((d:ℝ)/(h^par.β)))
    let S₀:=e.symm '' K
    let ref:=E₀.gaussian R order i
    let Q:=powerGaussianFamily ref (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let θ:=atoms.point l
    let old:=(Q.plan j).family d c.val
    let ξ:=((Q.menu j).mark θ ((d:ℝ),c.val)).frequency
    let amp:=E₀.amplitude R i
    let mag:=Real.sqrt (atoms.weight l)*Real.sqrt
      (jac*(P.density j:ℝ)*max 0 (E₀.actualStrength R order p C i j d c.val))
    let prim:=E₀.chargedBandPrimary R order p C par band i j d jac c.val
    let W:=atoms.weightField prim (fun _↦(d:ℝ)^2)
    let k:=8*(J+1)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale:=(2:ℝ)^(k+1)*(max 1 A)
    let total := revisitBase par fee solution initial (scale*P₀)
    let cost := mag^2*(visitOrderMass J
      (matchedVelocityPrice k (max (scale*nominal) total) (2*total+(firstCost+projectionCost)) freq) *
      h^incomingExponent par)
    (d:ℝ)≤Real.sqrt (h^blockExponent stage) → (b:ℝ)≤1 →
    (b:ℝ)/(h^par.β)≤(u:ℝ)/8 → ‖ξ‖≤freq →
    (∀ q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F q.val) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (H q.val) ∧
      tsupport (F q.val)⊆S₀ ∧ tsupport (H q.val)⊆S₀) →
    SlowPair k b c.val ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal →
    (∀ q:Fin (ℓ+1),SlowPair k b c.val ξ O (F q.val∘(e.symm:X→M)) (H q.val∘(e.symm:X→M))
      (P₀*revisitBill par fee solution h initial q)) →
    (∀ y∈O,
      ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024)) →
    (∀ y∈O,
      ‖F 0 (e.symm y)-materialChartPart e amp y • plainF (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖H 0 (e.symm y)-materialChartPart e amp y • plainH (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) →
    ∃ (V:QuarticWeight n M) (a:Fin V.count),
      V.count=1 ∧ V.wavelength a=(d:ℝ)^2 ∧
      V.realField a=∑ t∈Finset.range (ℓ+1),mag • F t ∧
      V.imagField a=∑ t∈Finset.range (ℓ+1),mag • H t ∧
      tsupport (V.realField a)⊆S₀ ∧ tsupport (V.imagField a)⊆S₀ ∧
      ForcingJet J b e.target (e '' S₀) (chartTensorField e (gramChange (W:=W) (U:=V) l a)) cost :=
  E₀.charged_return_atom_gram_from R (E₀.initialTarget R) i par angle
    (by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos])
    order p J ℓ C j c u bumps scaleSmall atoms l jac jacNN admitted cutEq
    fee solution feeNN solNN initial P₀ nominal firstCost projectionCost freq init p0 nomNN f0 pr0
    op observed visible inside F H plainF plainH


/-- Sum the actual quadrature weights on each thin lattice center before
counting centers. Rotations and atoms are never charged as extra centers. -/
set_option backward.isDefEq.respectTransparency false in
theorem ReachedGaussianPartition.charged_return_mass_occupancy_from
    {L : Type*} [Fintype L] [DecidableEq L] {Hh : L→Type*}
    {site : MixedPhysicalSite Key L n M} {owner : M→L}
    {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (order p : ℕ) (densityFee : ℝ) (fees : ℕ→ℝ×ℝ)
    (w v d step : OffsetPos) (bumps : E₀.PhysicalBumps R w)
    (whole : ∀ x:M,E₀.width x≤16*(w:ℝ))
    (wide:(d:ℝ)≤v) (mesh:(step:ℝ)≤d)
    (haloWidth : 2*((d:ℝ)/(site.amplitude^par.β))≤(w:ℝ))
    (sheets : ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap : ℝ≥0)
    (massBound : ∀ i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound : ∀ i:↥E₀.labels,∀j:Fin (R i.val).packet.count,((R i.val).packet.density j:ℝ)≤sheetCap)
    (J : ℕ)
    (source : ∀ i:↥E₀.labels,∀ a:Fin (R i.val).packet.count,∀ k≤p,
      WeightedJetBound (J-k) v (E₀.equation R i).domain
        (fun y↦(v:ℝ)^k • (E₀.sharedTargetsFrom R first order densityFee k).densityRead R E₀ order k densityFee i a y)
        (fees k).2) :
    let Station := Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let center := fun a:Station↦physicalLatticeSite (step:ℝ) a.2.2.val
    let halo := 2*((d:ℝ)/(site.amplitude^par.β))
    let jac := ((step:ℝ)/(d:ℝ))^n
    ∀ (atoms:∀ a:Station,OriginalAngularAtoms (E₀.gaussian R order a.1).law₀)
      (realized:Station→Prop),
    ∀ target : (∀ a,realized a→Metric.closedBall (center a) halo ⊆(site.chart (owner a.1.val)).target),
    let S := fun a:Station↦ if realized a then (site.chart (owner a.1.val)).symm '' Metric.closedBall (center a) halo else ∅
    let Atom := Σ a:Station,Fin (atoms a).count
    let mass := fun a:Atom↦(atoms a.1).weight a.2 *
      (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0 (E₀.actualStrengthFrom R first order p densityFee a.1.1 a.1.2.1 d (center a.1)))
    let unit := (massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees
    let H := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*unit
    (∀ a,0≤mass a) ∧ 0≤H ∧ ∀ x:M,(∑ a:Atom with x∈S a.1, |mass a|)≤H*site.amplitude^(-(n:ℝ)*par.β) := by
  classical
  intro Station center halo jac atoms realized target S Atom mass unit H
  let h:=site.amplitude
  have hp:0<h:=site.positive
  have βp:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have β1:h^par.β≤1:=Real.rpow_le_one hp.le site.small par.beta_pos.le
  have jacNN:0≤jac:=pow_nonneg (div_nonneg step.property.le d.property.le) _
  have feeNN : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have massNN (a:Atom):0≤mass a := by
    dsimp only [mass]
    exact mul_nonneg ((atoms a.1).positive a.2).le (mul_nonneg
      (mul_nonneg jacNN ((R a.1.1.val).packet.density a.1.2.1).property) (le_max_left _ _))
  have unitNN : 0≤unit := mul_nonneg (mul_nonneg massCap.property sheetCap.property) feeNN
  have D (a:Station) : max 0 (E₀.actualStrengthFrom R first order p densityFee a.1 a.2.1 d (center a))≤
      physicalDensityPolynomialFee p 0 fees := by
    have cIn := ((E₀.buffer a.1.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.2.property)).1
    let coeff := fun j:ℕ↦(E₀.sharedTargetsFrom R first order densityFee j).densityRead R E₀ order j densityFee a.1 a.2.1 (center a)
    have scale: (d:ℝ)/(v:ℝ)≤1 := (div_le_one v.property).mpr wide
    have term (j:Fin (p+1)) : (d:ℝ)^j.val*coeff j.val≤|(fees j.val).2| := by
      have price : |(v:ℝ)^j.val*coeff j.val|≤(fees j.val).2 := by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coeff] using
          (source a.1 a.2.1 j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) (center a) cIn
      calc
        _ ≤ |(d:ℝ)^j.val*coeff j.val| := le_abs_self _
        _ = ((d:ℝ)/(v:ℝ))^j.val*|(v:ℝ)^j.val*coeff j.val| := by
          rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos v.property,div_pow]
          field_simp [pow_ne_zero j.val v.property.ne'] <;> ring
        _ ≤ |(v:ℝ)^j.val*coeff j.val| :=
          mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le v.property.le) scale)
        _ ≤ _ := price.trans (le_abs_self _)
    apply max_le feeNN
    simpa only [ReachedGaussianPartition.actualStrengthFrom,physicalDensityPolynomialFee,coeff,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>term j)
  have stationPrice (v:Station) : (∑ l:Fin (atoms v).count,mass ⟨v,l⟩)≤jac*unit := by
    let density:=((R v.1.val).packet.density v.2.1:ℝ)
    let a:=max 0 (E₀.actualStrengthFrom R first order p densityFee v.1 v.2.1 d (center v))
    have dNN : 0≤density := ((R v.1.val).packet.density v.2.1).property
    have q : (∑ l,(atoms v).weight l)≤(massCap:ℝ) := (atoms v).mass.le.trans (massBound v.1)
    change (∑ l,(atoms v).weight l*(jac*density*a))≤_
    rw [←Finset.sum_mul]
    calc
      _ ≤ (massCap:ℝ)*(jac*density*a) :=
        mul_le_mul_of_nonneg_right q (mul_nonneg (mul_nonneg jacNN dNN) (le_max_left _ _))
      _ ≤ (massCap:ℝ)*(jac*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (sheetBound v.1 v.2.1) jacNN) (D v) (le_max_left _ _) (by positivity))
          massCap.property
      _ = jac*unit := by dsimp only [unit]; ring
  refine ⟨massNN,(by dsimp only [H]; positivity),?_⟩
  intro y
  let origin:=fun i:L↦site.chart i y
  let count := E₀.enlarged_cluster_grid_count R (w:ℝ) bumps whole sheets 1 counted step origin
    halo (by dsimp only [halo]; positivity) haloWidth
  have nearStation (a:Station) (hy:y∈S a) : dist (center a) (origin (owner a.1.val))≤halo := by
    by_cases chosen:realized a
    · have inImage : y∈(site.chart (owner a.1.val)).symm '' Metric.closedBall (center a) halo := by
        simpa only [S,if_pos chosen] using hy
      obtain ⟨z,hz,rfl⟩ := inImage
      change dist (center a) ((site.chart (owner a.1.val)) ((site.chart (owner a.1.val)).symm z))≤halo
      rw [(site.chart (owner a.1.val)).right_inv (target a chosen hz),dist_comm]
      exact Metric.mem_closedBall.mp hz
    · exfalso
      simpa only [S,if_neg chosen,Set.mem_empty_iff_false] using hy
  let N := (materialClusterRoomPrice (n:=n) M L*sheets:ℕ)
  have count' :
      ((Finset.univ.filter fun a:Σi:↥E₀.labels,E₀.chargedGridIndex R i step×Fin 1 =>
        dist (center ⟨a.1,a.2.1⟩) (origin (owner a.1.val))≤halo).card:ℝ)≤
          (N:ℝ)*(2*(halo/(step:ℝ))+5)^n := by
    simpa only [N,mul_one] using count
  let neib := Finset.univ.filter fun a:Σi:↥E₀.labels,E₀.chargedGridIndex R i step×Fin 1 =>
    dist (center ⟨a.1,a.2.1⟩) (origin (owner a.1.val))≤halo
  have pay (a:Station) : (∑ l:Fin (atoms a).count, if y∈S a then mass ⟨a,l⟩ else 0) ≤
      if dist (center a) (origin (owner a.1.val))≤halo then jac*unit else 0 := by
    by_cases yes:y∈S a
    · simpa only [if_pos yes,if_pos (nearStation a yes)] using stationPrice a
    · simpa only [if_neg yes,Finset.sum_const_zero] using
        (show 0≤(if dist (center a) (origin (owner a.1.val))≤halo then jac*unit else 0) from
          by split <;> positivity)
  have counts :
      (∑ a:Station, if dist (center a) (origin (owner a.1.val))≤halo then jac*unit else 0) =
        (neib.card:ℝ)*(jac*unit) := by
    calc
      _ = ∑ a:Σ i:↥E₀.labels,E₀.chargedGridIndex R i step×Fin 1,
          if dist (center ⟨a.1,a.2.1⟩) (origin (owner a.1.val))≤halo then jac*unit else 0 := by
        simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Fin.sum_univ_one]
      _ = ∑ _a∈neib,jac*unit := by rw [neib,Finset.sum_filter]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have size :
      (2*(halo/(step:ℝ))+5)*((step:ℝ)/(d:ℝ))≤9*h^(-par.β) := by
    have m1 : (step:ℝ)/(d:ℝ)≤1 := (div_le_one d.property).mpr mesh
    have inv1 : 1≤(h^par.β)⁻¹ := (one_le_inv₀ βp).mpr β1
    rw [Real.rpow_neg hp.le]
    have eq : (2*(halo/(step:ℝ))+5)*((step:ℝ)/(d:ℝ)) =
        4*(h^par.β)⁻¹+5*((step:ℝ)/(d:ℝ)) := by
      dsimp only [halo,h]
      field_simp [step.property.ne',d.property.ne',βp.ne'] <;> ring
    linarith only [eq,m1,inv1]
  calc
    (∑ a:Atom with y∈S a.1, |mass a|) =
        ∑ a:Station,∑ l:Fin (atoms a).count, if y∈S a then mass ⟨a,l⟩ else 0 := by
      rw [Finset.sum_filter,Fintype.sum_sigma]
      simp only [abs_of_nonneg (massNN _)]
    _ ≤ (neib.card:ℝ)*(jac*unit) :=
      (Finset.sum_le_sum (s:=Finset.univ) (fun a _=>pay a)).trans_eq counts
    _ ≤ (N:ℝ)*(2*(halo/(step:ℝ))+5)^n*(jac*unit) :=
      mul_le_mul_of_nonneg_right count' (mul_nonneg jacNN unitNN)
    _ = (N:ℝ)*(((2*(halo/(step:ℝ))+5)*((step:ℝ)/(d:ℝ)))^n)*unit := by
      dsimp only [jac]; rw [mul_pow]; ring
    _ ≤ (N:ℝ)*(9*h^(-par.β))^n*unit :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by dsimp only [halo]; positivity) size n) (Nat.cast_nonneg _)) unitNN
    _ = H*h^(-(n:ℝ)*par.β) := by
      dsimp only [H,N,h]
      rw [mul_pow,←Real.rpow_mul_natCast hp.le,show -par.β*(n:ℝ)=-(n:ℝ)*par.β by ring]
      ring

#print axioms ReachedGaussianPartition.charged_return_mass_occupancy

theorem ReachedGaussianPartition.charged_return_mass_occupancy
    {L : Type*} [Fintype L] [DecidableEq L] {Hh : L→Type*}
    {site : MixedPhysicalSite Key L n M} {owner : M→L}
    {stress : VG≃ₗ[ℝ]SymmetricSquare X} {met : VG≃L[ℝ]StrongDual ℝ VG}
    {law : ∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body : ∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x:M, OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (order p : ℕ) (densityFee : ℝ) (fees : ℕ→ℝ×ℝ)
    (w d step : OffsetPos) (bumps : E₀.PhysicalBumps R w)
    (whole : ∀ x:M,E₀.width x≤16*(w:ℝ))
    (wide:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (haloWidth : 2*((d:ℝ)/(site.amplitude^par.β))≤(w:ℝ))
    (sheets : ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap : ℝ≥0)
    (massBound : ∀ i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound : ∀ i:↥E₀.labels,∀j:Fin (R i.val).packet.count,((R i.val).packet.density j:ℝ)≤sheetCap)
    (J : ℕ)
    (source : ∀ i:↥E₀.labels,∀ a:Fin (R i.val).packet.count,∀ k≤p,
      WeightedJetBound (J-k) w (E₀.equation R i).domain
        (fun y↦(w:ℝ)^k • (E₀.sharedTargets R order densityFee k).densityRead R E₀ order k densityFee i a y)
        (fees k).2) :
    let Station := Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let center := fun a:Station↦physicalLatticeSite (step:ℝ) a.2.2.val
    let halo := 2*((d:ℝ)/(site.amplitude^par.β))
    let jac := ((step:ℝ)/(d:ℝ))^n
    ∀ (atoms:∀ a:Station,OriginalAngularAtoms (E₀.gaussian R order a.1).law₀)
      (realized:Station→Prop),
    ∀ target : (∀ a,realized a→Metric.closedBall (center a) halo ⊆(site.chart (owner a.1.val)).target),
    let S := fun a:Station↦ if realized a then (site.chart (owner a.1.val)).symm '' Metric.closedBall (center a) halo else ∅
    let Atom := Σ a:Station,Fin (atoms a).count
    let mass := fun a:Atom↦(atoms a.1).weight a.2 *
      (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0 (E₀.actualStrength R order p densityFee a.1.1 a.1.2.1 d (center a.1)))
    let unit := (massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees
    let H := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*unit
    (∀ a,0≤mass a) ∧ 0≤H ∧ ∀ x:M,(∑ a:Atom with x∈S a.1, |mass a|)≤H*site.amplitude^(-(n:ℝ)*par.β) :=
  E₀.charged_return_mass_occupancy_from R (E₀.initialTarget R) par order p densityFee fees
    w w d step bumps whole wide mesh haloWidth sheets counted massCap sheetCap massBound sheetBound J source


/-- Transfer the priced Gram terms from their original owner charts and
sum only their active thin supports. Each term's exact squared mass stays
in the estimate; no floor is inserted by the owner transfer. -/
set_option backward.isDefEq.respectTransparency false in
theorem charged_gram_owner_sum {L I : Type*} [Fintype L] [DecidableEq L] [Fintype I]
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (angle : par.η<blockExponent stage/400000) (J : ℕ)
    (site : MixedPhysicalSite Key L n M) (owner:I→L)
    (W U:I→QuarticWeight n M) (j:∀ a,Fin (W a).count) (l:∀ a,Fin (U a).count)
    (sw:∀ a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((W a).imagField (j a)))
    (su:∀ a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((U a).imagField (l a)))
    (support:I→Set M)
    (closed:∀ a,IsClosed (support a)) (inside:∀ a,support a⊆site.window (owner a))
    (earlier:∀ a,tsupport ((W a).realField (j a))⊆support a ∧ tsupport ((W a).imagField (j a))⊆support a)
    (later:∀ a,tsupport ((U a).realField (l a))⊆support a ∧ tsupport ((U a).imagField (l a))⊆support a)
    (b:OffsetPos) (short:(b:ℝ)≤1) (mass:I→ℝ) (massNN:∀ a,0≤mass a)
    (H budget:ℝ) (hNN:0≤H) (budgetNN:0≤budget)
    (counted:∀ x:M,(∑ a:I with x∈support a,|mass a|)≤budget*site.amplitude^(-(n:ℝ)*par.β))
    (rows:∀ a,let e:=site.chart (owner a)
      ForcingJet J b e.target (e '' support a)
        (chartTensorField e (gramChange (W:=W a) (U:=U a) (j a) (l a)))
        (mass a*(H*site.amplitude^incomingExponent par))) :
    ∀ o:L,let e:=site.chart o
      ForcingJet J b e.target (site.obs o)
        (fun z↦∑ a:I,chartTensorField e (gramChange (W:=W a) (U:=U a) (j a) (l a)) z)
        ((budget*(forcingTransitionPrice (site.transition J) J*H))*
          site.amplitude^(3*blockExponent stage/8192)) := by
  classical
  intro o e
  let h:=site.amplitude
  let T:=fun a↦gramChange (W:=W a) (U:=U a) (j a) (l a)
  let f:=fun a↦chartTensorField e (T a)
  let tr:=forcingTransitionPrice (site.transition J) J
  let power:=H*h^incomingExponent par
  let cap:=budget*(tr*H)
  have trNN:0≤tr:=transport_price_nn site J
  have powNN : 0≤power := mul_nonneg hNN (Real.rpow_nonneg site.positive.le _)
  have cNN : 0≤cap := mul_nonneg budgetNN (mul_nonneg trNN hNN)
  have hp : 0<h:=site.positive
  have he:e∈maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have all (a:I) := gram_change_chart (j a) (l a) (sw a) (su a) e he (support a) (closed a) (earlier a) (later a)
  have smooth : ContDiffOn ℝ ∞ (fun z↦∑ a:I,f a z) e.target := ContDiffOn.sum (fun a _↦(all a).1)
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg cNN (Real.rpow_nonneg site.positive.le _),?_⟩
  intro k hk z hz
  have ht:z∈e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have atPoint (a:I) (_:a∈(Finset.univ:Finset I)) : ContDiffAt ℝ k (f a) z :=
    ((all a).1.contDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply atPoint]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg b.property.le _)).trans
  rw [Finset.mul_sum]
  have each (a:I) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ k (f a) z‖ ≤ (if e.symm z∈support a then |mass a| else 0)*(tr*power) := by
    by_cases live:e.symm z∈support a
    · rw [if_pos live,abs_of_nonneg (massNN a)]
      have price := rows a
      have paid := owner_tensor_price site (owner a) o (T a) short z hz (inside a live)
        (show ForcingJet J b (site.chart (owner a)).target
          {site.chart (owner a) (e.symm z)} (chartTensorField (site.chart (owner a)) (T a)) (mass a*power) from
          ⟨price.smooth,price.budget.1,price.budget.2.1,fun r hr y hy↦ by
            rw [mem_singleton_iff.mp hy]
            exact price.budget.2.2 r hr _ ⟨e.symm z,live,rfl⟩⟩) k hk
      exact paid.trans_eq (by dsimp only [tr,power]; ring)
    · have zero := (all a).2 z ht live
      rw [(zero.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero,if_neg live,zero_mul]
  calc
    _ ≤ ∑ a:I,(if e.symm z∈support a then |mass a| else 0)*(tr*power) :=
      Finset.sum_le_sum fun a _↦each a
    _ = (∑ a:I with e.symm z∈support a, |mass a|)*(tr*power) := by rw [←Finset.sum_mul,Finset.sum_filter]
    _ ≤ budget*h^(-(n:ℝ)*par.β)*(tr*power) :=
      mul_le_mul_of_nonneg_right (counted (e.symm z)) (mul_nonneg trNN powNN)
    _ = cap*(h^incomingExponent par*h^(-(n:ℝ)*par.β)) := by dsimp only [cap,power]; ring
    _ ≤ _ := by
      rw [←Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp site.small (visit_sum_margin par angle)) cNN

#print axioms charged_gram_owner_sum






/-- Actual per-atom native returns, including the silent far atoms, on
one retuned clock. The true angular weights are charged once, using the
predecessor density and the thin support of the very same placed slots. -/
theorem ReachedGaussianPartition.charged_retuned_owner_from_placed_visits
    {L:Type*} [Fintype L] [DecidableEq L] {Hh:L→Type*}
    {site:MixedPhysicalSite Key L n M} {owner:M→L}
    {stress:VG≃ₗ[ℝ]SymmetricSquare X} {met:VG≃L[ℝ]StrongDual ℝ VG}
    {law:∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) stress met (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (angle:par.η<blockExponent stage/400000)
    {x:ℝ} (coarse:blockExponent stage≤x) (order p J ℓ sourceGrade:ℕ)
    (C:ℝ) (fees:ℕ→ℝ×ℝ) (u v step:OffsetPos) (bumps:E₀.PhysicalBumps R u)
    (scaleSmall:(site.scale:ℝ)≤1)
    (whole:∀y:M,E₀.width y≤16*(u:ℝ))
    (collar:∀i:↥E₀.labels,
      Metric.ball (R i.val).center (8*(u:ℝ))⊆
        CenteredGaussianMenu.sourceInterior site (owner i.val) ∩ (R i.val).packet.window)
    (sheets:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap:ℝ≥0) (massBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,((R i.val).packet.density a:ℝ)≤sheetCap)
    (source:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,∀k≤p,
      WeightedJetBound (sourceGrade-k) v (E₀.equation R i).domain
        (fun y=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order C k).densityRead R E₀ order k C i a y)
        (fees k).2)
    (admitted:∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x site.amplitude i a)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (fee solution:Fin (ℓ+1)→ℝ) (feeNN:∀q,0≤fee q) (solNN:∀q,0≤solution q)
    (initial P₀ nominal firstCost projectionCost freq:ℝ)
    (init:0≤initial) (p0:0≤P₀) (nomNN:0≤nominal) (f0:0≤firstCost) (pr0:0≤projectionCost) :
    let h:=site.amplitude
    let d:OffsetPos:=⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let b:=registeredPrimaryWidth d
    let Station:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let center:=fun a:Station=>physicalLatticeSite (step:ℝ) a.2.2.val
    let own:=fun a:Station=>owner a.1.val
    let keep:=fun a:Station=>center a∈Metric.closedBall (R a.1.val).center (6*(u:ℝ))
    let O:=fun a:Station=>Metric.ball (R a.1.val).center (8*(u:ℝ))
    let halo:=2*((d:ℝ)/(h^par.β))
    let support:=fun a:Station=>if keep a then (site.chart (own a)).symm '' Metric.closedBall (center a) halo else ∅
    let jac:=((step:ℝ)/(d:ℝ))^n
    let prim:=fun a:Station=>E₀.chargedBandPrimaryAtExponent R first order p C par coarse
      a.1 a.2.1 d jac (center a)
    let k:=8*(J+1)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale:=(2:ℝ)^(k+1)*(max 1 A)
    let total:=revisitBase par fee solution initial (scale*P₀)
    let H:=visitOrderMass J
      (matchedVelocityPrice k (max (scale*nominal) total) (2*total+(firstCost+projectionCost)) freq)
    let budget:=((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
      ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)
    (d:ℝ)≤Real.sqrt (h^blockExponent stage) → (d:ℝ)≤v → (step:ℝ)≤d →
    (b:ℝ)≤1 → (b:ℝ)/(h^par.β)≤(u:ℝ)/8 →
    ∀ (atoms:∀ a:Station,OriginalAngularAtoms (E₀.gaussian R order a.1).law₀),
    let Address:=Σ a:Station,Fin (atoms a).count
    let original:=fun a:Address=>(atoms a.1).weightField (prim a.1) (fun _=>(d:ℝ)^2)
    let mag:=fun a:Address=>Real.sqrt ((atoms a.1).weight a.2)*
      Real.sqrt (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0
        (E₀.actualStrengthFrom R first order p C a.1.1 a.1.2.1 d (center a.1)))
    ∀ (F D:Address→ℕ→M→Y) (plainF plainD:Address→M→Y),
    (∀a:Address,keep a.1 →
      let G:=E₀.gaussian R order a.1.1
      let Q:=powerGaussianFamily G (2*par.β/x)
        (physical_band_radius_above_coarse par coarse).1 (physical_band_radius_above_coarse par coarse).2.1
      let θ:=(atoms a.1).point a.2
      let c:=center a.1
      let old:=(Q.plan a.1.2.1).family d c
      let ξ:=((Q.menu a.1.2.1).mark θ ((d:ℝ),c)).frequency
      let e:=site.chart (own a.1)
      let α:=materialChartPart e (E₀.amplitude R a.1.1)
      ‖ξ‖≤freq ∧
        (∀q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F a q.val) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (D a q.val) ∧
          tsupport (F a q.val)⊆support a.1 ∧ tsupport (D a q.val)⊆support a.1) ∧
        SlowPair k b c ξ (O a.1) (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal ∧
        (∀q:Fin (ℓ+1),SlowPair k b c ξ (O a.1) (F a q.val∘(e.symm:X→M)) (D a q.val∘(e.symm:X→M))
          (P₀*revisitBill par fee solution h initial q)) ∧
        (∀ y∈O a.1,
          ‖plainF a (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
          ‖plainD a (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024)) ∧
        (∀ y∈O a.1,
          ‖F a 0 (e.symm y)-α y • plainF a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
          ‖D a 0 (e.symm y)-α y • plainD a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024))) →
    ∃ (replacement:Address→QuarticWeight n M) (slot:∀a,Fin (replacement a).count),
      (∀a,(replacement a).count=1 ∧ (replacement a).wavelength (slot a)=(d:ℝ)^2 ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement a).imagField (slot a)) ∧
        tsupport ((replacement a).realField (slot a))⊆support a.1 ∧
        tsupport ((replacement a).imagField (slot a))⊆support a.1 ∧
        (keep a.1 →
          ((replacement a).realField (slot a)=∑q∈Finset.range (ℓ+1),mag a • F a q) ∧
          ((replacement a).imagField (slot a)=∑q∈Finset.range (ℓ+1),mag a • D a q))) ∧
      ∀o:L,let e:=site.chart o
        ForcingJet J b e.target (site.obs o)
          (fun z=>∑a:Address,chartTensorField e
            (gramChange (W:=original a) (U:=replacement a) a.2 (slot a)) z)
          ((budget*(forcingTransitionPrice (site.transition J) J*H))*h^(3*blockExponent stage/8192)) := by
  classical
  intro h d b Station center own keep O halo support jac prim k A scale total H budget
    width dw mesh short thin atoms Address original mag F D plainF plainD node
  have βp:0<h^par.β:=Real.rpow_pos_of_pos site.positive _
  have ds:(d:ℝ)≤b:=by
    apply (sq_le_sq₀ d.property.le b.property.le).mp
    rw [registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have thinHalo:halo≤(u:ℝ):=by
    dsimp only [halo]
    have comp: (d:ℝ)/(h^par.β)≤(u:ℝ)/8:=
      (div_le_div_of_nonneg_right ds βp.le).trans thin
    linarith only [comp,u.property]
  have inBall (a:Station) (ha:keep a):Metric.closedBall (center a) (u:ℝ)⊆O a:=by
    intro y hy
    have h₁:=Metric.mem_closedBall.mp hy
    have h₂:=Metric.mem_closedBall.mp ha
    exact Metric.mem_ball.mpr ((dist_triangle y (center a) (R a.1.val).center).trans_lt
      (by linarith only [h₁,h₂,u.property]))
  have reading (a:Station) (ha:keep a) :
      Metric.closedBall (center a) halo⊆CenteredGaussianMenu.sourceInterior site (own a):=
    ((Metric.closedBall_subset_closedBall thinHalo).trans (inBall a ha)).trans
      ((collar a.1).trans inter_subset_left)
  have target (a:Station) (ha:keep a) :Metric.closedBall (center a) halo⊆(site.chart (own a)).target:=
    fun y hy=>(interior_subset (reading a ha hy)).1
  have owned (a:Station) :support a⊆site.window (own a):=by
    by_cases ha:keep a
    · rw [support,if_pos ha]
      rintro _ ⟨y,hy,rfl⟩
      exact (interior_subset (reading a ha hy)).2
    · rw [support,if_neg ha]
      exact empty_subset _
  have closed (a:Station) :IsClosed (support a):=by
    by_cases ha:keep a
    · rw [support,if_pos ha]
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((site.chart (own a)).continuousOn_symm.mono (target a ha))).isClosed
    · rw [support,if_neg ha]
      exact isClosed_empty
  have live (a:Station) : center a∈(R a.1.val).active:=
    ((E₀.buffer a.1.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.2.property)).1
  have clean (a:Address) : ContMDiff IM 𝓘(ℝ,Y) ∞ ((original a).imagField a.2):=
    ((atoms a.1).positions (prim a.1)).imagSmooth a.2
  have prior (a:Address) :
      tsupport ((original a).realField a.2)⊆support a.1 ∧ tsupport ((original a).imagField a.2)⊆support a.1:=by
    by_cases ha:keep a.1
    · let K:=E₀.chargedGridBody R order par (x:=x) site.positive a.1.1 a.1.2.1 (center a.1)
      have row:=E₀.charged_grid_position_body_at_exponent R first order p C par coarse site.positive
        a.1.1 a.1.2.1 (admitted _ _) _ (live a.1) jac (atoms a.1) a.2
      have ballFit :K⊆Metric.closedBall (center a.1) halo:=by
        intro y hy
        have hy₀:y∈primaryCutoffBody
            (fun w:X=>physicalGroundCutoff n ((h^par.β) • w)) (center a.1) d:=by
          have old:y∈primaryCutoffBody
              (fun w:X=>(R a.1.1.val).ground.cut ((h^par.β) • w)) (center a.1) d:=hy.1
          rwa [cut] at old
        exact charged_ground_thin_support (center a.1) d βp hy₀
      rw [support,if_pos ha]
      exact ⟨row.2.2.1.trans (image_mono ballFit),row.2.2.2.1.trans (image_mono ballFit)⟩
    · have zero:=E₀.far_charged_material_return_zero_from R first a.1.1 order p ℓ C par coarse site.small
        u bumps scaleSmall a.1.2.1 (cut _) (admitted _ _) _ (live a.1) jac (atoms a.1) a.2 thin ha
      change tsupport (((atoms a.1).positions (prim a.1)).realPosition a.2)⊆_ ∧
        tsupport (((atoms a.1).positions (prim a.1)).imagPosition a.2)⊆_
      rw [zero.1,zero.2.1,tsupport_zero,tsupport_zero]
      exact ⟨empty_subset _,empty_subset _⟩
  let mass:=fun a:Address=>(atoms a.1).weight a.2 *
    (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*
      max 0 (E₀.actualStrengthFrom R first order p C a.1.1 a.1.2.1 d (center a.1)))
  have massPaid:=E₀.charged_return_mass_occupancy_from R first par order p C fees u v d step
    bumps whole dw mesh thinHalo sheets counted massCap sheetCap massBound sheetBound sourceGrade source atoms keep target
  have Hnn:0≤H:=by dsimp only [H,visitOrderMass,visitGramPrice]; positivity
  have per(a:Address):∃(V:QuarticWeight n M)(l:Fin V.count),
      V.count=1 ∧ V.wavelength l=(d:ℝ)^2 ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField l) ∧
      tsupport (V.realField l)⊆support a.1 ∧ tsupport (V.imagField l)⊆support a.1 ∧
      (keep a.1 →
        (V.realField l=∑q∈Finset.range (ℓ+1),mag a • F a q) ∧
        (V.imagField l=∑q∈Finset.range (ℓ+1),mag a • D a q)) ∧
      let e:=site.chart (own a.1)
      ForcingJet J b e.target (e '' support a.1)
        (chartTensorField e (gramChange (W:=original a) (U:=V) a.2 l)) (mass a*(H*h^incomingExponent par)):=by
    by_cases ha:keep a.1
    · obtain ⟨fBound,supp,oldPair,visits,start,projected⟩:=node a ha
      have placed:=E₀.charged_return_atom_gram_from R first a.1.1 par angle coarse order p J ℓ C
        a.1.2.1 ⟨center a.1,live a.1⟩ u bumps scaleSmall (atoms a.1) a.2 jac
        (pow_nonneg (div_nonneg step.property.le d.property.le) _) (admitted _ _) (cut _)
        fee solution feeNN solNN initial P₀ nominal firstCost projectionCost freq init p0 nomNN f0 pr0
        (O:=O a.1) Metric.isOpen_ball ((collar a.1.1).trans inter_subset_left)
        ((collar a.1.1).trans inter_subset_right) (inBall a.1 ha) (F a) (D a) (plainF a) (plainD a)
      obtain ⟨V,l,count,wave,rf,im,rs,is,paid⟩:=placed width short thin fBound
        (fun q=>by simpa only [support,if_pos ha] using supp q) oldPair visits start projected
      have smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField l):=by
        rw [im]
        exact ContMDiff.sum (fun q hq=>
          ((supp ⟨q,Finset.mem_range.mp hq⟩).2.1).const_smul _)
      have gainEq:
          (Real.sqrt ((atoms a.1).weight a.2)*Real.sqrt
            (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0
              (E₀.actualStrengthFrom R first order p C a.1.1 a.1.2.1 d (center a.1))))^2=mass a:=by
        rw [mul_pow,Real.sq_sqrt ((atoms a.1).positive a.2).le,Real.sq_sqrt]
        · rfl
        · dsimp only [jac]; positivity
      refine ⟨V,l,count,wave,smooth,?_,?_,fun _=>⟨rf,im⟩,?_⟩
      · simpa only [support,if_pos ha] using rs
      · simpa only [support,if_pos ha] using is
      · rw [gainEq] at paid
        simpa only [support,if_pos ha,original,prim,H,k,A,scale,total,own,halo] using paid
    · let V:QuarticWeight n M:=⟨1,0,fun _=>0,fun _=>0,contMDiff_const,fun _=>contMDiff_const,fun _=>(d:ℝ)^2⟩
      let l:Fin V.count:=0
      have ns:tsupport (V.realField l)⊆support a.1 ∧ tsupport (V.imagField l)⊆support a.1:=by
        simp only [V,tsupport_zero,empty_subset,and_self]
      let e:=site.chart (own a.1)
      have he:=original_mixed_chart_maximal (site:=site) (own a.1)
      have state:=gram_change_chart a.2 l (clean a) (show ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField l) from contMDiff_const)
        e he (support a.1) (closed a.1) (prior a) ns
      have nn:0≤mass a*(H*h^incomingExponent par):=
        mul_nonneg (massPaid.1 a) (mul_nonneg Hnn (Real.rpow_nonneg site.positive.le _))
      refine ⟨V,l,rfl,rfl,contMDiff_const,ns.1,ns.2,fun h=>False.elim (ha h),⟨state.1,state.1.of_le (by simp),nn,?_⟩⟩
      intro q hq y hy
      exfalso
      simpa only [support,if_neg ha,Set.image_empty,Set.mem_empty_iff_false] using hy
  choose replacement slot sameCount clock smooth realSupport imagSupport positions rows using per
  refine ⟨replacement,slot,fun a=>⟨sameCount a,clock a,smooth a,realSupport a,imagSupport a,positions a⟩,?_⟩
  exact charged_gram_owner_sum par angle J site (fun a:Address=>own a.1) original replacement (fun a=>a.2) slot
    clean smooth (fun a=>support a.1) (fun a=>closed a.1) (fun a=>owned a.1) prior
    (fun a=>⟨realSupport a,imagSupport a⟩) b short mass massPaid.1 H budget Hnn massPaid.2.1 massPaid.2.2 rows

end PaidWideOrdinaryOffsets

end SampledPureReturn

section RegisteredMixedCenterPlacement

open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)

/-- The two positive Gaussian moment tables serve every occupied solving cell.
Each mixed word reads its determinant on the same nodes that built the two
charged phase registers and their buffered covers. -/
theorem ReachedGaussianPartition.exists_registered_mixed_cell_draws [DecidableEq L] {I : Type*} [Fintype I] [DecidableEq I]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (widths : ∀ i, Eᵣ.width i ≤ 16*(w:ℝ)) (reserve : ℝ≥0) (hr : 0 < reserve)
    (strata : ∀ i : ↥Eᵣ.labels, RadialMomentStrata (arity i) degree slots reserve) :
    let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
    let e:=blockExponent stage
    let h₀:=site.amplitude
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo:=span*h₀^(e/2-par.β)
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Node:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Node=>owner a.2.1.val) center
      (fun a:Node=>(Rᵣ a.2.1.val).packet.window) halo
    h₀ ≤ entry →
    let Θ:=fun a:Node=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Node=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Node→I→StrongDual ℝ X) (rows:QuarticStratumTest Node→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Node,∀a,Θ a→StrongDual ℝ X)
      (wave:Node→ℝ) (fast:QuarticStratumTest Node→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Node),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Node:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        ∀(other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Node=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
        ∀(origins:L→X) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
          let occupied:=Finset.univ.filter fun a:Node=>∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
          ∀m:Node→₀ℤ,m∈integerPrimaryWords occupied 4 → 2≤m.support.card →
            ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→Node,
              (some sign,ℓ)∈registeredClusterTests zone ∧ quarticOccurrenceWord sign ℓ=m ∧
              (∀j,ℓ j∈m.support) ∧
              let test : QuarticStratumTest Node := (some sign,ℓ)
              mixed < |(nativeRegisteredPencilMatrix tensor (basis test) (rows test)
                (∑ a∈m.support,((m a:ℝ)*(fast test/wave a)) • freq test a (draw a))).det| := by
  classical
  intro entry e h₀ span halo b d Sites Node center zone low Θ μ roomCap cap
    basis rows ratio freq wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  obtain ⟨hn,hw,layouts⟩ := Eᵣ.charged_visible_radial_cell_words Rᵣ order p N sheets degree slots C par
    x band step spacing w widthEq within bumps wide siteSmall sheetBound cut rate value positive early admitted
    arity selected A δ fee tolerance hA hδ feeNN tol compare carried low
  obtain ⟨packets,single,passed,_⟩ := Eᵣ.registered_visible_radial_moment_grids Rᵣ w bumps widths
    step degree slots sheets reserve sheetBound arity selected hr strata halo hn hw basis rows ratio freq
    wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  refine ⟨packets,single,?_⟩
  intro other later index atoms prim U lay room ticket
  obtain ⟨src,cover,layout,visible⟩ := layouts packets other later
  refine ⟨src,cover,layout,?_⟩
  intro origins o idx active observed occupied m hm multiple
  obtain ⟨sg,letters,tested,word,retained⟩ := (visible origins o idx active observed m hm).2 multiple
  refine ⟨sg,letters,tested,word,retained,?_⟩
  simpa only [word] using passed sg letters tested

#print axioms ReachedGaussianPartition.exists_registered_mixed_cell_draws

/-- A carrier returned by the registered-band purchase gives the two physical
positions on the grid cutoff. The lower weights enter through their measured
velocity windows. The scalar inverse fees are fixed before the cell is chosen. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word
    {Idx F : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis Idx ℝ (StrongDual ℝ X))
    (basis : Module.Basis Idx ℝ F) (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (R : MixedInverseRates) (cost : MaterialGridKernelCosts) (m depth : ℕ)
    (origins : L → X) (b : {s:ℝ // 0<s}) (o : L) (idx : Fin n → ℤ)
    (label : (ℕ⊕ℕ) →₀ ℤ) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l∈label.support, |(label l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (cost.spectralFraction j dual basis R:ℝ)*Δ)
    (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^x) ≤ b)
    (source : MaterialGridCarrierSource (q:=q) site j dual basis R cost (m+3+depth) o label
      (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x Δ) :
    let N := m+3+depth
    let rates := (MaterialGridKernelCosts.rates basis R).buffered
    let fees := mixedUnitFees (κ:=ℕ⊕ℕ) (ι:=L) (q:=q) (M:=M) j dual basis rates m depth
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx ∘
      ((site.chart o).symm : X → M)
    let ell : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ word : MixedIntegerWord (ℕ⊕ℕ) L S F n q,
      MaterialGridWordReceipt site j dual basis R cost N origins b o idx label x Δ source word ∧
      ∀ (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (grade : Fin 3)
        (primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ z ∈ site.obs o, site.observedVelocityWindow U o N ell primary τ 0 z) →
        (1 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow V o N ell second τ 1 z) →
        (2 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow Z o N ell third τ 2 z) →
        let actual := word.prepaidMaterialCell j site U V Z grade mask N cut primary second third τ
        actual.sourcePlaced j (site.chart o) site.G m depth site.slope site.amplitude fees.1 fees.2 ∧
          (site.chart o).symm '' actual.body ⊆ tsupport (physicalGridMask site.atlas site.center site.scale
            origins b o idx) := by
  classical
  intro N rates fees cut mask ell
  obtain ⟨word,receipt⟩ := exists_materialGridWordReceipt site j dual basis R cost N origins b o idx label
    x Δ hd h1 mass size source
  refine ⟨word,receipt,?_⟩
  intro U V Z grade primary second third τ nonnegative first priorSecond priorThird actual
  have raw := receipt.raw
  have whereRead := receipt.origin
  subst o
  have narrow : site.amplitude^word.exponent ≤ 1 := by
    rw [receipt.exponent,←Real.sq_sqrt (Real.rpow_nonneg site.positive.le x)]
    simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) (fit.trans small) 2
  have outside (y : X) (hy : y ∈ word.domain) (off : y ∉ word.outerBody) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (receipt.maskSupport ⟨hy,h⟩))).eq_of_nhds
  have tables (z : X) (hz : z ∈ word.samples ∩ tsupport mask) :
      MixedCellPointTables word site U V Z grade N mask cut primary second third τ z := by
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b word.source idx := by
      rw [←receipt.samples]
      exact hz.1
    have obs := receipt.observed hz.1
    apply Nonempty.some
    apply word.observedGridPointTable site origins b idx N small (by rwa [receipt.exponent])
      raw.openDomain raw.inChart z (receipt.solving hz.1) inBody U V Z grade primary second third τ
    · simpa only [receipt.exponent] using first z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorSecond h z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorThird h z obs
  have paid := word.prepaid_geometry_of_mask_samples j dual basis site rates U V Z grade N mask
    cut primary second third τ nonnegative raw outside narrow tables
  have placed := (mixedUnitFees_spec (κ:=ℕ⊕ℕ) (ι:=L) (q:=q) (M:=M) j dual basis rates m depth).2.2 actual
    (site.chart word.source) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) site.G
    (contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹) site.slope site.amplitude
    site.slope_ne site.positive (show 0 < word.determinant by rw [receipt.determinant]; exact half_pos hd) narrow paid
  refine ⟨placed,?_⟩
  have support : actual.body ⊆ word.outerBody :=
    mixedWordBody_subset actual.forcing paid.compact.isClosed paid.input.2.2.1
  rw [←receipt.physicalSupport]
  exact Set.image_mono support

#print axioms CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word

/-- A compact family of registered graph rows has one determinant conversion price.
The two registered bases, the fixed receiver bases and the pivot window set the
price before the receiver chooses an isometry of its actual kernel. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_to_material_grid_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) ↦
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B ↦ ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := (pivots B hB).contDiffAt_map_inverse.comp B (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image reg
  let bound₊ := max 0 bound
  let A := fun (v : Idx → F) ↦ (fun i k ↦ (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l ↦ dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F ↦ |(A v).det*T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A,Matrix.det_apply']
    fun_prop
  obtain ⟨price,cap⟩ := (isCompact_closedBall (0 : Idx → F) bound₊).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price,le_max_left _ _,?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range=⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l ↦ frame ⟨rows B l,inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ bound₊ := (hbound ⟨B,hB,rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) bound₊ := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l,inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker ↦ (x:S)) (frame.symm_apply_apply ⟨rows B l,inKernel l⟩)
    rw [ret,map_sum] at exp
    simpa only [A,map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual (fun l ↦ (frame.symm (basis l):S))
    (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det,abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords,close,rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

#print axioms registered_graph_to_material_grid_det_price

/-- A finite cover of the bounded nominal shapes pays for every live row
in the half-radius tube. The pivot is tested on the original full-radius
tube, so the constant precedes the live sheet, the mesh and the draw. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_tube_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius/2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal ↦ Metric.ball a.val (radius/2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a,ha,nearby⟩ := Metric.mem_closure_iff.mp hy (radius/2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by simpa only [balls,Metric.mem_ball,dist_comm] using nearby⟩
  obtain ⟨centers,covered⟩ := compactNominal.elim_finite_subcover balls (fun _ ↦ Metric.isOpen_ball) covers
  have pay (a : nominal) := registered_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1+∑ a∈centers,cost a
  have nonnegative : 0 ≤ ∑ a∈centers,cost a := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (one a)
  refine ⟨fee,by dsimp only [fee]; linarith only [nonnegative],?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c,hc,ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius/2 := hB
    have d₂ : dist a c.val < radius/2 := ac
    linarith only [dist_triangle B a c.val,d₁,d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s:=centers) (f:=cost) (fun p _ ↦ zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

#print axioms registered_graph_tube_det_price

/-- On a nominated Gaussian cell, its purchased quadratic windows guarantee the
pivot on an entire closed tube. Every independently registered row basis has
one price against the receiver's isometric kernel coordinates. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    obtain ⟨_,_,_,_,_,_,pivot⟩ := windows cell
    exact (pivot (z.val,(B,jet z.val)) ⟨z,hz,by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close,by simp [T.positive.le]⟩).1
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

/-- On a nominated Gaussian cell, the original radius-doubling receipt pays the
pivot on the entire twice-radius closed tube. Every independently registered row basis has
one price against the receiver's isometric kernel coordinates. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_of_pivot
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (pivot : T.ShapePivotRadius (2*r)) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a (2*r)) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    have paid := pivot cell z hz B (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)
    first | exact paid | exact paid.1
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact (2*r) (mul_pos (by norm_num) T.positive) guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by rw [show (2*r)/2=r by ring]; simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price

section OriginalMixedMomentCost

open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory IM M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {basis₀ : Basis (Fin n) ℝ X}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ X} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx =>
  nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
  (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
/-- Restrict the perturbation radius of the elected sheets. Their centers,
addresses, laws, angular coordinates and original room windows are shared. -/
def OriginalTerminalTemplates.halfRadius
    (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) (r/2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room ↦ (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room ↦ (book.template i side room).smaller (r/2) (half_pos positive) (half_le_self positive.le)

variable (rp : 0 < r) (bank : cbk.Anchors δ₁ δpos δsmall)


/-- Isometric coordinates of a live kernel determine the nominal rank as
soon as both kernels have the registered number of coordinates. -/
private theorem registered_nominal_onto_of_live_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {base B : S →L[ℝ] CriticalEmbedding.E h} {Idx : Type*} [Fintype Idx]
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk.halfRadius rp) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk.halfRadius rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    bank.registered_moment_word_cost windows rp spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price_of_pivot (pivot _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair cbk).1‖ ≤ r := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost



/-- Read a physical sheet from the full cubature node. The other coordinates
of the same Gaussian product remain part of its native moment law. -/
def OriginalRadialSheetReading.momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1)
    (node : radialMomentBody arity) : StrongDual ℝ X :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark,reading.frozen.action) z₀
  (1+radius*(u.2+1/2)) • reading.live.directionAt (book:=cbk) jet radius u.1

theorem OriginalRadialSheetReading.measurable_momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1) :
    Measurable (reading.momentFrequency z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

private theorem four_registered_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a∈word.support, |(word a:ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) ↦
    if letters i = a then (quarticOccurrenceSign (sign i):ℝ) else 0
  have evaluate (a : Letter) : (word a:ℝ) = ∑ i : Fin 4,term a i := by
    simp only [word,quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,Int.cast_sum,term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑a∈word.support,|term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i):ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| = if letters i=a then |(quarticOccurrenceSign (sign i):ℝ)| else 0 := by
      by_cases same : letters i=a <;> simp [term,same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a∈word.support,∑ i : Fin 4,|term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4,∑ a∈word.support,|term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4,(1:ℝ) := Finset.sum_le_sum (fun i _ ↦ each i)
    _ = 4 := by norm_num

/-- The receivers use an isometric trivialization of the actual kernel at
the donor's reference point, obtained from the dimension witnessed by the
original Gaussian menu. -/
noncomputable def MaterialHaarRoom.actualKernelCoordinates
    {F₁ : M → Y} {e : OpenPartialHomeomorph M X} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : X}
    {K : Type*} {ν : K → ∀ k,Measure (NativeMarkSource 96 k)} {sets : K → ∀ k,Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : X) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] X :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

#print axioms OriginalRadialSheetReading.measurable_momentFrequency
#print axioms MaterialHaarRoom.actualKernelCoordinates

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) (r*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    bank.registered_material_moment_word_cost rp dual basis windows pivot smoothShape spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    bank.charged_mixed_test_price rp dual basis windows pivot smoothShape spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(bank.ordinaryRatioBudget/r)).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=bank) par site.positive site.small
      rp (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget/r :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) rp.le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested


theorem OriginalTerminalTemplates.Anchors.registered_material_moment_pair_price_at_coefficients
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀(c₁ c₂:ℝ),h^(2*par.β)≤|c₁|→h^(2*par.β)≤|c₂|→
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+c₁ • f₁ x.1+c₂ • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    bank.registered_moment_pair_cost_at_coefficients windows rp spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price_of_pivot (pivot _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ c₁ c₂ first second
    raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ c₁ c₂ first second shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair cbk).1‖ ≤ r := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+c₁ • f₁ draw.1+c₂ • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

theorem OriginalTerminalTemplates.Anchors.charged_scheduled_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) (r*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1)
      (wave : Letter → ℝ)
      (wavePaid:∀ k,wave k∈Icc (h₀^(blockExponent stage+2*par.β)) (h₀^blockExponent stage))
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let coeff := fun l ↦ (word l:ℝ)*(registeredWordWavelength word wave/wave l)
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    bank.registered_material_moment_pair_price_at_coefficients rp dual basis windows pivot smoothShape spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape wave wavePaid centers halo
    coord zone ref idv chartRead freq sg letters tested word coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have weights:=registeredWordWavelength_coefficients word wave pos
      (fun k _=>wavePaid k) (four_registered_occurrences_mass sg letters)
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      (coeff a) (coeff b) (weights a ha).1 (weights b hb).1 frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

theorem OriginalTerminalTemplates.Anchors.exists_charged_scheduled_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (Clock : Type*) [Fintype Clock] [DecidableEq Clock]
        (step : Clock → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Clock ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Clock,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Clock,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (wave : Node → ℝ),
          (∀a,wave a∈Icc (h₀^(blockExponent stage+2*par.β)) (h₀^blockExponent stage)) →
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        ∃ packets : ∀ t:Clock,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := registeredWordWavelength word wave
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(fast/wave k)) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    bank.charged_scheduled_test_price rp dual basis windows pivot smoothShape spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(bank.ordinaryRatioBudget/r)).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths Clock _ _ step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord wave wavePaid idv chartRead rf
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) wave wavePaid centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => h₀^blockExponent stage
    | some sg => registeredWordWavelength (quarticOccurrenceWord sg e.2) wave
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=bank) par site.positive site.small
      rp (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget/r :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) rp.le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave k)
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids_scheduled R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) wave fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested


#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets


/-- The independent radial prices and the paid same-node avoidance of the
common draw yield the native return tape of the actual charged atom. The
atom is read through the same sheet key; no second draw or inverse is used. -/
theorem OriginalTerminalTemplates.Anchors.prepaid_charged_scheduled_node_kernel_tapes [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (floor cap:ℝ) (lower:0<floor) (upper:0≤cap) :
    let inverse := ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    ∃ (cost:ℕ→ℕ→ℝ),(∀ k l,0≤cost k l) ∧
    ∀ {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
      {site:MixedPhysicalSite Key L n M} (own:M→L)
      (R:∀ x:M,OriginalSpatialSiteRoom (h:=qFrame) site (own x) j₀ met
        (nativeRadialLaws (ordinaryLaw (own x))) (nativeRadialBodies (ordinaryBody (own x)))
        (r*site.amplitude^par.β) x)
      (E₀:ReachedGaussianPartition R)
      (trace:∀ x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      {aperture fee:ℝ},δ₁≤aperture→0≤fee→cbk.RadialSectionPrice aperture fee →
    ∀ {Clock:Type*} [Fintype Clock],∀ (step:Clock→{u:ℝ//0<u}) (order degree slots:ℕ)
      (arity:∀ i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀ i,(R i.val).packet.arity=fun j↦arity i j+1)
      (packets:∀ t:Clock,∀ v:Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t),
        RadialFixedMomentPacket (arity v.1) degree slots) (halo:ℝ),0≤halo →
      let Node:=Σt:Clock,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)×Fin slots
      let centers:=fun a:Node↦physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let owner:=fun a:Node↦own a.2.1.val
      let zone:=chargedVisibleClusterZone site.chart owner centers (fun a↦(R a.2.1.val).packet.window) halo
      let ratio:=fun a:Node↦(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (centers a) ∘
        (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
          (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
      let draw:=fun a:Node↦(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η)) →
      (∀ i:↥E₀.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) →
      (∀ i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap) →
      ∀ (band:Clock) (i:↥E₀.labels) (slot:Fin (Fintype.card (E₀.chargedGridIndex R i (step band)))),
      let key:=(Fintype.equivFin (E₀.chargedGridIndex R i (step band))).symm slot
      let atoms:=E₀.radialSiteMomentAtoms R order i (arity i) (shape i) (packets band ⟨i,key⟩)
      ∀ l:Fin slots,
      let P:=(R i.val).packet
      let N:=(R i.val).normal
      let j:=key.1
      let c:=physicalLatticeSite (step band:ℝ) key.2.val
      let t:=P.key j (atoms.point l)
      let pt:=(c,(P.original j).offset c+P.samplingRadius • t.val)
      let hc:c∈P.window:=(R i.val).subset ((E₀.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step band) _).mp key.2.property)).1
      let T:=mixedStressRangeSection N.stress (N.row c) ((P.original j).frequency pt)
      ‖T‖≤fee ∧ MaterialOrdinaryKernelSeriesVisitAt inverse cost P j c hc t (site.amplitude^par.η) (some T) := by
  classical
  intro inverse
  obtain ⟨cost,nn,use⟩ :=
    (exists_material_ordinary_kernel_uniform_series_mode (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame) true).choose_spec
      floor cap lower upper
  refine ⟨cost,nn,?_⟩
  intro stage par site own R E₀ trace aperture fee enter feeNN paid Clock _ step order degree slots arity shape packets halo haloNN
    Node centers owner zone ratio draw safe std gauss band i slot key atoms l P N j c t pt hc T
  let a:Node:=⟨band,i,key,l⟩
  have hcTarget : c∈(site.chart (own i.val)).target:=N.inside (P.inDomain hc)
  have self : a∈zone a := by
    unfold zone chargedVisibleClusterZone
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(site.chart (own i.val)).map_target hcTarget,?_,?_⟩
    · change (site.chart (own i.val)) ((site.chart (own i.val)).symm c)∈P.window
      rw [(site.chart (own i.val)).right_inv hcTarget]
      exact hc
    · change dist c ((site.chart (own i.val)) ((site.chart (own i.val)).symm c))≤halo
      rwa [(site.chart (own i.val)).right_inv hcTarget,dist_self]
  have separated : Endpoint.SpectralSeparated (P.fieldRatio j c t) (site.amplitude^par.η) :=
    Endpoint.spectralSeparated_of_not_failure (safe a self)
  have paidSection := (trace i.val).section_price_at_sample (anchors:=installedBank) enter feeNN paid j c hc t
  have rank := OriginalRadialRoomTrace.sheet_kernel_dimension (anchors:=installedBank)
    (OriginalRadialRoomTrace.forget_section (anchors:=installedBank) (trace i.val)) j c hc t
  refine ⟨paidSection,use P (std i) j c hc t (Real.rpow_pos_of_pos site.positive _) separated (gauss i) T ?_⟩
  intro f annihilates
  apply apply_mixedStressRangeSection
  exact P.ordinary_left_annihilator_mem_range j c hc t rank f annihilates

theorem OriginalTerminalTemplates.Anchors.prepaid_charged_node_kernel_tapes [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (floor cap:ℝ) (lower:0<floor) (upper:0≤cap) :
    let inverse := ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    ∃ (cost:ℕ→ℕ→ℝ),(∀ k l,0≤cost k l) ∧
    ∀ {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
      {site:MixedPhysicalSite Key L n M} (own:M→L)
      (R:∀ x:M,OriginalSpatialSiteRoom (h:=qFrame) site (own x) j₀ met
        (nativeRadialLaws (ordinaryLaw (own x))) (nativeRadialBodies (ordinaryBody (own x)))
        (r*site.amplitude^par.β) x)
      (E₀:ReachedGaussianPartition R)
      (trace:∀ x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      {aperture fee:ℝ},δ₁≤aperture→0≤fee→cbk.RadialSectionPrice aperture fee →
    ∀ (step:Fin 2→{u:ℝ//0<u}) (order degree slots:ℕ)
      (arity:∀ i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀ i,(R i.val).packet.arity=fun j↦arity i j+1)
      (packets:∀ t:Fin 2,∀ v:Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t),
        RadialFixedMomentPacket (arity v.1) degree slots) (halo:ℝ),0≤halo →
      let Node:=Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)×Fin slots
      let centers:=fun a:Node↦physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let owner:=fun a:Node↦own a.2.1.val
      let zone:=chargedVisibleClusterZone site.chart owner centers (fun a↦(R a.2.1.val).packet.window) halo
      let ratio:=fun a:Node↦(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (centers a) ∘
        (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
          (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
      let draw:=fun a:Node↦(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η)) →
      (∀ i:↥E₀.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) →
      (∀ i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap) →
      ∀ (band:Fin 2) (i:↥E₀.labels) (slot:Fin (Fintype.card (E₀.chargedGridIndex R i (step band)))),
      let key:=(Fintype.equivFin (E₀.chargedGridIndex R i (step band))).symm slot
      let atoms:=E₀.radialSiteMomentAtoms R order i (arity i) (shape i) (packets band ⟨i,key⟩)
      ∀ l:Fin slots,
      let P:=(R i.val).packet
      let N:=(R i.val).normal
      let j:=key.1
      let c:=physicalLatticeSite (step band:ℝ) key.2.val
      let t:=P.key j (atoms.point l)
      let pt:=(c,(P.original j).offset c+P.samplingRadius • t.val)
      let hc:c∈P.window:=(R i.val).subset ((E₀.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step band) _).mp key.2.property)).1
      let T:=mixedStressRangeSection N.stress (N.row c) ((P.original j).frequency pt)
      ‖T‖≤fee ∧ MaterialOrdinaryKernelSeriesVisitAt inverse cost P j c hc t (site.amplitude^par.η) (some T) := by
  intro inverse
  obtain ⟨cost,nn,read⟩:=prepaid_charged_scheduled_node_kernel_tapes installedBank floor cap lower upper
  refine ⟨cost,nn,?_⟩
  intro stage par site own R E₀ trace aperture fee enter feeNN paid
  exact read par own R E₀ trace enter feeNN paid (Clock:=Fin 2)

#print axioms OriginalTerminalTemplates.Anchors.prepaid_charged_scheduled_node_kernel_tapes

#print axioms OriginalTerminalTemplates.Anchors.prepaid_charged_node_kernel_tapes

/-- This independent observer is selected from the actual sampler, the
canonical block grade, and the two native operator rectangles. There is
no dependence on a failed state, a booked node, or the scalar flight. -/
/-- Buy and run the actual high-order ordinary tape on every selected
clock of the original joint draw. The same field ratio and point enter
both the spectral inverse and the physical wide-room profile recurrence. -/
def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (ℓ J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1)
    (initial:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (enter:OffsetPos) : Prop :=
    let inverse:=ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    let action:=ordinaryEarlyActionRequest (n:=n) (M:=M) S qFrame
    ∀ (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
        (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p),
      let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
        par.β par.beta_pos.le par.fine_width p phase wave
      ∀ (owner:M→L)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
          (r*site.amplitude^par.β) x)
        (partition:ReachedGaussianPartition R)
        (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
        (h1:site.amplitude≤1) (henter:site.amplitude≤(enter:ℝ))
        (σpos:0<site.σ) (σunit:site.σ≤1)
        {Clock:Type*} [Fintype Clock] (d:Clock→OffsetPos) (bandExp:Clock→ℝ)
        (coarse:∀t,blockExponent stage≤bandExp t)
        (exactWidth:∀t,(d t:ℝ)=Real.sqrt (site.amplitude^(bandExp t)))
        (clock:∀t,(d t:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage))
        (u:OffsetPos) (uUnit:(u:ℝ)≤1)
        (width:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
        (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
        (bumps:partition.PhysicalBumps R u) (siteSmall:(site.scale:ℝ)≤1)
        (rows:∀ i:↥partition.labels,
          PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
        (step:Clock→OffsetPos) (order degree slots:ℕ)
        (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
        (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
        (packets:∀t:Clock,∀v:Σi:↥partition.labels,partition.chargedGridIndex R i (step t),
          RadialFixedMomentPacket (arity v.1) degree slots)
        (halo:ℝ) (haloNN:0≤halo),
      let Node:=Σt:Clock,Σi:↥partition.labels,partition.chargedGridIndex R i (step t)×Fin slots
      let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let own:=fun a:Node=>owner a.2.1.val
      let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
      let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
        (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
          (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
      let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η)) →
      (∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) →
      (∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap) →
      (∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n) →
      (∀t:Clock,∀i:↥partition.labels,∀j,partition.admitsBand R order par (bandExp t) site.amplitude i j) →
      ∀ (band:Clock) (i:↥partition.labels)
        (slot:Fin (Fintype.card (partition.chargedGridIndex R i (step band)))) (l:Fin slots),
      let step:=step band
      let d:=d band
      let key:=(Fintype.equivFin (partition.chargedGridIndex R i step)).symm slot
      let atoms:=partition.radialSiteMomentAtoms R order i (arity i) (shape i) (packets band ⟨i,key⟩)
      let P := (R i.val).packet
      let N := (R i.val).normal
      let yc := (R i.val).center
      let j := key.1
      let c := physicalLatticeSite (step:ℝ) key.2.val
      let t := P.key j (atoms.point l)
      let α := materialChartPart (site.chart (owner i.val)) (partition.amplitude R i)
      let hc : c∈P.window := (R i.val).subset ((partition.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)).1
      let field := P.original j
      let pt := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency pt
      let h := site.amplitude
      let ε := h^par.η
      let b := registeredPrimaryWidth d
      let O := Metric.ball yc (8*(u:ℝ))
      let χ := historyFineMask ℓ c d (h^par.β)
      let weighted := firstMaterialHistoryMask α χ
      let H₀ := field.angular.hessian pt
      let Q := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      let K := (N.row c).ker
      c∈Metric.closedBall yc (6*(u:ℝ)) →
      materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1) →
      O⊆P.window → O⊆site.obs (owner i.val) →
      ∀ (F₀ E₀:ℝ),
      PhysicalSourceRowGeometry j₀ site.σ (site.reference∘((site.chart (owner i.val)).symm:X→M))
        N.frame (fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame))
        O (Metric.closedBall c (u:ℝ)) u u (need+2) cG G₀ R₀ R_B F₀ E₀ →
      PhysicalSourceRowGeometry N.stress site.slope (site.G∘((site.chart (owner i.val)).symm:X→M))
        N.frame (fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame)) O O u 1 (need+2)
        fastCG fastG fastR fastInv 2 1 →
      ∃ (src : Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ))
        (A B : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X)),
        src 0=0 ∧ B 0=0 ∧
        (∀ y, A 0 y=registeredPrimaryScale b *
          (physicalSchwartzChirp 2 0 chirp y*(Real.exp (-Q y y):ℂ))) ∧
        (∀ p:Fin (ℓ+1),
          tsupport (src p.succ : X→K→L[ℝ]ℂ) ⊆
            (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (weighted p.val)) ∧
        (∀ p<ℓ,∀ x∈tsupport (weighted p),weighted (p+1) x=1) ∧
        (b:ℝ)≤(u:ℝ) ∧ (b:ℝ)≤1 ∧
        (b:ℝ)/(h^par.β)≤(u:ℝ)/8 ∧ (b:ℝ)/(u:ℝ)≤8*h^(blockExponent stage/640) ∧
        (∀ p,tsupport (χ p)⊆Metric.closedBall c (u:ℝ)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          src p.succ y q = -P.ordinaryDoubleKernelRemainder j c y t q b
            (A p.val) (B p.val) (a p.val) (z p.val) (weighted p.val)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          let x := c+(b:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
            (fun _ : Unit ↦ fun v ↦ ξ (v-c)) (fun _ : Unit ↦ (b:ℝ)^2)
          let columns := ordinaryReturnCovectors c b (field.angular.right pt) phase
            (A p.val) (B p.val) (a p.val) (z p.val)
          let G := site.reference∘((site.chart (owner i.val)).symm:X→M)
          (homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).1) x κ : ℂ)+
            Complex.I*(homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).2) x κ : ℂ) =
              phase x*((weighted p.val x : ℂ)*src p.castSucc y q-src p.succ y q)) ∧
        let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
        (∀ i : Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
          SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*vals i.val) ∧
        (∀ p:Fin (ℓ+1),∀ j≤grade p.val,
          RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (z p.val)
            (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val))) ∧
        let e:=site.chart (owner i.val)
        let G:=site.reference∘(e.symm:X→M)
        let ident:=fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame)
        let carrier:=doubleVisitPhase b c ξ
        let rightMark:=field.angular.right pt
        let plate:=Metric.closedBall c (u:ℝ)
    ∃ (F H : ℕ→M→Y) (plainF plainH : M→Y),
    (∀ p : Fin (ℓ+1), ContMDiff IM 𝓘(ℝ,Y) ∞ (F p.val) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (H p.val) ∧ tsupport (F p.val)⊆e.symm '' plate ∧
      tsupport (H p.val)⊆e.symm '' plate ∧
      RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame ident e O (weighted p.val)
        (ordinaryReturnCovectors c b rightMark carrier (A p.val) (B p.val) (a p.val) (z p.val))
        carrier 0 0 (F p.val) (H p.val)) ∧
    (ContMDiff IM 𝓘(ℝ,Y) ∞ plainF ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ plainH ∧
      tsupport plainF⊆e.symm '' plate ∧ tsupport plainH⊆e.symm '' plate ∧
      RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame ident e O (χ 0)
        (ordinaryReturnCovectors c b rightMark carrier (A 0) (B 0) (a 0) (z 0)) carrier 0 0 plainF plainH) ∧
    (∀ y∈O,
      let row := physicalMaterialShapeRow N.stress site.σ G N.frame ident y
      let cov := ordinaryReturnCovectors c b rightMark carrier (A 0) (B 0) (a 0) (z 0)
      let proj := fun T : StrongDual ℝ S ↦ N.frame y
        ((InnerProductSpace.toDual ℝ (E qFrame)).symm (metricRowCoefficient (N.metric c) row T))
      F 0 (e.symm y)=α y • plainF (e.symm y)+proj (cutoffStress N.stress α (fun y ↦ χ 0 y • (cov y).1) y) ∧
      H 0 (e.symm y)=α y • plainH (e.symm y)+proj (cutoffStress N.stress α (fun y ↦ χ 0 y • (cov y).2) y)) ∧
    (∀q:Fin (ℓ+1),
      tsupport (F q.val)⊆e.symm '' Metric.closedBall c (2*((d:ℝ)/(h^par.β))) ∧
      tsupport (H q.val)⊆e.symm '' Metric.closedBall c (2*((d:ℝ)/(h^par.β)))) ∧
    let T:=(1+r)*gramFee
    let V:=Real.sqrt (Real.sqrt ((1+r)^n))*gramFee
    let cutCost:=(history_fine_masks n ℓ need).choose*
      max 1 ((2:ℝ)^(need+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1))
    let lift:=registeredFineSlowLiftPrice j₀ qFrame (J+1) fastCG fastG cutCost T V row invoice
    let oldG:=partition.gaussian R order i
    let powered:=powerGaussianFamily oldG (2*par.β/(bandExp band))
      (physical_band_radius_above_coarse par (coarse band)).1
      (physical_band_radius_above_coarse par (coarse band)).2.1
    let θ:=atoms.point l
    let old:=(powered.plan j).family d c
    let nominal:=(2:ℝ)^(J+1)*((groundParameterMenu n floor cap lower).positionPrice (J+1):ℝ)
    ‖ξ‖≤T ∧ ((powered.menu j).mark θ ((d:ℝ),c)).frequency=ξ ∧
    (b:ℝ)*(solution 0*h^(-par.η)*((b:ℝ)^3*initial))≤(b:ℝ)^3*h^(blockExponent stage/1024) ∧
    SlowPair J b c ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal ∧
    (∀q:Fin (ℓ+1),SlowPair J b c ξ O (F q.val∘(e.symm:X→M)) (H q.val∘(e.symm:X→M))
      (lift*revisitBill par fee solution h initial q)) ∧
    let startupSlot:=(‖Complex.reCLM‖+‖Complex.imCLM‖)*
      registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
    let projectionCost:=16*2*max 0 invoice*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
      αCost (need+1)*startupSlot
    (∀ y∈O,
      ‖F 0 (e.symm y)-α y • plainF (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖H 0 (e.symm y)-α y • plainH (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) ∧
    let Bmatch:=1+|α₀⁻¹|+|α₀⁻¹*L₀|+|2*invoice*(1+row)|+|2*cap|+
      |(history_fine_masks n ℓ need).choose|+|V|+|T|
    let firstCost:=positionGatePrice pTail floor (1/4:ℝ) 1
      (symbolErrorCost ‖integerFeedbackStressRead j₀‖ (max Bmatch (complementaryPrice Bmatch))) Bmatch Bmatch Bmatch
    ∀ y∈O,
      ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024)

theorem OriginalTerminalTemplates.Anchors.prepaid_scheduled_charged_profile_nodes [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (rPos:0<r) (positive:∀q:S,q≠0→0<met q q)
    {aperture sectionFee gramFee:ℝ} (enterA:δ₁≤aperture)
    (sectionNN:0≤sectionFee) (sectionPay:cbk.RadialSectionPrice aperture sectionFee)
    (gramNN:0≤gramFee) (gramPay:cbk.RadialOrdinaryPrice aperture gramFee true)
    (αCost:ℕ→ℝ) (αNN:∀J,0≤αCost J)
    (floor cap:ℝ) (lower:0<floor) (upper:0≤cap) :
    let inverse:=ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    let action:=ordinaryEarlyActionRequest (n:=n) (M:=M) S qFrame
    ∀ {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (angle:par.η<blockExponent stage/400000)
      (ℓ J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
      (high:∀q,J+1≤grade q) (hgrades:∀q≤ℓ+1,grade q≤need)
      (ladder:∀q<ℓ+1,ordinaryNativeProfileSourceOrder inverse action (grade (q+1))+2+pTail≤grade q)
      (moments:blockExponent stage/640≤(pTail:ℝ)*par.β)
      (cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice:ℝ)
      (imm:0<cG) (g0:0≤G₀) (r0:0≤R₀) (fastImm:0<fastCG) (fastNonneg:0≤fastG)
      (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
      (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀),
    ∃ (initial:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (enter:OffsetPos),
      0≤initial ∧ (∀q,0≤solution q ∧ solution q≤fee q) ∧
      installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par ℓ J grade need pTail
        cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice ag win centers scale scaleSmall blocks metric
        Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter := by
  intro inverse action
  obtain ⟨cost,costNN,tapes⟩:=
    installedBank.prepaid_charged_scheduled_node_kernel_tapes floor cap lower upper
  have buy:=ReachedGaussianPartition.exists_wide_w1_material_profile_callback
    (M:=M) (dim₀:=qFrame) j₀ met positive inverse cost costNN sectionFee sectionNN αCost αNN floor cap lower upper
  intro stage par angle ℓ J grade need pTail high hgrades ladder moments cG G₀ R₀ R_B fastCG fastG fastR fastInv
    rowFee invoice imm g0 r0 fastImm fastNonneg ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos
  let V:=Real.sqrt (Real.sqrt ((1+r)^n))*gramFee
  let ν:=(1+r)*gramFee
  let marks:=(1+r)^2*gramFee
  have vNN:0≤V:=mul_nonneg (Real.sqrt_nonneg _) gramNN
  have νNN:0≤ν:=mul_nonneg (by linarith only [rPos]) gramNN
  have markNN:0≤marks:=mul_nonneg (sq_nonneg _) gramNN
  obtain ⟨initial,fee,solution,enterProfile,init,paid,use⟩:=
    buy par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks gramFee imm g0 r0 vNN νNN markNN gramNN
  obtain ⟨enterStart,startPay⟩:=native_material_plain_startup_gain par angle solution initial (paid 0).1 init
  obtain ⟨enterMatch,matchPay⟩:=uniform_reached_initial_match (M:=M) (S:=S) (ι₀:=L) (κ:=Key) par 2
  let enter:OffsetPos:=⟨min (enterProfile:ℝ) (min (enterStart:ℝ) enterMatch),
    lt_min enterProfile.property (lt_min enterStart.property enterMatch.property)⟩
  refine ⟨initial,fee,solution,enter,init,paid,?_⟩
  unfold OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead
  intro pCurrent phase wave analytic site owner R partition trace h1 henter σpos σunit Clock _ d bandExp coarse exactWidth clock u uUnit width roomWidth bumps siteSmall
    rows steps order degree slots arity shape packets halo haloNN Node center own zone ratio draw safe std gauss cut admitted
    band i slot l thisStep d₀ key atoms P N yc j c t α hc field pt ξ h ε b O χ weighted H₀ Q chirp K
    close amp room observed F₀ E₀ geo fast
  have row:=tapes par owner R partition trace enterA sectionNN sectionPay steps order degree slots arity shape
    packets halo haloNN safe std gauss band i slot l
  obtain ⟨freq,right,left,loss⟩:=(trace i.val).ordinary_price_at_sample (anchors:=installedBank) enterA gramPay j c hc t
  have lossAt:=loss ε (Real.rpow_pos_of_pos site.positive _)
  simp only [CriticalEmbedding.Convergence.ReachedNormal.ordinaryDoubleLoss] at lossAt
  have inside (q:Fin 2):
      ‖(⟨field.angular.left pt q, ((field.angular.physical pt (field.inside c hc t)).2.1 q).1⟩:K)‖≤marks:=
    left q
  obtain ⟨src,A,B,a,z,zeroSrc,zeroB,start,srcSupport,nested,wideB,unitB,thin,gain,χwide,readback,evolves,sourceFee,profiles⟩:=
    use site owner R partition h1 (henter.trans (min_le_left _ _)) σpos σunit d₀ u uUnit (clock band) width roomWidth bumps scaleSmall
      i order thisStep slot atoms l (std i) close inside lossAt right freq (gauss i) row amp F₀ E₀ geo
  have live:c∈(R i.val).active:=
    ((partition.buffer i.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) thisStep _).mp key.2.property)).1
  have plateIn:Metric.closedBall c (u:ℝ)⊆O:=by
    intro y hy
    have atNode:=Metric.mem_closedBall.mp hy
    have atRoom:=Metric.mem_closedBall.mp close
    exact Metric.mem_ball.mpr ((dist_triangle y c yc).trans_lt (by linarith only [atNode,atRoom,u.property]))
  have actualGeometry:
      PhysicalSourceRowGeometry N.stress site.σ (site.reference∘((site.chart (owner i.val)).symm:X→M))
        N.frame (fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame))
        O (Metric.closedBall c (u:ℝ)) u u (need+2) cG G₀ R₀ R_B F₀ E₀:=by
    rw [(R i.val).tensor_eq]
    exact geo
  obtain ⟨F,H,plainF,plainH,placed,plain,projected⟩:=
    partition.place_first_material_return R i par order ℓ need (need+2) h1 j ⟨c,live⟩ d₀
      atoms l A B a z O (Metric.closedBall c (u:ℝ)) Metric.isOpen_ball room (isCompact_closedBall _ _)
      plateIn χwide actualGeometry
  have Jfit:J+2≤need+2:=by have h:=(high 0).trans (hgrades 0 (Nat.zero_le _)); omega
  have roomFit:(u:ℝ)≤2*(128*(u:ℝ)):=by linarith only [u.property]
  have slow:=partition.paid_material_return_slow_pairs R i par J (need+2) need Jfit grade high hgrades
    order j ⟨c,live⟩ atoms l d₀ u wideB unitB bumps siteSmall fee solution initial
    (fun q=>(paid q).1.trans (paid q).2) (fun q=>(paid q).1) init
    fastCG fastG fastR fastInv 2 1 (128*(u:ℝ)) 1 rowFee invoice ν V fastImm fastNonneg roomFit
    Metric.isOpen_ball room Subset.rfl (rows i) A B a z F H freq right fast profiles (fun q=>(placed q).2.2.2.2.1)
  let oldG:=partition.gaussian R order i
  let powered:=powerGaussianFamily oldG (2*par.β/(bandExp band))
    (physical_band_radius_above_coarse par (coarse band)).1 (physical_band_radius_above_coarse par (coarse band)).2.1
  let θ:=atoms.point l
  let old:=(powered.plan j).family d₀ c
  let mark:=P.sheetPolynomial j 1 pt (d₀:ℝ)
  let e₀:=site.chart (owner i.val)
  let ampAt:=fun side:Bool=>mark.chartAmplitude (oldG.menu j).cutoff (oldG.menu j).coordinate
    (oldG.menu j).grade (oldG.menu j).multi true side ⟨h^par.β,Real.rpow_pos_of_pos site.positive _⟩
  have actualD :
      d₀=(⟨Real.sqrt (h^(bandExp band)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:OffsetPos):=
    Subtype.ext (exactWidth band)
  have original:=partition.charged_plain_position_at_first_mark_at_exponent R i order par (coarse band)
    j ⟨c,live⟩ atoms l (admitted band i j)
  dsimp only at original
  rw [←actualD] at original
  have ξmark:mark.frequency=ξ:=by
    simp only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,ξ] <;> rfl
  have sameFreq:((powered.menu j).mark θ ((d₀:ℝ),c)).frequency=ξ:=by
    change ((oldG.menu j).mark θ ((d₀:ℝ),c)).frequency=ξ
    rw [original.1]
    exact ξmark
  have form:=gauss i c hc j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t (d₀:ℝ)
  have scaled:(h^par.β)∈Icc (0:ℝ) 1:=
    ⟨(Real.rpow_pos_of_pos site.positive _).le,Real.rpow_le_one site.positive.le site.small par.beta_pos.le⟩
  have dOne:(d₀:ℝ)≤1:=(clock band).trans
    ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)).trans_eq (by norm_num))
  have oldRead:=charged_gaussian_position_slow_pair J d₀ c (h^par.β) floor cap lower scaled dOne mark
    rfl form.2 form.1 (old.realPosition θ∘(e₀.symm:X→M)) (old.imagPosition θ∘(e₀.symm:X→M)) O (by
      intro y hy
      have yt:=N.inside (P.inDomain (room hy))
      simpa only [Function.comp_apply,ampAt,oldG,
        show (groundParameterMenu n floor cap lower).cutoff=(oldG.menu j).cutoff from (cut i).symm]
        using original.2 y yt)
  rw [ξmark] at oldRead
  have startGain:=startPay h site.positive ((henter.trans (min_le_right _ _)).trans (min_le_left _ _)) d₀ (clock band)
  let G₁:=site.reference∘(e₀.symm:X→M)
  let ident₁:=fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame)
  let carrier₁:=doubleVisitPhase b c ξ
  let startupSlot:=(‖Complex.reCLM‖+‖Complex.imCLM‖)*
    registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
  let projectionCost:=16*2*max 0 invoice*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
    αCost (need+1)*startupSlot
  have slotNN:0≤startupSlot:=by
    have χnn:=zero_le_one.trans (history_fine_masks n ℓ need).choose_spec.1
    have solNN:0≤solution 0:=(paid 0).1
    dsimp only [startupSlot,registeredFineGatedPrice,registeredFineCovectorPrice]; positivity
  have defect:∀ y∈O,
      ‖F 0 (e₀.symm y)-α y • plainF (e₀.symm y)‖≤projectionCost*(d₀:ℝ)^2*h^(blockExponent stage/1024) ∧
      ‖H 0 (e₀.symm y)-α y • plainH (e₀.symm y)‖≤projectionCost*(d₀:ℝ)^2*h^(blockExponent stage/1024):=by
    let cov:=ordinaryReturnCovectors c b (field.angular.right pt) carrier₁ (A 0) (B 0) (a 0) (z 0)
    let f:=fun y:X=>χ 0 y • (cov y).1
    let g:=fun y:X=>χ 0 y • (cov y).2
    let T₀:=solution 0*initial*h^(-par.η)
    have payA:RegisteredProfileCosts (grade 0) 0 (A 0) (B 0) (a 0) (z 0) ((b:ℝ)^3*T₀):=by
      have eq:(b:ℝ)^3*T₀=solution 0*h^(-par.η)*((b:ℝ)^3*initial):=by dsimp only [T₀]; ring
      simpa only [Fin.val_zero,registeredFineValues,eq] using profiles 0 0 (Nat.zero_le _)
    have βp:0<h^par.β:=Real.rpow_pos_of_pos site.positive _
    have β1:h^par.β≤1:=Real.rpow_le_one site.positive.le site.small par.beta_pos.le
    obtain ⟨_,_,_,reg,paidχ,_,_,_,_,_⟩:=
      (history_fine_masks n ℓ need).choose_spec.2 (fun _=>grade 0) (fun _=>hgrades 0 (by omega))
        c d₀ (h^par.β) βp β1
    obtain ⟨uw,_,bought⟩:=partition.owner_amplitude_forcing_jet R (u:ℝ) bumps siteSmall (need+1) i
    have sameWidth:(⟨(u:ℝ),uw⟩:OffsetPos)=u:=Subtype.ext rfl
    rw [sameWidth] at bought
    have phase:=(history_carrier_smooth d₀ c ξ).contDiffOn (s:=O)
    have sm:=ordinaryReturnCovectors_smooth c (b:ℝ) (field.angular.right pt) carrier₁ (A 0) (B 0) (a 0) (z 0) phase
    obtain ⟨_,_,frameJet⟩:=(rows i).2 u roomFit O room
    intro y hy
    have hr:‖N.frame y‖≤2:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using frameJet.2 0 (Nat.zero_le _) y hy
    have ha:DifferentiableAt ℝ α y:=
      (bought.smooth.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt (by simp)
    have ampBound:‖fderiv ℝ α y‖≤αCost (need+1)/(u:ℝ):=by
      apply (le_div_iff₀ u.property).2
      rw [mul_comm]
      have read:(u:ℝ)*‖fderiv ℝ α y‖≤
          materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1):=by
        simpa only [pow_one,norm_iteratedFDeriv_one] using bought.budget.2.2 1 (by omega : 1≤need+1) y trivial
      exact read.trans amp
    have freeF:DifferentiableAt ℝ f y:=
      (((reg 0).contDiffOn.smul sm.1).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have freeG:DifferentiableAt ℝ g y:=
      (((reg 0).contDiffOn.smul sm.2).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have unit:‖carrier₁ y‖≤1:=(materialIntegerPhase_unit _ _ _ y).le
    obtain ⟨rawF,rawG⟩:=first_material_raw_covector_position c b (field.angular.right pt) (χ 0) (A 0) (B 0) (a 0) (z 0)
      carrier₁ Metric.isOpen_ball le_rfl unitB right (paidχ 0 O) payA y hy unit
    have expand:(‖Complex.reCLM‖+‖Complex.imCLM‖)*
        (registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(b:ℝ)^4*T₀)=
        startupSlot*((b:ℝ)^4*h^(-par.η)):=by dsimp only [T₀,startupSlot]; ring
    have priceF:‖f y‖≤startupSlot*((b:ℝ)^4*h^(-par.η)):=rawF.trans_eq expand
    have priceG:‖g y‖≤startupSlot*((b:ℝ)^4*h^(-par.η)):=rawG.trans_eq expand
    have raw:=(rows i).section_at (room hy)
    have sameRow:N.row y=physicalMaterialShapeRow N.stress site.σ G₁ N.frame ident₁ y:=
      normalChart_physical_shape N y (P.inDomain (room hy))
        (actualGeometry.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    have invAt:‖metricRowRightInverse (N.metric c) (physicalMaterialShapeRow N.stress site.σ G₁ N.frame ident₁ y)‖≤
        max 0 invoice:=by
      rw [←sameRow,congrFun (R i.val).metric_eq c]
      exact raw.2.trans (le_max_right _ _)
    have pF:=registeredSlotVector_first_material_price par site.positive h1 angle d₀ u unitB gain
      N.stress (N.metric c) site.σ G₁ N.frame α f y ha freeF 2 (max 0 invoice)
      (αCost (need+1)) startupSlot (by norm_num) (le_max_left _ _) (αNN _) slotNN hr ampBound priceF invAt
    have pG:=registeredSlotVector_first_material_price par site.positive h1 angle d₀ u unitB gain
      N.stress (N.metric c) site.σ G₁ N.frame α g y ha freeG 2 (max 0 invoice)
      (αCost (need+1)) startupSlot (by norm_num) (le_max_left _ _) (αNN _) slotNN hr ampBound priceG invAt
    rw [registeredSlotVector_first_material N.stress (N.metric c) site.σ G₁ N.frame ident₁ α f y ha freeF,
      add_sub_cancel_left] at pF
    rw [registeredSlotVector_first_material N.stress (N.metric c) site.σ G₁ N.frame ident₁ α g y ha freeG,
      add_sub_cancel_left] at pG
    have exactFirst:=projected y hy
    rw [exactFirst.1,exactFirst.2,add_sub_cancel_left,add_sub_cancel_left]
    simpa only [projectionCost,(R i.val).tensor_eq] using And.intro pF pG
  let Bmatch:=1+|α₀⁻¹|+|α₀⁻¹*L₀|+|2*invoice*(1+rowFee)|+|2*cap|+
    |(history_fine_masks n ℓ need).choose|+|V|+|ν|
  have oneB:1≤Bmatch:=by
    dsimp only [Bmatch]
    linarith only [abs_nonneg α₀⁻¹,abs_nonneg (α₀⁻¹*L₀),abs_nonneg (2*invoice*(1+rowFee)),abs_nonneg (2*cap),
      abs_nonneg ((history_fine_masks n ℓ need).choose),abs_nonneg V,abs_nonneg ν]
  have allB (a b c d e f g:ℝ):let B:=1+|a|+|b|+|c|+|d|+|e|+|f|+|g|
      a≤B ∧ b≤B ∧ c≤B ∧ d≤B ∧ e≤B ∧ f≤B ∧ g≤B:=by
    intro B
    dsimp only [B]
    have ha:=le_abs_self a
    have hb:=le_abs_self b
    have hc:=le_abs_self c
    have hd:=le_abs_self d
    have he:=le_abs_self e
    have hf:=le_abs_self f
    have hg:=le_abs_self g
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d,abs_nonneg e,abs_nonneg f,abs_nonneg g]
  obtain ⟨invB,gradB,feeB,capB,χB,rightB,freqB⟩:=
    allB α₀⁻¹ (α₀⁻¹*L₀) (2*invoice*(1+rowFee)) (2*cap) (history_fine_masks n ℓ need).choose V ν
  let bill:=solution 0*h^(-par.η)*((b:ℝ)^3*initial)
  have bNN:0≤bill:=by
    dsimp only [bill]
    exact mul_nonneg (mul_nonneg (paid 0).1 (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (pow_nonneg b.property.le _) init)
  have paidStart:RegisteredProfileCosts (grade 0) 0 (A 0) 0 (a 0) (z 0) bill:=by
    simpa only [Fin.val_zero,registeredFineValues,zeroB,bill] using profiles 0 0 (Nat.zero_le _)
  have sameStart:∀ y:X,A 0 y=registeredPrimaryScale b*
      (physicalSchwartzChirp 2 0 mark.chirp y*(Real.exp (-mark.damping y y):ℂ)):=by
    simpa only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,Q,chirp,H₀] using start
  have pStart:RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G₁ N.frame ident₁ e₀ O (χ 0)
      (ordinaryReturnCovectors c b (field.angular.right pt) carrier₁ (A 0) 0 (a 0) (z 0))
      carrier₁ 0 0 plainF plainH:=by simpa only [zeroB] using plain.2.2.2.2
  have hmatch:pCurrent.amplitude≤(enterMatch:ℝ):=
    (henter.trans (min_le_right _ _)).trans (min_le_right _ _)
  have physicalWidth:=clock band
  have physicalThin:=thin
  have physicalGain:=startGain
  -- Rewrite only the scalar bandwidth, preserving the original R, atoms, and fields.
  rw [actualD] at physicalWidth
  dsimp only [b,bill,mark,carrier₁,χ] at physicalThin physicalGain sameStart pStart
  rw [actualD] at physicalThin physicalGain sameStart pStart
  have firstMatch:=ReachedGaussianPartition.paid_plain_first_position_match_at_exponent par enterMatch
    (matchPay qFrame Unit) ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos
    pCurrent phase wave analytic hmatch R partition i order ℓ (grade 0) need pTail moments j ⟨c,live⟩ atoms l
    (coarse band) (admitted band i j) (cut i) u width physicalWidth physicalThin Metric.isOpen_ball
    observed room (plateIn.trans room) (need+2) (by omega) rowFee invoice Bmatch floor cap lower (rows i)
    oneB invB gradB feeB capB χB (gauss i) (A 0) (a 0) (z 0) plainF plainH bill bNN
    (freq.trans freqB) (right.trans rightB) paidStart sameStart physicalGain pStart
  have firstMatchRead:=firstMatch
  dsimp only at firstMatchRead
  rw [←actualD] at firstMatchRead
  simp only [(R i.val).tensor_eq] at firstMatchRead
  refine ⟨src,A,B,a,z,zeroSrc,zeroB,start,srcSupport,nested,wideB,unitB,thin,gain,χwide,readback,evolves,
    sourceFee,profiles,F,H,plainF,plainH,placed,plain,projected,?_,freq,sameFreq,startGain,oldRead,slow,defect,firstMatchRead⟩
  let e:=site.chart (owner i.val)
  let sel:=Metric.closedBall c (2*((d₀:ℝ)/(h^par.β)))
  let carrier:=doubleVisitPhase b c ξ
  let idn:=fun _:X=>ContinuousLinearMap.id ℝ (E qFrame)
  let G:=site.reference∘(e.symm:X→M)
  have βp:0<h^par.β:=Real.rpow_pos_of_pos site.positive _
  have β1:h^par.β≤1:=Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  obtain ⟨compactχ,_,rawThin,regχ,_,nestedχ,_,_,_,_⟩:=
    (history_fine_masks n ℓ 0).choose_spec.2 (fun _=>0) (fun _=>le_rfl) c d₀ (h^par.β) βp β1
  have ampReg:ContDiff ℝ ∞ α:=((partition.amplitude_data R).2.2.1 i).1
  obtain ⟨weightedSupport,_,_,_,_⟩:=first_material_history_mask_receipts α χ ampReg regχ compactχ
    (fun q=>(χwide q).trans plateIn) ℓ nestedχ
  have clip(q:ℕ):tsupport (weighted q)⊆sel:=
    (weightedSupport q).trans ((rawThin q).trans (charged_ground_thin_support c d₀ βp))
  have dB:(d₀:ℝ)≤(b:ℝ):=by
    apply (sq_le_sq₀ d₀.property.le b.property.le).mp
    rw [show (b:ℝ)^2=2*(d₀:ℝ)^2 from registeredPrimaryWidth_sq d₀]
    linarith only [sq_nonneg (d₀:ℝ)]
  have selIn:sel⊆Metric.closedBall c (u:ℝ):=by
    apply Metric.closedBall_subset_closedBall
    have hd: (d₀:ℝ)/(h^par.β)≤(u:ℝ)/8:=(div_le_div_of_nonneg_right dB βp.le).trans thin
    linarith only [hd,u.property]
  have target:O⊆e.target:=fun y hy=>N.inside (P.inDomain (room hy))
  have closed:IsClosed (e.symm '' sel):=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (selIn.trans (plateIn.trans target)))).isClosed
  intro q
  have absent (y:X) (hy:y∈Metric.closedBall c (u:ℝ)) (outside:y∉sel):
      F q.val (e.symm y)=0 ∧ H q.val (e.symm y)=0:=by
    have no:y∉tsupport (weighted q.val):=fun hit=>outside (clip _ hit)
    obtain ⟨a₀,b₀⟩:=slot_pair_off N.stress (N.metric c) site.σ G N.frame idn e O (weighted q.val)
      _ carrier (F q.val) (H q.val) (placed q).2.2.2.2
      (Metric.isOpen_ball.mem_nhds (plateIn hy)) no
    exact ⟨a₀.eq_of_nhds,b₀.eq_of_nhds⟩
  have shrink (f:M→Y) (wide:tsupport f⊆e.symm '' Metric.closedBall c (u:ℝ))
      (dead:∀y∈Metric.closedBall c (u:ℝ),y∉sel→f (e.symm y)=0):
      tsupport f⊆e.symm '' sel:=by
    apply closure_minimal _ closed
    intro p hp
    obtain ⟨y,hy,rfl⟩:=wide (subset_tsupport _ hp)
    have hc:y∈sel:=by
      by_contra miss
      exact hp (dead y hy miss)
    exact ⟨y,hc,rfl⟩
  exact ⟨shrink _ (placed q).2.2.1 (fun y hy miss=>(absent y hy miss).1),
    shrink _ (placed q).2.2.2.1 (fun y hy miss=>(absent y hy miss).2)⟩

noncomputable def ordinaryChargedReturnObserver (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) : ℕ :=
  let visits:=2*nativeGridFeedbackDepth n stage+2
  let output:=Checks.outputGrade (blockExponent (stage+1))
  let base:=8*(output+1)+1
  let pTail:=registeredRoomThinMoments stage visits par.β (par.η+7*(blockExponent stage/5120))
  let request:=ordinaryNativeProfileLadder
    (ordinaryEarlyInverseRequest (n:=n) (M:=M) Vg dim)
    (ordinaryEarlyActionRequest (n:=n) (M:=M) Vg dim)
  historyProfileOrder request pTail base (visits+1)+2

theorem ordinaryChargedReturnObserver_positive (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    1≤ordinaryChargedReturnObserver (M:=M) Vg dim par := by
  unfold ordinaryChargedReturnObserver
  omega


def ordinaryChargedReturnSpatialOrder (stage extra : ℕ) : ℕ :=
  max (8*(Checks.outputGrade (blockExponent (stage+1))+1)) extra

noncomputable def ordinaryChargedReturnObserverFor (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (extra : ℕ) : ℕ :=
  let visits:=2*nativeGridFeedbackDepth n stage+2
  let base:=ordinaryChargedReturnSpatialOrder stage extra+1
  let pTail:=registeredRoomThinMoments stage visits par.β (par.η+7*(blockExponent stage/5120))
  let request:=ordinaryNativeProfileLadder
    (ordinaryEarlyInverseRequest (n:=n) (M:=M) Vg dim)
    (ordinaryEarlyActionRequest (n:=n) (M:=M) Vg dim)
  historyProfileOrder request pTail base (visits+1)+2

theorem ordinaryChargedReturnObserverFor_positive (Vg : Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (dim : ℕ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (extra : ℕ) :
    1≤ordinaryChargedReturnObserverFor (M:=M) Vg dim par extra := by
  unfold ordinaryChargedReturnObserverFor
  omega


#print axioms ordinaryChargedReturnObserver
#print axioms ordinaryChargedReturnObserver_positive

/-- The fixed spectral and cubature receipt of the original full book. Both
weights and all later shifted rows consume this one set of joint nodes. -/
def OriginalTerminalTemplates.Anchors.ChargedMixedGridDraw [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (ε₀ : ℝ) (dᵥ : ℕ) (exponent : ℝ) (sheets arityCap : ℕ)
    (inverseBound gain : ℝ) (single pair : ℝ≥0) : Prop :=
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det|

/-- Fix the count loss on the original booked product before selecting the
observer. The continuation is executed now, before any amplitude, on its
entire fixed sampler. The draw receipt is the original producer's actual
callback, not a new source inferred from equality of exponents. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_grid_with_native_observer
    [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain)
    (countBefore : ℕ → ℝ≥0) (shapeOrder : ℕ)
    (Ready : (∀k,PhysicalFeedbackParameters n k) → ℕ → (ℕ→ℕ) → Prop)
    (install : ∀ par jobs, (∀ k,1≤jobs k) → Ready par shapeOrder jobs) :
    ∃ ε₀ > (0:ℝ), ∃ probeOrder dᵥ : ℕ, 0 < probeOrder ∧ 0 < dᵥ ∧
    ∃ exponent:{v:ℝ//0<v}, (exponent:ℝ)=min (1/(2*(probeOrder:ℝ))) (1/(4*(n:ℝ))) ∧
    ∃ single pair : ℝ≥0,
      let reserveLoss := spectralCalibration n (dᵥ+6*n*(1+2)) exponent
      let countLoss := fun r=>countBefore r+reserveLoss+1250
      let parAt := fun r=>nativeRegisteredTwoTierSampling n r
        (Checks.outputGrade (blockExponent (r+1))) (countLoss r)
      let observer := fun r=>ordinaryChargedReturnObserver (M:=M) S qFrame (parAt r)
      (∀r,(parAt r).η<blockExponent r/400000) ∧
      (∀r,12*(n:ℝ)*((parAt r).β+(parAt r).β+(parAt r).β) <
        min ((parAt r).η-(parAt r).β) ((exponent:ℝ)*(parAt r).η-2*(dᵥ:ℝ)*(parAt r).β)) ∧
      Ready parAt shapeOrder observer ∧
      bank.ChargedMixedGridDraw dual basis ε₀ dᵥ exponent sheets arityCap inverseBound gain single pair := by
  classical
  obtain ⟨ε₀,hε,m,d,hm,hd,ePos,single,pair,draw⟩ :=
    bank.exists_charged_mixed_grid_packets rp dual basis windows pivot smoothShape spatial
      sheets arityCap inverseBound gain boundOne gainNN
  let exponent : {v:ℝ//0<v} := ⟨min (1/(2*(m:ℝ))) (1/(4*(n:ℝ))),ePos⟩
  refine ⟨ε₀,hε,m,d,hm,hd,exponent,rfl,single,pair,?_⟩
  intro reserveLoss countLoss parAt observer
  have one : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have nPos : 0<(n:ℝ) := zero_lt_one.trans_le one
  have exponent_le : (exponent:ℝ) ≤ 1 :=
    (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr
      (by linarith only [one]))
  have paid (k:ℕ) : reserveLoss ≤ countLoss k :=
    (le_add_of_nonneg_left (show 0≤countBefore k from bot_le)).trans
      (le_add_of_nonneg_right (by norm_num))
  have angle (k:ℕ) : (parAt k).η<blockExponent k/400000 := by
    let loss := nativeRegisteredTwoTierLoss n k (Checks.outputGrade (blockExponent (k+1))) (countLoss k)
    let total := feedbackLossTotal Finset.univ loss
    have reserve : (1250:ℝ)≤(countLoss k:ℝ) :=
      NNReal.coe_le_coe.mpr (le_add_of_nonneg_left
        (show 0≤countBefore k+reserveLoss from bot_le))
    have enough : (1250:ℝ)≤total := reserve.trans (nativeRegisteredTwoTierLoss_count _ _ _ _)
    have maxEta := feedbackSamplingEta_block n k total
    have hD : 0<320*(1+total) := by linarith only [enough]
    have h := (le_div_iff₀ hD).mp maxEta
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<400000)).mpr
    have strict : (400000:ℝ)<320*(1+total) := by linarith only [enough]
    exact (mul_lt_mul_of_pos_left strict (parAt k).eta_pos).trans_le h
  refine ⟨angle,?_,install parAt observer (fun k =>
    ordinaryChargedReturnObserver_positive (M:=M) S qFrame (parAt k)),draw⟩
  intro k
  have price := nativeRegisteredTwoTierSampling_halo n k (Checks.outputGrade (blockExponent (k+1))) d 1
    (show 1≤n by omega) exponent exponent_le (countLoss k) (paid k)
  rw [show 12*(n:ℝ)*((parAt k).β+(parAt k).β+(parAt k).β) =
    12*((n:ℝ)*((1:ℝ)+2)*(parAt k).β) by ring]
  exact lt_min price.1 price.2


theorem native_scheduled_real_clock_range {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (pos:0<levels) (t:Fin levels) :
    blockExponent stage+2*(par.β/(levels:ℝ))*t.val∈
      Icc (blockExponent stage) (blockExponent stage+2*par.β) := by
  have levelsPos:0<(levels:ℝ):=by exact_mod_cast pos
  have index:(t.val:ℝ)≤(levels:ℝ):=by exact_mod_cast t.isLt.le
  have slope:0≤par.β/(levels:ℝ):=div_nonneg par.beta_pos.le levelsPos.le
  have h:2*(par.β/(levels:ℝ))*(t.val:ℝ)≤2*par.β := calc
    _≤2*(par.β/(levels:ℝ))*(levels:ℝ):=mul_le_mul_of_nonneg_left index (mul_nonneg (by norm_num) slope)
    _=2*par.β:=by rw [mul_assoc,div_mul_cancel₀ _ levelsPos.ne']
  exact ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) slope) (Nat.cast_nonneg _)),
    add_le_add_left h _⟩

def OriginalTerminalTemplates.Anchors.ChargedScheduledGridDraw [DecidableEq L]
    (levels:ℕ→ℕ) (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (ε₀ : ℝ) (dᵥ : ℕ) (exponent : ℝ) (sheets arityCap : ℕ)
    (inverseBound gain : ℝ) (single pair : ℝ≥0) : Prop :=
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Clock:=Fin (levels stage)
        let x:=fun t:Clock=>blockExponent stage+2*(par.β/(levels stage:ℝ))*t.val
        let step:=fun t:Clock=> (⟨Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β,
          mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))
            (Real.rpow_pos_of_pos site.positive _)⟩ : {s:ℝ//0<s})
        let Sites := fun t:Clock ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Clock,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Clock,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
        let wave:=fun a:Node=>h₀^(x a.1)
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        ∃ packets : ∀ t:Clock,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := registeredWordWavelength word wave
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(fast/wave k)) • rf a k (draw k))).det|

theorem OriginalTerminalTemplates.Anchors.charged_scheduled_grid_with_native_observer_for_at_orders
    [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain)
    (levels:ℕ→ℕ) (levelsPos:∀ k,0<levels k)
    (countBefore : ℕ → ℝ≥0) (shapeOrder : ℕ)
    (spatialRequested : (k:ℕ) → PhysicalFeedbackParameters n k → ℕ)
    (positive : ∀ k P,1≤spatialRequested k P)
    (Ready : (∀k,PhysicalFeedbackParameters n k) → ℕ → (ℕ→ℕ) → Prop)
    (install : ∀ par jobs, (∀ k,1≤jobs k) → Ready par shapeOrder jobs) :
    ∃ ε₀ > (0:ℝ), ∃ probeOrder dᵥ : ℕ, 0 < probeOrder ∧ 0 < dᵥ ∧
    ∃ exponent:{v:ℝ//0<v}, (exponent:ℝ)=min (1/(2*(probeOrder:ℝ))) (1/(4*(n:ℝ))) ∧
    ∃ single pair : ℝ≥0,
      let reserveLoss := spectralCalibration n (dᵥ+6*n*(1+2)) exponent
      let countLoss := fun r=>countBefore r+reserveLoss+1250
      let parAt := fun r=>nativeRegisteredTwoTierSampling n r
        (Checks.outputGrade (blockExponent (r+1))) (countLoss r)
      let observer := fun r=>spatialRequested r (parAt r)
      (∀r,(parAt r).η<blockExponent r/400000) ∧
      (∀r,12*(n:ℝ)*((parAt r).β+(parAt r).β+(parAt r).β) <
        min ((parAt r).η-(parAt r).β) ((exponent:ℝ)*(parAt r).η-2*(dᵥ:ℝ)*(parAt r).β)) ∧
      Ready parAt shapeOrder observer ∧
      bank.ChargedScheduledGridDraw levels dual basis ε₀ dᵥ exponent sheets arityCap inverseBound gain single pair := by
  classical
  obtain ⟨ε₀,hε,m,d,hm,hd,ePos,single,pair,draw⟩ :=
    bank.exists_charged_scheduled_grid_packets rp dual basis windows pivot smoothShape spatial
      sheets arityCap inverseBound gain boundOne gainNN
  let exponent : {v:ℝ//0<v} := ⟨min (1/(2*(m:ℝ))) (1/(4*(n:ℝ))),ePos⟩
  refine ⟨ε₀,hε,m,d,hm,hd,exponent,rfl,single,pair,?_⟩
  intro reserveLoss countLoss parAt observer
  have one : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have nPos : 0<(n:ℝ) := zero_lt_one.trans_le one
  have exponent_le : (exponent:ℝ) ≤ 1 :=
    (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr
      (by linarith only [one]))
  have paid (k:ℕ) : reserveLoss ≤ countLoss k :=
    (le_add_of_nonneg_left (show 0≤countBefore k from bot_le)).trans
      (le_add_of_nonneg_right (by norm_num))
  have angle (k:ℕ) : (parAt k).η<blockExponent k/400000 := by
    let loss := nativeRegisteredTwoTierLoss n k (Checks.outputGrade (blockExponent (k+1))) (countLoss k)
    let total := feedbackLossTotal Finset.univ loss
    have reserve : (1250:ℝ)≤(countLoss k:ℝ) :=
      NNReal.coe_le_coe.mpr (le_add_of_nonneg_left
        (show 0≤countBefore k+reserveLoss from bot_le))
    have enough : (1250:ℝ)≤total := reserve.trans (nativeRegisteredTwoTierLoss_count _ _ _ _)
    have maxEta := feedbackSamplingEta_block n k total
    have hD : 0<320*(1+total) := by linarith only [enough]
    have h := (le_div_iff₀ hD).mp maxEta
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<400000)).mpr
    have strict : (400000:ℝ)<320*(1+total) := by linarith only [enough]
    exact (mul_lt_mul_of_pos_left strict (parAt k).eta_pos).trans_le h
  refine ⟨angle,?_,install parAt observer (fun k=>positive k (parAt k)),?_⟩
  · intro k
    have price := nativeRegisteredTwoTierSampling_halo n k (Checks.outputGrade (blockExponent (k+1))) d 1
      (show 1≤n by omega) exponent exponent_le (countLoss k) (paid k)
    rw [show 12*(n:ℝ)*((parAt k).β+(parAt k).β+(parAt k).β) =
      12*((n:ℝ)*((1:ℝ)+2)*(parAt k).β) by ring]
    exact lt_min price.1 price.2
  · intro stage P site thinAt own R E₀ trace w bumps widths degree slots reserve reservePos sheetCount
      arity shape arityBound strata halo nonnegative haloFit Clock x step Sites Node centers owner zone ref ticket mass reading
      ratio cap h₀ cost₁ cost₂ dependency coord wave idv chartRead rf
    have inRange (a:Node):wave a∈Icc (h₀^(blockExponent stage+2*P.β)) (h₀^blockExponent stage):=
      let box:=native_scheduled_real_clock_range P (levelsPos stage) a.1
      ⟨Real.rpow_le_rpow_of_exponent_ge site.positive site.small box.2,
        Real.rpow_le_rpow_of_exponent_ge site.positive site.small box.1⟩
    exact draw stage P thinAt own R E₀ trace w bumps widths Clock step degree slots reserve reservePos sheetCount
      arity shape arityBound strata halo nonnegative haloFit dependency coord wave inRange

theorem OriginalRadialDensityInstallationWithRowPricesAndSceneObserverAtAngularOrder.prepay_full_native_observers_scheduled
    [DecidableEq L] {tol : ℝ}
    (rPos : 0<r)
    (installation :
      OriginalRadialDensityInstallationWithRowPricesAndSceneObserverAtAngularOrder (keepDensity:=true) (tol:=tol)
        (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=fun i=>ordinaryLaw i) (bodies:=fun i=>ordinaryBody i)
        (names:=names) (atlas:=atlas) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height)
        (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
        (hh:=hh) (seed:=seed) (spray:=spray) (q:=parameter) (rawSmooth:=rawSmooth)
        (core:=core) (copies:=copies) r true)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2≤n)
    (inverseBound gain : ℝ) (boundOne : 1≤inverseBound) (gainNN : 0≤gain)
    (levels:ℕ→ℕ) (levelsPos:∀ k,0<levels k)
    (countBefore : ℕ→ℝ≥0) (shapeOrder : ℕ)
    (requested extraSpatial angleRequested : (k:ℕ) → PhysicalFeedbackParameters n k → ℕ) :
    ∃ book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb (fun i=>ordinaryLaw i) (fun i=>ordinaryBody i) r,
    ∃ δ : ℝ,∃ hd : 0<δ,∃ small : δ≤r,∃ bank : book.Anchors δ hd small,
    tol≤δ/8 ∧ bank.sampledBookPrices true ∧
    (∀ i side room,(book.template i side room).ShapePivotRadius (2*r)) ∧
    ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry : MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
    ∃ ε₀ > (0:ℝ), ∃ probeOrder dᵥ : ℕ, 0<probeOrder ∧ 0<dᵥ ∧
    ∃ exponent : {v:ℝ // 0<v},
    (exponent:ℝ)=min (1/(2*(probeOrder:ℝ))) (1/(4*(n:ℝ))) ∧ ∃ single pair : ℝ≥0,
      let sheets := ∑ i, Fintype.card (bank.Label i true)
      let arityCap := bank.momentArityBound
      let reserveLoss := spectralCalibration n (dᵥ+6*n*(1+2)) exponent
      let countLoss := fun k=>countBefore k+reserveLoss+1250
      let parAt := fun k=>nativeRegisteredTwoTierSampling n k
        (Checks.outputGrade (blockExponent (k+1))) (countLoss k)
      let observer := fun k=>max (ordinaryChargedReturnObserverFor (M:=M) S qFrame (parAt k) (requested k (parAt k)))
        (extraSpatial k (parAt k))
      (∀k,(parAt k).η<blockExponent k/400000) ∧
      (∀k,12*(n:ℝ)*((parAt k).β+(parAt k).β+(parAt k).β) <
        min ((parAt k).η-(parAt k).β) ((exponent:ℝ)*(parAt k).η-2*(dᵥ:ℝ)*(parAt k).β)) ∧
      OriginalRadialDensityObserverFlightAtAngularOrder (keepDensity:=true) (tol:=tol) (q:=parameter) (hh:=hh)
        (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (seed:=seed)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) bank physical γ scalar cap₂ geometry
        true parAt shapeOrder observer (some (fun k=>angleRequested k (parAt k))) ∧
      bank.ChargedScheduledGridDraw levels dual basis ε₀ dᵥ exponent sheets arityCap inverseBound gain single pair := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,pivot,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothed,serve⟩ := installation
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,pivot,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothed,?_⟩
  exact bank.charged_scheduled_grid_with_native_observer_for_at_orders rPos dual basis cash.2 pivot smoothShape spatial
    (∑ i, Fintype.card (bank.Label i true)) bank.momentArityBound inverseBound gain boundOne gainNN
    levels levelsPos countBefore shapeOrder
    (fun k par=>max (ordinaryChargedReturnObserverFor (M:=M) S qFrame par (requested k par)) (extraSpatial k par))
    (fun k par=>(ordinaryChargedReturnObserverFor_positive (M:=M) S qFrame par (requested k par)).trans (le_max_left _ _))
    (fun par ord J => OriginalRadialDensityObserverFlightAtAngularOrder (keepDensity:=true) (tol:=tol) (q:=parameter) (hh:=hh)
        (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) bank physical γ scalar cap₂
      geometry true par ord J (some (fun k=>angleRequested k (par k))))
    (fun par J hJ => serve par shapeOrder J hJ (some (fun k=>angleRequested k (par k))))



theorem native_total_primary_component {I Idx:Type*} [Fintype I] [Fintype Idx]
    (site:MixedPhysicalSite Key Idx n M) (family:I→PhysicalBand n M)
    (s:I→ℝ) (positive:∀i,0≤s i) (unit:∀i,s i≤1) (m:ℕ)
    (wave:∀i a,(family i).wavelength a≠0)
    (value error:∀i,Idx→X→Fin (family i).count→ℝ)
    (errorNN:∀i o z a,0≤error i o z a)
    (native:∀i o z,z∈site.obs o→∀ a:Fin (family i).count,
      NativePacketBound (site.chart o) z (m+2) site.δ
        ((family i).primary.realPosition a) (value i o z a))
    (strain:∀i o z,z∈site.obs o→∀ a:Fin (family i).count,∀ k≤m,∀ u v:X,
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference ((family i).primary.realPosition a)))
        z k site.δ (error i o z a*(‖u‖*‖v‖))))
    (move:∀o z,z∈site.obs o→|Real.sqrt site.amplitude|*(∑ i,∑ a,value i o z a)≤
      site.amplitude^(1/2-1/40:ℝ))
    (compare:∀o z,z∈site.obs o→|Real.sqrt site.amplitude|*(∑ i,∑ a,error i o z a)≤
      site.amplitude^(17/8:ℝ)/2) :
    let U:=PhysicalBand.total family s
    QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt site.amplitude)
      site.σ site.amplitude site.δ 1 1 {U.weight} := by
  classical
  intro U
  let ix : Fin U.weight.count ≃ PhysicalBand.Label family := PhysicalBand.read family
  let value₀ (o:Idx) (z:X) (a:Fin U.weight.count) := value (ix a).1 o z (ix a).2
  let error₀ (o:Idx) (z:X) (_:ℕ) (a:Fin U.weight.count) := error (ix a).1 o z (ix a).2
  have field (a:Fin U.weight.count) :
      U.weight.realField a=Real.sqrt (s (ix a).1) • (family (ix a).1).primary.realPosition (ix a).2 := by
    funext x
    change ((fixedLabelCells (Fintype.card (PhysicalBand.Label family))).positions
      (primaryAtomicLaw (PhysicalBand.mass family s)) id (PhysicalBand.raw family)).realPosition a x=_
    rw [PhysicalBand.positions family s positive]
    rfl
  have clock (a:Fin U.weight.count) : U.weight.wavelength a≠0 :=
    wave (ix a).1 (ix a).2
  have target (o:Idx) (z:X) (hz:z∈site.obs o) : z∈(site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have paid (o:Idx) (z:X) (hz:z∈site.obs o) (a:Fin U.weight.count) :
      NativePacketBound (site.chart o) z (m+2) site.δ (U.weight.realField a) (value₀ o z a) := by
    let e:=site.chart o
    let i:=ix a
    let c:=Real.sqrt (s i.1)
    let F:=(family i.1).primary.realPosition i.2
    have cn:0≤c:=Real.sqrt_nonneg _
    have cu:c≤1:=(Real.sqrt_le_sqrt (unit i.1)).trans_eq Real.sqrt_one
    have observe:=native i.1 o z hz i.2
    have nn:0≤value₀ o z a:=(norm_nonneg _).trans observe.1
    have he:e∈maximalAtlas IM ∞ M:=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have reg : ContDiffOn ℝ ∞ (F ∘ (e.symm:X→M)) e.target :=
      (((family i.1).primary.realSmooth i.2).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    rw [field]
    change NativePacketBound e z (m+2) site.δ (c • F) (value₀ o z a)
    refine ⟨?_,?_⟩
    · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg cn]
      exact (mul_le_mul_of_nonneg_left observe.1 cn).trans (mul_le_of_le_one_left nn cu)
    · intro k hk
      have old:=observe.2 k hk
      have seen:=target o z hz
      have regular : ContDiffAt ℝ (k+1:ℕ) (F ∘ (e.symm:X→M)) z :=
        (reg.contDiffAt (e.open_target.mem_nhds seen)).of_le (by simp)
      rw [iteratedFDerivWithin_of_isOpen (k+1) e.open_target seen] at old ⊢
      change site.δ^k*‖iteratedFDeriv ℝ (k+1) (c • (F ∘ (e.symm:X→M))) z‖≤_
      rw [iteratedFDeriv_const_smul_apply regular,norm_smul,Real.norm_eq_abs,abs_of_nonneg cn,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left old cn).trans (mul_le_of_le_one_left nn cu)
  have signs (o:Idx) (z:X) (hz:z∈site.obs o) (a:Fin U.weight.count)
      (k:ℕ) (hk:k≤m) (u v:X) :
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference (U.weight.realField a)))
        z k site.δ (error₀ o z k a*(‖u‖*‖v‖))) := by
    let e:=site.chart o
    let i:=ix a
    let c:=Real.sqrt (s i.1)
    let F:=(family i.1).primary.realPosition i.2
    let f:=quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference F)
    have cn:0≤c:=Real.sqrt_nonneg _
    have cu:c≤1:=(Real.sqrt_le_sqrt (unit i.1)).trans_eq Real.sqrt_one
    have nn:0≤error₀ o z k a*(‖u‖*‖v‖):=
      mul_nonneg (errorNN i.1 o z i.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have scalar : quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference (U.weight.realField a)) = c • f := by
      funext y
      rw [field]
      exact primary_strain_smul site.reference c ((family i.1).primary.realSmooth i.2)
        site.σ e u v y
    obtain ⟨old⟩:=strain i.1 o z hz i.2 k hk u v
    rw [scalar]
    refine ⟨⟨old.window,old.isOpen,old.mem,old.reg.const_smul c,?_⟩⟩
    have prev:=old.bound
    have regular : ContDiffAt ℝ k f z := old.reg.contDiffAt (old.isOpen.mem_nhds old.mem)
    rw [iteratedFDerivWithin_of_isOpen k old.isOpen old.mem] at prev ⊢
    rw [iteratedFDeriv_const_smul_apply regular,norm_smul,Real.norm_eq_abs,abs_of_nonneg cn,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left prev cn).trans (mul_le_of_le_one_left nn cu)
  have movement (o:Idx) (z:X) (hz:z∈site.obs o) :
      |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,value₀ o z a)≤
        1*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2)) := by
    change |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,value (ix a).1 o z (ix a).2)≤_
    rw [ix.sum_comp (fun p↦value p.1 o z p.2),Fintype.sum_sigma]
    simpa only [pow_one,zero_add,one_mul,mul_zero,zero_div,Real.rpow_zero,mul_one] using move o z hz
  have comparison (o:Idx) (z:X) (hz:z∈site.obs o) (k:ℕ) (_:k≤m) :
      |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,error₀ o z k a)≤1*site.amplitude^(2+1/8:ℝ) := by
    change |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,error (ix a).1 o z (ix a).2)≤_
    rw [ix.sum_comp (fun p↦error p.1 o z p.2),Fintype.sum_sigma,pow_one,one_mul,
      show (2+1/8:ℝ)=17/8 by norm_num]
    exact (compare o z hz).trans (half_le_self (Real.rpow_nonneg site.positive.le _))
  let finished := PrimaryFeedbackComponents.of_homogeneous_bounds site U m 1 1 rfl
    value₀ error₀ clock paid signs movement comparison
  have same : finished.selected=U := by
    simp only [finished,PrimaryFeedbackComponents.of_homogeneous_bounds_selected]
  simpa only [same] using finished.componentSolve

theorem native_scheduled_component_after_guarded_mean
    {stage levels:ℕ} {L:Type*} [Fintype L]
    (site:MixedPhysicalSite Key L n M) (m:ℕ)
    (family:Fin levels→PhysicalBand n M)
    {Address:Fin levels→Type*} [∀ i,Fintype (Address i)]
    (replacement:∀ i,Address i→QuarticWeight n M)
    (slot:∀ i a,Fin (replacement i a).count)
    (imag:∀ i a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement i a).imagField (slot i a)))
    (retained:∀ i,∃ (mean:QuarticMeanField n M) (count:ℕ) (fields:Fin count→QuarticMeanField n M),
      family i=PhysicalBand.withNormalFields (chargedReturnedBand (replacement i) (slot i) (imag i) mean) fields)
    (d:Fin levels→OffsetPos) (wave:∀ i a,(replacement i a).wavelength (slot i a)=(d i:ℝ)^2)
    (error value:∀ i,L→X→Address i→ℝ)
    (errorNN:∀ i o z a,0≤error i o z a)
    (signed:∀ i o z,z∈site.obs o→∀ k≤m,∀ (a:Address i) (v w:X),
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) v w
        (linearStrain (I:=IM) site.σ site.reference ((replacement i a).realField (slot i a))))
        z k site.δ (error i o z a*(‖v‖*‖w‖))))
    (motion:∀ i o z,z∈site.obs o→∀ a:Address i,
      NativePacketBound (site.chart o) z (m+2) site.δ ((replacement i a).realField (slot i a)) (value i o z a))
    (signedCap motionCap:ℝ)
    (signedSum:∀ i o z,(∑ a,error i o z a)≤signedCap)
    (motionSum:∀ i o z,(∑ a,value i o z a)≤motionCap)
    (paySigns:∀ a:Fin levels→ℝ,(∀ i,a i≤signedCap)→
      |Real.sqrt site.amplitude|*(∑ i,a i)≤site.amplitude^(17/8:ℝ)/2)
    (payMotion:∀ a:Fin levels→ℝ,(∀ i,a i≤motionCap)→
      |Real.sqrt site.amplitude|*(∑ i,a i)≤site.amplitude^(1/2-1/40:ℝ)) :
    let s:=fun i:Fin levels=>(site.amplitude^(blockExponent stage/4096))^i.val
    let U:=PhysicalBand.total family s
    QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt site.amplitude)
      site.σ site.amplitude site.δ 1 1 {U.weight} := by
  classical
  intro s U
  have naddr (i:Fin levels):(family i).count=Fintype.card (Address i):=by
    obtain ⟨mean,count,fields,same⟩:=retained i
    exact congrArg PhysicalBand.count same
  let ix (i:Fin levels):Fin (family i).count≃Address i:=
    (finCongr (naddr i)).trans (Fintype.equivFin (Address i)).symm
  have readEq (i:Fin levels) (a:Fin (family i).count) :
      (family i).primary.realPosition a=(replacement i (ix i a)).realField (slot i (ix i a)) ∧
      (family i).primary.imagPosition a=(replacement i (ix i a)).imagField (slot i (ix i a)) ∧
      (family i).wavelength a=(replacement i (ix i a)).wavelength (slot i (ix i a)) := by
    obtain ⟨mean,count,fields,same⟩:=retained i
    exact native_charged_band_canonical_index (replacement i) (slot i) (imag i) (family i) mean fields same a
  let signedFee (i:Fin levels) (o:L) (z:X) (a:Fin (family i).count):=error i o z (ix i a)
  let motionFee (i:Fin levels) (o:L) (z:X) (a:Fin (family i).count):=value i o z (ix i a)
  have nonnegative (i:Fin levels):0≤s i:=pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  have contract (i:Fin levels):s i≤1:=
    pow_le_one₀ (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_le_one site.positive.le site.small (div_nonneg (blockExponent_pos stage).le (by norm_num))) _
  have clock (i:Fin levels) (a:Fin (family i).count):(family i).wavelength a≠0:=by
    rw [(readEq i a).2.2,wave]
    exact (sq_pos_of_pos (d i).property).ne'
  have paidSigns (i:Fin levels) (o:L) (z:X) (hz:z∈site.obs o) (a:Fin (family i).count)
      (k:ℕ) (hk:k≤m) (v w:X) :
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) v w
        (linearStrain (I:=IM) site.σ site.reference ((family i).primary.realPosition a)))
        z k site.δ (signedFee i o z a*(‖v‖*‖w‖))) := by
    simpa only [signedFee,(readEq i a).1] using signed i o z hz k hk (ix i a) v w
  have paidMotion (i:Fin levels) (o:L) (z:X) (hz:z∈site.obs o) (a:Fin (family i).count) :
      NativePacketBound (site.chart o) z (m+2) site.δ ((family i).primary.realPosition a) (motionFee i o z a) := by
    simpa only [motionFee,(readEq i a).1] using motion i o z hz (ix i a)
  have combinedSigns (o:L) (z:X) :
      |Real.sqrt site.amplitude|*(∑ i,∑ a,signedFee i o z a)≤site.amplitude^(17/8:ℝ)/2 := by
    apply paySigns
    intro i
    change (∑ a,error i o z (ix i a))≤_
    rw [(ix i).sum_comp (error i o z)]
    exact signedSum i o z
  have combinedMotion (o:L) (z:X) :
      |Real.sqrt site.amplitude|*(∑ i,∑ a,motionFee i o z a)≤site.amplitude^(1/2-1/40:ℝ) := by
    apply payMotion
    intro i
    change (∑ a,value i o z (ix i a))≤_
    rw [(ix i).sum_comp (value i o z)]
    exact motionSum i o z
  exact native_total_primary_component site family s nonnegative contract m clock motionFee signedFee
    (fun i o z a↦errorNN i o z (ix i a)) paidMotion paidSigns
    (fun o z _↦combinedMotion o z) (fun o z _↦combinedSigns o z)


#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_grid_with_native_observer

/-- Read the new diagonal defect at the width of the original positive
cubature. Only the new correction is restricted from the wider return
window; the old scalar defects are not rescaled upwards. -/
private theorem charged_component_defect_sub
    (leading physical sampled correction:X→ChartForm X)
    (O Z:Set X) (op:IsOpen O) (inside:Z⊆O)
    (m k:ℕ) (hk:k≤m) (δ b:{v:ℝ // 0<v}) (fit:(δ:ℝ)≤(b:ℝ))
    (z:X) (hz:z∈Z) (v w:X) (leftFee rightFee changeFee total:ℝ)
    (left:QuarticComponentJet (fun y↦(leading y-physical y) v w) z k δ (leftFee*(‖v‖*‖w‖)))
    (right:QuarticComponentJet (fun y↦(physical y-sampled y) v w) z k δ (rightFee*(‖v‖*‖w‖)))
    (correctionJet:ForcingJet m b O Z correction changeFee)
    (spent:leftFee+rightFee+changeFee≤total) :
    Nonempty (QuarticComponentJet (fun y↦(leading y-(sampled y+correction y)) v w) z k δ
      (total*(‖v‖*‖w‖))) := by
  have obs:=inside hz
  have deltaReg:ContDiffAt ℝ k correction z :=
    (correctionJet.smooth.contDiffAt (op.mem_nhds obs)).of_le (by simp)
  have deltaBound:(δ:ℝ)^k*‖iteratedFDeriv ℝ k correction z‖≤changeFee :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le fit _) (norm_nonneg _)).trans
      (correctionJet.budget.2.2 k hk z hz)
  obtain ⟨cut⟩ := quadrature_bilinear_jet op obs deltaReg.contDiffWithinAt δ.property.le
    deltaBound v w
  have localL:=left.reg.contDiffAt (left.isOpen.mem_nhds left.mem)
  have localR:=right.reg.contDiffAt (right.isOpen.mem_nhds right.mem)
  have localC:=cut.reg.contDiffAt (cut.isOpen.mem_nhds cut.mem)
  let l:=fun y↦(leading y-physical y) v w
  let r:=fun y↦(physical y-sampled y) v w
  let c:=fun y↦correction y v w
  have eq : (fun y↦(leading y-(sampled y+correction y)) v w)=l+r-c := by
    funext y
    simp only [l,r,c,Pi.add_apply,Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
    ring
  rw [eq]
  refine ⟨⟨O,op,obs,((localL.add localR).sub localC).contDiffWithinAt,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op obs,iteratedFDeriv_sub_apply (localL.add localR) localC,
    iteratedFDeriv_add_apply localL localR]
  have ll := left.restrict_bound op obs
  have rr := right.restrict_bound op obs
  have cc := cut.restrict_bound op obs
  rw [iteratedFDerivWithin_of_isOpen k op obs] at ll rr cc
  calc
    _ ≤ (δ:ℝ)^k*(‖iteratedFDeriv ℝ k l z‖+‖iteratedFDeriv ℝ k r z‖+‖iteratedFDeriv ℝ k c z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add_right (norm_add_le _ _) _))) (pow_nonneg δ.property.le _)
    _ = (δ:ℝ)^k*‖iteratedFDeriv ℝ k l z‖+(δ:ℝ)^k*‖iteratedFDeriv ℝ k r z‖+
          (δ:ℝ)^k*‖iteratedFDeriv ℝ k c z‖ := by ring
    _ ≤ (leftFee+rightFee+changeFee)*(‖v‖*‖w‖) := by
      simpa only [add_mul] using add_le_add (add_le_add ll rr) cc
    _ ≤ _ := mul_le_mul_of_nonneg_right spent (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The actual middle-source cutoffs are one on the retained preceding
source. Therefore selecting each placed visit once leaves only the final
registered kernel source, including the first material commutator. -/
private theorem native_material_cut_telescope {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (ℓ:ℕ) (χ:ℕ→X→ℝ) (c:X) (b:{x:ℝ // 0<x})
    (src:Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ)) (zero:src 0=0)
    (kept:∀ p:Fin (ℓ+1), tsupport (src p.succ:X→K→L[ℝ]ℂ) ⊆
      (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (χ p.val))
    (nested:∀ p<ℓ,∀ x∈tsupport (χ p),χ (p+1) x=1) (y:X) (q:K) :
    (∑ p:Fin (ℓ+1),(χ p.val (c+(b:ℝ) • y):ℂ)*src p.castSucc y q-src p.succ y q)
      = -src (Fin.last (ℓ+1)) y q := by
  have paidInput (p:Fin (ℓ+1)) :
      (χ p.val (c+(b:ℝ) • y):ℂ)*src p.castSucc y q=src p.castSucc y q := by
    by_cases atZero : p.val=0
    · have eq : p.castSucc=(0:Fin (ℓ+2)) := Fin.ext atZero
      rw [eq,zero]
      simp
    · by_cases nz : src p.castSucc y q=0
      · simp only [nz,mul_zero]
      let prev : Fin (ℓ+1) := ⟨p.val-1,by omega⟩
      have eq : prev.succ=p.castSucc := Fin.ext (by dsimp only [prev]; omega)
      have point : y∈tsupport (src p.castSucc : X→K→L[ℝ]ℂ) :=
        subset_tsupport _ (fun fail ↦ nz (by
          change src p.castSucc y=0 at fail
          rw [fail,ContinuousLinearMap.zero_apply]))
      have touch := kept prev (by simpa only [eq] using point)
      have value := nested prev.val (by dsimp only [prev]; omega) (c+(b:ℝ) • y) touch
      have idx : prev.val+1=p.val := by dsimp only [prev]; omega
      rw [idx,value,Complex.ofReal_one,one_mul]
  simp only [Finset.sum_sub_distrib,paidInput]
  have endSum := Fin.sum_univ_castSucc (fun r:Fin (ℓ+2)↦src r y q)
  have startSum := Fin.sum_univ_succ (fun r:Fin (ℓ+2)↦src r y q)
  simp only [zero,SchwartzMap.zero_apply,ContinuousLinearMap.zero_apply,zero_add] at startSum
  linear_combination startSum-endSum

/-- Intertwine the exact center and live kernel projections without choosing
a new frame, contour or marked point. The inverse is the operator inverse
on the fixed ambient stress space, so its compact price precedes the node. -/
private def nativeProjectionIntertwiner {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P₀ P:S→L[ℝ]S) : S→L[ℝ]S :=
  ContinuousLinearMap.id ℝ S+(P-P₀).comp ((2:ℝ) • P₀-ContinuousLinearMap.id ℝ S)

private theorem nativeProjectionIntertwiner_near {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P₀ P:S→L[ℝ]S) :
    ‖nativeProjectionIntertwiner P₀ P-ContinuousLinearMap.id ℝ S‖≤‖P-P₀‖*(2*‖P₀‖+1) := by
  rw [nativeProjectionIntertwiner,add_sub_cancel_left]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact add_le_add_left (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=S)) _

private theorem native_return_center_kernel_lift
    {S T:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (met:S≃L[ℝ]StrongDual ℝ S) (positive:∀ u:S,u≠0→0<met u u)
    (B₀ B:S→L[ℝ]T) (onto₀:Function.Surjective B₀) (onto:Function.Surjective B) :
    let P₀:=metricKernelProjection met B₀
    let P:=metricKernelProjection met B
    let A:=nativeProjectionIntertwiner P₀ P
    ‖P-P₀‖*(2*‖P₀‖+1)≤1/2 →
    A.IsInvertible ∧ ‖A.inverse‖≤2 ∧
    ∀ t:S,let q:=A.inverse (P t)
      B₀ q=0 ∧ P q=P t := by
  intro P₀ P A small
  obtain ⟨L,same,bound⟩:=near_identity_equiv_with_inverse_bound A
    ((nativeProjectionIntertwiner_near P₀ P).trans small)
  have pc (t:S) : B₀ (P₀ t)=0 :=
    metricKernelProjection_mem met positive B₀ onto₀ t
  have live (t:S) : B (P t)=0 :=
    metricKernelProjection_mem met positive B onto t
  have pcTwice (t:S):P₀ (P₀ t)=P₀ t := metricKernelProjection_of_mem met B₀ (P₀ t) (pc t)
  have twice (t:S):P (P t)=P t := metricKernelProjection_of_mem met B (P t) (live t)
  have unfoldA (t:S) : A t=P (P₀ t)+(t-P₀ t-P (t-P₀ t)) := by
    simp only [A,nativeProjectionIntertwiner,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,
      map_sub,map_smul,pcTwice,two_smul]
    abel
  have commute (t:S) : A (P₀ t)=P (A t) := by
    simp only [unfoldA,pcTwice,sub_self,map_zero,sub_zero,add_zero,map_add,map_sub,twice] <;> abel
  refine ⟨⟨L,same⟩,?_,?_⟩
  · rw [←same,ContinuousLinearMap.inverse_equiv]
    exact bound
  intro t q
  have Aq : A q=P t := by
    change A (A.inverse (P t))=_
    rw [←same,ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  have fixed : P₀ q=q := by
    apply L.injective
    change A (P₀ q)=A q
    rw [commute,Aq,twice]
  refine ⟨?_,?_⟩
  · simpa only [fixed] using pc q
  · rw [←Aq,unfoldA,fixed,sub_self,map_zero,sub_zero,add_zero]

/-- A compact inverse bill on the fixed operator space. The live kernel
does not enter the compactness argument. -/
private theorem exists_native_return_inverse_jet {S:Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S] (J:ℕ) :
    ∃ C:ℝ,0≤C ∧
      ∀ b:{r:ℝ // 0<r},∀ {O Z:Set X},IsOpen O→Z⊆O→
      ∀ A:X→S→L[ℝ]S,∀ B:ℝ,ForcingJet J b O Z A B →
      (∀ y∈O,‖A y-ContinuousLinearMap.id ℝ S‖≤(1:ℝ)/2) →
      ForcingJet J b O Z (fun y↦(A y).inverse)
        ((∑ k∈Finset.range (J+1),(k.factorial:ℝ))*C*(max 1 B)^J) := by
  let I:=ContinuousLinearMap.id ℝ S
  let ball:=Metric.ball I (3/4:ℝ)
  let compact:=Metric.closedBall I (1/2:ℝ)
  let inv : (S→L[ℝ]S)→(S→L[ℝ]S):=ContinuousLinearMap.inverse
  have invAt (A:S→L[ℝ]S) (ha:A∈ball) : A.IsInvertible := by
    have small:‖A-I‖<1 := by
      have bound:‖A-I‖<3/4 := by simpa only [ball,Metric.mem_ball,dist_eq_norm] using ha
      linarith only [bound]
    have injective:Function.Injective A := by
      intro v w same
      let k:=v-w
      have hk:A k=0 := by simp only [k,map_sub,same,sub_self]
      have zero : k=0 := by
        by_contra nz
        have positive:=norm_pos_iff.mpr nz
        have lower : ‖k‖≤‖A-I‖*‖k‖ := by
          have read := (A-I).le_opNorm k
          simpa only [ContinuousLinearMap.sub_apply,I,ContinuousLinearMap.id_apply,hk,zero_sub,norm_neg] using read
        apply (not_lt_of_ge lower)
        simpa only [one_mul] using mul_lt_mul_of_pos_right small positive
      exact sub_eq_zero.mp zero
    refine ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨injective,LinearMap.surjective_of_injective injective⟩).toContinuousLinearEquiv,rfl⟩
  have inside : compact⊆ball :=
    Metric.closedBall_subset_ball (by norm_num)
  have smooth : ContDiffOn ℝ ∞ inv ball :=
    fun A hA↦(invAt A hA).contDiffAt_map_inverse.contDiffWithinAt
  have fees (k:ℕ) : ∃ price:ℝ,0≤price ∧ ∀ A∈compact,‖iteratedFDeriv ℝ k inv A‖≤price := by
    have regular : ContinuousOn (fun A↦‖iteratedFDeriv ℝ k inv A‖) compact :=
      fun A ha↦((invAt A (inside ha)).contDiffAt_map_inverse (n:=∞)
        |>.continuousAt_iteratedFDeriv (by simp) |>.norm).continuousWithinAt
    obtain ⟨price,charged⟩ := (isCompact_closedBall I (1/2:ℝ)).bddAbove_image regular
    exact ⟨max 0 price,le_max_left _ _,fun A ha↦(charged ⟨A,ha,rfl⟩).trans (le_max_right _ _)⟩
  choose fee nonneg paid using fees
  let C:=∑ k∈Finset.range (J+1),fee k
  have cNN : 0≤C := Finset.sum_nonneg (fun k _↦nonneg k)
  refine ⟨C,cNN,?_⟩
  intro b O Z op sub A B jet small
  let D:=max 1 B
  let cap:ℝ:=∑ k∈Finset.range (J+1),(k.factorial:ℝ)
  have bound (y:X) (hy:y∈O):A y∈compact := by
    simpa only [compact,Metric.mem_closedBall,dist_eq_norm] using small y hy
  have maps : MapsTo A O ball := fun y hy↦inside (bound y hy)
  have r : ContDiffOn ℝ ∞ (fun y↦(A y).inverse) O := smooth.comp jet.smooth maps
  have dn : 0≤D := zero_le_one.trans (le_max_left _ _)
  refine ⟨r,r.of_le (by simp),mul_nonneg
    (mul_nonneg (Finset.sum_nonneg fun k _↦Nat.cast_nonneg _) cNN) (pow_nonneg dn _),?_⟩
  intro k hk y hy
  have atO:=sub hy
  have fit : (∑ j∈Finset.range (J+1),(j.factorial:ℝ))≥(k.factorial:ℝ) :=
    Finset.single_le_sum (fun j _↦Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have raw := norm_iteratedFDerivWithin_comp_le (n:=k) smooth jet.smooth (by simp)
    Metric.isOpen_ball.uniqueDiffOn op.uniqueDiffOn maps atO (C:=C) (D:=D/(b:ℝ))
    (fun i hi↦by
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (maps atO)]
      exact (paid i _ (bound y atO)).trans
        (Finset.single_le_sum (fun j _↦nonneg j) (Finset.mem_range.mpr (by omega))))
    (fun i first last↦by
      rw [iteratedFDerivWithin_of_isOpen i op atO,div_pow]
      apply (le_div_iff₀ (pow_pos b.property _)).mpr
      rw [mul_comm]
      refine (jet.budget.2.2 i (last.trans hk) y hy).trans ?_
      have atLeast : 1≤D := le_max_left _ _
      exact (le_max_right _ _).trans (by simpa only [pow_one] using pow_le_pow_right₀ atLeast first))
  rw [iteratedFDerivWithin_of_isOpen k op atO] at raw
  calc
    _ ≤ (b:ℝ)^k*((k.factorial:ℝ)*C*(D/(b:ℝ))^k) :=
      mul_le_mul_of_nonneg_left raw (pow_nonneg b.property.le _)
    _ = ((k.factorial:ℝ)*C)*D^k := by
      rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ (cap*C)*D^J :=
      mul_le_mul (mul_le_mul_of_nonneg_right fit cNN) (pow_le_pow_right₀ (le_max_left _ _) hk)
        (pow_nonneg dn _) (by positivity)

/-- The actual paid derivative of the projection controls the change on
its observed closed node ball; the consumed width remains the original
physical size of that ball. -/
private theorem native_return_projection_window {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (b:{r:ℝ // 0<r}) (c:X) {O:Set X} (op:IsOpen O)
    (inside:Metric.closedBall c (b:ℝ)⊆O) (P:X→S→L[ℝ]S) (H D:ℝ) (J:ℕ)
    (jet:ForcingJet J b O (Metric.closedBall c (b:ℝ)) P H)
    (der:ForcingJet (J+1) b O (Metric.closedBall c (b:ℝ)) (fderiv ℝ P) D)
    (small:((2*H+1)*D)*(b:ℝ)≤1/2) :
    ∀ y∈Metric.closedBall c (b:ℝ),‖P y-P c‖*(2*‖P c‖+1)≤1/2 := by
  have hc:c∈Metric.closedBall c (b:ℝ) := Metric.mem_closedBall_self b.property.le
  have cap : ‖P c‖≤H := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using jet.budget.2.2 0 (Nat.zero_le _) c hc
  have first (z:X) (hz:z∈Metric.closedBall c (b:ℝ)) : ‖fderiv ℝ P z‖≤D := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using der.budget.2.2 0 (Nat.zero_le _) z hz
  intro y hy
  have localPrice := (convex_closedBall c (b:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz↦(jet.smooth.contDiffAt (op.mem_nhds (inside hz))).differentiableAt (by simp))
    first hc hy
  have fit : ‖y-c‖≤(b:ℝ) := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
  have diff : ‖P y-P c‖≤D*(b:ℝ) :=
    localPrice.trans (mul_le_mul_of_nonneg_left fit der.budget.2.1)
  calc
    _≤ (D*(b:ℝ))*(2*H+1) :=
      mul_le_mul diff (by linarith only [cap]) (by positivity)
        (mul_nonneg der.budget.2.1 b.property.le)
    _ = ((2*H+1)*D)*(b:ℝ) := by ring
    _≤_ := small

private theorem native_return_projection_entry (stage:ℕ) (price:ℝ)
    (nn:0≤price) :
    ∃ enter : {r:ℝ // 0<r},∀ h:ℝ,0<h→h≤(enter:ℝ)→
      price*(33*h^(blockExponent stage/2-blockExponent stage/640)/128)≤1/2 := by
  let E:=blockExponent stage/2-blockExponent stage/640
  have ep:0<E := by dsimp only [E]; linarith only [blockExponent_pos stage]
  let D:=max 1 (price*33/128)
  have dp : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  let e : {r:ℝ // 0<r}:=⟨((2*D)⁻¹)^(E⁻¹),Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) _⟩
  have eq : (e:ℝ)^E=(2*D)⁻¹ := by
    dsimp only [e]
    rw [←Real.rpow_mul (by positivity : 0≤(2*D)⁻¹),inv_mul_cancel₀ ep.ne',Real.rpow_one]
  refine ⟨e,fun h hp he↦?_⟩
  change price*(33*h^E/128)≤_
  calc
    _=(price*33/128)*h^E := by ring
    _≤ D*h^E := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _≤ D*(e:ℝ)^E := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le he ep.le) dp.le
    _=1/2 := by rw [eq]; field_simp [dp.ne']; <;> ring

/-- The operator giving the actual central test has a uniform jet bill,
with no derivatives of a sampled kernel frame in the tariff. -/
private theorem exists_native_return_test_jets {S:Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S] (J:ℕ) (H:ℝ) (hn:0≤H) :
    ∃ C:ℝ,0≤C ∧ ∀ b:{r:ℝ // 0<r},∀ {O:Set X},IsOpen O→∀ c∈O,
      ∀ P:X→S→L[ℝ]S,ForcingJet J b O O P H →
      (∀ y∈O,‖P y-P c‖*(2*‖P c‖+1)≤1/2) →
      ForcingJet J b O O (fun y↦(nativeProjectionIntertwiner (P c) (P y)).inverse.comp (P y)) C := by
  obtain ⟨inverseCost,invNN,buy⟩:=exists_native_return_inverse_jet (S:=S) (n:=n) J
  let pre:=1+2*H*(2*H+1)
  let post:=(∑ k∈Finset.range (J+1),(k.factorial:ℝ))*inverseCost*(max 1 pre)^J
  refine ⟨(2:ℝ)^J*post*H,by dsimp only [post,pre]; positivity,?_⟩
  intro b O op c hc P pay small
  let A := fun y↦nativeProjectionIntertwiner (P c) (P y)
  let I := ContinuousLinearMap.id ℝ S
  let L := (ContinuousLinearMap.compL ℝ S S S).flip ((2:ℝ) • P c-I)
  have pc : ‖P c‖≤H := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using pay.budget.2.2 0 (Nat.zero_le _) c hc
  have nb : ‖L‖≤2*H+1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro A₀
    change ‖A₀.comp ((2:ℝ) • P c-I)‖≤_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg A₀)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add (mul_le_mul_of_nonneg_left pc (by norm_num)) (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=S))
  have cb : ‖I-L (P c)‖≤1+(2*H+1)*H := by
    refine (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=S)) ?_)
    exact (L.le_opNorm (P c)).trans (mul_le_mul nb pc (norm_nonneg _) (by positivity))
  have first := ForcingJet.add op Subset.rfl
    (ForcingJet.const (N:=J) (ell:=b) (U:=O) (Z:=O) (I-L (P c))) (ForcingJet.linear op Subset.rfl L pay)
  have paidA : ForcingJet J b O O A pre := by
    refine (ForcingJet.congr op Subset.rfl first (fun y _↦?_)).increase ?_
    · change I-L (P c)+L (P y)=I+L (P y-P c)
      rw [map_sub]; abel
    · dsimp only [pre]
      have prod := mul_le_mul_of_nonneg_right nb hn
      linarith only [cb,prod]
  have nearA : ∀ y∈O,‖A y-I‖≤(1:ℝ)/2 := fun y hy↦
    (nativeProjectionIntertwiner_near (P c) (P y)).trans (small y hy)
  have paidInverse := buy b op Subset.rfl A pre paidA nearA
  have comp : ‖ContinuousLinearMap.compL ℝ S S S‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v↦ContinuousLinearMap.opNorm_comp_le t v)
  exact ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.compL ℝ S S S) comp paidInverse pay

private theorem native_registered_terminal_prefix {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) (smallAngle:par.η<blockExponent stage/400000) :
    let ℓ:=2*nativeGridFeedbackDepth n stage+1
    ∀ (fee:Fin (ℓ+1)→ℝ), (∀ p,0≤fee p) → ∀ h initial:ℝ,0<h→h≤1→0≤initial→
    let γ:=7*(blockExponent stage/5120)
    let base:=registeredFineValues fee 1 par.η γ initial (ℓ+1)
    0≤base ∧ registeredFineValues fee h par.η γ initial (ℓ+1)≤base*h^2 := by
  intro ℓ fee nn h initial hp small init γ base
  let depth:=nativeGridFeedbackDepth n stage
  have spent := (nativeGridFeedbackDepth_spec n stage).1
  change 4<((depth+1:ℕ):ℝ)*physicalFeedbackMargin stage at spent
  have margin : physicalFeedbackMargin stage/4≤-par.η+γ := by
    unfold physicalFeedbackMargin γ
    linarith only [smallAngle,blockExponent_pos stage]
  have total:=mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (depth+1))
  have power:2≤(-par.η+γ)*((ℓ+1:ℕ):ℝ) := by
    change 2≤(-par.η+γ)*((2*depth+1+1:ℕ):ℝ)
    push_cast at spent total ⊢
    nlinarith only [spent,total]
  obtain ⟨free,eq⟩:=registered_fine_prefix fee nn h par.η γ initial init (ℓ+1) le_rfl
  rw [eq,←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  refine ⟨free,mul_le_mul_of_nonneg_left ?_ free⟩
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hp small power

private theorem native_registered_terminal_zoom {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m:ℕ) (b:{r:ℝ // 0<r}) (c:X) (dst : SchwartzMap X V) (C:ℝ) (cn:0≤C)
    (paid:∀k≤m,SchwartzMap.seminorm ℝ 0 k dst≤C) :
    ForcingJet m b univ univ (fun x↦dst ((b:ℝ)⁻¹ • (x-c))) C := by
  let y₀:=-(b:ℝ)⁻¹ • c
  have form : (fun x:X↦dst ((b:ℝ)⁻¹ • (x-c)))=(fun x:X↦dst (y₀+(b:ℝ)⁻¹ • x)) := by
    funext x
    congr 1
    simp only [y₀,smul_sub,neg_smul,sub_eq_add_neg,add_comm]
  rw [form]
  have r := dst.smooth ⊤
  have smooth : ContDiff ℝ ∞ (fun x:X↦dst (y₀+(b:ℝ)⁻¹ • x)) :=
    r.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),cn,?_⟩
  intro k hk x _
  rw [Correction.Phase1.affine_material_source_jet isOpen_univ k (r.contDiffOn.of_le (by simp))
    y₀ (b:ℝ)⁻¹ x (mem_univ _),norm_smul,Real.norm_eq_abs,abs_pow,
    abs_of_nonneg (inv_nonneg.mpr b.property.le),mul_assoc,←mul_pow,mul_inv_cancel₀ b.property.ne',one_pow,one_mul]
  exact (by simpa only [pow_zero,one_mul] using
    (SchwartzMap.le_seminorm ℝ 0 k dst (y₀+(b:ℝ)⁻¹ • x)).trans (paid k hk))

section NativeTerminalLift
variable {S:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

private theorem native_terminal_lift {J : ℕ} (K : Submodule ℝ S) {O : Set X} (op : IsOpen O)
    (c : X) (d₀ : {r:ℝ // 0<r}) (small : (d₀:ℝ) ≤ 1)
    (ξ : StrongDual ℝ X) (freq : ℝ) (hf : ‖ξ‖ ≤ freq)
    (t : S) (L : X → S →L[ℝ] S) {fee cost mass : ℝ}
    (inj : ∀ x ∈ O, L x t ∈ K) (jetL : ForcingJet J d₀ O O L fee)
    (dst : SchwartzMap X (K →L[ℝ] ℂ))
    (paidDst : ForcingJet J d₀ univ univ (fun x => dst ((d₀:ℝ)⁻¹ • (x-c))) cost)
    (F : X → ℝ) :
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let δ₀ : {r:ℝ // 0<r} := ⟨(d₀:ℝ)^2,sq_pos_of_pos d₀.property⟩
    let power := (max 1 (2*freq))^J
    let carrierFee := ‖Complex.ofRealCLM‖*power+(2:ℝ)^J*power*‖Complex.I‖
    (∀ x,∀ hx : x ∈ O,
      F x = Real.sqrt mass * (2 * -(carrier x *
        dst ((d₀:ℝ)⁻¹ • (x-c)) ⟨L x t,inj x hx⟩).re)) →
    ForcingJet J δ₀ O O F (Real.sqrt mass * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^J*carrierFee*((2:ℝ)^J*cost*(‖t‖*fee)))))) := by
  intro φ wave carrier δ₀ power carrierFee value
  have dp := d₀.property
  have fine : (δ₀:ℝ) ≤ d₀ := by
    change (d₀:ℝ)^2 ≤ (d₀:ℝ)
    nlinarith
  have clk : ((2:ℤ):ℝ)*(δ₀:ℝ) = 2*wave () := by norm_num [δ₀,wave]
  have smooth : ContDiffOn ℝ ∞ (φ ()) O :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have jet := ForcingJet.harmonic_affine_carrier () 2 (by norm_num) φ wave J δ₀ clk ξ c
    (Z:=O) smooth (fun _ _ => Filter.EventuallyEq.rfl)
  let b := (max 1 (2*freq))^J
  let H := ‖Complex.ofRealCLM‖*b + (2:ℝ)^J*b*‖Complex.I‖
  have paid : ForcingJet J δ₀ O O carrier H := by
    apply jet.increase
    have p : (max 1 ‖(2:ℝ) • ξ‖)^J ≤ b := by
      unfold b
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact pow_le_pow_left₀ (by positivity)
        (max_le_max le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num))) J
    exact add_le_add (mul_le_mul_of_nonneg_left p (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) (norm_nonneg _))
  let evalK : (S →L[ℝ] S) →L[ℝ] K :=
    K.orthogonalProjectionOnto.comp (ContinuousLinearMap.apply ℝ S t)
  have size : ‖evalK‖ ≤ ‖t‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro R
    exact (K.norm_orthogonalProjectionOnto_apply_le (R t)).trans
      ((R.le_opNorm t).trans_eq (mul_comm _ _))
  have test : ForcingJet J d₀ O O (fun x => evalK (L x)) (‖t‖*fee) :=
    (ForcingJet.linear op Subset.rfl evalK jetL).increase
      (mul_le_mul_of_nonneg_right size jetL.budget.2.1)
  have central : ForcingJet J d₀ O O (fun x => dst ((d₀:ℝ)⁻¹ • (x-c))) cost :=
    ⟨paidDst.smooth.mono (subset_univ _), paidDst.budget.1.mono (subset_univ _),
      paidDst.budget.2.1,fun i hi x _ => paidDst.budget.2.2 i hi x (mem_univ _)⟩
  let item := fun x : X => dst ((d₀:ℝ)⁻¹ • (x-c)) (evalK (L x))
  have scalar : ForcingJet J d₀ O O item ((2:ℝ)^J*cost*(‖t‖*fee)) := by
    exact ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (K →L[ℝ] ℂ))
      (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simp) central test
  have short : ForcingJet J δ₀ O O item ((2:ℝ)^J*cost*(‖t‖*fee)) := by
    simpa only [max_eq_left ((div_le_one d₀.property).2 fine),one_pow,one_mul] using
      scalar.change_width (v:=δ₀) (le_refl J) (Subset.refl O) (Subset.refl O)
  have raw := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) paid short
  have fee₀ := ForcingJet.scale op Subset.rfl (Real.sqrt mass)
    (ForcingJet.scale op Subset.rfl (2:ℝ) (ForcingJet.neg op Subset.rfl
      (ForcingJet.linear op Subset.rfl Complex.reCLM raw)))
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ)<2)] at fee₀
  apply ForcingJet.congr op Subset.rfl fee₀
  intro x hx
  have live : evalK (L x) = (⟨L x t,inj x hx⟩ : K) :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (⟨L x t,inj x hx⟩ : K)
  rw [value x hx,←live]
  rfl

end NativeTerminalLift

/-- The support count below is on the actual thin lattice. The angular
factor is the original number of nodes per station, not an assumed unit
mass for the square roots of the positive weights. -/
private theorem ReachedGaussianPartition.charged_return_atom_count
    {L:Type*} [Fintype L] {Hh:L→Type*} {site:MixedPhysicalSite Key L n M}
    {owner:M→L} {S:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {tensor:S≃ₗ[ℝ]SymmetricSquare X} {met:S≃L[ℝ]StrongDual ℝ S} {dim₀:ℕ}
    {law:∀ i,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,Hh i→∀k,Set (NativeMarkSource 96 k)}
    {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) tensor met (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (w d step:{v:ℝ // 0<v}) (bumps:E₀.PhysicalBumps R w) (whole:∀ x,E₀.width x≤16*(w:ℝ))
    (spacing:(step:ℝ)=(d:ℝ)*site.amplitude^par.β) (sheets slots:ℕ)
    (counted:∀ i:↥E₀.labels,(R i.val).packet.count≤sheets) :
    let Station:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let c:=fun a:Station↦physicalLatticeSite (step:ℝ) a.2.2.val
    let halo:=2*((d:ℝ)/site.amplitude^par.β)
    halo≤(w:ℝ) →
    ∀ held:Station→Bool,
    (∀ a,held a=true→Metric.closedBall (c a) halo⊆(site.chart (owner a.1.val)).target) →
    let body:=fun a:Station↦if held a=true then
      (site.chart (owner a.1.val)).symm '' Metric.closedBall (c a) halo else ∅
    ∀ x:M, ((Finset.univ.filter fun a:Station×Fin slots↦x∈body a.1).card:ℝ)≤
      (((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n)*
        site.amplitude^(-(2*(n:ℝ)*par.β)) := by
  classical
  intro Station c halo thin held target body x
  let I:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step×Fin slots
  let reindex : (Station×Fin slots) ≃ I :=
    ⟨fun a↦⟨a.1.1,a.1.2,a.2⟩,fun a↦⟨⟨a.1,a.2.1⟩,a.2.2⟩,
      fun a↦by cases a; rfl,fun a↦by cases a; rfl⟩
  let origin:=fun i:L↦site.chart i x
  let chosen := Finset.univ.filter fun a:Station×Fin slots↦x∈body a.1
  let countedSet := Finset.univ.filter fun a:I↦dist (c ⟨a.1,a.2.1⟩) (origin (owner a.1.val))≤halo
  have fits : chosen.map reindex.toEmbedding⊆countedSet := by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp ha
    have vis: x∈body v.1 := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases bought:held v.1=true
    · have actual:x∈(site.chart (owner v.1.1.val)).symm '' Metric.closedBall (c v.1) halo := by
        simpa only [body,if_pos bought] using vis
      obtain ⟨z,hz,rfl⟩:=actual
      change dist (c v.1) ((site.chart (owner v.1.1.val)) ((site.chart (owner v.1.1.val)).symm z))≤halo
      rw [(site.chart (owner v.1.1.val)).right_inv (target v.1 bought hz),dist_comm]
      exact Metric.mem_closedBall.mp hz
    · exfalso
      simpa only [body,if_neg bought,Set.mem_empty_iff_false] using vis
  have cap := E₀.enlarged_cluster_grid_count R (w:ℝ) bumps whole sheets slots counted step origin halo
    (by dsimp only [halo]; positivity) thin
  let h:=site.amplitude
  have hp:0<h:=site.positive
  have βp:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have β1:h^par.β≤1:=Real.rpow_le_one hp.le site.small par.beta_pos.le
  have wide : (h^par.β)⁻¹≥1 := (one_le_inv₀ βp).mpr β1
  have mulTwo : ((h^par.β)⁻¹)^2=h^(-2*par.β) := by
    rw [←Real.rpow_neg hp.le,←Real.rpow_mul_natCast hp.le]
    congr 1 <;> ring
  have one : 1≤((h^par.β)⁻¹)^2 := by nlinarith only [wide,sq_nonneg ((h^par.β)⁻¹-1)]
  have span : 2*(halo/(step:ℝ))+5≤9*h^(-2*par.β) := by
    have eq : 2*(halo/(step:ℝ))+5=4*((h^par.β)⁻¹)^2+5 := by
      rw [spacing]
      dsimp only [halo,h]
      field_simp [d.property.ne',βp.ne'] <;> ring
    rw [eq,←mulTwo]
    linarith only [one]
  have ncard : (chosen.card:ℝ)≤(countedSet.card:ℝ) := by
    exact_mod_cast (by simpa only [Finset.card_map] using Finset.card_le_card fits)
  let fee:=((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)
  calc
    _≤(countedSet.card:ℝ) := ncard
    _≤fee*(2*(halo/(step:ℝ))+5)^n := cap
    _≤fee*(9*h^(-2*par.β))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp only [halo]; positivity) span _) (by positivity)
    _=fee*(9:ℝ)^n*h^(-(2*(n:ℝ)*par.β)) := by
      rw [mul_pow,←Real.rpow_mul_natCast hp.le]
      congr 2 <;> ring

private theorem charged_return_sqrt_mass
    {I:Type*} (s:Finset I) (mass:I→ℝ) (nonneg:∀ a,0≤mass a)
    (h ν B C:ℝ) (hp:0<h) (hu:h≤1) (vn:0≤ν) (bn:0≤B) (cn:0≤C)
    (count:(s.card:ℝ)≤C*h^(-2*ν)) (total:(∑ a∈s,|mass a|)≤B*h^(-ν)) :
    (∑ a∈s,Real.sqrt (mass a))≤Real.sqrt (C*B)*h^(-2*ν) := by
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (R:=ℝ) s
    (f:=fun _↦(1:ℝ)) (g:=mass) (r:=fun a↦Real.sqrt (mass a))
    (fun _ _↦zero_le_one) (fun a _↦nonneg a)
    (fun a _↦by rw [Real.sq_sqrt (nonneg a),one_mul])
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have total' : (∑ a∈s,mass a)≤B*h^(-ν) := by
    simpa only [abs_of_nonneg (nonneg _)] using total
  have paid : (∑ a∈s,Real.sqrt (mass a))^2≤
      (Real.sqrt (C*B)*h^(-2*ν))^2 := by
    calc
      _≤(C*h^(-2*ν))*(B*h^(-ν)) :=
        cs.trans (mul_le_mul count total' (Finset.sum_nonneg fun a _↦nonneg a) (by positivity))
      _=(C*B)*h^(-3*ν) := by rw [mul_mul_mul_comm,←Real.rpow_add hp]; congr 2 <;> ring
      _≤(C*B)*h^(-4*ν) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp hu (by linarith)) (mul_nonneg cn bn)
      _=(Real.sqrt (C*B)*h^(-2*ν))^2 := by
        rw [mul_pow,Real.sq_sqrt (mul_nonneg cn bn),←Real.rpow_mul_natCast hp.le]; congr 2 <;> ring
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _↦Real.sqrt_nonneg _) (by positivity)).mp paid

/-- The tensor test is a fixed bounded bilinear map in the observer's two
arguments. Its price is chosen with the original stress tensor. -/
private def nativeStressTestProduct {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (tensor:S≃ₗ[ℝ]SymmetricSquare X) : X→L[ℝ] X→L[ℝ] S :=
  ({ toFun:=fun v↦(tensor.symm.toLinearMap.comp (symmetricSquareProduct X v)).toContinuousLinearMap
     map_add':=by intro u v; ext w; simp only [LinearMap.coe_toContinuousLinearMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
       map_add,ContinuousLinearMap.add_apply,LinearMap.add_apply]
     map_smul':=by intro r v; ext w; simp only [LinearMap.coe_toContinuousLinearMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
       map_smul,ContinuousLinearMap.smul_apply,LinearMap.smul_apply,RingHom.id_apply] } :
       X→ₗ[ℝ] X→L[ℝ]S).toContinuousLinearMap

private theorem native_stress_test_bound {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (tensor:S≃ₗ[ℝ]SymmetricSquare X) (u v:X) :
    ‖tensor.symm (symmetricSquareProduct X u v)‖≤‖nativeStressTestProduct tensor‖*(‖u‖*‖v‖) := by
  let A:=nativeStressTestProduct tensor
  change ‖A u v‖≤_
  exact ((A u).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg v)).trans_eq
    (mul_assoc _ _ _))

private theorem native_signed_sum_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:ℝ) (cn:0≤C) :
    ∃ cap:{v:ℝ // 0<v},∀h:ℝ,0<h→h≤(cap:ℝ)→
      |Real.sqrt h|*(C*h^2*h^(-2*((n:ℝ)*par.β)))≤h^(17/8:ℝ)/2 := by
  let ν:=(n:ℝ)*par.β
  let γ:=(3/8:ℝ)-2*ν
  have margin : physicalFeedbackMargin stage≤blockExponent stage/2 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_pos stage]
  have det := par.determinant_loss
  change par.η+2*(n:ℝ)*par.β≤physicalFeedbackMargin stage/4 at det
  have γp:0<γ := by
    dsimp only [γ,ν]
    linarith only [det,margin,blockExponent_le stage,par.eta_pos]
  let scale := max 1 (2*C)
  have sp:0<scale := zero_lt_one.trans_le (le_max_left _ _)
  let cap : {v:ℝ // 0<v} := ⟨(scale⁻¹)^(γ⁻¹),Real.rpow_pos_of_pos (inv_pos.mpr sp) _⟩
  have capValue : (cap:ℝ)^γ=scale⁻¹ := by
    dsimp only [cap]
    rw [←Real.rpow_mul (inv_nonneg.mpr sp.le),inv_mul_cancel₀ γp.ne',Real.rpow_one]
  refine ⟨cap,fun h hp small↦?_⟩
  have compare : C*h^γ≤1/2 := by
    have paid : 2*C*h^γ≤1 := calc
      _≤scale*h^γ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _≤scale*(cap:ℝ)^γ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le small γp.le) sp.le
      _=1 := by rw [capValue,mul_inv_cancel₀ sp.ne']
    linarith only [paid]
  calc
    _=(C*h^γ)*h^(17/8:ℝ) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_two]
      calc
        _=C*(h^(1/2:ℝ)*h^(2:ℝ)*h^(-2*ν)) := by dsimp only [ν]; ring
        _=C*(h^γ*h^(17/8:ℝ)) := by
          rw [←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
          congr 2; dsimp only [γ]; ring
        _=_ := by ring
    _≤_ := (mul_le_mul_of_nonneg_right compare (Real.rpow_nonneg hp.le _)).trans_eq (by ring)

section NativeSignedOwner
variable {idx:Type*} [Fintype idx] [DecidableEq idx]

private theorem native_charged_observed_strain (site : MixedPhysicalSite Key idx n M) (i : idx)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (body : Set M) (support : tsupport F ⊆ body) (win : body ⊆ site.window i)
    (O : Set X) (within : ∀ p ∈ body,site.chart i p ∈ O)
    (m : ℕ) (d : {r:ℝ // 0<r}) (thin : site.δ ≤ (d:ℝ)) (C : ℝ) (hc : 0 ≤ C)
    (paid : ∀ u v : X, ForcingJet m d O O
      (quarticPacketComponent (site.chart i) u v (linearStrain (I:=IM) site.σ site.reference F))
      (C*(‖u‖*‖v‖))) :
    let B := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    ∀ b z,z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X,
      let price := if (site.chart b).symm z ∈ body then B*C else 0
      Nonempty (QuarticComponentJet
        (quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference F))
        z k site.δ (price*(‖u‖*‖v‖))) := by
  classical
  intro B b z hz k hk u v price
  let ob := site.chart b
  let e := site.chart i
  let W := linearStrain (I:=IM) site.σ site.reference F
  let actual := quarticPacketComponent ob u v W
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have hb : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hz' : z∈ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  by_cases hit : ob.symm z ∈ body
  · let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    let R := (e : M → X) ∘ (ob.symm : X → M)
    have op : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have loc : z ∈ U := ⟨hz',site.inside i (win hit)⟩
    have maps : MapsTo R U e.target := fun _ hy => e.map_source hy.2
    let tensor := chartTensorField e W
    have reg : ContDiffOn ℝ ∞ tensor e.target := by
      change ContDiffOn ℝ ∞
        (chartTensorField e (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference F)) e.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul (site.σ⁻¹:ℝ)
    let T := gaussianProjectionTransition site.atlas site.window site.closed site.inside m
    have bank := gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m
    have tr := bank.2.2.2 site.center site.scale site.smallScale i b z hz (win hit)
    have ep : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have native (q : ℕ) (hq : q ≤ k) (a p : X) :
        site.δ^q*‖iteratedFDeriv ℝ q (fun y => tensor y a p) (R z)‖ ≤ C*‖a‖*‖p‖ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep.le thin q) (norm_nonneg _)).trans
        ((paid a p).budget.2.2 q (hq.trans hk) (R z) (within _ hit))
    have cost := packetTransport_chart_jet e.open_target op R (maximalTransition_contDiffOn he hb)
      maps tensor reg z loc k site.δ T C ep small (zero_le_one.trans bank.1) hc
      (fun j h1 hj => tr j h1 (by omega)) native u v
    have eq : EqOn actual
        (fun y => tensor (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) U :=
      fun y hy => quarticPacketComponent_chart_transition e ob he hb W y u v hy.1 hy.2
    have smoothO : ContDiffOn ℝ ∞ (chartTensorField ob W) ob.target := by
      change ContDiffOn ℝ ∞
        (chartTensorField ob (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference F)) ob.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn ob hb _ _ site.smooth smooth).const_smul (site.σ⁻¹:ℝ)
    have scalar := (smoothO.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
    change Nonempty (QuarticComponentJet actual z k site.δ (price*(‖u‖*‖v‖)))
    refine ⟨⟨U,op,loc,((scalar z hz').of_le (by simp)).mono inter_subset_left,?_⟩⟩
    rw [eq.iteratedFDerivWithin k loc,iteratedFDerivWithin_of_isOpen _ op loc]
    apply cost.trans
    have p : price = B*C := if_pos hit
    rw [p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bank.2.2.1 k hk) hc)
      (by positivity)
  · let U := ob.target ∩ (ob.symm : X → M) ⁻¹' (tsupport F)ᶜ
    have op : IsOpen U := ob.isOpen_inter_preimage_symm (isClosed_tsupport F).isOpen_compl
    have loc : z ∈ U := ⟨hz',fun h => hit (support h)⟩
    have eq : EqOn actual (fun _ => (0:ℝ)) U := by
      intro x hx
      have killed : (F ∘ (ob.symm : X → M)) =ᶠ[𝓝 x] (fun _ => (0:Y)) := by
        filter_upwards [op.mem_nhds hx] with y hy
        change F (ob.symm y) = 0
        exact image_eq_zero_of_notMem_tsupport (show ob.symm y ∉ tsupport F from hy.2)
      have zero : fderiv ℝ (F ∘ (ob.symm : X → M)) x = 0 := by
        erw [killed.fderiv_eq (𝕜:=ℝ),fderiv_const] <;> rfl
      have vel (a : X) : weightChartVelocity ob F x a = 0 := by
        unfold weightChartVelocity
        erw [←fderiv_chart_repr_apply F ob hb hx.1
          (smooth.contMDiffAt.mdifferentiableAt (by simp)) a,zero] <;> rfl
      change site.σ⁻¹*(inner ℝ (weightChartVelocity ob site.reference x u) (weightChartVelocity ob F x v)+
        inner ℝ (weightChartVelocity ob F x u) (weightChartVelocity ob site.reference x v)) = 0
      simp [vel]
    change Nonempty (QuarticComponentJet actual z k site.δ (price*(‖u‖*‖v‖)))
    refine ⟨⟨U,op,loc,contDiffWithinAt_const.congr_of_mem (fun _ hy => eq hy) loc,?_⟩⟩
    have p : price = 0 := if_neg hit
    rw [p,zero_mul,eq.iteratedFDerivWithin k loc]
    cases k with
    | zero => simp only [norm_iteratedFDerivWithin_zero,norm_zero,mul_zero,le_refl]
    | succ j => simp only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,
        norm_zero,mul_zero,le_refl]

end NativeSignedOwner

/-- Differentiate the true physical carrier together with its returned
slow envelope. The amplitude is still weighted by the original squared
clock, so the first physical derivative does not lose the width. -/
private theorem native_charged_slow_position (m J:ℕ) (order:m≤J+1)
    (b:{r:ℝ // 0<r}) (small:(b:ℝ)≤1) (c:X) (ξ:StrongDual ℝ X) (ν:ℝ) (freq:‖ξ‖≤ν)
    {O:Set X} (op:IsOpen O) (F H:X→Y) (C:ℝ)
    (pair:SlowPair J b c ξ O F H C) :
    let clock:{r:ℝ // 0<r}:=⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩
    let carrierFee:=‖Complex.ofRealCLM‖*(max 1 (2*ν))^m+
      (2:ℝ)^m*(max 1 (2*ν))^m*‖Complex.I‖
    let price := (2:ℝ)^m*(‖Complex.reCLM‖+‖Complex.imCLM‖)*carrierFee*C
    ForcingJet m clock O O F ((clock:ℝ)*price) ∧
    ForcingJet m clock O O H ((clock:ℝ)*price) := by
  intro clock carrierFee price
  let φ := fun _ : Unit ↦ fun x↦ξ (x-c)
  let wave := fun _ : Unit↦(b:ℝ)^2
  have fit : (clock:ℝ)≤(b:ℝ) := by
    change (b:ℝ)^2≤(b:ℝ)
    rw [pow_two]
    exact mul_le_of_le_one_right b.property.le small
  have reg : ContDiffOn ℝ ∞ (φ ()) O := (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have clockId : ((2:ℤ):ℝ)*(clock:ℝ)=2*wave () := by norm_num [clock,wave]
  have raw := ForcingJet.harmonic_affine_carrier () 2 (by norm_num) φ wave m clock clockId ξ c
    (Z:=O) reg (fun _ _↦Filter.EventuallyEq.rfl)
  have car : ForcingJet m clock O O (doubleVisitPhase b c ξ) carrierFee := by
    apply raw.increase
    have value : (max 1 ‖(2:ℝ) • ξ‖)^m≤(max 1 (2*ν))^m := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact pow_le_pow_left₀ (by positivity) (max_le_max le_rfl
        (mul_le_mul_of_nonneg_left freq (by norm_num))) _
    exact add_le_add (mul_le_mul_of_nonneg_left value (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left value (by positivity)) (norm_nonneg _))
  obtain ⟨A,B,a,b₀,read⟩:=pair
  have ja : ForcingJet m clock O O A ((clock:ℝ)*C) := by
    simpa only [clock,max_eq_left ((div_le_one b.property).2 fit),one_pow,one_mul] using
      a.change_width (v:=clock) order (Subset.rfl : O⊆O) (Subset.rfl : O⊆O)
  have jb : ForcingJet m clock O O B ((clock:ℝ)*C) := by
    simpa only [clock,max_eq_left ((div_le_one b.property).2 fit),one_pow,one_mul] using
      b₀.change_width (v:=clock) order (Subset.rfl : O⊆O) (Subset.rfl : O⊆O)
  have re := ForcingJet.linear op Subset.rfl Complex.reCLM car
  have im := ForcingJet.linear op Subset.rfl Complex.imCLM car
  have real := ForcingJet.add op Subset.rfl (ForcingJet.product op Subset.rfl re ja)
    (ForcingJet.product op Subset.rfl (ForcingJet.neg op Subset.rfl im) jb)
  have imag := ForcingJet.add op Subset.rfl (ForcingJet.product op Subset.rfl im ja)
    (ForcingJet.product op Subset.rfl re jb)
  refine ⟨(ForcingJet.congr op Subset.rfl real (fun x hx↦(read x hx).1)).increase ?_,
    (ForcingJet.congr op Subset.rfl imag (fun x hx↦(read x hx).2)).increase ?_⟩ <;>
    apply le_of_eq <;> dsimp only [price] <;> ring

section NativeMotionTransfer
variable {idx:Type*} [Fintype idx] [DecidableEq idx]

private def nativeMotionAtlasPrice (site:MixedPhysicalSite Key idx n M) (m:ℕ) : ℝ :=
  (∑ j∈Finset.range (m+2),(j.factorial:ℝ))*
    (gaussianProjectionTransition site.atlas site.window site.closed site.inside m)^(m+1)

private theorem native_motion_atlas_one (site:MixedPhysicalSite Key idx n M) (m:ℕ) :
    1≤nativeMotionAtlasPrice site m := by
  have trans := (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).1
  have factorial : (1:ℝ)≤∑ j∈Finset.range (m+2),(j.factorial:ℝ) := by
    simpa only [Nat.factorial_zero,Nat.cast_one] using
      (Finset.single_le_sum (s:=Finset.range (m+2)) (f:=fun j:ℕ↦(j.factorial:ℝ))
        (fun _ _↦by positivity) (Finset.mem_range.mpr (show 0<m+2 by omega)))
  unfold nativeMotionAtlasPrice
  exact one_le_mul_of_one_le_of_one_le factorial (one_le_pow₀ trans)

private theorem native_charged_observed_motion (site:MixedPhysicalSite Key idx n M) (i:idx)
    (m:ℕ) (clock:{r:ℝ // 0<r}) (unit:(clock:ℝ)≤1) (fit:site.δ≤(clock:ℝ))
    (F:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (body:Set M) (held:tsupport F⊆body) (win:body⊆site.window i)
    (O:Set X) (inside:∀p∈body,site.chart i p∈O)
    (C:ℝ) (cn:0≤C)
    (paid:ForcingJet (m+1) clock O O (F∘((site.chart i).symm:X→M)) ((clock:ℝ)*C)) :
    ∀ o z,z∈site.obs o→NativePacketBound (site.chart o) z m site.δ F
      (if (site.chart o).symm z∈body then nativeMotionAtlasPrice site m*C else 0) := by
  classical
  intro o z hz
  let e:=site.chart i
  let ob:=site.chart o
  let T:=gaussianProjectionTransition site.atlas site.window site.closed site.inside m
  have he:e∈maximalAtlas IM ∞ M:=nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have ho:ob∈maximalAtlas IM ∞ M:=nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hz':z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  by_cases hit:ob.symm z∈body
  · rw [if_pos hit]
    let U:=ob.target ∩ (ob.symm:X→M) ⁻¹' e.source
    let R:=e ∘ (ob.symm:X→M)
    let f:=F ∘ (e.symm:X→M)
    have op:=ob.isOpen_inter_preimage_symm e.open_source
    have inU:z∈U:=⟨hz',site.inside i (win hit)⟩
    have inO:R z∈O:=inside _ hit
    have target : MapsTo R U e.target := fun _ h↦e.map_source h.2
    have ff:ContDiffOn ℝ ∞ f e.target :=
      (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
    have rr:ContDiffOn ℝ ∞ R U:=maximalTransition_contDiffOn he ho
    have same : EqOn (F ∘ (ob.symm:X→M)) (f∘R) U := by
      intro y hy
      change F (ob.symm y)=F (e.symm (e (ob.symm y)))
      rw [e.left_inv hy.2]
    have read := (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).2.2.2
      site.center site.scale site.smallScale i o z hz (win hit)
    have τone:1≤T:=(gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).1
    have pos : 0<site.δ:=Real.rpow_pos_of_pos site.positive _
    refine ⟨?_,?_⟩
    · have localBound : ‖f (R z)‖≤(clock:ℝ)*C := by
        simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using paid.budget.2.2 0 (Nat.zero_le _) _ inO
      rw [show F (ob.symm z)=f (R z) from same inU]
      exact (localBound.trans (mul_le_of_le_one_left cn unit)).trans
        (le_mul_of_one_le_left cn (native_motion_atlas_one site m))
    · intro j hj
      rw [iteratedFDerivWithin_of_isOpen (j+1) ob.open_target hz',
        ←iteratedFDerivWithin_of_isOpen (j+1) op inU,same.iteratedFDerivWithin (j+1) inU]
      have chain := norm_iteratedFDerivWithin_comp_le (n:=j+1) ff rr (by simp)
        e.open_target.uniqueDiffOn op.uniqueDiffOn target inU (C:=C/(clock:ℝ)^j) (D:=T)
        (fun p hp↦by
          rw [iteratedFDerivWithin_of_isOpen p e.open_target (target inU)]
          apply (le_div_iff₀ (pow_pos clock.property _)).mpr
          have ord : p≤m+1 := hp.trans (Nat.succ_le_succ hj)
          have base := paid.budget.2.2 p ord _ inO
          have fit' : (clock:ℝ)^(j+1)≤(clock:ℝ)^p :=
            pow_le_pow_of_le_one clock.property.le unit hp
          have narrowed := (mul_le_mul_of_nonneg_right fit' (norm_nonneg _)).trans base
          have scaled : (clock:ℝ)*(‖iteratedFDeriv ℝ p f (R z)‖*(clock:ℝ)^j)≤(clock:ℝ)*C := calc
            _ = (clock:ℝ)^(j+1)*‖iteratedFDeriv ℝ p f (R z)‖ := by rw [pow_succ]; ring
            _ ≤ _ := narrowed
          exact (mul_le_mul_left clock.property).mp scaled)
        (fun p positive hp↦ by
          rw [iteratedFDerivWithin_of_isOpen p op inU]
          exact read p positive (hp.trans (Nat.succ_le_succ hj)))
      have fact : ((j+1).factorial:ℝ)≤∑ k∈Finset.range (m+2),(k.factorial:ℝ) :=
        Finset.single_le_sum (fun _ _↦by positivity) (Finset.mem_range.mpr (by omega))
      calc
        _≤(clock:ℝ)^j*(((j+1).factorial:ℝ)*(C/(clock:ℝ)^j)*T^(j+1)) :=
          mul_le_mul (pow_le_pow_left₀ pos.le fit _) chain (norm_nonneg _) (pow_nonneg clock.property.le _)
        _=((j+1).factorial:ℝ)*T^(j+1)*C := by field_simp [clock.property.ne'] <;> ring
        _≤_ := mul_le_mul_of_nonneg_right
          (mul_le_mul fact (pow_le_pow_right₀ τone (Nat.succ_le_succ hj)) (by positivity) (by positivity)) cn
  · rw [if_neg hit]
    let U:=ob.target ∩ (ob.symm:X→M) ⁻¹' (tsupport F)ᶜ
    have op:=ob.isOpen_inter_preimage_symm (isClosed_tsupport F).isOpen_compl
    have inU:z∈U:=⟨hz',fun h↦hit (held h)⟩
    have same : EqOn (F∘(ob.symm:X→M)) (0:X→Y) U :=
      fun _ hy↦image_eq_zero_of_notMem_tsupport (show _∉tsupport F from hy.2)
    refine ⟨by rw [show F (ob.symm z)=0 from same inU,norm_zero],?_⟩
    intro j _
    rw [iteratedFDerivWithin_of_isOpen (j+1) ob.open_target hz',
      ←iteratedFDerivWithin_of_isOpen (j+1) op inU,same.iteratedFDerivWithin (j+1) inU]
    simp only [iteratedFDerivWithin_zero,norm_zero,mul_zero,le_refl]

end NativeMotionTransfer

private theorem native_movement_sum_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:ℝ) (cn:0≤C) :
    ∃ cap:{r:ℝ // 0<r},∀ h:ℝ,0<h→h≤(cap:ℝ)→
      |Real.sqrt h|*(C*h^(-par.η)*h^(-2*((n:ℝ)*par.β)))≤h^(1/2-1/40:ℝ) := by
  let γ:=(1/40:ℝ)-(par.η+2*((n:ℝ)*par.β))
  have det:=par.determinant_loss
  change par.η+2*(n:ℝ)*par.β≤physicalFeedbackMargin stage/4 at det
  have qp : 0<γ := by
    dsimp only [γ]
    unfold physicalFeedbackMargin at det
    linarith only [det,blockExponent_le stage]
  let cost := max (1:ℝ) C
  have cp : 0<cost := zero_lt_one.trans_le (le_max_left _ _)
  let cap : {r:ℝ // 0<r} := ⟨(cost⁻¹)^(γ⁻¹),Real.rpow_pos_of_pos (inv_pos.mpr cp) _⟩
  have capValue : (cap:ℝ)^γ=cost⁻¹ := by
    dsimp only [cap]
    rw [←Real.rpow_mul (inv_nonneg.mpr cp.le),inv_mul_cancel₀ qp.ne',Real.rpow_one]
  refine ⟨cap,fun h hp after↦?_⟩
  have fit : C*h^γ≤1 := calc
    _≤cost*h^γ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _≤cost*(cap:ℝ)^γ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le after qp.le) cp.le
    _=1 := by rw [capValue,mul_inv_cancel₀ cp.ne']
  calc
    _=(C*h^γ)*h^(1/2-1/40:ℝ) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow]
      calc
        _=C*(h^(1/2:ℝ)*h^(-par.η)*h^(-2*((n:ℝ)*par.β))) := by ring
        _=C*(h^γ*h^(1/2-1/40:ℝ)) := by
          rw [←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
          congr 2; dsimp only [γ]; ring
        _=_ := by ring
    _≤_ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) fit

/-- A single designated band's primary, indexed by the original finite
addresses. A position or wavelength is read, never sampled again. -/
def chargedReturnedPrimary {I:Type*} [Fintype I]
    (W:I→QuarticWeight n M) (slot:∀ a,Fin (W a).count) : MixedPhysicalWeight Key n M :=
  let idx := (Fintype.equivFin I).symm
  ⟨⟨Fintype.card I,0,fun a↦(W (idx a)).realField (slot (idx a)),
      fun a↦(W (idx a)).imagField (slot (idx a)),contMDiff_const,
      fun a↦(W (idx a)).realSmooth (slot (idx a)),
      fun a↦(W (idx a)).wavelength (slot (idx a))⟩,sampledPrimaryLabel⟩

/-- Signed comparison and motion are two prices on exactly the fields
selected by the true material tape. No independently normalized band
enters the stage-zero weight in either price. -/
theorem charged_retuned_full_signed_from_evolution
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Idx:Type*} [Fintype Idx] (site:MixedPhysicalSite Key Idx n M) (owner:Idx)
    {rank ℓ:ℕ} (N:NormalMeanChart S rank site.reference (site.chart owner) site.σ)
    (met:S≃L[ℝ]StrongDual ℝ S) (positive:∀t:S,t≠0→0<met t t)
    (fixed:∀x:X,N.metric x=met)
    (c:X) (center:c∈N.domain) (b u:{r:ℝ // 0<r}) (fit:(b:ℝ)≤u)
    (O:Set X) (op:IsOpen O) (live:O⊆N.domain) (inside:Metric.closedBall c (u:ℝ)⊆O)
    (m J:ℕ) (order:m≤J) (freq:StrongDual ℝ X)
    (χ:ℕ→X→ℝ) (columns:ℕ→X→(StrongDual ℝ X)×(StrongDual ℝ X))
    (F D:ℕ→M→Y) :
    let e:=site.chart owner
    let G:=site.reference∘((e.symm:X→M))
    let ident:=fun _ : X↦ContinuousLinearMap.id ℝ (E rank)
    let K:=(N.row c).ker
    let carrier:=doubleVisitPhase b c freq
    let Π:=fun x↦metricKernelProjection (N.metric x) (N.row x)
    let V:=Metric.ball c (u:ℝ)
    let lift:=fun y↦(nativeProjectionIntertwiner (Π c) (Π y)).inverse.comp (Π y)
    ∀ (src:Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ)),src 0=0 →
    (∀p:Fin (ℓ+1),tsupport (src p.succ:X→K→L[ℝ]ℂ)⊆
      (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (χ p.val)) →
    (∀p<ℓ,∀x∈tsupport (χ p),χ (p+1) x=1) →
    ContDiffOn ℝ ∞ G O →
    (∀p:Fin (ℓ+1),RegisteredSlotRepresentatives N.stress (N.metric c)
      site.σ G N.frame ident e O (χ p.val) (columns p.val) carrier 0 0 (F p.val) (D p.val)) →
    (∀ (p:Fin (ℓ+1)) y (q:K), let x:=c+(b:ℝ) • y
      let κ:=Π x q.val
      (homogeneousStress N.stress G (fun v↦χ p.val v • (columns p.val v).1) x κ:ℂ)+
        Complex.I*(homogeneousStress N.stress G (fun v↦χ p.val v • (columns p.val v).2) x κ:ℂ) =
      carrier x*((χ p.val x:ℂ)*src p.castSucc y q-src p.succ y q)) →
    ∀ projectFee derFee testFee:ℝ,
    ForcingJet J u O (Metric.closedBall c (u:ℝ)) Π projectFee →
    ForcingJet (J+1) u O (Metric.closedBall c (u:ℝ)) (fderiv ℝ Π) derFee →
    ((2*projectFee+1)*derFee)*(u:ℝ)≤1/2 →
    (∀P:X→S→L[ℝ]S,ForcingJet m u V V P projectFee →
      (∀y∈V,‖P y-P c‖*(2*‖P c‖+1)≤1/2) →
      ForcingJet m u V V (fun y↦(nativeProjectionIntertwiner (P c) (P y)).inverse.comp (P y)) testFee) →
    ForcingJet m b V V lift testFee ∧
    (∀y∈V,∀t:S,lift y t∈K) ∧
    (∀ y∈V,∀v w:X,let t:=N.stress.symm (symmetricSquareProduct X v w)
      ∃q:K,(q:S)=lift y t ∧
        (∑p:Fin (ℓ+1),(quarticPacketComponent e v w
          (linearStrain (I:=IM) site.σ site.reference (F p.val)) y:ℂ)+Complex.I*
          (quarticPacketComponent e v w
            (linearStrain (I:=IM) site.σ site.reference (D p.val)) y:ℂ))=
        (-2:ℂ)*(carrier y*src (Fin.last (ℓ+1)) ((b:ℝ)⁻¹ • (y-c)) q)) := by
  intro e G ident K carrier Π V lift src zero kept nested smooth placed evolves
    projectFee derFee testFee projection derivative enter testBuy
  let inner : V⊆O := Metric.ball_subset_closedBall.trans inside
  have signs (y:X) (hy:y∈O) (v w:X) (q:K) :
      let t:=N.stress.symm (symmetricSquareProduct X v w)
      let read:=fun f:M→Y↦quarticPacketComponent e v w (linearStrain (I:=IM) site.σ site.reference f) y
      Π y t=Π y q.val →
      (∑p:Fin (ℓ+1),(read (F p.val):ℂ)+Complex.I*(read (D p.val):ℂ))=
        (-2:ℂ)*(carrier y*src (Fin.last (ℓ+1)) ((b:ℝ)⁻¹ • (y-c)) q) := by
    intro t read same
    let y₀:=(b:ℝ)⁻¹ • (y-c)
    have zoom : c+(b:ℝ) • y₀=y := by
      dsimp only [y₀];rw [smul_smul,mul_inv_cancel₀ b.property.ne',one_smul];abel
    have rowEq : physicalMaterialShapeRow N.stress site.σ G N.frame ident y=N.row y :=
      (normalChart_physical_shape N y (live hy) (smooth.contDiffAt (op.mem_nhds hy))).symm
    have metricEq : N.metric c=N.metric y := by rw [fixed c,fixed y]
    have per (p:Fin(ℓ+1)) :
        (read (F p.val):ℂ)+Complex.I*(read (D p.val):ℂ)=
          (2:ℂ)*carrier y*((χ p.val y:ℂ)*src p.castSucc y₀ q-src p.succ y₀ q) := by
      have law := (placed p).2 y hy v w
      dsimp only at law
      change metricKernelProjection (N.metric y) (N.row y) t=
        metricKernelProjection (N.metric y) (N.row y) q.val at same
      rw [rowEq,metricEq,same] at law
      have step:=evolves p y₀ q
      dsimp only at step
      rw [zoom] at step
      dsimp only [carrier,doubleVisitPhase] at law step ⊢
      rw [law,step]
      ring
    have endTape:=native_material_cut_telescope ℓ χ c b src zero kept nested y₀ q
    rw [zoom] at endTape
    simp_rw [per]
    rw [←Finset.mul_sum,endTape]
    ring
  have near := native_return_projection_window u c op inside Π projectFee derFee J projection derivative enter
  have projectionSmall : ForcingJet m u V V Π projectFee := by
    refine ⟨projection.smooth.mono inner,(projection.budget.1.mono inner).of_le (by exact_mod_cast order),
      projection.budget.2.1,?_⟩
    intro k hk y hy
    exact projection.budget.2.2 k (hk.trans order) y (Metric.ball_subset_closedBall hy)
  have liftPaid := testBuy Π projectionSmall (fun y hy↦near y (Metric.ball_subset_closedBall hy))
  have paid : ForcingJet m b V V lift testFee := by
    simpa only [max_eq_left ((div_le_one u.property).mpr fit),one_pow,one_mul] using
      liftPaid.change_width (v:=b) (le_refl m) Subset.rfl Subset.rfl
  have test (y:X) (hy:y∈V) (t:S) : lift y t∈K ∧ Π y (lift y t)=Π y t := by
    have get := native_return_center_kernel_lift met positive (N.row c) (N.row y)
      (N.onto c center) (N.onto y (live (inner hy)))
    have bounded := get (by simpa only [Π,fixed] using near y (Metric.ball_subset_closedBall hy))
    simpa only [Π,lift,ContinuousLinearMap.comp_apply,fixed,ContinuousLinearMap.mem_ker] using bounded.2.2 t
  refine ⟨paid,fun y hy t↦(test y hy t).1,?_⟩
  intro y hy v w t
  exact ⟨⟨lift y t,(test y hy t).1⟩,rfl,signs y (inner hy) v w
    ⟨lift y t,(test y hy t).1⟩ (test y hy t).2.symm⟩

#print axioms charged_retuned_full_signed_from_evolution

theorem charged_retuned_slot_local_jets
    {S:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor:S≃ₗ[ℝ]SymmetricSquare X)
    {Idx:Type*} [Fintype Idx] (site:MixedPhysicalSite Key Idx n M) (o:Idx)
    {stage ℓ:ℕ} (par:PhysicalFeedbackParameters n stage) (angle:par.η<blockExponent stage/400000)
    (m J:ℕ) (enough:m+3≤J+1)
    (c:X) (d b:{r:ℝ // 0<r}) (fits:(d:ℝ)≤b) (unit:(b:ℝ)≤1)
    (ξ:StrongDual ℝ X) (freq:ℝ) (bound:‖ξ‖≤freq)
    (O V:Set X) (openO:IsOpen O) (openV:IsOpen V) (inner:V⊆O)
    (F D:ℕ→M→Y) (real imag:M→Y)
    (mag:ℝ) (magNN:0≤mag)
    (realRead:real=∑p∈Finset.range (ℓ+1),mag • F p)
    (imagRead:imag=∑p∈Finset.range (ℓ+1),mag • D p)
    (regular:∀p:Fin(ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F p.val))
    (fee solution:Fin(ℓ+1)→ℝ) (feeNN:∀p,0≤fee p) (solNN:∀p,0≤solution p)
    (initial lift:ℝ) (init:0≤initial) (liftNN:0≤lift)
    (visits:∀ p:Fin(ℓ+1), let e:=site.chart o
      SlowPair J b c ξ O (F p.val ∘ (e.symm:X→M)) (D p.val ∘ (e.symm:X→M))
        (lift*revisitBill par fee solution site.amplitude initial p))
    (K:Submodule ℝ S) (read:X→S→L[ℝ]S) (testFee:ℝ)
    (control:ForcingJet m b V V read testFee)
    (kernel:∀y∈V,∀t:S,read y t∈K)
    (dst:SchwartzMap X (K→L[ℝ]ℂ)) (terminal:ℝ) (terminalNN:0≤terminal)
    (paidDst:∀k≤m,SchwartzMap.seminorm ℝ 0 k dst≤terminal*site.amplitude^2) :
    let h:=site.amplitude
    let e:=site.chart o
    let carrier:=materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit↦fun y=>ξ (y-c)) (fun _ : Unit↦(b:ℝ)^2)
    let harmonic:=fun k:ℕ↦‖Complex.ofRealCLM‖*(max 1 (2*freq))^k+
      (2:ℝ)^k*(max 1 (2*freq))^k*‖Complex.I‖
    let signCost:=2*(‖Complex.reCLM‖*((2:ℝ)^m*harmonic m*((2:ℝ)^m*terminal*testFee)))*
      ‖nativeStressTestProduct tensor‖
    let moveCost:=(2:ℝ)^(m+3)*(‖Complex.reCLM‖+‖Complex.imCLM‖)*harmonic (m+3)*
      ((2:ℝ)^(J+1)*revisitBase par fee solution initial lift)
    (∀ y∈V,∀u v:X,let t:=tensor.symm (symmetricSquareProduct X u v)
      ∃k:K,(k:S)=read y t ∧
        (∑ p:Fin(ℓ+1),(quarticPacketComponent e u v
          (linearStrain (I:=IM) site.σ site.reference (F p.val)) y:ℂ)+Complex.I*
          (quarticPacketComponent e u v
            (linearStrain (I:=IM) site.σ site.reference (D p.val)) y:ℂ))=
        (-2:ℂ)*(carrier y*dst ((b:ℝ)⁻¹ • (y-c)) k)) →
    (∀u v:X,ForcingJet m ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ V V
      (quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference real))
      ((mag*(signCost*h^2))*(‖u‖*‖v‖))) ∧
    ForcingJet (m+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ V V (real ∘ (e.symm:X→M))
      ((b:ℝ)^2*(mag*moveCost*h^(-par.η))) := by
  intro h e carrier harmonic signCost moveCost fullSigned
  refine ⟨?_,?_⟩
  · intro u v
    let t:=tensor.symm (symmetricSquareProduct X u v)
    let N:=fun y↦quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference real) y
    let means:Fin(ℓ+1)→QuarticMeanField n M:=fun p↦⟨F p.val,regular p⟩
    have fieldEq : real=mag • (finiteNormalMean Finset.univ means).field := by
      rw [realRead,←Fin.sum_univ_eq_sum_range]
      simp only [finiteNormalMean,means,Finset.smul_sum]
    have signal (y:X) (hy:y∈V) :
        N y=Real.sqrt (mag^2)*(2*-(carrier y*dst ((b:ℝ)⁻¹ • (y-c))
          ⟨read y t,kernel y hy t⟩).re) := by
      obtain ⟨Q,Qeq,signed⟩:=fullSigned y hy u v
      have same : Q=(⟨read y t,kernel y hy t⟩:K):=Subtype.ext Qeq
      rw [same] at signed
      have signedReal:=congrArg Complex.re signed
      rw [Real.sqrt_sq_eq_abs,abs_of_nonneg magNN]
      change quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference real) y=_
      rw [fieldEq,primary_strain_smul site.reference _ (finiteNormalMean Finset.univ means).smooth]
      apply congrArg (fun a:ℝ↦mag*a)
      have sum := (finite_normal_mean_strain Finset.univ means site.reference site.σ).2
        (e.symm y) (inverseChartTangent e y u) (inverseChartTangent e y v)
      refine sum.trans ?_
      change (∑ p:Fin (ℓ+1),quarticPacketComponent e u v
        (linearStrain (I:=IM) site.σ site.reference (F p.val)) y)=_
      norm_num [Complex.re_sum,Complex.add_re,Complex.mul_re] at signedReal ⊢
      linarith only [signedReal]
    have scaled:=native_registered_terminal_zoom m b c dst (terminal*h^2)
      (mul_nonneg terminalNN (sq_nonneg _)) paidDst
    have measured:=native_terminal_lift K openV c b unit ξ freq bound t read
      (fun y hy↦kernel y hy t) control dst scaled N signal
    have thin : (d:ℝ)^2≤(b:ℝ)^2:=pow_le_pow_left₀ d.property.le fits _
    let width:{r:ℝ // 0<r}:=⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
    have retune:=measured.change_width (v:=width) (le_refl m) Subset.rfl Subset.rfl
    have adjust : (width:ℝ)/(b:ℝ)^2≤1:=(div_le_one (sq_pos_of_pos b.property)).mpr thin
    simp only [max_eq_left adjust,one_pow,one_mul,Real.sqrt_sq_eq_abs,abs_of_nonneg magNN] at retune
    apply retune.increase
    have stressBound : ‖t‖≤‖nativeStressTestProduct tensor‖*(‖u‖*‖v‖):=
      native_stress_test_bound tensor u v
    let core:=2*(‖Complex.reCLM‖*((2:ℝ)^m*harmonic m*((2:ℝ)^m*terminal*testFee)))
    have non : 0≤core := by
      have testNN:=control.budget.2.1
      dsimp only [core,harmonic]
      positivity
    calc
      _ = (mag*(core*h^2))*‖t‖ := by dsimp only [core,harmonic];ring
      _ ≤ (mag*(core*h^2))*(‖nativeStressTestProduct tensor‖*(‖u‖*‖v‖)) :=
        mul_le_mul_of_nonneg_left stressBound (mul_nonneg magNN (mul_nonneg non (sq_nonneg _)))
      _ = _ := by dsimp only [core,signCost];ring
  · have aggregate:=slow_visits par angle fee solution feeNN solNN initial lift init liftNN
      site.positive site.small e F D b c ξ openO visits
    have weight : ForcingJet (J+1) b O O (fun _↦mag) mag := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg magNN] using
        (ForcingJet.const (N:=J+1) (ell:=b) (U:=O) (Z:=O) mag)
    have pair:=slowPair_material_scalar openO (fun _↦mag) weight aggregate.2.1
    have fr : (real ∘ (e.symm:X→M)) =
        (fun y↦mag • ((∑ p∈Finset.range (ℓ+1),F p) ∘ (e.symm:X→M)) y) := by
      rw [realRead]
      funext y
      simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
    have im : (imag ∘ (e.symm:X→M)) =
        (fun y↦mag • ((∑ p∈Finset.range (ℓ+1),D p) ∘ (e.symm:X→M)) y) := by
      rw [imagRead]
      funext y
      simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
    rw [←fr,←im] at pair
    have result := (native_charged_slow_position (m+3) J enough b unit c ξ freq bound openO
      (real ∘ (e.symm:X→M)) (imag ∘ (e.symm:X→M)) _ pair).1
    refine ⟨result.smooth.mono inner,result.budget.1.mono inner,?_,?_⟩
    · convert result.budget.2.1 using 1
      dsimp only [moveCost,harmonic]
      ring
    · intro k hk y hy
      refine (result.budget.2.2 k hk y (inner hy)).trans_eq ?_
      dsimp only [moveCost,harmonic]
      ring

#print axioms charged_retuned_slot_local_jets

/-- Finish the signed and motion read of an actually placed native tape
before multiplying it by its current physical atom mass. The terminal
Schwartz budget is read at Fin.last from the prepaid history and not
bought again after the target or the mass is known. -/
theorem charged_retuned_tape_terminal_of_placed_history
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Idx:Type*} [Fintype Idx] (site:MixedPhysicalSite Key Idx n M) (owner:Idx)
    {rank:ℕ} (N:NormalMeanChart S rank site.reference (site.chart owner) site.σ)
    (met:S≃L[ℝ]StrongDual ℝ S) (positive:∀t:S,t≠0→0<met t t)
    (fixed:∀x:X,N.metric x=met) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (angle:par.η<blockExponent stage/400000)
    (m J:ℕ) (enough:m+3≤J+1) (grade:ℕ→ℕ)
    (inverse action:ℕ→ℕ→Finset (ℕ×ℕ))
    (c:X) (center:c∈N.domain) (d b u:{r:ℝ // 0<r})
    (fits:(d:ℝ)≤b) (wide:(b:ℝ)≤u) (unit:(b:ℝ)≤1)
    (O:Set X) (op:IsOpen O) (live:O⊆N.domain) (inside:Metric.closedBall c (u:ℝ)⊆O)
    (ξ:StrongDual ℝ X) (freq:ℝ) (bound:‖ξ‖≤freq)
    (χ:ℕ→X→ℝ) (columns:ℕ→X→(StrongDual ℝ X)×(StrongDual ℝ X))
    (F D:ℕ→M→Y) :
    let ℓ:=2*nativeGridFeedbackDepth n stage+1
    let e:=site.chart owner
    let G:=site.reference∘((e.symm:X→M))
    let ident:=fun _ : X↦ContinuousLinearMap.id ℝ (E rank)
    let K:=(N.row c).ker
    let carrier:=doubleVisitPhase b c ξ
    let Π:=fun x↦metricKernelProjection (N.metric x) (N.row x)
    let V:=Metric.ball c (u:ℝ)
    let h:=site.amplitude
    let γ:=7*(blockExponent stage/5120)
    m≤grade (ℓ+1) →
    ∀ (fee solution:Fin(ℓ+1)→ℝ), (∀p,0≤fee p) → (∀p,0≤solution p) →
    ∀ initial lift:ℝ,0≤initial→0≤lift →
    (∀p:Fin(ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F p.val)) →
    (∀p:Fin(ℓ+1),SlowPair J b c ξ O (F p.val∘(e.symm:X→M)) (D p.val∘(e.symm:X→M))
      (lift*revisitBill par fee solution h initial p)) →
    ∀(src:Fin(ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ)),src 0=0 →
    (∀p:Fin (ℓ+1),tsupport (src p.succ:X→K→L[ℝ]ℂ)⊆
      (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (χ p.val)) →
    (∀p<ℓ,∀x∈tsupport (χ p),χ (p+1) x=1) →
    ContDiffOn ℝ ∞ G O →
    (∀p:Fin(ℓ+1),RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame ident e O (χ p.val)
      (columns p.val) carrier 0 0 (F p.val) (D p.val)) →
    (∀ (p:Fin (ℓ+1)) y (q:K),let x:=c+(b:ℝ) • y
      let κ:=Π x q.val
      (homogeneousStress N.stress G (fun v↦χ p.val v • (columns p.val v).1) x κ:ℂ)+
        Complex.I*(homogeneousStress N.stress G (fun v↦χ p.val v • (columns p.val v).2) x κ:ℂ) =
      carrier x*((χ p.val x:ℂ)*src p.castSucc y q-src p.succ y q)) →
    (∀i:Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val)→
      SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*registeredFineValues fee h par.η γ initial i.val) →
    ∀ projectFee derFee testFee:ℝ,
    ForcingJet m u O (Metric.closedBall c (u:ℝ)) Π projectFee →
    ForcingJet (m+1) u O (Metric.closedBall c (u:ℝ)) (fderiv ℝ Π) derFee →
    ((2*projectFee+1)*derFee)*(u:ℝ)≤1/2 →
    (∀P:X→S→L[ℝ]S,ForcingJet m u V V P projectFee →
      (∀y∈V,‖P y-P c‖*(2*‖P c‖+1)≤1/2) →
      ForcingJet m u V V (fun y↦(nativeProjectionIntertwiner (P c) (P y)).inverse.comp (P y)) testFee) →
    let terminalBase:=registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let harmonic:=fun k:ℕ↦‖Complex.ofRealCLM‖*(max 1 (2*freq))^k+
      (2:ℝ)^k*(max 1 (2*freq))^k*‖Complex.I‖
    let signCost:=2*(‖Complex.reCLM‖*((2:ℝ)^m*harmonic m*((2:ℝ)^m*terminalBase*testFee)))*
      ‖nativeStressTestProduct N.stress‖
    let moveCost:=(2:ℝ)^(m+3)*(‖Complex.reCLM‖+‖Complex.imCLM‖)*harmonic (m+3)*
      ((2:ℝ)^(J+1)*revisitBase par fee solution initial lift)
    ∀ (mag:ℝ),0≤mag→∀ (real imag:M→Y),
      real=(∑p∈Finset.range (ℓ+1),mag • F p) →
      imag=(∑p∈Finset.range (ℓ+1),mag • D p) →
      (∀v w:X,ForcingJet m ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ V V
        (quarticPacketComponent e v w (linearStrain (I:=IM) site.σ site.reference real))
        ((mag*(signCost*h^2))*(‖v‖*‖w‖))) ∧
      ForcingJet (m+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ V V (real∘(e.symm:X→M))
        ((b:ℝ)^2*(mag*moveCost*h^(-par.η))) := by
  intro ℓ e G ident K carrier Π V h γ terminalOrder fee solution feeNN solNN initial lift
    init liftNN regular visits src zero kept nested smooth placed evolves sourceFee
    projectFee derFee testFee project deriv half testBuy terminalBase harmonic signCost moveCost
  let dst:=src (Fin.last (ℓ+1))
  have tail:=native_registered_terminal_prefix par angle fee feeNN h initial site.positive site.small init
  have terminalNN:0≤terminalBase:=tail.1
  have paidDst (k:ℕ) (hk:k≤m) : SchwartzMap.seminorm ℝ 0 k dst≤terminalBase*h^2 := by
    have good:(0,k)∈ordinaryNativeProfileRequest inverse action (grade (ℓ+1)):=
      Finset.mem_union.mpr (Or.inl (Finset.mem_Iic.mpr
        ⟨Nat.zero_le _,(hk.trans terminalOrder).trans (Nat.le_succ _)⟩))
    have own := sourceFee (Fin.last (ℓ+1)) 0 k good
    refine own.trans ((mul_le_mul_of_nonneg_left tail.2 (pow_nonneg b.property.le _)).trans ?_)
    exact mul_le_of_le_one_left (mul_nonneg terminalNN (sq_nonneg _)) (pow_le_one₀ b.property.le unit)
  obtain ⟨control,kernel,signed⟩:=charged_retuned_full_signed_from_evolution site owner N met positive fixed
    c center b u wide O op live inside m m le_rfl ξ χ columns F D src zero kept nested smooth placed evolves
    projectFee derFee testFee project deriv half testBuy
  intro mag magNN real imag realRead imagRead
  exact charged_retuned_slot_local_jets N.stress site owner par angle m J enough c d b fits unit ξ freq bound
    O V op Metric.isOpen_ball (Metric.ball_subset_closedBall.trans inside) F D real imag
    mag magNN realRead imagRead regular fee solution feeNN solNN initial lift init liftNN visits K
    (fun y↦(nativeProjectionIntertwiner (Π c) (Π y)).inverse.comp (Π y)) testFee
    control kernel dst terminalBase terminalNN paidDst signed

#print axioms charged_retuned_tape_terminal_of_placed_history

theorem charged_retained_slots_readout {I Idx:Type*} [Fintype I] [Fintype Idx] [DecidableEq Idx]
    (site:MixedPhysicalSite Key Idx n M) (m:ℕ) (F:I→M→Y)
    (smooth:∀a,ContMDiff IM 𝓘(ℝ,Y) ∞ (F a)) (owner:I→Idx) (body:I→Set M)
    (support:∀a,tsupport (F a)⊆body a) (window:∀a,body a⊆site.window (owner a))
    (d b:{r:ℝ // 0<r}) (fit:site.δ≤(d:ℝ)^2) (wider:(d:ℝ)≤b) (unit:(b:ℝ)≤1)
    (η ν signCost movementCost countFee occupancyFee:ℝ) (non:0≤ν)
    (nonSign:0≤signCost) (nonMove:0≤movementCost) (nonCount:0≤countFee) (nonOcc:0≤occupancyFee)
    (mass:I→ℝ) (nonMass:∀a,0≤mass a) :
    let h:=site.amplitude
    let ownerFee:=gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    let movementAtlas:=nativeMotionAtlasPrice site (m+2)
    let signedTotal:=ownerFee*signCost*Real.sqrt (countFee*occupancyFee)
    let motionTotal:=movementAtlas*movementCost*Real.sqrt (countFee*occupancyFee)
    (∀x:M,((Finset.univ.filter (fun a:I↦x∈body a)).card:ℝ)≤countFee*h^(-2*ν)) →
    (∀x:M,(∑ a∈Finset.univ.filter (fun a:I↦x∈body a),|mass a|)≤occupancyFee*h^(-ν)) →
    (∀a:I,let e:=site.chart (owner a)
      ∃O:Set X, (∀x∈body a,e x∈O) ∧
        (∀u v:X,ForcingJet m ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ O O
          (quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference (F a)))
          ((Real.sqrt (mass a)*(signCost*h^2))*(‖u‖*‖v‖))) ∧
        ForcingJet (m+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ O O
          (F a ∘ (e.symm:X→M)) ((b:ℝ)^2*(Real.sqrt (mass a)*movementCost*h^(-η)))) →
    ∃ error value:Idx→X→I→ℝ,
      (∀ o z a,0≤error o z a) ∧
      (∀o z,z∈site.obs o→∀k≤m,∀a u v,
        Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) u v
          (linearStrain (I:=IM) site.σ site.reference (F a))) z k site.δ
          (error o z a*(‖u‖*‖v‖)))) ∧
      (∀o z,z∈site.obs o→∀a,
        NativePacketBound (site.chart o) z (m+2) site.δ (F a) (value o z a)) ∧
      (∀o z,(∑ a,error o z a)≤signedTotal*h^2*h^(-2*ν)) ∧
      (∀o z,(∑ a,value o z a)≤motionTotal*h^(-η)*h^(-2*ν)) := by
  classical
  intro h ownerFee movementAtlas signedTotal motionTotal count total localRead
  have hp:0<h:=site.positive
  let sign:=fun a:I↦Real.sqrt (mass a)*(signCost*h^2)
  let speed:=fun a:I↦Real.sqrt (mass a)*movementCost*h^(-η)
  let error:=fun (o:Idx) (z:X) (a:I)↦if (site.chart o).symm z∈body a then ownerFee*sign a else 0
  let value:=fun (o:Idx) (z:X) (a:I)↦if (site.chart o).symm z∈body a then movementAtlas*speed a else 0
  have bn:0≤ownerFee:=(gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).2.1
  have mn:0≤movementAtlas:=zero_le_one.trans (native_motion_atlas_one site (m+2))
  have sn (a:I):0≤sign a:=mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg nonSign (sq_nonneg _))
  have vn (a:I):0≤speed a:=mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) nonMove) (Real.rpow_nonneg hp.le _)
  have clockFit:site.δ≤(b:ℝ)^2:=fit.trans (pow_le_pow_left₀ d.property.le wider _)
  have clockOne:(b:ℝ)^2≤1:=pow_le_one₀ b.property.le unit
  refine ⟨error,value,?_,?_,?_,?_,?_⟩
  · intro o z a
    dsimp only [error]
    split <;> first | exact mul_nonneg bn (sn a) | exact le_rfl
  · intro o z hz k hk a u v
    obtain ⟨O,seen,signed,_⟩:=localRead a
    simpa only [error,ownerFee,sign] using
      native_charged_observed_strain site (owner a) (F a) (smooth a) (body a)
        (support a) (window a) O seen m ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ fit
        (sign a) (sn a) signed o z hz k hk u v
  · intro o z hz a
    obtain ⟨O,seen,_,motion⟩:=localRead a
    simpa only [value,movementAtlas,speed] using
      native_charged_observed_motion site (owner a) (m+2)
        ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ clockOne clockFit (F a) (smooth a)
        (body a) (support a) (window a) O seen (speed a) (vn a) motion o z hz
  · intro o z
    let x:=(site.chart o).symm z
    let act:=Finset.univ.filter fun a:I↦x∈body a
    have cs := charged_return_sqrt_mass act mass nonMass h ν occupancyFee countFee hp site.small
      non nonOcc nonCount (count x) (total x)
    have eq : (∑ a:I,error o z a)=ownerFee*signCost*h^2*(∑ a∈act,Real.sqrt (mass a)) := by
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [error,x,sign]
      split <;> ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left cs (mul_nonneg (mul_nonneg bn nonSign) (sq_nonneg _))).trans_eq
      (by dsimp only [signedTotal];ring)
  · intro o z
    let x:=(site.chart o).symm z
    let act:=Finset.univ.filter fun a:I↦x∈body a
    have cs := charged_return_sqrt_mass act mass nonMass h ν occupancyFee countFee hp site.small
      non nonOcc nonCount (count x) (total x)
    have eq : (∑ a:I,value o z a)=movementAtlas*movementCost*h^(-η)*(∑ a∈act,Real.sqrt (mass a)) := by
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [value,x,speed]
      split <;> ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left cs
      (mul_nonneg (mul_nonneg mn nonMove) (Real.rpow_nonneg hp.le _))).trans_eq
      (by dsimp only [motionTotal];ring)

#print axioms charged_retained_slots_readout


open scoped Classical in
/-- Sum the signed and motion reads of the actual retuned quadrature atoms.
The same original atom, predecessor density and physical support enter the
square root, the occurrence count, and the owner transfer. In particular,
a discarded address has an empty support, not a newly chosen position. -/
noncomputable def ReachedGaussianPartition.charged_scheduled_retuned_readout
    {L:Type*} [Fintype L] [DecidableEq L] {Hh:L→Type*}
    {site:MixedPhysicalSite Key L n M} {owner:M→L}
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {tensor:S≃ₗ[ℝ]SymmetricSquare X} {met:S≃L[ℝ]StrongDual ℝ S} {rank:ℕ}
    {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=rank) (Hh:=Hh (owner x)) site (owner x) tensor met
      (nativeRadialLaws (fun _ k↦(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k↦nativeSamplingUnitBall k)) radius x)
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (order p m sourceGrade degree slots:ℕ) (C:ℝ) (fees:ℕ→ℝ×ℝ)
    (u prev d step:OffsetPos) (bumps:E₀.PhysicalBumps R u)
    (whole:∀ x,E₀.width x≤16*(u:ℝ)) (spacing:(step:ℝ)=(d:ℝ)*site.amplitude^par.β)
    (previous:(d:ℝ)≤prev) (mesh:(step:ℝ)≤d) (fit:site.δ≤(d:ℝ)^2)
    (unit:(registeredPrimaryWidth d:ℝ)≤1) (thin:2*((d:ℝ)/(site.amplitude^par.β))≤u)
    (collar:∀ i:↥E₀.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆
      CenteredGaussianMenu.sourceInterior site (owner i.val))
    (sheets:ℕ) (counted:∀ i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap:ℝ≥0) (massBound:∀ i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound:∀ i:↥E₀.labels,∀ a:Fin (R i.val).packet.count,((R i.val).packet.density a:ℝ)≤sheetCap)
    (source:∀ i:↥E₀.labels,∀ a:Fin (R i.val).packet.count,∀k≤p,
      WeightedJetBound (sourceGrade-k) prev (E₀.equation R i).domain
        (fun y↦(prev:ℝ)^k • (E₀.sharedTargetsFrom R first order C k).densityRead R E₀ order k C i a y)
        (fees k).2)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀v:Σi:↥E₀.labels,E₀.chargedGridIndex R i step,
      RadialFixedMomentPacket (arity v.1) degree slots)
    (signCost movementCost occupancyFee:ℝ) (signNN:0≤signCost) (moveNN:0≤movementCost)
    (occupancyPaid:((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
      ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)≤occupancyFee) :=
  let h:=site.amplitude
  let b:=registeredPrimaryWidth d
  let Station:=Σi:↥E₀.labels,E₀.chargedGridIndex R i step
  let own:=fun a:Station↦owner a.1.val
  let center:=fun a:Station↦physicalLatticeSite (step:ℝ) a.2.2.val
  let keep:=fun a:Station↦center a∈Metric.closedBall (R a.1.val).center (6*(u:ℝ))
  let halo:=2*((d:ℝ)/(h^par.β))
  let support:=fun a:Station↦if keep a then (site.chart (own a)).symm '' Metric.closedBall (center a) halo else ∅
  let atoms:=fun a:Station↦E₀.radialSiteMomentAtoms R order a.1 (arity a.1) (shape a.1) (packets a)
  let Address:=Σa:Station,Fin (atoms a).count
  let jac:=((step:ℝ)/(d:ℝ))^n
  let density:=fun a:Station↦jac*((R a.1.val).packet.density a.2.1:ℝ)*max 0
    (E₀.actualStrengthFrom R first order p C a.1 a.2.1 d (center a))
  let mass:=fun a:Address↦(atoms a.1).weight a.2*density a.1
  let mag:=fun a:Address↦Real.sqrt ((atoms a.1).weight a.2)*Real.sqrt (density a.1)
  let countFee:=((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n
  let ν:=(n:ℝ)*par.β
  fun (replacement:Address→QuarticWeight n M) (slot:∀a,Fin (replacement a).count)
      (fields:∀a,tsupport ((replacement a).realField (slot a))⊆support a.1)
      (localRead:∀ a:Address,keep a.1→
        let e:=site.chart (own a.1)
        let O:=Metric.ball (center a.1) (u:ℝ)
        Metric.closedBall (center a.1) halo⊆O ∧
        (∀ v w:X,ForcingJet m ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ O O
          (quarticPacketComponent e v w (linearStrain (I:=IM) site.σ site.reference ((replacement a).realField (slot a))))
          ((mag a*(signCost*h^2))*(‖v‖*‖w‖))) ∧
        ForcingJet (m+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ O O
          ((replacement a).realField (slot a)∘(e.symm:X→M))
          ((b:ℝ)^2*(mag a*movementCost*h^(-par.η)))) =>
  have collarAt (a:Station) (ha:keep a):
      Metric.closedBall (center a) halo⊆CenteredGaussianMenu.sourceInterior site (own a):=by
    intro y hy
    have h₁:dist y (center a)≤(u:ℝ):=(Metric.mem_closedBall.mp hy).trans thin
    have h₂:=Metric.mem_closedBall.mp ha
    exact collar a.1 (Metric.mem_ball.mpr ((dist_triangle y (center a) (R a.1.val).center).trans_lt
      (by linarith only [h₁,h₂,u.property])))
  have target (a:Station) (ha:keep a):Metric.closedBall (center a) halo⊆(site.chart (own a)).target:=
    fun y hy↦(interior_subset (collarAt a ha hy)).1
  have owned (a:Station):support a⊆site.window (own a):=by
    by_cases ha:keep a
    · rw [support,if_pos ha]
      rintro x ⟨y,hy,rfl⟩
      exact (interior_subset (collarAt a ha hy)).2
    · simp only [support,if_neg ha,empty_subset]
  have massPrice:=E₀.charged_return_mass_occupancy_from R first par order p C fees u prev d step
    bumps whole previous mesh thin sheets counted massCap sheetCap massBound sheetBound sourceGrade source atoms keep target
  have nonMass (a:Address):0≤mass a:=massPrice.1 a
  have nonOcc:0≤occupancyFee:=massPrice.2.1.trans occupancyPaid
  have amount (x:M):(∑ a:Address with x∈support a.1,|mass a|)≤occupancyFee*h^(-ν):=by
    have priced : (∑ a:Address with x∈support a.1,|mass a|)≤
          (((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
            ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees))*h^(-ν):=by
      simpa only [h,ν,neg_mul] using massPrice.2.2 x
    exact priced.trans (mul_le_mul_of_nonneg_right occupancyPaid (Real.rpow_nonneg site.positive.le _))
  -- Only the counting finset uses product notation; every field and mass keeps its sigma address.
  let addressCount:Address≃Station×Fin slots:=
    ⟨fun a↦(a.1,a.2),fun a↦⟨a.1,a.2⟩,fun a↦by cases a; rfl,fun a↦by cases a; rfl⟩
  have count (x:M):((Finset.univ.filter (fun a:Address↦x∈support a.1)).card:ℝ)≤countFee*h^(-2*ν):=by
    let selected:=Finset.univ.filter (fun a:Address↦x∈support a.1)
    let countedProduct:=Finset.univ.filter (fun a:Station×Fin slots↦x∈support a.1)
    have mapped : selected.map addressCount.toEmbedding=countedProduct := by
      ext a
      constructor
      · intro ha
        obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
      · intro ha
        refine Finset.mem_map.mpr ⟨addressCount.symm a,?_,addressCount.apply_symm_apply a⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    have cardEq:selected.card=countedProduct.card:=by rw [←mapped,Finset.card_map]
    have got:=E₀.charged_return_atom_count R par u d step bumps whole spacing sheets slots counted thin
      (fun a↦decide (keep a)) (fun a ha↦target a (of_decide_eq_true ha)) x
    have exactCount:(countedProduct.card:ℝ)≤countFee*h^(-2*ν):=by
      simpa only [countedProduct,countFee,support,decide_eq_true_eq,ν,neg_mul,mul_assoc] using got
    change (selected.card:ℝ)≤_
    rw [cardEq]
    exact exactCount
  have exactMass (a:Address):Real.sqrt (mass a)=mag a:=by
    simpa only [mass,mag] using Real.sqrt_mul ((atoms a.1).positive a.2).le (density a.1)
  have bWidth:(d:ℝ)≤(b:ℝ):=by
    apply (sq_le_sq₀ d.property.le b.property.le).mp
    rw [registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  charged_retained_slots_readout site m (fun a:Address↦(replacement a).realField (slot a))
    (fun a↦(replacement a).realSmooth (slot a)) (fun a↦own a.1) (fun a↦support a.1) fields
    (fun a↦owned a.1) d b fit bWidth unit par.η ν signCost movementCost countFee occupancyFee
    (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le) signNN moveNN (by dsimp only [countFee]; positivity)
    nonOcc mass nonMass count amount (by
      intro a e
      by_cases ha:keep a.1
      · obtain ⟨inside,signed,movement⟩:=localRead a ha
        refine ⟨Metric.ball (center a.1) (u:ℝ),?_,?_,?_⟩
        · intro x hx
          have present:x∈e.symm '' Metric.closedBall (center a.1) halo:=by
            simpa only [support,if_pos ha] using hx
          obtain ⟨y,hy,rfl⟩:=present
          simpa only [e.right_inv (target a.1 ha hy)] using inside hy
        · simpa only [exactMass a] using signed
        · simpa only [exactMass a] using movement
      · refine ⟨∅,?_,?_,?_⟩
        · intro x hx
          simpa only [support,if_neg ha] using hx
        · intro v w
          exact ⟨by simp,by simp,mul_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg signNN (sq_nonneg _)))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)),fun _ _ _ hy↦False.elim hy⟩
        · exact ⟨by simp,by simp,mul_nonneg (sq_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) moveNN)
              (Real.rpow_nonneg site.positive.le _)),fun _ _ _ hy↦False.elim hy⟩)

#print axioms ReachedGaussianPartition.charged_scheduled_retuned_readout


private theorem charged_returned_primary_component {I idx:Type*} [Fintype I] [Fintype idx]
    (site:MixedPhysicalSite Key idx n M) (m:ℕ)
    (W:I→QuarticWeight n M) (slot:∀ a,Fin (W a).count)
    (wave:∀ a,(W a).wavelength (slot a)≠0)
    (value error:idx→X→I→ℝ)
    (native:∀ o z,z∈site.obs o→∀ a:I,NativePacketBound (site.chart o) z (m+2) site.δ
      ((W a).realField (slot a)) (value o z a))
    (strain:∀ o z,z∈site.obs o→∀ k≤m,∀ a u v,
      Nonempty (QuarticComponentJet
        (quarticPacketComponent (site.chart o) u v
          (linearStrain (I:=IM) site.σ site.reference ((W a).realField (slot a))))
        z k site.δ (error o z a*(‖u‖*‖v‖))))
    (move:∀ o z,z∈site.obs o→|Real.sqrt site.amplitude|*(∑ a,value o z a)≤
      site.amplitude^(1/2-1/40:ℝ))
    (compare:∀ o z,z∈site.obs o→|Real.sqrt site.amplitude|*(∑ a,error o z a)≤
      site.amplitude^(17/8:ℝ)/2) :
    QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt site.amplitude)
      site.σ site.amplitude site.δ 1 1 {(chargedReturnedPrimary W slot).weight} := by
  classical
  let U:=chargedReturnedPrimary W slot
  let i:Fin U.weight.count≃I:=(Fintype.equivFin I).symm
  let v:=fun o z a↦value o z (i a)
  let t:=fun o z (_:ℕ) a↦error o z (i a)
  have vMove (o:idx) (z:X) (hz:z∈site.obs o) :
      |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,v o z a)≤
        1*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2)) := by
    change |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,value o z (i a))≤_
    rw [i.sum_comp]
    simpa only [pow_one,zero_add,one_mul,mul_zero,zero_div,Real.rpow_zero,mul_one] using move o z hz
  have eCompare (o:idx) (z:X) (hz:z∈site.obs o) (k:ℕ) (_:k≤m) :
      |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,t o z k a)≤1*site.amplitude^(2+1/8:ℝ) := by
    change |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a,error o z (i a))≤_
    rw [i.sum_comp,pow_one,one_mul,show (2+1/8:ℝ)=17/8 by norm_num]
    exact (compare o z hz).trans (by have h:=Real.rpow_nonneg site.positive.le (17/8:ℝ); linarith only [h])
  let pack := PrimaryFeedbackComponents.of_homogeneous_bounds site U m 1 1 rfl v t
    (fun a↦wave (i a)) (fun o z hz a↦native o z hz (i a))
    (fun o z hz a k hk u v↦strain o z hz k hk (i a) u v) vMove eCompare
  have same : pack.selected=U := by simp only [pack,PrimaryFeedbackComponents.of_homogeneous_bounds_selected]
  simpa only [same] using pack.componentSolve


/-- Rescale only the analytic exponent in a native return. Neither the
installed state nor its window is transported by this reparametrization. -/
def nativeRefinementParameters {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (s:ℝ) (one:1≤s) : PhysicalFeedbackParameters n stage :=
  have sp:0<s:=zero_lt_one.trans_le one
  have b:par.β/s≤par.β:=div_le_self par.beta_pos.le one
  have e:par.η/s≤par.η:=div_le_self par.eta_pos.le one
  ⟨par.β/s,par.η/s,div_pos par.beta_pos sp,div_pos par.eta_pos sp,
    (mul_le_mul_of_nonneg_left b (by norm_num)).trans par.fine_width,
    (add_le_add e (mul_le_mul_of_nonneg_left b (by positivity))).trans par.determinant_loss⟩

/-- The true intermediate widths can be read as coarse bands in the
analytic Gaussian theorem, which takes an independent amplitude.
The perturbation, actual lattice ratio, spectral/determinant margins,
and the collar are compared with the original installed values. -/
theorem native_refinement_band_geometry {stage levels:ℕ} (par:PhysicalFeedbackParameters n stage)
    (levelsPos:0<levels) (h:ℝ) (hp:0<h) (small:h≤1) (i:Fin (levels+1)) :
    let s:=CriticalEmbedding.Feedback.localPower par levels i.val
    let t:=h^s
    let P:=nativeRefinementParameters par s (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
    let d:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
    let d₀:=Real.sqrt (h^blockExponent stage)
    let step:=d*h^par.β
    0<t ∧ t≤h ∧ 0<d ∧ d≤d₀ ∧
    s≤1+2*par.β/blockExponent stage ∧
    t^P.β=h^par.β ∧ t^P.η=h^par.η ∧ t^P.detLoss=h^par.detLoss ∧
    d=Real.sqrt (t^blockExponent stage) ∧
    t^(blockExponent stage/2-P.β)=d/(h^par.β) ∧
    step/d=t^P.β ∧ 2*(d/(h^par.β))≤2*(d₀/(h^par.β)) := by
  intro s t P d d₀ step
  have one:1≤s:=CriticalEmbedding.Feedback.localPower_one par levelsPos i.val
  have sp:0<s:=zero_lt_one.trans_le one
  have stateRange:=CriticalEmbedding.Feedback.band_range par levelsPos hp small i.val (by omega)
  have bandClock:=CriticalEmbedding.Feedback.band_step par levelsPos hp small i.val
  have βeq : t^P.β=h^par.β := by
    change (h^s)^(par.β/s)=_
    rw [←Real.rpow_mul hp.le,mul_div_cancel₀ _ sp.ne']
  have ηeq : t^P.η=h^par.η := by
    change (h^s)^(par.η/s)=_
    rw [←Real.rpow_mul hp.le,mul_div_cancel₀ _ sp.ne']
  have nativeDet:s*P.detLoss=par.detLoss := by
    change s*(par.η/s+2*(n:ℝ)*(par.β/s))=par.η+2*(n:ℝ)*par.β
    rw [mul_add,mul_div_cancel₀ _ sp.ne']
    field_simp [sp.ne'] <;> ring
  have detEq : t^P.detLoss=h^par.detLoss := by
    change (h^s)^P.detLoss=_
    rw [←Real.rpow_mul hp.le,nativeDet]
  have tp:0<t:=bandClock.1
  have half:(t^(blockExponent stage/2-P.β))=d/(h^par.β) := by
    rw [Real.rpow_sub tp,βeq,show d=Real.sqrt (t^blockExponent stage) from bandClock.2.2.2.1]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul tp.le]
    congr 2 <;> ring
  have clock:step/d=t^P.β := by
    rw [βeq]
    dsimp only [step]
    field_simp [stateRange.1.ne'] <;> ring
  have top:s≤1+2*par.β/blockExponent stage := by
    have pos:(0:ℝ)<levels := by exact_mod_cast levelsPos
    have loc:(i.val:ℝ)≤levels := by exact_mod_cast (show i.val≤levels by omega)
    have mid:(par.β/(levels:ℝ))*(i.val:ℝ)≤par.β := calc
      _≤(par.β/(levels:ℝ))*(levels:ℝ) :=
        mul_le_mul_of_nonneg_left loc (div_nonneg par.beta_pos.le pos.le)
      _=_ := div_mul_cancel₀ _ pos.ne'
    have ex:=blockExponent_pos stage
    change 1+2*(par.β/(levels:ℝ))*(i.val:ℝ)/blockExponent stage≤_
    rw [mul_assoc]
    exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mid (by norm_num)) ex.le) _
  exact ⟨tp,bandClock.2.1,stateRange.1,stateRange.2.2.1,top,βeq,ηeq,detEq,bandClock.2.2.2.1,half,clock,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right stateRange.2.2.1 (Real.rpow_nonneg hp.le _)) (by norm_num)⟩

/-- No new room admission is needed for an intermediate scale: its
actual radius is bounded by that of the original coarse packet. -/
theorem ReachedGaussianPartition.admits_native_refinement_band
    {L:Type*} [Fintype L] {H:L→Type*} {site:MixedPhysicalSite Key L n M}
    {owner:M→L} {S:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {tensor:S≃ₗ[ℝ]SymmetricSquare X} {met:S≃L[ℝ]StrongDual ℝ S} {dim₀:ℕ}
    {law:∀ i,H i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i,H i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=dim₀) site (owner x) tensor met (law (owner x)) (body (owner x)) radius x)
    (partition:ReachedGaussianPartition R) {stage levels:ℕ} (par:PhysicalFeedbackParameters n stage)
    (levelsPos:0<levels) (h:ℝ) (hp:0<h) (small:h≤1) (level:Fin(levels+1))
    (order:ℕ) (i:↥partition.labels) (a:Fin (R i.val).packet.count)
    (coarse:partition.admitsBand R order par (blockExponent stage) h i a) :
    let s:=CriticalEmbedding.Feedback.localPower par levels level.val
    let t:=h^s
    let P:=nativeRefinementParameters par s (CriticalEmbedding.Feedback.localPower_one par levelsPos level.val)
    partition.admitsBand R order P (blockExponent stage) t i a := by
  intro s t P
  obtain ⟨_,_,_,width,_,_,_,_,clock,radiusEq,_,hull⟩:=
    native_refinement_band_geometry par levelsPos h hp small level
  have bound:t^(blockExponent stage/2-P.β)≤h^(blockExponent stage/2-par.β) := by

    have law := (physical_band_radius par (Or.inl rfl :
      blockExponent stage=blockExponent stage ∨ blockExponent stage=blockExponent stage+2*par.β)).2.2 h hp
    calc
      _=CriticalEmbedding.Feedback.bandWidth par levels h level.val/(h^par.β) := radiusEq
      _≤Real.sqrt (h^blockExponent stage)/(h^par.β) :=
        div_le_div_of_nonneg_right width (Real.rpow_nonneg hp.le _)
      _=_ := by rw [←law.1]; exact law.2
  have flat : Real.sqrt (t^blockExponent stage)≤Real.sqrt (h^blockExponent stage) := clock.symm.le.trans width
  exact ⟨flat.trans coarse.1,flat.trans coarse.2.1,bound.trans coarse.2.2.1,
     (mul_le_mul_of_nonneg_right bound (zero_le_one.trans (materialCutoffBound_one _ _))).trans coarse.2.2.2⟩

/-- Pay an arbitrarily prescribed finite positive power gap before the
amplitude is chosen. The price here may be the actual evaluated tariff
after selecting the two integer differentiation depths. -/
private theorem native_charged_power_price
    (C e q fee:ℝ) (nn:0≤C) (gap:q<e) (pos:0<fee) :
    ∃ u:{r:ℝ//0<r}, (u:ℝ)≤1 ∧ ∀ h:ℝ,0<h→h≤(u:ℝ)→C*h^e≤fee*h^q := by
  let a:=max 1 (C/fee)
  have ha:0<a := zero_lt_one.trans_le (le_max_left _ _)
  let w:ℝ:=(a⁻¹)^((e-q)⁻¹)
  have wp : 0<w := Real.rpow_pos_of_pos (inv_pos.mpr ha) _
  let u:{r:ℝ//0<r}:=⟨min 1 w,lt_min zero_lt_one wp⟩
  have mul : w^(e-q)=a⁻¹ := by
    dsimp only [w]
    rw [←Real.rpow_mul (inv_nonneg.mpr ha.le),inv_mul_cancel₀ (sub_pos.mpr gap).ne',Real.rpow_one]
  refine ⟨u,min_le_left _ _,?_⟩
  intro h hp used
  have withCost : a*h^(e-q)≤1 := calc
    _≤a*w^(e-q) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le (used.trans (min_le_right _ _)) (sub_nonneg.mpr gap.le)) ha.le
    _=1 := by rw [mul,mul_inv_cancel₀ ha.ne']
  have spend : C*h^(e-q)≤fee := calc
    _≤(fee*a)*h^(e-q) := mul_le_mul_of_nonneg_right
      (by
        have t:=mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (C/fee)) pos.le
        have same:fee*(C/fee)=C := by field_simp
        rwa [same] at t) (Real.rpow_nonneg hp.le _)
    _=fee*(a*h^(e-q)) := by ring
    _≤fee := mul_le_of_le_one_right pos.le withCost
  calc
    _=(C*h^(e-q))*h^q := by rw [mul_assoc,←Real.rpow_add hp]; congr 1 <;> ring
    _≤_ := mul_le_mul_of_nonneg_right spend (Real.rpow_nonneg hp.le _)

/-- Enlarge the actual physical Taylor order before fixing its price.
The horizontal derivative budget is independent of the selected sampler
and the terminal output grade. Choosing the angular order here is only
needed if the legacy squared-width angular observer is used. -/
theorem native_charged_refinement_depth {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (J:ℕ) :
    let gain:=blockExponent stage/640
    let budget:ℝ:=9/8+(J:ℝ)*(blockExponent stage/2+par.β)
    ∃ p degree:ℕ, budget<gain*((p+1:ℕ):ℝ) ∧ budget<par.β*((degree+1:ℕ):ℝ) ∧
      ∀ K A r fee:ℝ,0≤K→0≤A→0≤r→0<fee→
        ∃ cap:{h:ℝ//0<h}, (cap:ℝ)≤1 ∧ ∀ h:ℝ,0<h→h≤(cap:ℝ)→
        ∀ x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let d:=Real.sqrt (h^x)
        let w:=(33:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
        K*(d/w)^(p+1)≤fee*h^budget ∧ (r*h^par.β)^(degree+1)*A≤fee*h^budget := by
  intro gain budget
  have gp:0<gain := div_pos (blockExponent_pos stage) (by norm_num)
  obtain ⟨p,payP⟩ := exists_nat_gt (budget/gain)
  obtain ⟨degree,payD⟩ := exists_nat_gt (budget/par.β)
  have pitch : budget<gain*((p+1:ℕ):ℝ) := calc
    _<(p:ℝ)*gain := (div_lt_iff₀ gp).mp payP
    _≤_ := by push_cast; nlinarith only [gp]
  have angle : budget<par.β*((degree+1:ℕ):ℝ) := calc
    _<(degree:ℝ)*par.β := (div_lt_iff₀ par.beta_pos).mp payD
    _≤_ := by push_cast; nlinarith only [par.beta_pos]
  refine ⟨p,degree,pitch,angle,?_⟩
  intro K A r fee hK hA hr hf
  obtain ⟨s,os,spatial⟩ := native_charged_power_price (K*(128/33:ℝ)^(p+1)) _ budget fee
    (by positivity) pitch hf
  obtain ⟨a,oa,angular⟩ := native_charged_power_price (r^(degree+1)*A) _ budget fee
    (by positivity) angle hf
  let cap:{h:ℝ//0<h}:=⟨min (s:ℝ) a,lt_min s.property a.property⟩
  refine ⟨cap,(min_le_left _ _).trans os,?_⟩
  intro h hp small x band d w
  have hs:h≤(s:ℝ):=small.trans (min_le_left _ _)
  have ha:h≤(a:ℝ):=small.trans (min_le_right _ _)
  have low:blockExponent stage≤x := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have root:d=h^(x/2) := by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1 <;> ring
  have wpos : 0<w := by dsimp only [w]; positivity
  have rwd : d/w=(128/33:ℝ)*h^(x/2-(blockExponent stage/2-blockExponent stage/640)) := by
    rw [root,Real.rpow_sub hp]
    dsimp only [w]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
  have ratio:d/w≤(128/33:ℝ)*h^gain := by
    rw [rwd]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (hs.trans os) (by dsimp only [gain]; linarith only [low]))
      (by norm_num)
  refine ⟨?_,?_⟩
  · have divNN:0≤d/w := div_nonneg (Real.sqrt_nonneg _) wpos.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ divNN ratio _) hK).trans ?_
    rw [mul_pow,←Real.rpow_mul_natCast hp.le,←mul_assoc]
    exact spatial h hp hs
  · rw [mul_pow,←Real.rpow_mul_natCast hp.le]
    rw [mul_right_comm]
    exact angular h hp ha

/-- Keep the original moment degree and sampler. Prepay more spatial
Taylor depth for the original continuous and frozen-grid tariffs, so the
latter's squared-width proof can be read at the actual spatial width.
The lattice step, finite angular packets and selected angles do not
occur in the choice of the spatial depth. -/
theorem OriginalTerminalTemplates.Anchors.prepaid_spatial_refinement_depth
    [DecidableEq L] (geometry:MixedPriceGeometry atlas)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (N:ℕ) :
    let count:=∑o:L,Fintype.card (bank.Label o true)
    let loss:ℝ:=(N:ℝ)*(blockExponent stage/2+par.β)
    ∃ p:ℕ, ∀ rate value mass joint:ℝ,∀ positive:0<rate,
      ∀ (densityPrices:ℕ→ℝ) (tolerance:ℝ),0<tolerance →
      let cont:=physicalPositivePrimaryPairFee atlas geometry p N count par mass joint rate value
        positive densityPrices
      let grid:=physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
        mass joint rate value positive densityPrices
      ∃ cap:{v:ℝ//0<v}, (cap:ℝ)≤1 ∧ ∀ h:ℝ,0<h→h≤(cap:ℝ)→
        ∀ x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let d:=Real.sqrt (h^x)
        let w:=(33:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
        (cont+2*grid)*(d/w)^(p+1)≤tolerance*h^(9/8+loss) := by
  intro count loss
  obtain ⟨p,degree,_,_,pay⟩ := native_charged_refinement_depth par N
  refine ⟨p,?_⟩
  intro rate value mass joint positive densityPrices tolerance tp cont grid
  have cn:0≤cont:=zero_le_one.trans (le_max_left _ _)
  have gn:0≤grid:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨cap,one,bought⟩:=pay (cont+2*grid) 0 0 tolerance
    (add_nonneg cn (mul_nonneg (by norm_num) gn)) le_rfl le_rfl tp
  refine ⟨cap,one,?_⟩
  intro h hp small x band d w
  exact (bought h hp small x band).1

/-- Choose both spatial orders on the original amplitude budget. The
Taylor term uses the actual wide room over the original h; the frozen
grid uses the original step ratio. The angular cubature degree is not
changed by this purchase. -/
theorem native_refinement_spatial_history_entry {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (N:ℕ) :
    let maxScale:ℝ:=1+2*par.β/blockExponent stage
    let target:ℝ:=maxScale*(9/8+(N:ℝ)*(blockExponent stage/2+par.β))
    ∃ p gridOrder:ℕ,
      ∀ materialPrice latticePrice:Fin (levels+1)→ℝ,
        (∀ i,0≤materialPrice i) → (∀ i,0≤latticePrice i) → ∀ fee>0,
      ∃ enter:{x:ℝ//0<x}, (enter:ℝ)≤1 ∧
        ∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin(levels+1),
        let s:=CriticalEmbedding.Feedback.localPower par levels i.val
        let P:=nativeRefinementParameters par s (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
        let t:=h^s
        let d:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
        let w:=(33:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
        let step:=d*h^par.β
        materialPrice i*(d/w)^(p+1)+latticePrice i*(step/d)^gridOrder≤
          fee*t^(9/8+(N:ℝ)*(blockExponent stage/2+P.β)) := by
  intro maxScale target
  let gain:=blockExponent stage/640
  have gp:0<gain:=div_pos (blockExponent_pos _) (by norm_num)
  obtain ⟨p,qp⟩:=exists_nat_gt (target/gain)
  obtain ⟨gridOrder,qg⟩:=exists_nat_gt (target/par.β)
  have pgap:target<gain*((p+1:ℕ):ℝ) := calc
    _<(p:ℝ)*gain := (div_lt_iff₀ gp).mp qp
    _≤_ := by push_cast; nlinarith only [gp]
  have ggap:target<par.β*(gridOrder:ℝ) :=
    ((div_lt_iff₀ par.beta_pos).mp qg).trans_eq (mul_comm _ _)
  refine ⟨p,gridOrder,?_⟩
  intro materialPrice latticePrice mp lp fee fp
  let C:=∑i,materialPrice i
  let G:=∑i,latticePrice i
  have cN:0≤C:=Finset.sum_nonneg fun i _=>mp i
  have gN:0≤G:=Finset.sum_nonneg fun i _=>lp i
  obtain ⟨c,cOne,materialGate⟩ := native_charged_power_price (C*(128/33:ℝ)^(p+1))
    (gain*((p+1:ℕ):ℝ)) target (fee/2) (by positivity) pgap (half_pos fp)
  obtain ⟨g,gOne,gridGate⟩ := native_charged_power_price G (par.β*(gridOrder:ℝ)) target (fee/2)
    gN ggap (half_pos fp)
  let enter:{x:ℝ//0<x}:=⟨min (c:ℝ) g,lt_min c.property g.property⟩
  refine ⟨enter,(min_le_left _ _).trans cOne,?_⟩
  intro h hp allowed i s P t d w step
  have hc:h≤(c:ℝ):=allowed.trans (min_le_left _ _)
  have hg:h≤(g:ℝ):=allowed.trans (min_le_right _ _)
  have small:h≤1:=hc.trans cOne
  obtain ⟨tp,_,dp,dc,top,βeq,_,_,_,_,mesh,_⟩:=native_refinement_band_geometry par levelsPos h hp small i
  have wn:0<w := by dsimp only [w]; positivity
  have coarse:Real.sqrt (h^blockExponent stage)/w=(128/33:ℝ)*h^gain:=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    dsimp only [w,gain]
    rw [show blockExponent stage*(1/2:ℝ)=
      (blockExponent stage/2-blockExponent stage/640)+(blockExponent stage/640) by ring,Real.rpow_add hp]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
  have ratio:d/w≤(128/33:ℝ)*h^gain:=
    (div_le_div_of_nonneg_right dc wn.le).trans_eq coarse
  have matN : materialPrice i≤C := Finset.single_le_sum (fun a _=>mp a) (Finset.mem_univ i)
  have meshN : latticePrice i≤G := Finset.single_le_sum (fun a _=>lp a) (Finset.mem_univ i)
  have spendMat : materialPrice i*(d/w)^(p+1)≤(fee/2)*h^target := by
    have price := mul_le_mul matN (pow_le_pow_left₀ (div_nonneg dp.le wn.le) ratio _) (by positivity) cN
    refine price.trans ?_
    rw [mul_pow,←Real.rpow_mul_natCast hp.le,←mul_assoc]
    exact materialGate h hp hc
  have spendGrid : latticePrice i*(step/d)^gridOrder≤(fee/2)*h^target := by
    rw [show step/d=h^par.β from mesh.trans βeq,←Real.rpow_mul_natCast hp.le]
    exact (mul_le_mul_of_nonneg_right meshN (Real.rpow_nonneg hp.le _)).trans (gridGate h hp hg)
  have sp:0<s:=zero_lt_one.trans_le (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
  have betaBound:P.β≤par.β := div_le_self par.beta_pos.le (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
  have a:0≤(9/8:ℝ)+(N:ℝ)*(blockExponent stage/2+P.β) :=
    add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (div_nonneg (blockExponent_pos stage).le (by norm_num)) P.beta_pos.le))
  have b:0≤maxScale:=sp.le.trans top
  have final : h^target≤t^(9/8+(N:ℝ)*(blockExponent stage/2+P.β)) := by
    change h^target≤(h^s)^(9/8+(N:ℝ)*(blockExponent stage/2+P.β))
    rw [←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (mul_le_mul top
      (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left betaBound _) (Nat.cast_nonneg _)) _) a b)
  calc
    _≤(fee/2)*h^target+(fee/2)*h^target := add_le_add spendMat spendGrid
    _=fee*h^target := by ring
    _≤_ := mul_le_mul_of_nonneg_left final fp.le

/-- The target power needed by a physical observer of the output order,
uniform in the original fixed clock list. It does not use the input order. -/
def nativeRetunedOutputPower {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (N:ℕ) : ℝ :=
  (1+2*par.β/blockExponent stage)*(9/8+(N:ℝ)*(blockExponent stage/2+par.β))

private theorem native_retuned_taylor_degree_exists {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (out:ℕ) :
    ∃ p:ℕ,nativeRetunedOutputPower par out <
      CriticalEmbedding.Feedback.stepExponent par levels*((p+1:ℕ):ℝ) := by
  have positive:0<CriticalEmbedding.Feedback.stepExponent par levels :=
    (CriticalEmbedding.Feedback.step_range par levelsPos).1
  obtain ⟨p,h⟩:=exists_nat_gt
    (nativeRetunedOutputPower par out / CriticalEmbedding.Feedback.stepExponent par levels)
  refine ⟨p,((div_lt_iff₀ positive).mp h).trans_le ?_⟩
  calc
    (p:ℝ)*CriticalEmbedding.Feedback.stepExponent par levels =
      CriticalEmbedding.Feedback.stepExponent par levels*(p:ℝ) := mul_comm _ _
    _≤_:=mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ p) positive.le

/-- Start with the terminal order; iterate backwards using only the
order wanted at the output of each actual finite clock transition. -/
noncomputable def nativeRetunedHistoryOrder {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal index:ℕ) : ℕ :=
  Nat.rec terminal (fun _ out=>out+(native_retuned_taylor_degree_exists par levelsPos out).choose+5)
    (levels-index)

noncomputable def nativeRetunedHistoryTaylor {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ) (i:Fin levels) : ℕ :=
  (native_retuned_taylor_degree_exists par levelsPos
    (nativeRetunedHistoryOrder par levelsPos terminal (i.val+1))).choose

theorem native_retuned_history_order_at_transition {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ) (i:Fin levels) :
    nativeRetunedHistoryOrder par levelsPos terminal i.val =
      nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)+nativeRetunedHistoryTaylor par levelsPos terminal i+5 := by
  have visits:levels-i.val=Nat.succ (levels-(i.val+1)) := by have hi:=i.isLt; omega
  unfold nativeRetunedHistoryTaylor nativeRetunedHistoryOrder
  rw [visits] <;> rfl

theorem native_retuned_history_order_bound {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ) :
    nativeRetunedHistoryOrder par levelsPos terminal levels=terminal ∧
      ∀ i:Fin (levels+1),nativeRetunedHistoryOrder par levelsPos terminal i.val≤
        nativeRetunedHistoryOrder par levelsPos terminal 0 := by
  let ladder := fun fuel:ℕ=>Nat.rec terminal
    (fun _ out=>out+(native_retuned_taylor_degree_exists par levelsPos out).choose+5) fuel
  have mono:Monotone ladder:=by
    apply monotone_nat_of_le_succ
    intro k
    change ladder k≤ladder k+(native_retuned_taylor_degree_exists par levelsPos (ladder k)).choose+5
    omega
  refine ⟨by simp [nativeRetunedHistoryOrder],?_⟩
  intro i
  change ladder (levels-i.val)≤ladder levels
  exact mono (Nat.sub_le _ _)

/-- Each transition pays the Taylor tail using the real predecessor
width, and the lattice error using the unchanged pitch relative to the
new width. Both degrees are computed before sampling from the output
order. The original wide room is not rescaled. -/
theorem native_retuned_spatial_history_entry_with_ordered_fees {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ)
    (materialPrice latticePrice:Fin levels→ℕ→ℝ)
    (nonnegMaterial:∀ i G,0≤materialPrice i G) (nonnegLattice:∀ i G,0≤latticePrice i G)
    (ε:ℝ) (εpos:0<ε) :
    ∃ gridOrder:Fin levels→ℕ,∃ enter:{x:ℝ//0<x},(enter:ℝ)≤1 ∧
      ∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,
        let out:=nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)
        let p:=nativeRetunedHistoryTaylor par levelsPos terminal i
        let v:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
        let d:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val+1)
        let step:=d*h^par.β
        materialPrice i (gridOrder i)*(d/v)^(p+1)+latticePrice i (gridOrder i)*(step/d)^(gridOrder i)≤
          ε*h^(nativeRetunedOutputPower par out) := by
  classical
  let out:=fun i:Fin levels=>nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)
  let p:=nativeRetunedHistoryTaylor par levelsPos terminal
  let gap:=CriticalEmbedding.Feedback.stepExponent par levels
  have gapPos:0<gap:=(CriticalEmbedding.Feedback.step_range par levelsPos).1
  choose gridOrder gridPay using fun i:Fin levels=>exists_nat_gt (nativeRetunedOutputPower par (out i)/par.β)
  have priceMat (i:Fin levels) : nativeRetunedOutputPower par (out i)<gap*((p i+1:ℕ):ℝ) :=
    (native_retuned_taylor_degree_exists par levelsPos (out i)).choose_spec
  have priceGrid (i:Fin levels) : nativeRetunedOutputPower par (out i)<par.β*(gridOrder i:ℝ) :=
    ((div_lt_iff₀ par.beta_pos).mp (gridPay i)).trans_eq (mul_comm _ _)
  choose matCap matOne payMat using fun i:Fin levels=>
    native_charged_power_price (materialPrice i (gridOrder i)) (gap*((p i+1:ℕ):ℝ)) (nativeRetunedOutputPower par (out i))
      (ε/2) (nonnegMaterial i (gridOrder i)) (priceMat i) (half_pos εpos)
  choose gridCap gridOne payGrid using fun i:Fin levels=>
    native_charged_power_price (latticePrice i (gridOrder i)) (par.β*(gridOrder i:ℝ)) (nativeRetunedOutputPower par (out i))
      (ε/2) (nonnegLattice i (gridOrder i)) (priceGrid i) (half_pos εpos)
  let enter:{x:ℝ//0<x}:= ⟨min 1
    (CriticalEmbedding.Endpoint.commonHistoryRatio (fun i:Fin levels=>min (matCap i:ℝ) (gridCap i:ℝ))),
    lt_min one_pos (CriticalEmbedding.Endpoint.common_history_ratio _
      (fun i=>lt_min (matCap i).property (gridCap i).property)).1⟩
  have small:(enter:ℝ)≤1:=min_le_left _ _
  refine ⟨gridOrder,enter,small,?_⟩
  intro h hp fit i outAt pAt v d step
  have chosen := (CriticalEmbedding.Endpoint.common_history_ratio
    (fun a:Fin levels=>min (matCap a:ℝ) (gridCap a:ℝ))
    (fun a=>lt_min (matCap a).property (gridCap a).property)).2.2 i
  have both:h≤min (matCap i:ℝ) (gridCap i:ℝ) :=
    fit.trans ((min_le_right _ _).trans chosen)
  have width:(d/v)=h^gap := by
    have vp:0<v:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
    change CriticalEmbedding.Feedback.bandWidth par levels h (i.val+1)/v=h^gap
    rw [(CriticalEmbedding.Feedback.band_step par levelsPos hp (fit.trans small) i.val).2.2.2.2.2]
    change (v*h^gap)/v=h^gap
    field_simp [vp.ne']
  have pitch:step/d=h^par.β := by
    have dp:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
    dsimp only [step]
    field_simp [dp.ne']
  rw [width,pitch,←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le]
  exact (add_le_add (payMat i h hp (both.trans (min_le_left _ _)))
    (payGrid i h hp (both.trans (min_le_right _ _)))).trans_eq (by ring)

theorem native_retuned_spatial_history_entry {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ)
    (materialPrice latticePrice:Fin levels→ℝ)
    (nonnegMaterial:∀ i,0≤materialPrice i) (nonnegLattice:∀ i,0≤latticePrice i)
    (ε:ℝ) (εpos:0<ε) :
    ∃ gridOrder:Fin levels→ℕ,∃ enter:{x:ℝ//0<x},(enter:ℝ)≤1 ∧
      ∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,
        let out:=nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)
        let p:=nativeRetunedHistoryTaylor par levelsPos terminal i
        let v:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
        let d:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val+1)
        let step:=d*h^par.β
        materialPrice i*(d/v)^(p+1)+latticePrice i*(step/d)^(gridOrder i)≤
          ε*h^(nativeRetunedOutputPower par out) := by
  exact native_retuned_spatial_history_entry_with_ordered_fees par levelsPos terminal
    (fun i _=>materialPrice i) (fun i _=>latticePrice i)
    (fun i _=>nonnegMaterial i) (fun i _=>nonnegLattice i) ε εpos

/-- At the birth the original target is read at its paid wide-room
scale, not at the previous clock (there is no previous clock). Buy its
Taylor degree from the requested output order, then the independent
lattice degree, and only then spend the actual early tariffs. -/
theorem native_retuned_birth_spatial_entry {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) (N:ℕ)
    (materialPrice latticePrice:ℕ→ℕ→ℝ)
    (nonnegMaterial:∀ p G,0≤materialPrice p G) (nonnegLattice:∀ p G,0≤latticePrice p G)
    (ε:ℝ) (εpos:0<ε) :
    ∃ p G:ℕ,∃ enter:{x:ℝ//0<x},(enter:ℝ)≤1 ∧
      ∀h:ℝ,0<h→h≤(enter:ℝ)→
      let d:=Real.sqrt (h^blockExponent stage)
      let u:=33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step:=d*h^par.β
      materialPrice p G*(d/u)^(p+1)+latticePrice p G*(step/d)^G≤ε*h^(nativeRetunedOutputPower par N) := by
  let τ:=blockExponent stage/640
  let exponent:=nativeRetunedOutputPower par N
  have τp:0<τ:=div_pos (blockExponent_pos stage) (by norm_num)
  obtain ⟨p,ap⟩:=exists_nat_gt (exponent/τ)
  obtain ⟨G,aG⟩:=exists_nat_gt (exponent/par.β)
  have paidP:exponent<τ*((p+1:ℕ):ℝ):=
    ((div_lt_iff₀ τp).mp ap).trans_le (by
      rw [mul_comm (p:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ p) τp.le)
  have paidG:exponent<par.β*(G:ℝ):=by
    simpa only [mul_comm (G:ℝ) par.β] using (div_lt_iff₀ par.beta_pos).mp aG
  let pref:ℝ:=128/33
  have prefNN:0≤pref:=by dsimp only [pref]; norm_num
  obtain ⟨A,Aone,mat⟩:=native_charged_power_price
    (materialPrice p G*pref^(p+1)) (τ*((p+1:ℕ):ℝ)) exponent (ε/2)
    (mul_nonneg (nonnegMaterial _ _) (pow_nonneg prefNN _)) paidP (half_pos εpos)
  obtain ⟨B,Bone,grid⟩:=native_charged_power_price
    (latticePrice p G) (par.β*(G:ℝ)) exponent (ε/2)
    (nonnegLattice _ _) paidG (half_pos εpos)
  let enter:{x:ℝ//0<x}:=⟨min (A:ℝ) (B:ℝ),lt_min A.property B.property⟩
  refine ⟨p,G,enter,(min_le_left _ _).trans Aone,?_⟩
  intro h hp fits d u step
  have hs:d=h^(blockExponent stage/2):=by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1 <;> ring
  have width:d/u=pref*h^τ:=by
    dsimp only [u,τ,pref]
    rw [hs,Real.rpow_sub hp]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/640)).ne',
      (Real.rpow_pos_of_pos hp (blockExponent stage/2)).ne'] <;> ring
  have dp:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have mesh:step/d=h^par.β:=by dsimp only [step]; field_simp [dp.ne']
  rw [width,mesh,mul_pow,←mul_assoc,←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le]
  exact (add_le_add (mat h hp (fits.trans (min_le_left _ _))) (grid h hp (fits.trans (min_le_right _ _)))).trans_eq
    (by dsimp only [exponent]; ring)

/-- The two analytic quadrature targets transported from the genuine
pre-h physical clock. No installed row radius is changed by this read. -/
theorem native_retuned_analytic_allowance {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels)
    (h:ℝ) (hp:0<h) (small:h≤1) (i:Fin (levels+1)) (N:ℕ) :
    let s:=CriticalEmbedding.Feedback.localPower par levels i.val
    let t:=h^s
    let P:=nativeRefinementParameters par s
      (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
    h^(nativeRetunedOutputPower par N)≤t^(9/8+(N:ℝ)*(blockExponent stage/2+P.β)) ∧
      t^(9/8:ℝ)≤h^(9/8:ℝ) := by
  intro s t P
  have band:=native_refinement_band_geometry par levelsPos h hp small i
  have so:1≤s:=CriticalEmbedding.Feedback.localPower_one par levelsPos i.val
  have sp:0<s:=zero_lt_one.trans_le so
  have stepPrice:P.β≤par.β:=by
    change par.β/s≤par.β
    exact (div_le_iff₀ sp).mpr (le_mul_of_one_le_right par.beta_pos.le so)
  have compare:9/8+(N:ℝ)*(blockExponent stage/2+P.β)≤
      9/8+(N:ℝ)*(blockExponent stage/2+par.β):=by
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left stepPrice _) (Nat.cast_nonneg _)) _
  have originalNN:0≤9/8+(N:ℝ)*(blockExponent stage/2+par.β):=by
    have e:=blockExponent_pos stage
    have bp:=par.beta_pos
    positivity
  constructor
  · change h^(nativeRetunedOutputPower par N)≤(h^s)^(9/8+(N:ℝ)*(blockExponent stage/2+P.β))
    rw [←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact (mul_le_mul_of_nonneg_left compare sp.le).trans
      (mul_le_mul_of_nonneg_right band.2.2.2.2.1 originalNN)
  · exact Real.rpow_le_rpow band.1.le band.2.1 (by norm_num)


/-- Compare the physical Gaussian bandwidth exponent with the analytic
coarse call, at precisely the original positive width and cutoff. -/
theorem native_retuned_analytic_band_read {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels)
    (h:ℝ) (hp:0<h) (i:Fin (levels+1)) :
    let s:=CriticalEmbedding.Feedback.localPower par levels i.val
    let t:=h^s
    let P:=nativeRefinementParameters par s
      (CriticalEmbedding.Feedback.localPower_one par levelsPos i.val)
    let x:=s*blockExponent stage
    blockExponent stage≤x ∧ t^blockExponent stage=h^x ∧
      t^(blockExponent stage/2-P.β)=h^(x/2-par.β) ∧ 2*P.β/blockExponent stage=2*par.β/x := by
  intro s t P x
  have so:1≤s:=CriticalEmbedding.Feedback.localPower_one par levelsPos i.val
  have sp:0<s:=zero_lt_one.trans_le so
  have ep:=blockExponent_pos stage
  refine ⟨le_mul_of_one_le_left ep.le so, ?_, ?_, ?_⟩
  · change (h^s)^blockExponent stage=h^(s*blockExponent stage)
    rw [←Real.rpow_mul hp.le]
  · change (h^s)^(blockExponent stage/2-par.β/s)=h^(x/2-par.β)
    rw [←Real.rpow_mul hp.le]
    congr 1
    dsimp only [x]
    field_simp [sp.ne'] <;> ring
  · change 2*(par.β/s)/blockExponent stage=2*par.β/(s*blockExponent stage)
    field_simp [sp.ne',ep.ne'] <;> ring

/-- For the same physical slot, spend just the purchased extra amplitude
power; the actual order and the original derivative remain unchanged. -/
private theorem native_charged_component_to_spatial_width
    {f:X→ℝ} {z:X} {k J stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {h x C:ℝ} (hp:0<h) (small:h≤1) (hk:k≤J)
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (cn:0≤C)
    (p:QuarticComponentJet f z k (h^x) (C*h^(9/8+(J:ℝ)*(blockExponent stage/2+par.β)))) :
    QuarticComponentJet f z k (Real.sqrt (h^x)) (C*h^(9/8:ℝ)) := by
  let d:=Real.sqrt (h^x)
  have dp:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have sq:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have root:d=h^(x/2) := by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1 <;> ring
  have lo:0≤x/2 := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have hi:x/2≤blockExponent stage/2+par.β := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have power : h^((J:ℝ)*(blockExponent stage/2+par.β))≤d^k := by
    rw [root,←Real.rpow_mul_natCast hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    have km:(k:ℝ)≤(J:ℝ) := by exact_mod_cast hk
    calc
      _≤(x/2)*(J:ℝ) := mul_le_mul_of_nonneg_left km lo
      _≤_ := by rw [mul_comm (x/2) (J:ℝ)]; exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  refine ⟨p.window,p.isOpen,p.mem,p.reg,?_⟩
  have seen:=p.bound
  have widthPow : (h^x)^k=d^k*d^k := by rw [←sq,pow_two,mul_pow]
  rw [widthPow,Real.rpow_add hp] at seen
  change d^k*‖iteratedFDerivWithin ℝ k f p.window z‖≤_
  apply (mul_le_mul_iff_right₀ (pow_pos dp k)).mp
  calc
    (d^k*‖iteratedFDerivWithin ℝ k f p.window z‖)*d^k
        =d^k*d^k*‖iteratedFDerivWithin ℝ k f p.window z‖ := by ring
    _≤C*(h^(9/8:ℝ)*h^((J:ℝ)*(blockExponent stage/2+par.β))) := seen
    _≤_ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left power
          (mul_nonneg cn (Real.rpow_nonneg hp.le _))

/-- Recover the norm of the same tensor derivative from its two test slots.
No basis-dependent price or change of observing width enters this step. -/
private theorem native_bilinear_jet_of_components
    (F:X→ChartForm X) (O Z:Set X) (op:IsOpen O) (inside:Z⊆O)
    (N:ℕ) (d:{v:ℝ//0<v}) (C:ℝ) (nn:0≤C)
    (regular:ContDiffOn ℝ ∞ F O)
    (component:∀ z∈Z,∀ k≤N,∀ u v:X,
      Nonempty (QuarticComponentJet (fun y↦F y u v) z k d (C*(‖u‖*‖v‖)))) :
    ForcingJet N d O Z F C := by
  refine ⟨regular,regular.of_le (by simp),nn,?_⟩
  intro k hk z hz
  let w:ℝ := (d:ℝ)^k
  have wp : 0<w := pow_pos d.property _
  have now : ContDiffAt ℝ k F z := (regular.contDiffAt (op.mem_nhds (inside hz))).of_le (by simp)
  have all : ‖iteratedFDeriv ℝ k F z‖≤C/w := by
    apply ContinuousMultilinearMap.opNorm_le_bound (div_nonneg nn wp.le)
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let eval : ChartForm X→L[ℝ]ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (X→L[ℝ]ℝ) u)
    have read : iteratedFDeriv ℝ k F z i u v=iteratedFDeriv ℝ k (fun x↦F x u v) z i := by
      change eval.compContinuousMultilinearMap (iteratedFDeriv ℝ k F z) i =
        iteratedFDeriv ℝ k (eval∘F) z i
      rw [eval.iteratedFDeriv_comp_left now le_rfl]
    obtain ⟨p⟩ := component z hz k hk u v
    have scalar := p.restrict_bound op (inside hz)
    rw [iteratedFDerivWithin_of_isOpen k op (inside hz)] at scalar
    have each : ‖iteratedFDeriv ℝ k (fun x↦F x u v) z‖≤(C/w)*(‖u‖*‖v‖) := by
      calc
        _≤(C*(‖u‖*‖v‖))/w :=
          (le_div_iff₀ wp).2 ((mul_comm _ _).le.trans scalar)
        _=_ := by ring
    rw [read]
    exact ((iteratedFDeriv ℝ k (fun x↦F x u v) z).le_opNorm i).trans
      ((mul_le_mul_of_nonneg_right each (by positivity)).trans_eq (by ring))
  exact (mul_comm _ _).le.trans ((le_div_iff₀ wp).1 all)

/-- The response entering mean refinement uses the actual charged
representatives and the single already placed triangular mean. -/
def chargedReturnedBand {I:Type*} [Fintype I]
    (W:I→QuarticWeight n M) (slot:∀ a,Fin (W a).count)
    (imag:∀ a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((W a).imagField (slot a)))
    (mean:QuarticMeanField n M) : PhysicalBand n M :=
  let r:=(Fintype.equivFin I).symm
  ⟨Fintype.card I,⟨fun a↦(W (r a)).realField (slot (r a)),
      fun a↦(W (r a)).imagField (slot (r a)),
      fun a↦(W (r a)).realSmooth (slot (r a)),fun a↦imag (r a)⟩,
      fun a↦(W (r a)).wavelength (slot (r a)),1,fun _↦mean⟩

/-- The returned band's intrinsic defect has exactly the measured chart
reading, not the old Gaussian diagonal. Its normal term is the actual
placed field in the same normalization as the signed component price. -/
private theorem charged_returned_band_defect_read {I idx:Type*} [Fintype I] [Fintype idx] [DecidableEq idx]
    (site:MixedPhysicalSite Key idx n M) (T:SymmetricTensorSection (I:=IM) (M:=M))
    (W:I→QuarticWeight n M) (slot:∀ a,Fin (W a).count)
    (imag:∀ a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((W a).imagField (slot a)))
    (mean:QuarticMeanField n M) (e:OpenPartialHomeomorph M X) (he:e∈maximalAtlas IM ∞ M) :
    let P:=chargedReturnedBand W slot imag mean
    let f:=fun y↦chartTensorField e T.val y-
      chartTensorField e (linearStrain (I:=IM) site.σ site.reference mean.field) y-
      ∑ a:I,bandGram (W a) (slot a) e y
    EqOn (chartTensorField e (P.defect site T).val) f e.target ∧
    (ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target →
      ContDiffOn ℝ ∞ (chartTensorField e (P.defect site T).val) e.target) := by
  intro P f
  have mf : P.normal.field=mean.field := by
    funext x
    simp [P,chargedReturnedBand,PhysicalBand.normal,finiteNormalMean]
  have gram (y:X) : chartTensorField e P.gramSection.val y=∑ a:I,bandGram (W a) (slot a) e y := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change quarticPacketComponent e u v P.gramSection.val y=(∑ a:I,bandGram (W a) (slot a) e y) u v
    rw [P.read_gram e y u v]
    change (∑ j:Fin (Fintype.card I),bandGram (W ((Fintype.equivFin I).symm j))
      (slot ((Fintype.equivFin I).symm j)) e y u v) = _
    simp only [ContinuousLinearMap.sum_apply]
    exact (Fintype.equivFin I).symm.sum_comp _
  have equal : EqOn (chartTensorField e (P.defect site T).val) f e.target := by
    intro y hy
    have strain :
        chartTensorField e (P.normalSection site).val y =
          chartTensorField e (linearStrain (I:=IM) site.σ site.reference mean.field) y := by
      change chartTensorField e (linearStrain (I:=IM) site.slope site.G P.normal.field) y=_
      rw [mf]
      exact mixed_divided_strain_observer site mean e he hy
    change chartTensorField e ((T.val-P.gramSection.val)-(P.normalSection site).val) y=f y
    rw [chartTensorField_sub,chartTensorField_sub,Pi.sub_apply,Pi.sub_apply,gram,strain]
    dsimp only [f]
    abel
  refine ⟨equal,fun reg↦?_⟩
  have strain := chart_strain_contDiffOn site.reference site.smooth site.σ mean e he
  have gramReg (a:I) : ContDiffOn ℝ ∞ (fun y↦bandGram (W a) (slot a) e y) e.target :=
    (oneSlot (W a) (slot a) (imag a)).chartMean_smooth e he ()
  exact ((reg.sub strain).sub (ContDiffOn.sum fun a _↦gramReg a)).congr equal

/-- The signed tape's old field and the analytic charged cubature use
one and the same Gaussian family, not just the same centre or mass. -/
theorem ReachedGaussianPartition.charged_band_primary_analytic_clone
    {Hh:L→Type*} {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner:M→L}
    {law:∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par P:PhysicalFeedbackParameters n stage)
    {x y:ℝ} (coarse:blockExponent stage≤x)
    (band:y=blockExponent stage ∨ y=blockExponent stage+2*P.β) (scale:2*P.β/y=2*par.β/x)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (d jac:ℝ) (c:X) :
    E₀.chargedBandPrimaryFrom R first order p C P (x:=y) band i a d jac c =
      E₀.chargedBandPrimaryAtExponent R first order p C par coarse i a d jac c := by
  let G:=E₀.gaussian R order i
  have same (a b:ℝ) (equal:a=b) (ap:0<a) (am:a<1) (bp:0<b) (bm:b<1) :
      powerGaussianFamily G a ap am=powerGaussianFamily G b bp bm:=by
    subst b
    rfl
  have cy:blockExponent stage≤y:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [P.beta_pos]
  unfold ReachedGaussianPartition.chargedBandPrimaryFrom ReachedGaussianPartition.chargedBandPrimaryAtExponent
  rw [same (2*P.β/y) (2*par.β/x) scale (physical_band_radius_above_coarse P cy).1
    (physical_band_radius_above_coarse P cy).2.1 (physical_band_radius_above_coarse par coarse).1
    (physical_band_radius_above_coarse par coarse).2.1]

/-- The analytic read uses exactly the original physical admission, so
one does not reopen the angular event or weaken the tube aperture. -/
theorem ReachedGaussianPartition.charged_admits_at_analytic_clock
    {Hh:L→Type*} {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner:M→L}
    {law:∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (law (owner x)) (body (owner x)) radius x) (E₀:ReachedGaussianPartition R)
    (order:ℕ) {stage:ℕ} (par P:PhysicalFeedbackParameters n stage) {h t x:ℝ}
    (window:t^blockExponent stage=h^x)
    (cut:t^(blockExponent stage/2-P.β)=h^(x/2-par.β))
    (held:∀i a,E₀.admitsBand R order par x h i a) :
    ∀i a,E₀.admitsBand R order P (blockExponent stage) t i a := by
  intro i a
  simpa only [ReachedGaussianPartition.admitsBand,window,cut] using held i a

/-- A single adjacent transition consumes the original radial cubature,
the exact signed Gram change for its returned representatives, and the
retuned triangular normal field. The receiver is priced at the executed
width, so it can be the literal target of the next transition. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.retuned_signed_defect_on_original_atoms [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:installedBank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {own:M→L} {stage:ℕ}
    (par physicalPar:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    (radiusEq:r*site.amplitude^physicalPar.β=r*h^par.β)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*site.amplitude^physicalPar.β) xm}
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    (order p N J slots gridOrder:ℕ) (observes:N≤observer stage) (shape:N+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (installedBank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*site.amplitude^physicalPar.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w v:{s:ℝ//0<s}) (withinRoom:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x xPhys:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (coarse:blockExponent stage≤xPhys) (sameν:2*par.β/x=2*physicalPar.β/xPhys)
    (clock:h^x=site.amplitude^xPhys)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargetsFrom R first order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(v:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*site.amplitude^physicalPar.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:L,Fintype.card (installedBank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J v Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:L,Fintype.card (installedBank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p N count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p N gridOrder count par
        mass joint rate value positive (fun k=>(fees k).2)
      let material:=(Real.sqrt (h^x)/(v:ℝ))^(p+1)
      let lattice:=((step:ℝ)/Real.sqrt (h^x))^gridOrder
      material*cont+(material+lattice)*grid≤
         εobs*h^(9/8+(N:ℝ)*(blockExponent stage/2+par.β))) :
    let d:{v:ℝ//0<v}:=⟨Real.sqrt (site.amplitude^xPhys),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimaryFrom R first order p scalar par band i (d:ℝ) step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let ix:=fun i:↥E₀.labels=>Fintype.equivFin (E₀.chargedGridIndex R i step)
    let Station:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let nativeAtoms:=fun a:Station=>atoms a.1 (ix a.1 a.2)
    let Address:=Σ a:Station,Fin (nativeAtoms a).count
    let original:=fun a:Address=>(nativeAtoms a.1).weightField
      (E₀.chargedBandPrimaryAtExponent R first order p scalar physicalPar coarse a.1.1 a.1.2.1
        d (((step:ℝ)/(d:ℝ))^n) (physicalLatticeSite (step:ℝ) a.1.2.2.val))
      (fun _=>(d:ℝ)^2)
    ∀ (replacement:Address→QuarticWeight n M) (slot:∀a,Fin (replacement a).count)
      (imag:∀a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement a).imagField (slot a)))
      (b:OffsetPos) (width:(d:ℝ)≤b) (changeFee total:ℝ) (totalPos:0<total),
    (∀o:L,let ob:=site.chart o
      ForcingJet N b ob.target (site.obs o)
        (fun z=>∑a:Address,chartTensorField ob
          (gramChange (W:=original a) (U:=replacement a) a.2 (slot a)) z) changeFee) →
    3*εobs*h^(9/8:ℝ)+changeFee≤total →
    let mean:=E₀.triangleMeanFrom R first order p scalar (d:ℝ)
    let P:=chargedReturnedBand replacement slot imag mean
    (finiteNormalMean Finset.univ (E₀.retunedMeanFields R first order p scalar (d:ℝ))).field=P.normal.field ∧
      PhysicalBand.Priced site (P.defect site first.tensorField) N d total ∧
      ∃ next:ReachedGaussianTarget R E₀,
        next.tensorField=PhysicalBand.renormalize (P.defect site first.tensorField) total ∧
        PhysicalBand.Priced site next.tensorField N d 1 := by
  classical
  intro d prim atoms ix Station nativeAtoms Address original replacement slot imag b width changeFee total totalPos exactGram spent mean P
  have source:=inventory.primary_retuned_return_on_registered_atoms_from_spatial_parts
    (bank:=installedBank) par hp radiusEq E₀ first order p N J slots gridOrder observes shape scalar rate value mass positive
    εobs fees counted trace values w v withinRoom bumps siteSmall one sources x band admitted floor
    within step mesh arity layout packets reserve joint gaussian massOne hOne charts cover spatial
  have earth:=source
  simp only [clock] at earth
  have paid : PhysicalBand.Priced site (P.defect site first.tensorField) N d total := by
    intro o
    let ob:=site.chart o
    have maxOb:=original_mixed_chart_maximal (site:=site) o
    have here:=observed_inside_physical_source site chart charts cover o
    have inside:site.obs o⊆ob.target :=fun _ hz=>(interior_subset (here hz)).1
    let sampled:=fun z:X=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
    let correction:=fun z:X=>∑a:Address,chartTensorField ob
      (gramChange (W:=original a) (U:=replacement a) a.2 (slot a)) z
    have originalSum (z:X) :sampled z=∑a:Address,bandGram (original a) a.2 ob z := by
      dsimp only [sampled,Address]
      rw [Fintype.sum_sigma]
      change (∑i:↥E₀.labels,_)=(∑a:Σ i:↥E₀.labels,E₀.chargedGridIndex R i step,_)
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑a:E₀.chargedGridIndex R i step,(atoms i (ix i a)).diagonal (prim i (ix i a)) ob z :=
          ((ix i).sum_comp (fun l=>(atoms i l).diagonal (prim i l) ob z)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          have samePrim:prim i (ix i a)=E₀.chargedBandPrimaryAtExponent R first order p scalar physicalPar coarse
              i a.1 d (((step:ℝ)/(d:ℝ))^n) (physicalLatticeSite (step:ℝ) a.2.val):=by
            dsimp only [prim,ReachedGaussianPartition.chargedGridPrimaryFrom,ix]
            simp only [Equiv.symm_apply_apply]
            exact E₀.charged_band_primary_analytic_clone R first order p scalar physicalPar par coarse band sameν
              i a.1 d (((step:ℝ)/(d:ℝ))^n) (physicalLatticeSite (step:ℝ) a.2.val)
          rw [samePrim]
          unfold OriginalAngularAtoms.diagonal
          apply Finset.sum_congr rfl
          intro l _
          rfl
    have changedSum (z:X) :sampled z+correction z=∑a:Address,bandGram (replacement a) (slot a) ob z := by
      have diff:correction z=∑a:Address,(bandGram (replacement a) (slot a) ob z-
          bandGram (original a) a.2 ob z):=by
        simp only [correction,gram_change_formula,Pi.sub_apply]
      rw [originalSum,diff,Finset.sum_sub_distrib]
      abel
    have changeAtD:ForcingJet N d ob.target (site.obs o) correction changeFee:=by
      simpa only [max_eq_left ((div_le_one b.property).mpr width),one_pow,one_mul] using
        ((exactGram o).change_width (v:=d) (le_refl N) Subset.rfl Subset.rfl)
    have combine:=((((earth o).2.add ob.open_target inside (earth o).1).sub ob.open_target inside changeAtD).increase
      (show εobs*h^(9/8:ℝ)+2*εobs*h^(9/8:ℝ)+changeFee≤total by
        calc
          _=3*εobs*h^(9/8:ℝ)+changeFee:=by ring
          _≤total:=spent))
    have read:=(charged_returned_band_defect_read site first.tensorField replacement slot imag mean ob maxOb).1
    apply combine.congr ob.open_target inside
    intro z hz
    rw [read hz]
    simp only [Pi.sub_apply,Pi.add_apply]
    change _ - (∑a:Address,bandGram (replacement a) (slot a) ob z) = _ - _ + (_-sampled z) - correction z
    rw [←changedSum z]
    abel
  let next:=PhysicalBand.renormalize (P.defect site first.tensorField) total
  have firstPrice:PhysicalBand.Priced site next N d 1 :=
    PhysicalBand.reduce_price site (P.defect site first.tensorField) N d total totalPos paid
  have sameNormal:(finiteNormalMean Finset.univ (E₀.retunedMeanFields R first order p scalar (d:ℝ))).field
      =P.normal.field:=by
    rw [E₀.retunedMeanFields_read R first order p scalar (d:ℝ)]
    funext z
    simp [P,mean,chargedReturnedBand,PhysicalBand.normal,finiteNormalMean]
  exact ⟨sameNormal,paid,E₀.readTargetOfForcingJet R next firstPrice,rfl,firstPrice⟩

/-- Real adjacent receiver: the weighted owner Gram is produced from
the same placed native columns and original cubature, then immediately
consumed by the physical-width signed residual/next-target read. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.retuned_signed_defect_of_placed_visits [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:installedBank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {own:M→L} {stage:ℕ}
    (par physicalPar:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    (radiusEq:r*site.amplitude^physicalPar.β=r*h^par.β)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*site.amplitude^physicalPar.β) xm}
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    (order p N J slots gridOrder:ℕ) (observes:N≤observer stage) (shape:N+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (installedBank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*site.amplitude^physicalPar.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w v:{s:ℝ//0<s}) (withinRoom:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x xPhys:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (coarse:blockExponent stage≤xPhys) (sameν:2*par.β/x=2*physicalPar.β/xPhys)
    (clock:h^x=site.amplitude^xPhys)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargetsFrom R first order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(v:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*site.amplitude^physicalPar.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:L,Fintype.card (installedBank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J v Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:L,Fintype.card (installedBank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p N count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p N gridOrder count par
        mass joint rate value positive (fun k=>(fees k).2)
      let material:=(Real.sqrt (h^x)/(v:ℝ))^(p+1)
      let lattice:=((step:ℝ)/Real.sqrt (h^x))^gridOrder
      material*cont+(material+lattice)*grid≤
         εobs*h^(9/8+(N:ℝ)*(blockExponent stage/2+par.β)))
    (angle:physicalPar.η<blockExponent stage/400000)
    (whole:∀y:M,E₀.width y≤16*(w:ℝ))
    (collar:∀i:↥E₀.labels,
      Metric.ball (R i.val).center (8*(w:ℝ))⊆
        CenteredGaussianMenu.sourceInterior site (own i.val) ∩ (R i.val).packet.window)
    (sheets:ℕ) (sheetCount:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap:ℝ≥0)
    (massBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,((R i.val).packet.density a:ℝ)≤sheetCap)
    (physicalAdmitted:∀i:↥E₀.labels,∀a,E₀.admitsBand R order physicalPar xPhys site.amplitude i a)
    (ℓ:ℕ) (fee solution:Fin (ℓ+1)→ℝ) (feeNN:∀q,0≤fee q) (solNN:∀q,0≤solution q)
    (initial P₀ nominal firstCost projectionCost freq:ℝ)
    (init:0≤initial) (p0:0≤P₀) (nomNN:0≤nominal) (f0:0≤firstCost) (pr0:0≤projectionCost)
    {BIdx F₀:Type*} [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:Key→M→ℝ) (wave:Key→ℝ) (gradeOut ν₀:ℕ) (rates:Fin 3→MixedInverseRates)
    (normalBook:NativeGridSeedCosts) (loss:(normalBook.mean 0).loss=0)
    (rowFee frameFee inverseFee:ℝ) (inverseNN:0≤inverseFee)
    (normalFee:Fin(p+1)→ℝ) (normalNN:∀j,0≤normalFee j) :
    let d:{v:ℝ//0<v}:=⟨Real.sqrt (site.amplitude^xPhys),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimaryFrom R first order p scalar par band i (d:ℝ) step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let ix:=fun i:↥E₀.labels=>Fintype.equivFin (E₀.chargedGridIndex R i step)
    let Station:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let nativeAtoms:=fun a:Station=>atoms a.1 (ix a.1 a.2)
    let Address:=Σ a:Station,Fin (nativeAtoms a).count
    let original:=fun a:Address=>(nativeAtoms a.1).weightField
      (E₀.chargedBandPrimaryAtExponent R first order p scalar physicalPar coarse a.1.1 a.1.2.1
        d (((step:ℝ)/(d:ℝ))^n) (physicalLatticeSite (step:ℝ) a.1.2.2.val))
      (fun _=>(d:ℝ)^2)
    let h₀:=site.amplitude
    let b:=registeredPrimaryWidth d
    let center:=fun a:Station=>physicalLatticeSite (step:ℝ) a.2.2.val
    let owner:=fun a:Station=>own a.1.val
    let keep:=fun a:Station=>center a∈Metric.closedBall (R a.1.val).center (6*(w:ℝ))
    let O:=fun a:Station=>Metric.ball (R a.1.val).center (8*(w:ℝ))
    let halo:=2*((d:ℝ)/(h₀^physicalPar.β))
    let support:=fun a:Station=>if keep a then (site.chart (owner a)).symm '' Metric.closedBall (center a) halo else ∅
    let jac:=((step:ℝ)/(d:ℝ))^n
    let k:=8*(N+1)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale:=(2:ℝ)^(k+1)*(max 1 A)
    let returnFee:=revisitBase physicalPar fee solution initial (scale*P₀)
    let H:=visitOrderMass N
      (matchedVelocityPrice k (max (scale*nominal) returnFee) (2*returnFee+(firstCost+projectionCost)) freq)
    let budget:=((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
      ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)
    let changeFee:=(budget*(forcingTransitionPrice (site.transition N) N*H))*h₀^(3*blockExponent stage/8192)
    let mag:=fun a:Address=>Real.sqrt ((nativeAtoms a.1).weight a.2)*
      Real.sqrt (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0
        (E₀.actualStrengthFrom R first order p scalar a.1.1 a.1.2.1 d (center a.1)))
    (b:ℝ)≤1 → (b:ℝ)/(h₀^physicalPar.β)≤(w:ℝ)/8 →
    ∀ (F D:Address→ℕ→M→Y) (plainF plainD:Address→M→Y),
    (∀a:Address,keep a.1 →
      let G:=E₀.gaussian R order a.1.1
      let Q:=powerGaussianFamily G (2*physicalPar.β/xPhys)
        (physical_band_radius_above_coarse physicalPar coarse).1 (physical_band_radius_above_coarse physicalPar coarse).2.1
      let θ:=(nativeAtoms a.1).point a.2
      let c:=center a.1
      let old:=(Q.plan a.1.2.1).family d c
      let ξ:=((Q.menu a.1.2.1).mark θ ((d:ℝ),c)).frequency
      let e:=site.chart (owner a.1)
      let α:=materialChartPart e (E₀.amplitude R a.1.1)
      ‖ξ‖≤freq ∧
        (∀q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F a q.val) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (D a q.val) ∧
          tsupport (F a q.val)⊆support a.1 ∧ tsupport (D a q.val)⊆support a.1) ∧
        SlowPair k b c ξ (O a.1) (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal ∧
        (∀q:Fin (ℓ+1),SlowPair k b c ξ (O a.1) (F a q.val∘(e.symm:X→M)) (D a q.val∘(e.symm:X→M))
          (P₀*revisitBill physicalPar fee solution h₀ initial q)) ∧
        (∀ y∈O a.1,
          ‖plainF a (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h₀^(blockExponent stage/1024) ∧
          ‖plainD a (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h₀^(blockExponent stage/1024)) ∧
        (∀ y∈O a.1,
          ‖F a 0 (e.symm y)-α y • plainF a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h₀^(blockExponent stage/1024) ∧
          ‖D a 0 (e.symm y)-α y • plainD a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h₀^(blockExponent stage/1024))) →
    let Jm:=quarticFeedbackBase gradeOut (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v₀:OffsetPos:=⟨Real.sqrt (site.amplitude^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let count:=∑o:L,Fintype.card (installedBank.Label o true)
    let ampMean:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jm+2)
    let primaryFee:=fun j:Fin(p+1)=>(1+mass*|(fees j.val).2|)*nativeMaterialCoefficientPrice n count
      (Jm+1) 0 ampMean mass joint rate value positive
    let lift:=(max 1 ((v₀:ℝ)/(v:ℝ)))^(Jm+1)
    Jm+1+p≤J →
    (∀i:↥E₀.labels,WeightedJetBound (Jm+1) v₀ (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jm+1) v₀ (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν₀ inverseFee ((E₀.equation R i).row z)) →
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order scalar k).chartRead i z) (fees k).1) →
    (∀ (j:Fin(p+1)) (i:↥E₀.labels),
      originalMeanGeometryFee (h:=qFrame) (E₀.equation R i).stress Jm rowFee frameFee inverseFee*
        (((2:ℝ)^(Jm+1)*(2^(Jm+1)*ampMean*ampMean)*(fees j.val).1+
          ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)*lift)≤normalFee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jm:ℝ)*
      (∑j:Fin(p+1),normalFee j)≤((normalBook.mean 0).coefficient:ℝ)*site.δ^(-1:ℝ) →
    ∀(total:ℝ),0<total → 3*εobs*h^(9/8:ℝ)+changeFee≤total →
    ∃ (replacement:Address→QuarticWeight n M) (slot:∀a,Fin (replacement a).count)
      (imag:∀a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement a).imagField (slot a))),
      (∀a,(replacement a).count=1 ∧ (replacement a).wavelength (slot a)=(d:ℝ)^2 ∧
        tsupport ((replacement a).realField (slot a))⊆support a.1 ∧
        tsupport ((replacement a).imagField (slot a))⊆support a.1 ∧
        (keep a.1 →
          ((replacement a).realField (slot a)=∑q∈Finset.range (ℓ+1),mag a • F a q) ∧
          ((replacement a).imagField (slot a)=∑q∈Finset.range (ℓ+1),mag a • D a q))) ∧
      let mean:=E₀.triangleMeanFrom R first order p scalar (d:ℝ)
      let P:=chargedReturnedBand replacement slot imag mean
      (finiteNormalMean Finset.univ (E₀.retunedMeanFields R first order p scalar (d:ℝ))).field=P.normal.field ∧
      Nonempty (SpatialNormalMeanSources (q:=qFrame) j₀ dual basis site phase wave stage gradeOut rates normalBook
        (0:Fin 2).castSucc (Fintype.card (Fin(p+1)×↥E₀.labels)) (E₀.retunedMeanFields R first order p scalar (d:ℝ)) 0) ∧
      PhysicalBand.Priced site (P.defect site first.tensorField) N d total ∧
      ∃ next:ReachedGaussianTarget R E₀,
        next.tensorField=PhysicalBand.renormalize (P.defect site first.tensorField) total ∧
        PhysicalBand.Priced site next.tensorField N d 1 := by
  classical
  intro d prim atoms ix Station nativeAtoms Address original h₀ b center owner keep O halo support jac k A scale
    returnFee H budget changeFee mag short thin F D plainF plainD nodes
    Jm v₀ count ampMean primaryFee lift meanOrder meanRows meanFrame meanInverse targets meanCosts meanBudget total totalPos spent
  have dWidth:(d:ℝ)≤Real.sqrt (h₀^blockExponent stage):=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small coarse)
  have dPrev:(d:ℝ)≤v:=by simpa only [clock] using within
  have dStep:(step:ℝ)≤d:=by
    rw [mesh,clock]
    exact mul_le_of_le_one_right d.property.le (Real.rpow_le_one hp.le hOne par.beta_pos.le)
  have ownerRows:=E₀.charged_retuned_owner_from_placed_visits R first physicalPar angle coarse
    order p N ℓ J scalar fees w v step bumps siteSmall whole collar sheets sheetCount massCap sheetCap massBound sheetBound
    (fun i a k hk=>sources k (hk.trans (by omega)) i a) physicalAdmitted (fun i=>(values i.val).1)
    fee solution feeNN solNN initial P₀ nominal firstCost projectionCost freq init p0 nomNN f0 pr0
    dWidth dPrev dStep short thin nativeAtoms F D plainF plainD nodes
  obtain ⟨replacement,slot,fields,gram⟩:=ownerRows
  let imag:=fun a:Address=>(fields a).2.2.1
  have held:=OriginalTerminalTemplates.Anchors.RadialAngularInventory.retuned_signed_defect_on_original_atoms
    installedBank inventory par physicalPar hp radiusEq
    E₀ first order p N J slots gridOrder observes shape scalar rate value mass positive εobs fees counted trace values
    w v withinRoom bumps siteSmall one sources x xPhys band coarse sameν clock admitted floor within step mesh
    arity layout packets reserve joint gaussian massOne hOne charts cover spatial
    replacement slot imag b (by
      apply (sq_le_sq₀ d.property.le b.property.le).mp
      rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
      linarith only [sq_nonneg (d:ℝ)]) changeFee total totalPos gram spent
  have sourcePair (i:↥E₀.labels) (j:Fin(p+1)):=
    E₀.retuned_triangle_material_source_pair R first order p Jm J meanOrder scalar i j
      w v withinRoom (withinRoom.trans one) bumps siteSmall count (counted i.val) (values i.val).1 rate value mass joint
      positive (values i.val).2.1 massOne fees (values i.val).2.2.1 (values i.val).2.2.2 (gaussian i)
      ⟨targets j.val (by have hj:=j.isLt;omega) i,fun a=>sources j.val (by have hj:=j.isLt;omega) i a⟩
  have meanSource:=E₀.retuned_triangle_normal_sources R dual basis phase wave first stage gradeOut order p ν₀
    scalar rates normalBook w v d d.property.le bumps siteSmall rowFee frameFee inverseFee inverseNN
    (fun j=>(fees j.val).1) primaryFee normalFee normalNN withinRoom dPrev loss meanRows meanFrame meanInverse
    (fun j i=>(sourcePair i j).1) (fun j i=>(sourcePair i j).2) meanCosts meanBudget
  refine ⟨replacement,slot,imag,fun a=>⟨(fields a).1,(fields a).2.1,(fields a).2.2.2⟩,
    held.1,meanSource,held.2.1,held.2.2⟩


/-- Carry the terminal sign and motion of the same placed histories
through the exact retuned Gram and the original physical owner sum.
The residual, normal fields, and signed readout use one replacement. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.retuned_signed_motion_of_placed_visits [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:installedBank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {own:M→L} {stage:ℕ}
    (par physicalPar:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    (radiusEq:r*site.amplitude^physicalPar.β=r*h^par.β)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*site.amplitude^physicalPar.β) xm}
    (E₀:ReachedGaussianPartition R) (first:ReachedGaussianTarget R E₀)
    (order p N J slots gridOrder:ℕ) (observes:N≤observer stage) (shape:N+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (installedBank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*site.amplitude^physicalPar.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w v:{s:ℝ//0<s}) (withinRoom:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x xPhys:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (coarse:blockExponent stage≤xPhys) (sameν:2*par.β/x=2*physicalPar.β/xPhys)
    (clock:h^x=site.amplitude^xPhys)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin(p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargetsFrom R first order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(v:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*site.amplitude^physicalPar.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:L,Fintype.card (installedBank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J v Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:L,Fintype.card (installedBank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p N count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p N gridOrder count par
        mass joint rate value positive (fun k=>(fees k).2)
      let material:=(Real.sqrt (h^x)/(v:ℝ))^(p+1)
      let lattice:=((step:ℝ)/Real.sqrt (h^x))^gridOrder
      material*cont+(material+lattice)*grid≤
         εobs*h^(9/8+(N:ℝ)*(blockExponent stage/2+par.β)))
    (angle:physicalPar.η<blockExponent stage/400000)
    (whole:∀y:M,E₀.width y≤16*(w:ℝ))
    (collar:∀i:↥E₀.labels,
      Metric.ball (R i.val).center (8*(w:ℝ))⊆
        CenteredGaussianMenu.sourceInterior site (own i.val) ∩ (R i.val).packet.window)
    (sheets:ℕ) (sheetCount:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (massCap sheetCap:ℝ≥0)
    (massBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤↑massCap)
    (sheetBound:∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,((R i.val).packet.density a:ℝ)≤sheetCap)
    (physicalAdmitted:∀i:↥E₀.labels,∀a,E₀.admitsBand R order physicalPar xPhys site.amplitude i a)
    (ℓ:ℕ) (fee solution:Fin (ℓ+1)→ℝ) (feeNN:∀q,0≤fee q) (solNN:∀q,0≤solution q)
    (initial P₀ nominal firstCost projectionCost freq:ℝ)
    (init:0≤initial) (p0:0≤P₀) (nomNN:0≤nominal) (f0:0≤firstCost) (pr0:0≤projectionCost)
    {BIdx F₀:Type*} [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:Key→M→ℝ) (wave:Key→ℝ) (gradeOut ν₀:ℕ) (rates:Fin 3→MixedInverseRates)
    (normalBook:NativeGridSeedCosts) (loss:(normalBook.mean 0).loss=0)
    (rowFee frameFee inverseFee:ℝ) (inverseNN:0≤inverseFee)
    (normalFee:Fin(p+1)→ℝ) (normalNN:∀j,0≤normalFee j) :
    let d:{v:ℝ//0<v}:=⟨Real.sqrt (site.amplitude^xPhys),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimaryFrom R first order p scalar par band i (d:ℝ) step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    let ix:=fun i:↥E₀.labels=>Fintype.equivFin (E₀.chargedGridIndex R i step)
    let Station:=Σ i:↥E₀.labels,E₀.chargedGridIndex R i step
    let nativeAtoms:=fun a:Station=>atoms a.1 (ix a.1 a.2)
    let Address:=Σ a:Station,Fin (nativeAtoms a).count
    let original:=fun a:Address=>(nativeAtoms a.1).weightField
      (E₀.chargedBandPrimaryAtExponent R first order p scalar physicalPar coarse a.1.1 a.1.2.1
        d (((step:ℝ)/(d:ℝ))^n) (physicalLatticeSite (step:ℝ) a.1.2.2.val))
      (fun _=>(d:ℝ)^2)
    let h₀:=site.amplitude
    let b:=registeredPrimaryWidth d
    let center:=fun a:Station=>physicalLatticeSite (step:ℝ) a.2.2.val
    let owner:=fun a:Station=>own a.1.val
    let keep:=fun a:Station=>center a∈Metric.closedBall (R a.1.val).center (6*(w:ℝ))
    let O:=fun a:Station=>Metric.ball (R a.1.val).center (8*(w:ℝ))
    let halo:=2*((d:ℝ)/(h₀^physicalPar.β))
    let support:=fun a:Station=>if keep a then (site.chart (owner a)).symm '' Metric.closedBall (center a) halo else ∅
    let jac:=((step:ℝ)/(d:ℝ))^n
    let k:=8*(N+1)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let scale:=(2:ℝ)^(k+1)*(max 1 A)
    let returnFee:=revisitBase physicalPar fee solution initial (scale*P₀)
    let H:=visitOrderMass N
      (matchedVelocityPrice k (max (scale*nominal) returnFee) (2*returnFee+(firstCost+projectionCost)) freq)
    let budget:=((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
      ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)
    let changeFee:=(budget*(forcingTransitionPrice (site.transition N) N*H))*h₀^(3*blockExponent stage/8192)
    let mag:=fun a:Address=>Real.sqrt ((nativeAtoms a.1).weight a.2)*
      Real.sqrt (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*max 0
        (E₀.actualStrengthFrom R first order p scalar a.1.1 a.1.2.1 d (center a.1)))
    (b:ℝ)≤1 → (b:ℝ)/(h₀^physicalPar.β)≤(w:ℝ)/8 →
    ∀ (F D:Address→ℕ→M→Y) (plainF plainD:Address→M→Y),
    (∀a:Address,keep a.1 →
      let G:=E₀.gaussian R order a.1.1
      let Q:=powerGaussianFamily G (2*physicalPar.β/xPhys)
        (physical_band_radius_above_coarse physicalPar coarse).1 (physical_band_radius_above_coarse physicalPar coarse).2.1
      let θ:=(nativeAtoms a.1).point a.2
      let c:=center a.1
      let old:=(Q.plan a.1.2.1).family d c
      let ξ:=((Q.menu a.1.2.1).mark θ ((d:ℝ),c)).frequency
      let e:=site.chart (owner a.1)
      let α:=materialChartPart e (E₀.amplitude R a.1.1)
      ‖ξ‖≤freq ∧
        (∀q:Fin (ℓ+1),ContMDiff IM 𝓘(ℝ,Y) ∞ (F a q.val) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (D a q.val) ∧
          tsupport (F a q.val)⊆support a.1 ∧ tsupport (D a q.val)⊆support a.1) ∧
        SlowPair k b c ξ (O a.1) (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal ∧
        (∀q:Fin (ℓ+1),SlowPair k b c ξ (O a.1) (F a q.val∘(e.symm:X→M)) (D a q.val∘(e.symm:X→M))
          (P₀*revisitBill physicalPar fee solution h₀ initial q)) ∧
        (∀ y∈O a.1,
          ‖plainF a (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h₀^(blockExponent stage/1024) ∧
          ‖plainD a (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h₀^(blockExponent stage/1024)) ∧
        (∀ y∈O a.1,
          ‖F a 0 (e.symm y)-α y • plainF a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h₀^(blockExponent stage/1024) ∧
          ‖D a 0 (e.symm y)-α y • plainD a (e.symm y)‖≤projectionCost*(d:ℝ)^2*h₀^(blockExponent stage/1024))) →
    site.δ≤site.amplitude^xPhys →
    ∀ (signCost movementCost occupancyFee:ℝ),0≤signCost→0≤movementCost→budget≤occupancyFee →
    (∀ a:Address,keep a.1 →
      let e:=site.chart (owner a.1)
      let localO:=Metric.ball (center a.1) (w:ℝ)
      Metric.closedBall (center a.1) halo⊆localO ∧
      ∀ (weight:ℝ),0≤weight→∀ real imag:M→Y,
        real=(∑q∈Finset.range (ℓ+1),weight • F a q) →
        imag=(∑q∈Finset.range (ℓ+1),weight • D a q) →
        (∀ v w:X,ForcingJet gradeOut ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ localO localO
          (quarticPacketComponent e v w (linearStrain (I:=IM) site.σ site.reference real))
          ((weight*(signCost*h₀^2))*(‖v‖*‖w‖))) ∧
        ForcingJet (gradeOut+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ localO localO (real∘(e.symm:X→M))
          ((b:ℝ)^2*(weight*movementCost*h₀^(-physicalPar.η)))) →
    let Jm:=quarticFeedbackBase gradeOut (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v₀:OffsetPos:=⟨Real.sqrt (site.amplitude^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let count:=∑o:L,Fintype.card (installedBank.Label o true)
    let ampMean:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jm+2)
    let primaryFee:=fun j:Fin(p+1)=>(1+mass*|(fees j.val).2|)*nativeMaterialCoefficientPrice n count
      (Jm+1) 0 ampMean mass joint rate value positive
    let lift:=(max 1 ((v₀:ℝ)/(v:ℝ)))^(Jm+1)
    Jm+1+p≤J →
    (∀i:↥E₀.labels,WeightedJetBound (Jm+1) v₀ (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jm+1) v₀ (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν₀ inverseFee ((E₀.equation R i).row z)) →
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^k • (E₀.sharedTargetsFrom R first order scalar k).chartRead i z) (fees k).1) →
    (∀ (j:Fin(p+1)) (i:↥E₀.labels),
      originalMeanGeometryFee (h:=qFrame) (E₀.equation R i).stress Jm rowFee frameFee inverseFee*
        (((2:ℝ)^(Jm+1)*(2^(Jm+1)*ampMean*ampMean)*(fees j.val).1+
          ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)*lift)≤normalFee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jm:ℝ)*
      (∑j:Fin(p+1),normalFee j)≤((normalBook.mean 0).coefficient:ℝ)*site.δ^(-1:ℝ) →
    ∀(total:ℝ),0<total → 3*εobs*h^(9/8:ℝ)+changeFee≤total →
    ∃ (replacement:Address→QuarticWeight n M) (slot:∀a,Fin (replacement a).count)
      (imag:∀a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement a).imagField (slot a))),
      (∀a,(replacement a).count=1 ∧ (replacement a).wavelength (slot a)=(d:ℝ)^2 ∧
        tsupport ((replacement a).realField (slot a))⊆support a.1 ∧
        tsupport ((replacement a).imagField (slot a))⊆support a.1 ∧
        (keep a.1 →
          ((replacement a).realField (slot a)=∑q∈Finset.range (ℓ+1),mag a • F a q) ∧
          ((replacement a).imagField (slot a)=∑q∈Finset.range (ℓ+1),mag a • D a q))) ∧
      let mean:=E₀.triangleMeanFrom R first order p scalar (d:ℝ)
      let P:=chargedReturnedBand replacement slot imag mean
      (finiteNormalMean Finset.univ (E₀.retunedMeanFields R first order p scalar (d:ℝ))).field=P.normal.field ∧
      Nonempty (SpatialNormalMeanSources (q:=qFrame) j₀ dual basis site phase wave stage gradeOut rates normalBook
        (0:Fin 2).castSucc (Fintype.card (Fin(p+1)×↥E₀.labels)) (E₀.retunedMeanFields R first order p scalar (d:ℝ)) 0) ∧
      PhysicalBand.Priced site (P.defect site first.tensorField) N d total ∧
      let countFee:=((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n
      let signedTotal:=gaussianProjectionFactor site.atlas site.window site.closed site.inside gradeOut*
        signCost*Real.sqrt (countFee*occupancyFee)
      let motionTotal:=nativeMotionAtlasPrice site (gradeOut+2)*movementCost*Real.sqrt (countFee*occupancyFee)
      let ν:=(n:ℝ)*physicalPar.β
      ∃ error value:L→X→Address→ℝ,
        (∀o z a,0≤error o z a) ∧
        (∀o z,z∈site.obs o→∀j≤gradeOut,∀a u v,
          Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart o) u v
            (linearStrain (I:=IM) site.σ site.reference ((replacement a).realField (slot a)))) z j site.δ
            (error o z a*(‖u‖*‖v‖)))) ∧
        (∀o z,z∈site.obs o→∀a,
          NativePacketBound (site.chart o) z (gradeOut+2) site.δ ((replacement a).realField (slot a)) (value o z a)) ∧
        (∀o z,(∑ a,error o z a)≤signedTotal*h₀^2*h₀^(-2*ν)) ∧
        (∀o z,(∑ a,value o z a)≤motionTotal*h₀^(-physicalPar.η)*h₀^(-2*ν)) := by
  classical
  intro d prim atoms ix Station nativeAtoms Address original h₀ b center owner keep O halo support jac k A scale
    returnFee H budget changeFee mag short thin F D plainF plainD nodes fit signCost movementCost occupancyFee
    signNN movementNN occupancy terminal
    Jm v₀ count ampMean primaryFee lift meanOrder meanRows meanFrame meanInverse targets meanCosts meanBudget total totalPos spent
  obtain ⟨replacement,slot,imag,fieldData,normalEq,normalSource,defect,_,_,_⟩ :=
    inventory.retuned_signed_defect_of_placed_visits installedBank par physicalPar hp radiusEq E₀ first
      order p N J slots gridOrder observes shape scalar rate value mass positive εobs fees counted trace values
      w v withinRoom bumps siteSmall one sources x xPhys band coarse sameν clock admitted floor within step mesh arity layout
      packets reserve joint gaussian massOne hOne charts cover spatial angle whole collar sheets sheetCount massCap sheetCap
      massBound sheetBound physicalAdmitted ℓ fee solution feeNN solNN initial P₀ nominal firstCost projectionCost freq
      init p0 nomNN f0 pr0 dual basis phase wave gradeOut ν₀ rates normalBook loss rowFee frameFee inverseFee inverseNN
      normalFee normalNN short thin F D plainF plainD nodes meanOrder meanRows meanFrame meanInverse
      targets meanCosts meanBudget total totalPos spent
  have sameβ : h₀^physicalPar.β=h^par.β :=
    mul_left_cancel₀ (ne_of_gt (δpos.trans_le δsmall)) radiusEq
  have spacing:(step:ℝ)=(d:ℝ)*h₀^physicalPar.β := by rw [mesh,clock,sameβ]; rfl
  have dPrev:(d:ℝ)≤v := by simpa only [clock] using within
  have dFit:site.δ≤(d:ℝ)^2 := by
    rw [show (d:ℝ)^2=h₀^xPhys from Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
    exact fit
  have meshFit:(step:ℝ)≤d := by
    rw [spacing]
    exact mul_le_of_le_one_right d.property.le (Real.rpow_le_one site.positive.le site.small physicalPar.beta_pos.le)
  have dLeB:(d:ℝ)≤b:=by
    apply (sq_le_sq₀ d.property.le b.property.le).mp
    rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have haloFit:2*((d:ℝ)/(h₀^physicalPar.β))≤w := by
    have hpβ:=Real.rpow_pos_of_pos site.positive physicalPar.β
    have dm:=div_le_div_of_nonneg_right dLeB hpβ.le
    linarith only [dm,thin,w.property]
  have measured:=E₀.charged_scheduled_retuned_readout R first physicalPar order p gradeOut J (degree stage) slots scalar fees
    w v d step bumps whole spacing dPrev meshFit dFit short haloFit (fun i↦(collar i).trans inter_subset_left)
    sheets sheetCount massCap sheetCap massBound sheetBound (fun i a j hj↦sources j (hj.trans (by omega)) i a)
    arity layout (fun a:Station↦packets a.1 (ix a.1 a.2)) signCost movementCost occupancyFee
    signNN movementNN occupancy replacement slot (fun a↦(fieldData a).2.2.1) (by
      intro a ha e U
      obtain ⟨narrow,paid⟩:=terminal a ha
      have nonneg:0≤mag a:=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact ⟨narrow,paid (mag a) nonneg _ _ ((fieldData a).2.2.2.2 ha).1 ((fieldData a).2.2.2.2 ha).2⟩)
  exact ⟨replacement,slot,imag,fieldData,normalEq,normalSource,defect,measured⟩

#print axioms OriginalTerminalTemplates.Anchors.RadialAngularInventory.retuned_signed_motion_of_placed_visits


/-- The angular quote is read on the same physical radius at every
scheduled clock. The stricter gap is at analytic time, not the older
single-clock condition. The existing moment degree pays it before h. -/
theorem native_scheduled_angular_entry [DecidableEq L] {stage levels:ℕ}
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag)
    (par:PhysicalFeedbackParameters n stage) (levelsPositive:0<levels)
    (p observer:Fin levels→ℕ) (degree count:ℕ)
    (degreePaid:⌈6/CriticalEmbedding.Feedback.stepExponent par levels⌉₊≤degree)
    (radius rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤radius)
    (fees:Fin levels→ℕ→ℝ×ℝ) (εobs:ℝ) (εpos:0<εobs) :
    ∃ enter:OffsetPos,(enter:ℝ)≤1 ∧ ∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,
      let P:=CriticalEmbedding.Feedback.commonDrawParameters par levelsPositive i.val
      let t:=h^CriticalEmbedding.Feedback.localPower par levels i.val
      (radius*h^par.β)^(degree+1)*physicalMomentPairFee ag win (p i) (observer i) degree count
        P rate value mass cost coord positive (fees i)≤εobs*t^(9/8:ℝ) := by
  classical
  let P:=fun i:Fin levels=>CriticalEmbedding.Feedback.commonDrawParameters par levelsPositive i.val
  let power:=fun i:Fin levels=>CriticalEmbedding.Feedback.localPower par levels i.val
  have stepPos:0<CriticalEmbedding.Feedback.stepExponent par levels :=
    (CriticalEmbedding.Feedback.step_range par levelsPositive).1
  have stepBeta:CriticalEmbedding.Feedback.stepExponent par levels≤par.β :=
    (CriticalEmbedding.Feedback.step_range par levelsPositive).2
  have six:6≤((degree+1:ℕ):ℝ)*par.β := by
    have ceilPaid:6/CriticalEmbedding.Feedback.stepExponent par levels≤(degree:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast degreePaid)
    have paid:6≤(degree:ℝ)*CriticalEmbedding.Feedback.stepExponent par levels :=
      (div_le_iff₀ stepPos).mp ceilPaid
    exact paid.trans ((mul_le_mul_of_nonneg_left stepBeta (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ degree) par.beta_pos.le))
  have powerPos (i:Fin levels):0<power i :=
    zero_lt_one.trans_le (CriticalEmbedding.Feedback.localPower_one par levelsPositive _)
  have powerBound (i:Fin levels):power i≤2 := by
    have E:=blockExponent_pos stage
    have levelsR:0<(levels:ℝ):=by exact_mod_cast levelsPositive
    have iR:(i.val:ℝ)≤(levels:ℝ):=by exact_mod_cast i.isLt.le
    have term:2*CriticalEmbedding.Feedback.stepExponent par levels*(i.val:ℝ)≤2*par.β := by
      unfold CriticalEmbedding.Feedback.stepExponent
      calc
        _ ≤ 2*(par.β/(levels:ℝ))*(levels:ℝ) :=
          mul_le_mul_of_nonneg_left iR (by positivity)
        _ = _ := by rw [mul_assoc,div_mul_cancel₀ _ levelsR.ne']
    have upper:(2*CriticalEmbedding.Feedback.stepExponent par levels*(i.val:ℝ))/blockExponent stage≤1 :=
      (div_le_iff₀ E).mpr (term.trans (by linarith only [par.fine_width,E]))
    change 1+_≤2
    linarith only [upper]
  have gap (i:Fin levels):(9/8:ℝ)<((degree+1:ℕ):ℝ)*(P i).β := by
    change (9/8:ℝ)<((degree+1:ℕ):ℝ)*(par.β/power i)
    rw [←mul_div_assoc]
    exact (lt_div_iff₀ (powerPos i)).mpr (by linarith only [six,powerBound i])
  have localPaid (i:Fin levels) := exists_fixed_moment_pair_entry ag win (P i) (p i) (observer i)
    degree count radius rate value mass cost coord positive rr (fees i) εobs εpos (gap i)
  choose A ap ao spend using localPaid
  let C:ℝ:=1+∑i:Fin levels,(A i)⁻¹
  have sumNN:0≤∑i:Fin levels,(A i)⁻¹ :=
    Finset.sum_nonneg fun i _=>inv_nonneg.mpr (ap i).le
  have cp:0<C := by dsimp only [C]; positivity
  let enter:OffsetPos:=⟨1/C,one_div_pos.mpr cp⟩
  refine ⟨enter,(div_le_one cp).mpr (by dsimp only [C]; linarith),?_⟩
  intro h hp small i Pᵢ t
  have payGate:(enter:ℝ)≤A i := by
    have invPaid:(A i)⁻¹≤C := by
      have there:(A i)⁻¹≤∑j:Fin levels,(A j)⁻¹ :=
        Finset.single_le_sum (f:=fun j=>(A j)⁻¹) (fun j _=>inv_nonneg.mpr (ap j).le) (Finset.mem_univ i)
      dsimp only [C]
      linarith
    change 1/C≤A i
    apply (div_le_iff₀ cp).mpr
    have m:=mul_le_mul_of_nonneg_left invPaid (ap i).le
    rwa [mul_inv_cancel₀ (ap i).ne'] at m
  have clocks:=CriticalEmbedding.Feedback.commonDraw_band par levelsPositive hp
    (small.trans ((div_le_one cp).mpr (by dsimp only [C]; linarith))) i.val
  have got:=(spend i t clocks.1 (clocks.2.1.trans (small.trans payGate))).1
  have radiusEq:t^(P i).β=h^par.β:=clocks.2.2.2.1
  rw [radiusEq] at got
  exact got

/-- Close the measured profile recurrence at each occupied address of the
actual joint positive draw. The inverse bound is prepaid on the original
tight radial aperture; the selected tape is produced, not postulated. -/
theorem OriginalTerminalTemplates.Anchors.prepaid_charged_material_profile_tape [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (rPos:0<r) (positive:∀ q:S,q≠0→0<met q q) {aperture sectionFee gramFee:ℝ}
    (enterA:δ₁≤aperture) (sectionNN:0≤sectionFee)
    (sectionPay:cbk.RadialSectionPrice aperture sectionFee)
    (gramNN:0≤gramFee) (gramPay:cbk.RadialOrdinaryPrice aperture gramFee true)
    (αCost:ℕ→ℝ) (αNN:∀ J,0≤αCost J)
    (floor cap:ℝ) (lower:0<floor) (upper:0≤cap)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:{v:ℝ // 0<v}) (scaleSmall:(scale:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (metric:Reference.Draft.Metric n M)
    (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀)
    (rowFee inverseFee:ℝ) (rowNN:0≤rowFee) :
    let inverse := ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    let action := ordinaryEarlyActionRequest (n:=n) (M:=M) S qFrame
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
      (angle:par.η<blockExponent stage/400000),
    let ℓ:=2*nativeGridFeedbackDepth n stage+1
    let m:=Checks.outputGrade (blockExponent (stage+1))
    let J:=8*(m+1)
    let pTail:=registeredRoomThinMoments stage (ℓ+1) par.β (par.η+7*(blockExponent stage/5120))
    let request:=ordinaryNativeProfileLadder inverse action
    let grade:=fun p:ℕ↦historyProfileOrder request pTail (J+1) (ℓ+1-p)
    let need:=historyProfileOrder request pTail (J+1) (ℓ+2)
    let cG := (scale:ℝ)^2*α₀^2
    let G₀ := (scale:ℝ)*max L₀ 1
    let R₀ := (∑ k:Fin qFrame,‖physicalNormalColumnRead j₀ k‖)*rowFee
    let R_B := 1+inverseFee
    let marks := (1+r)^2*gramFee
    let V := Real.sqrt (Real.sqrt ((1+r)^n))*gramFee
    let ν := (1+r)*gramFee
    let Bmatch := 1+|α₀⁻¹|+|α₀⁻¹*L₀|+|2*inverseFee*(1+rowFee)|+|2*cap|+
      |(history_fine_masks n ℓ need).choose|+|V|+|ν|
    let firstCost := positionGatePrice pTail floor (1/4:ℝ) 1
      (symbolErrorCost ‖integerFeedbackStressRead j₀‖ (max Bmatch (complementaryPrice Bmatch))) Bmatch Bmatch Bmatch
    let nominal := (2:ℝ)^(J+1)*((groundParameterMenu n floor cap lower).positionPrice (J+1):ℝ)
    ∀ (sheets densityOrder pLayer slots : ℕ) (massCap sheetCap : ℝ≥0) (densityFees : ℕ→ℝ×ℝ)
        (degreeAt observerAt : ℕ→ℕ) (coord : ℝ) (angularFee : ℕ→ℝ)
        (inventory : installedBank.RadialAngularInventory degreeAt observerAt coord angularFee)
        (orderShape : observerAt stage+pLayer+5≤densityOrder) (observerFit : m≤observerAt stage)
        (εobs : ℝ), 0≤εobs →
    ∃ (initial : ℝ) (fee solution : Fin (ℓ+1)→ℝ) (signCost movementCost:ℝ) (enter : {v:ℝ // 0<v}),
      let startupSlot := (‖Complex.reCLM‖+‖Complex.imCLM‖)*
        registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
      let projectionCost := 16*2*max 0 inverseFee*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
        αCost (need+1)*startupSlot
      let amplitudeFee := fun k:ℕ↦materialNativeAmplitudePrice ag ⟨win.window,win.closed,win.inside⟩ k
      let gateFee := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amplitudeFee (need+1))
      let liftFee := registeredFineSlowLiftPrice j₀ qFrame (J+1) (α₀^2) (max L₀ 1) gateFee ν V rowFee inverseFee
      let scalarFee := (2:ℝ)^(J+1)*max 1 (amplitudeFee (J+1))
      let returnFee := revisitBase par fee solution initial (scalarFee*liftFee)
      let gramCost := visitOrderMass m
        (matchedVelocityPrice J (max (scalarFee*nominal) returnFee) (2*returnFee+firstCost+projectionCost) ν)
      let occupancyFee := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
        ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee pLayer 0 densityFees)
      let commonCost := occupancyFee*(forcingTransitionPrice (ag.integerPacketTransitionCost win.window win.closed win.inside m) m*gramCost)
      0≤initial ∧ (∀ p,0≤solution p ∧ solution p≤fee p) ∧ 0≤firstCost ∧ 0≤projectionCost ∧ 0≤signCost ∧ 0≤movementCost ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→h≤1 ∧ h^(blockExponent stage/4096)≤1/2 ∧
        (3*εobs+2*commonCost)*h^(3*blockExponent stage/8192)≤h^(blockExponent stage/4096)) ∧
      ∀ (p:PhysicalIterationState (n:=n) (M:=M))
        (phase:L→Key→X→ℝ) (wave:L→Key→ℝ) (high:ℕ), need+2≤high →
      PhysicalCorrectionOrderAt ag centers scale blocks metric Fstar μ L₀ α₀ guard stage high p →
      let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
        par.β par.beta_pos.le par.fine_width p phase wave
      ∀ (owner:M→L)
        (R:∀ x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
          (r*site.amplitude^par.β) x)
        (partition:ReachedGaussianPartition R)
        (trace:∀ x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
        (henter : site.amplitude≤(enter:ℝ))
        (u : {v:ℝ // 0<v}) (uUnit : (u:ℝ)≤1)
        (width : (u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
        (roomWidth:∀ x:M,(R x).radius=32*(u:ℝ))
        (partitionWidth:∀ x:M,partition.width x≤16*(u:ℝ))
        (bumps:partition.PhysicalBumps R u)
        (cutEq:∀ i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
        (observed:∀ z:M,Metric.ball (R z).center (8*(u:ℝ))⊆site.obs (owner z))
        (sourceCollar:∀ z:M,Metric.closedBall (R z).center (2*(R z).radius)⊆
          CenteredGaussianMenu.sourceInterior site (owner z))
        (fitWidth:(u:ℝ)≤p.width*p.amplitude^(blocks stage).ε)
        (purchased:∀ i:↥partition.labels,PurchasedNormalRowBounds (R i.val).normal met (need+2)
          (R i.val).packet.window (128*(u:ℝ)) rowFee inverseFee)
        (x:Fin 2→ℝ) (bandLaw:∀ t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
        (step:Fin 2→{v:ℝ // 0<v}) (spacing:∀ t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
        (order:ℕ) (densityFee:ℝ)
        (counted:∀ i:↥partition.labels,(R i.val).packet.count≤sheets)
        (lawPaid:∀ i:↥partition.labels,(partition.gaussian R order i).law₀.real univ≤↑massCap)
        (densityPaid:∀ i:↥partition.labels,∀ j:Fin (R i.val).packet.count,((R i.val).packet.density j:ℝ)≤↑sheetCap)
        (baseStrength:∀ i:↥partition.labels,∀ a:Fin (R i.val).packet.count,∀ k≤densityOrder,
          WeightedJetBound (densityOrder-k) u (partition.equation R i).domain
            (fun y↦(u:ℝ)^k • (partition.sharedTargets R order densityFee k).densityRead R partition order k densityFee i a y)
            (densityFees k).2)
      (arity:∀ i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀ i,(R i.val).packet.arity=fun j↦arity i j+1)
      (packets:∀ t:Fin 2,∀ v:Σi:↥partition.labels,partition.chargedGridIndex R i (step t),
        RadialFixedMomentPacket (arity v.1) (degreeAt stage) slots)
       (rate value mass joint:ℝ) (ratePos:0<rate) (massOne:1≤mass)
       (countedBook:∀ y:M,(R y).packet.count≤∑o:L,Fintype.card (installedBank.Label o true))
       (oldValues:∀ y:M,(R y).ground.cut=physicalGroundCutoff n ∧
         (R y).packet.PolynomialGaussianBounds (r*site.amplitude^par.β) rate value ∧
         (compactMaterialHaar (R y).packet.commonBody (R y).packet.commonHaar).real univ≤mass ∧
         ∀ a,((R y).packet.density a:ℝ)≤mass)
       (oldJoint:∀ i:↥partition.labels,∀ Z⊆(R i.val).packet.window,
         (R i.val).packet.JointCoefficientPrice densityOrder u Z joint)
       (chartId:∀ i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
       (chartCover:∀ i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
       (halo:ℝ),0≤halo →
      let Node:=Σt:Fin 2,Σi:↥partition.labels,partition.chargedGridIndex R i (step t)×Fin slots
      let centers:=fun a:Node↦physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let owns:=fun a:Node↦owner a.2.1.val
      let zone:=chargedVisibleClusterZone site.chart owns centers (fun a↦(R a.2.1.val).packet.window) halo
      let ratio:=fun a:Node↦(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (centers a) ∘
        (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
          (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
      let draw:=fun a:Node↦(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      (∀ a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η)) →
      (∀ i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) →
      (∀ i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap) →
      let nodeReceipt := ∀ (band:Fin 2) (i:↥partition.labels) (slot:Fin (Fintype.card (partition.chargedGridIndex R i (step band)))) (l:Fin slots),
      let P := (R i.val).packet
      let N := (R i.val).normal
      let yc := (R i.val).center
      let key := (Fintype.equivFin (partition.chargedGridIndex R i (step band))).symm slot
      let j := key.1
      let c := physicalLatticeSite (step band:ℝ) key.2.val
      let atoms:=partition.radialSiteMomentAtoms R order i (arity i) (shape i) (packets band ⟨i,key⟩)
      let t := P.key j (atoms.point l)
      let α := materialChartPart (site.chart (owner i.val)) (partition.amplitude R i)
      let hc : c∈P.window := (R i.val).subset ((partition.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step band) _).mp key.2.property)).1
      let field := P.original j
      let pt := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency pt
      let h := site.amplitude
      let ε := h^par.η
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^(x band)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let b := registeredPrimaryWidth d
      let O := Metric.ball yc (8*(u:ℝ))
      let χ := historyFineMask ℓ c d (h^par.β)
      let weighted := firstMaterialHistoryMask α χ
      let H₀ := field.angular.hessian pt
      let Q := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let chirp := markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      let K := (N.row c).ker
      c∈Metric.closedBall yc (6*(u:ℝ)) →
      partition.admitsBand R order par (x band) site.amplitude i j →
      materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1) →
      ∃ (src : Fin (ℓ+2)→SchwartzMap X (K→L[ℝ]ℂ))
        (A B : ℕ→SchwartzMap X ℂ) (a z : ℕ→SchwartzMap X (StrongDual ℝ X)),
        src 0=0 ∧ B 0=0 ∧
        (∀ y, A 0 y=registeredPrimaryScale b *
          (physicalSchwartzChirp 2 0 chirp y*(Real.exp (-Q y y):ℂ))) ∧
        (∀ p:Fin (ℓ+1),
          tsupport (src p.succ : X→K→L[ℝ]ℂ) ⊆
            (fun y:X↦c+(b:ℝ) • y) ⁻¹' tsupport (weighted p.val)) ∧
        (∀ p<ℓ,∀ x∈tsupport (weighted p),weighted (p+1) x=1) ∧
        (b:ℝ)≤(u:ℝ) ∧ (b:ℝ)≤1 ∧
        (b:ℝ)*(solution 0*h^(-par.η)*((b:ℝ)^3*initial))≤(b:ℝ)^3*h^(blockExponent stage/1024) ∧
        (∀ p,tsupport (χ p)⊆Metric.closedBall c (u:ℝ)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          src p.succ y q = -P.ordinaryDoubleKernelRemainder j c y t q b
            (A p.val) (B p.val) (a p.val) (z p.val) (weighted p.val)) ∧
        (∀ (p : Fin (ℓ+1)) y (q : K),
          let x := c+(b:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
            (fun _ : Unit ↦ fun v ↦ ξ (v-c)) (fun _ : Unit ↦ (b:ℝ)^2)
          let columns := ordinaryReturnCovectors c b (field.angular.right pt) phase
            (A p.val) (B p.val) (a p.val) (z p.val)
          let G := site.reference∘((site.chart (owner i.val)).symm:X→M)
          (homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).1) x κ : ℂ)+
            Complex.I*(homogeneousStress N.stress G (fun v ↦ weighted p.val v • (columns v).2) x κ : ℂ) =
              phase x*((weighted p.val x : ℂ)*src p.castSucc y q-src p.succ y q)) ∧
        let vals := registeredFineValues fee h par.η (7*(blockExponent stage/5120)) initial
        (∀ i : Fin (ℓ+2),∀ k l,(k,l)∈ordinaryNativeProfileRequest inverse action (grade i.val) →
          SchwartzMap.seminorm ℝ k l (src i)≤(b:ℝ)^3*vals i.val) ∧
        (∀ p:Fin (ℓ+1),∀ j≤grade p.val,
          RegisteredProfileCosts (grade p.val) j (A p.val) (B p.val) (a p.val) (z p.val)
            (solution p*h^(-par.η)*((b:ℝ)^3*vals p.val))) ∧
        let e := site.chart (owner i.val)
        let G := site.reference∘(e.symm:X→M)
        let ident := fun _ : X↦ContinuousLinearMap.id ℝ (E qFrame)
        let carrier := doubleVisitPhase b c ξ
        let right := field.angular.right pt
        let K₀ := Metric.closedBall c (u:ℝ)
        let Ksel := Metric.closedBall c (2*((d:ℝ)/(h^par.β)))
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)
        let cut := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amp)
        let lift := registeredFineSlowLiftPrice j₀ qFrame (J+1) (α₀^2) (max L₀ 1) cut ν V rowFee inverseFee
        let ρ : {v:ℝ // 0<v} := ⟨h^par.β,Real.rpow_pos_of_pos site.positive _⟩
        let oldG := partition.gaussian R order i
        let originalBand:=bandLaw band
        let powered:=powerGaussianFamily oldG (2*par.β/(x band))
          (physical_band_radius par originalBand).1 (physical_band_radius par originalBand).2.1
        let θ:=atoms.point l
        let mark:=P.sheetPolynomial j 1 pt (d:ℝ)
        let amp:=fun side:Bool↦mark.chartAmplitude (oldG.menu j).cutoff (oldG.menu j).coordinate
          (oldG.menu j).grade (oldG.menu j).multi true side ρ
        let old:=(powered.plan j).family d c
        let jac:=((step band:ℝ)/(d:ℝ))^n
        let W:=atoms.weightField (partition.chargedBandPrimary R order pLayer densityFee par originalBand i j d jac c)
          (fun _↦(d:ℝ)^2)
        let mag:=Real.sqrt (atoms.weight l)*Real.sqrt
          (jac*(P.density j:ℝ)*max 0 (partition.actualStrength R order pLayer densityFee i j d c))
        let A₁ := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
        let box := (2:ℝ)^(J+1)*(max 1 A₁)
        let total := revisitBase par fee solution initial (box*lift)
        let price := mag^2*(visitOrderMass m
          (matchedVelocityPrice J (max (box*nominal) total) (2*total+(firstCost+projectionCost)) ν)*
          h^incomingExponent par)
        (∀ y∈e.target,
          old.realPosition θ (e.symm y)=GaussianPrimary.realPosition mark.frequency (amp false) (amp true) c d y ∧
          old.imagPosition θ (e.symm y)=GaussianPrimary.imagPosition mark.frequency (amp false) (amp true) c d y) ∧
        SlowPair J b c ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal ∧
        ∃ (F H : ℕ→M→Y) (plainF plainH : M→Y),
          (∀ p:Fin (ℓ+1), ContMDiff IM 𝓘(ℝ,Y) ∞ (F p.val) ∧
            ContMDiff IM 𝓘(ℝ,Y) ∞ (H p.val) ∧
            tsupport (F p.val)⊆e.symm '' K₀ ∧ tsupport (H p.val)⊆e.symm '' K₀ ∧
            RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame ident e O (weighted p.val)
              (ordinaryReturnCovectors c b right carrier (A p.val) (B p.val) (a p.val) (z p.val))
              carrier 0 0 (F p.val) (H p.val)) ∧
          (ContMDiff IM 𝓘(ℝ,Y) ∞ plainF ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ plainH ∧
            tsupport plainF⊆e.symm '' K₀ ∧ tsupport plainH⊆e.symm '' K₀ ∧
            RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame ident e O (χ 0)
              (ordinaryReturnCovectors c b right carrier (A 0) (B 0) (a 0) (z 0))
              carrier 0 0 plainF plainH) ∧
          (∀ y∈O,
            ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
            ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024)) ∧
          (∀ y∈O,
            ‖F 0 (e.symm y)-α y • plainF (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
            ‖H 0 (e.symm y)-α y • plainH (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024)) ∧
          (∀ p:Fin (ℓ+1),SlowPair J b c ξ O (F p.val∘(e.symm:X→M)) (H p.val∘(e.symm:X→M))
            (lift*revisitBill par fee solution h initial p)) ∧
          (∀ y∈O,
            let row := physicalMaterialShapeRow N.stress site.σ G N.frame ident y
            let cov := ordinaryReturnCovectors c b right carrier (A 0) (B 0) (a 0) (z 0)
            let proj := fun T:StrongDual ℝ S↦N.frame y
              ((InnerProductSpace.toDual ℝ (E qFrame)).symm (metricRowCoefficient (N.metric c) row T))
            F 0 (e.symm y)=α y • plainF (e.symm y)+proj (cutoffStress N.stress α (fun x↦χ 0 x • (cov x).1) y) ∧
            H 0 (e.symm y)=α y • plainH (e.symm y)+proj (cutoffStress N.stress α (fun x↦χ 0 x • (cov x).2) y)) ∧
          ∃ (V:QuarticWeight n M) (a:Fin V.count),
            V.count=1 ∧ V.wavelength a=(d:ℝ)^2 ∧
            V.realField a=∑ q∈Finset.range (ℓ+1),mag • F q ∧
            V.imagField a=∑ q∈Finset.range (ℓ+1),mag • H q ∧
            tsupport (V.realField a)⊆e.symm '' Ksel ∧ tsupport (V.imagField a)⊆e.symm '' Ksel ∧
            ForcingJet m b e.target (e '' (e.symm '' Ksel)) (chartTensorField e (gramChange (W:=W) (U:=V) l a)) price
      nodeReceipt ∧
      (∀ band:Fin 2,
        let originalBand:=bandLaw band
        let h:=site.amplitude
        let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^(x band)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let b:=registeredPrimaryWidth d
        let Station:=Σ i:↥partition.labels,partition.chargedGridIndex R i (step band)
        let Address:=Station×Fin slots
        let c:=fun a:Station↦physicalLatticeSite (step band:ℝ) a.2.2.val
        let atoms:=fun a:Station↦partition.radialSiteMomentAtoms R order a.1 (arity a.1) (shape a.1) (packets band a)
        let jac:=((step band:ℝ)/(d:ℝ))^n
        let U:=fun a:Station↦(atoms a).weightField
          (partition.chargedBandPrimary R order pLayer densityFee par originalBand a.1 a.2.1 d jac (c a))
          (fun _↦(d:ℝ)^2)
        let keep:=fun a:Station↦c a∈Metric.closedBall (R a.1.val).center (6*(u:ℝ))
        let support:=fun a:Station↦if keep a then
          (site.chart (owner a.1.val)).symm '' Metric.closedBall (c a) (2*((d:ℝ)/(h^par.β))) else ∅
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)
        let cut := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amp)
        let lift := registeredFineSlowLiftPrice j₀ qFrame (J+1) (α₀^2) (max L₀ 1) cut ν V rowFee inverseFee
        let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
        let scale := (2:ℝ)^(J+1)*max 1 A
        let total := revisitBase par fee solution initial (scale*lift)
        let H := visitOrderMass m
          (matchedVelocityPrice J (max (scale*nominal) total) (2*total+(firstCost+projectionCost)) ν)
        let budget := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
          ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee pLayer 0 densityFees)
        (∀ a:Station,partition.admitsBand R order par (x band) site.amplitude a.1 a.2.1) →
        amp≤αCost (need+1) →
        (∀ i a (z:(partition.equation R i).domain),
          let G:=partition.gaussian R order i
          (1/2:ℝ)≤∑k:Fin(pLayer+1),(d:ℝ)^k.val*
            (partition.sharedTargets R order densityFee k.val).intensities R partition k.val densityFee i z
              ((G.labels z a).1) ((G.labels z a).2)) →
        (r*h^par.β)^(degreeAt stage+1)*physicalMomentPairFee site.atlas
          ⟨site.window,site.closed,site.inside⟩ pLayer (observerAt stage) (degreeAt stage)
          (∑o:L,Fintype.card (installedBank.Label o true)) par rate value mass (angularFee stage) coord
          ratePos densityFees≤εobs*h^(9/8:ℝ) →
        (let count:=∑o:L,Fintype.card (installedBank.Label o true)
         let geometry:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
         let cont:=physicalPositivePrimaryPairFee site.atlas geometry pLayer (observerAt stage) count
           par mass joint rate value ratePos (fun k↦(densityFees k).2)
         let grid:=physicalFrozenGridPairFee site.atlas geometry pLayer (observerAt stage)
           (fixedPrimaryMeshOrder par pLayer) count par mass joint rate value ratePos (fun k↦(densityFees k).2)
         (cont+2*grid)*((d:ℝ)/(u:ℝ))^(pLayer+1)≤
           εobs*h^(9/8+(observerAt stage:ℝ)*(blockExponent stage/2+par.β))) →
        ∃ (replacement:Address→QuarticWeight n M) (slot:∀ a,Fin (replacement a).count)
          (imag:∀ a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement a).imagField (slot a))),
          (∀ a,(replacement a).count=1 ∧ (replacement a).wavelength (slot a)=(d:ℝ)^2 ∧
            tsupport ((replacement a).realField (slot a))⊆support a.1 ∧
            tsupport ((replacement a).imagField (slot a))⊆support a.1) ∧
          ((∀ o:L,let e:=site.chart o
            let correction := (fun z↦∑ a:Address,chartTensorField e
                (gramChange (W:=U a.1) (U:=replacement a) a.2 (slot a)) z)
            let old := fun z↦∑ a:Station,(atoms a).diagonal
              (partition.chargedBandPrimary R order pLayer densityFee par originalBand a.1 a.2.1 d jac (c a)) e z
            let leading := chartTensorField e site.demand.val-chartTensorField e
              (linearStrain (I:=IM) site.σ site.reference (partition.triangleMean R order pLayer densityFee d).field)
            ForcingJet m b e.target (site.obs o) correction (commonCost*h^(3*blockExponent stage/8192)) ∧
            ∀ z∈site.obs o,∀ k≤m,∀ v w:X,
              Nonempty (QuarticComponentJet (fun y↦
                (leading y-∑ a:Address,bandGram (replacement a) (slot a) e y) v w) z k (h^(x band))
                (h^(blockExponent stage/4096)*(‖v‖*‖w‖)))) ∧
           (let P:=chargedReturnedBand replacement slot imag (partition.triangleMean R order pLayer densityFee d)
            let v := d
            ∃ T₁:ReachedGaussianTarget R partition,
              T₁.tensorField=PhysicalBand.renormalize (P.defect site site.demand) (h^(blockExponent stage/4096)) ∧
              PhysicalBand.Priced site T₁.tensorField m v 1)) ∧
           (∃ error:L→X→Address→ℝ,
             (∀ o z,z∈site.obs o → |Real.sqrt h|*(∑ a,error o z a)≤h^(17/8:ℝ)/2) ∧
             ∀ o z,z∈site.obs o → ∀ k≤m,∀ a u' v',
               Nonempty (QuarticComponentJet
                 (quarticPacketComponent (site.chart o) u' v'
                   (linearStrain (I:=IM) site.σ site.reference ((replacement a).realField (slot a))))
                 z k site.δ (error o z a*(‖u'‖*‖v'‖)))) ∧
           (∃ move:L→X→Address→ℝ,
             (∀ o z,z∈site.obs o→|Real.sqrt h|*(∑ a,move o z a)≤h^(1/2-1/40:ℝ)) ∧
             ∀ o z,z∈site.obs o→∀ a:Address,
               NativePacketBound (site.chart o) z (m+2) site.δ
                 ((replacement a).realField (slot a)) (move o z a)) ∧
           QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt h) site.σ h site.δ 1 1
             {(chargedReturnedPrimary replacement slot).weight} ∧
           (∀ (phase':Key→M→ℝ) (wave':Key→ℝ),
             let Q:=chargedReturnedPrimary replacement slot
             let ix:Fin Q.weight.count≃Address:=(Fintype.equivFin Address).symm
             ∃ cover : MixedPrimaryCover (site.withMaterialPhases phase' wave') Q,
               (∀ a,cover.primary a=Sum.inl a.val ∧
                 cover.source a=owner (ix a).1.1.val ∧
                 (site.chart (cover.source a)).symm '' cover.body a=support (ix a).1 ∧
                 support (ix a).1⊆site.window (cover.source a) ∧
                 ContMDiff IM 𝓘(ℝ,Y) ∞ (Q.weight.imagField a) ∧
                 Q.weight.wavelength a=(d:ℝ)^2) ∧
               (cover.countRate:ℝ)=(((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n) ∧
               (cover.loss:ℝ)=2*(n:ℝ)*par.β)) := by
  intro inverse action
  obtain ⟨cost,nn,tapes⟩ :=
    installedBank.prepaid_charged_node_kernel_tapes floor cap lower upper
  have buy := ReachedGaussianPartition.exists_wide_w1_material_profile_callback
    (M:=M) (dim₀:=qFrame) j₀ met positive inverse cost nn sectionFee sectionNN αCost αNN floor cap lower upper
  intro stage par angle ℓ m J pTail request grade need cG G₀ R₀ R_B marks V ν Bmatch firstCost nominal
    sheets densityOrder pLayer slots massCap sheetCap densityFees degreeAt observerAt coord angularFee inventory
    orderShape observerFit εobs entranceNN
  have paidOrders := ordinary_native_profile_ladder_paid inverse action pTail (J+1) (ℓ+1)
  have hgrades (p:ℕ) (_:p≤ℓ+1) : grade p≤need := paidOrders.1 p
  have ladder : ∀ p<ℓ+1, ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p :=
    paidOrders.2
  have chain := history_profile_chain request pTail (J+1) (ℓ+1)
  have hiOrder (p:ℕ) : J+1≤grade p := (chain.2.1 p).1
  have velOrder : J+2≤need+2 := by
    have high := (hiOrder 0).trans (hgrades 0 (Nat.zero_le _))
    omega
  have moments : blockExponent stage/640 ≤ (pTail:ℝ)*par.β :=
    (registered_room_thin_moments stage (ℓ+1) par.β
      (par.η+7*(blockExponent stage/5120)) par.beta_pos).1.le
  have imm:0<cG := mul_pos (sq_pos_of_pos scale.property) (sq_pos_of_pos αpos)
  have g0:0≤G₀ := mul_nonneg scale.property.le (zero_le_one.trans (le_max_right _ _))
  have r0:0≤R₀ := mul_nonneg (Finset.sum_nonneg fun _ _↦norm_nonneg _) rowNN
  have nnV : 0≤V := mul_nonneg (Real.sqrt_nonneg _) gramNN
  have nnν : 0≤ν := mul_nonneg (by linarith only [rPos]) gramNN
  have nmarks : 0≤marks := mul_nonneg (sq_nonneg _) gramNN
  obtain ⟨projectFee,derFee,projectNN,derNN,projectBuy⟩ :=
    Convergence.ReachedNormal.exists_paid_material_projection_jets
      (q:=qFrame) j₀ met positive (need+1) R₀ R_B r0
  obtain ⟨enterProject,projectEntry⟩ := native_return_projection_entry stage ((2*projectFee+1)*derFee)
    (mul_nonneg (by linarith only [projectNN]) derNN)
  obtain ⟨initial,fee,solution,enterProfile,init,paid,use⟩ :=
    buy par ℓ grade need pTail hgrades ladder moments cG G₀ R₀ R_B V ν marks gramFee imm g0 r0 nnV nnν nmarks gramNN
  obtain ⟨testFee,testNN,testBuy⟩ := exists_native_return_test_jets (S:=S) (n:=n) m projectFee projectNN
  let terminalBase := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial (ℓ+1)
  have feeNN (p:Fin (ℓ+1)) : 0≤fee p := (paid p).1.trans (paid p).2
  have terminalNN : 0≤terminalBase :=
    (registered_fine_prefix fee feeNN 1 par.η (7*(blockExponent stage/5120)) initial init (ℓ+1) le_rfl).1
  let phaseFee := ‖Complex.ofRealCLM‖*(max 1 (2*ν))^m+
    (2:ℝ)^m*(max 1 (2*ν))^m*‖Complex.I‖
  let unsignedCost := 2*(‖Complex.reCLM‖*((2:ℝ)^m*phaseFee*((2:ℝ)^m*terminalBase*testFee)))
  let signCost := unsignedCost*‖nativeStressTestProduct j₀‖
  have unsignedNN : 0≤unsignedCost := by dsimp only [unsignedCost,phaseFee]; positivity
  have signNN : 0≤signCost := mul_nonneg unsignedNN (norm_nonneg _)
  obtain ⟨enterStart,startPay⟩ := native_material_plain_startup_gain par angle solution initial (paid 0).1 init
  obtain ⟨enterMatch,matchPay⟩ := uniform_reached_initial_match (M:=M) (S:=S) (ι₀:=L) (κ:=Key) par 2
  obtain ⟨enterThin,thinPay⟩:=native_history_wide_clearance par
  let suffix : {v:ℝ // 0<v} := ⟨min (enterMatch:ℝ) enterThin,lt_min enterMatch.property enterThin.property⟩
  let q : {v:ℝ // 0<v} := ⟨min (enterStart:ℝ) suffix,lt_min enterStart.property suffix.property⟩
  let before : {v:ℝ // 0<v} := ⟨min (enterProfile:ℝ) q,lt_min enterProfile.property q.property⟩
  let beforeSigns : {v:ℝ // 0<v} := ⟨min (before:ℝ) enterProject,lt_min before.property enterProject.property⟩
  let amplitudeFee:=fun k:ℕ↦materialNativeAmplitudePrice ag ⟨win.window,win.closed,win.inside⟩ k
  let gateFee := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amplitudeFee (need+1))
  let liftFee := registeredFineSlowLiftPrice j₀ qFrame (J+1) (α₀^2) (max L₀ 1) gateFee ν V rowFee inverseFee
  let movementPhase := ‖Complex.ofRealCLM‖*(max 1 (2*ν))^(m+3)+
    (2:ℝ)^(m+3)*(max 1 (2*ν))^(m+3)*‖Complex.I‖
  let movementFactor := (2:ℝ)^(m+3)*(‖Complex.reCLM‖+‖Complex.imCLM‖)*movementPhase
  let core := revisitBase par fee solution initial liftFee
  let movementCost := movementFactor*((2:ℝ)^(J+1)*core)
  have moveNN : 0≤movementCost := by
    have liftNN : 0≤liftFee := by dsimp only [liftFee,registeredFineSlowLiftPrice]; exact abs_nonneg _
    have coreNN := (registered_fine_tail_sharp par angle fee solution feeNN (fun q↦(paid q).1) 1 initial
      one_pos le_rfl init).2.1
    dsimp only [movementCost,movementFactor,movementPhase,core,revisitBase]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg liftNN coreNN))
  let scalarFee := (2:ℝ)^(J+1)*max 1 (amplitudeFee (J+1))
  let returnFee := revisitBase par fee solution initial (scalarFee*liftFee)
  let startupSlot := (‖Complex.reCLM‖+‖Complex.imCLM‖)*
    registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
  let projectionCost := 16*2*max 0 inverseFee*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
    αCost (need+1)*startupSlot
  let gramCost := visitOrderMass m
    (matchedVelocityPrice J (max (scalarFee*nominal) returnFee) (2*returnFee+firstCost+projectionCost) ν)
  let occupancyFee := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
    ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee pLayer 0 densityFees)
  let commonCost := occupancyFee*(forcingTransitionPrice (ag.integerPacketTransitionCost win.window win.closed win.inside m) m*gramCost)
  let countFee := ((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n
  let ownerFee := gaussianProjectionFactor ag win.window win.closed win.inside m
  have ownerNN : 0≤ownerFee := (gaussianProjectionFactor_spec ag win.window win.closed win.inside m).2.1
  let signedTotal := ownerFee*signCost*Real.sqrt (countFee*occupancyFee)
  obtain ⟨enterSigns,paySigns⟩ := native_signed_sum_entry par signedTotal
    (mul_nonneg (mul_nonneg ownerNN signNN) (Real.sqrt_nonneg _))
  let beforeMotion : {v:ℝ // 0<v} := ⟨min (beforeSigns:ℝ) enterSigns,lt_min beforeSigns.property enterSigns.property⟩
  let movementAtlas := (∑ j∈Finset.range (m+4),(j.factorial:ℝ))*
    (gaussianProjectionTransition ag win.window win.closed win.inside (m+2))^(m+3)
  have chartNN : 0≤movementAtlas := by
    have pos := (gaussianProjectionFactor_spec ag win.window win.closed win.inside (m+2)).1
    dsimp only [movementAtlas]; positivity
  let motionTotal := movementAtlas*movementCost*Real.sqrt (countFee*occupancyFee)
  obtain ⟨enterMotion,payMotion⟩:=native_movement_sum_entry par motionTotal
    (mul_nonneg (mul_nonneg chartNN moveNN) (Real.sqrt_nonneg _))
  let basic : {v:ℝ // 0<v} := ⟨min (beforeMotion:ℝ) enterMotion,lt_min beforeMotion.property enterMotion.property⟩
  obtain ⟨enter,gate⟩ := refinement_gate stage (fun _ : Fin 1↦3*εobs+2*commonCost) (fun _↦basic)
  refine ⟨initial,fee,solution,signCost,movementCost,enter,?_⟩
  dsimp only

  have χNN : 0≤(history_fine_masks n ℓ need).choose :=
    zero_le_one.trans (history_fine_masks n ℓ need).choose_spec.1
  have slotNN : 0≤startupSlot := by
    dsimp only [startupSlot,registeredFineGatedPrice,registeredFineCovectorPrice]
    have solutionNN := (paid 0).1
    positivity
  have projectionNN : 0≤projectionCost := by
    dsimp only [projectionCost]
    have paidA:=αNN (need+1)
    positivity
  have oneMatch : 1≤Bmatch := by
    dsimp only [Bmatch]; linarith only [abs_nonneg α₀⁻¹,abs_nonneg (α₀⁻¹*L₀),
      abs_nonneg (2*inverseFee*(1+rowFee)),abs_nonneg (2*cap),
      abs_nonneg ((history_fine_masks n ℓ need).choose),abs_nonneg V,abs_nonneg ν]
  have boundMatch (a b c d e f g : ℝ) : let total := 1+|a|+|b|+|c|+|d|+|e|+|f|+|g|
      a≤total ∧ b≤total ∧ c≤total ∧ d≤total ∧ e≤total ∧ f≤total ∧ g≤total := by
    intro total
    dsimp only [total]
    have ha := le_abs_self a
    have hb := le_abs_self b
    have hc := le_abs_self c
    have hd := le_abs_self d
    have he := le_abs_self e
    have hf := le_abs_self f
    have hg := le_abs_self g
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d,abs_nonneg e,abs_nonneg f,abs_nonneg g]
  obtain ⟨invMatch,gradMatch,feeMatch,capMatch,cutMatch,rightMatch,freqMatch⟩ :=
    boundMatch α₀⁻¹ (α₀⁻¹*L₀) (2*inverseFee*(1+rowFee)) (2*cap)
      (history_fine_masks n ℓ need).choose V ν
  have firstNN : 0≤firstCost := by
    have mNN : 0≤max Bmatch (complementaryPrice Bmatch) := (zero_le_one.trans oneMatch).trans (le_max_left _ _)
    have bNN : 0≤Bmatch := zero_le_one.trans oneMatch
    dsimp only [firstCost,positionGatePrice,gaussianCutPrice,symbolErrorCost]
    positivity
  refine ⟨init,paid,firstNN,projectionNN,signNN,moveNN,?_,?_⟩
  · intro h hp small
    obtain ⟨one,half,spent⟩:=gate h hp small
    exact ⟨one,half,(spent 0).2⟩
  intro p phase wave high highFit source site owner R partition trace enterSmall u uUnit width
    roomWidth partitionWidth bumps cutEq observed sourceCollar fitWidth purchased x bandLaw step spacing order
    densityFee counted lawPaid densityPaid baseStrength arity shape packets
    rate value mass joint ratePos massOne countedBook oldValues oldJoint chartId chartCover halo haloNN Node centers owns zone ratio draw bandAdmitted safe std gauss nodeReceipt
  have basicEnter : site.amplitude≤(basic:ℝ) := ((gate site.amplitude site.positive enterSmall).2.2 0).1
  have beforeMotionEnter : site.amplitude≤(beforeMotion:ℝ) := basicEnter.trans (min_le_left _ _)
  have beforeSignEnter : site.amplitude≤(beforeSigns:ℝ) := beforeMotionEnter.trans (min_le_left _ _)
  have he : site.amplitude≤(before:ℝ) := beforeSignEnter.trans (min_le_left _ _)
  have projectSmall : ((2*projectFee+1)*derFee)*(u:ℝ)≤1/2 := by
    rw [width]
    exact projectEntry site.amplitude site.positive (beforeSignEnter.trans (min_le_right _ _))
  have paidNodes : nodeReceipt := by
    intro band i slot l P N yc key j c atoms t α hc field pt ξ h ε d b O χ weighted H₀ Q chirp K
      hc6 admitted ampCost
    have h1 : site.amplitude≤1 := site.small
    have σpos : 0<site.σ := mul_pos scale.property μpos
    have σunit : site.σ≤1 := mul_le_one₀ scaleSmall μpos.le μunit
    have obs : O⊆P.window := by
      intro y hy
      apply (R i.val).subset
      apply Metric.mem_ball.mpr
      rw [roomWidth]
      exact (Metric.mem_ball.mp hy).trans (by linarith only [u.property])
    have inside : Metric.closedBall c (u:ℝ)⊆O := by
      intro y hy
      have atRoom := Metric.mem_closedBall.mp hc6
      have atNode := Metric.mem_closedBall.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y c yc).trans_lt (by linarith only [atNode,atRoom,u.property]))
    have roomFit : (u:ℝ)≤2*(128*(u:ℝ)) := by linarith only [u.property]
    have refGeo := reached_reference_wide_geometry_at_source_order ag win centers scale scaleSmall blocks metric Fstar smooth
      μ L₀ α₀ guard μpos μunit αpos stage p par phase wave high (need+2) highFit source (owner i.val) N met P.window O
      (Metric.closedBall c (u:ℝ)) Metric.isOpen_ball inside obs P.inDomain (observed i.val)
      (128*(u:ℝ)) rowFee inverseFee (purchased i) u roomFit fitWidth
    have fastGeo := reached_owner_geometry_at_source_order ag win centers scale scaleSmall blocks metric Fstar smooth
      μ L₀ α₀ guard μpos μunit αpos stage p par phase wave high (need+2) highFit source (owner i.val) N met P.window O
      Metric.isOpen_ball obs P.inDomain (observed i.val) (128*(u:ℝ)) rowFee inverseFee (purchased i) u roomFit fitWidth
    have geo : PhysicalSourceRowGeometry j₀ site.σ
        (site.reference∘((site.chart (owner i.val)).symm:X→M)) N.frame
        (fun _ : X↦ContinuousLinearMap.id ℝ (E qFrame)) O (Metric.closedBall c (u:ℝ))
        u u (need+2) cG G₀ R₀ R_B 2 1 := by
      simpa only [cG,G₀,R₀,R_B,(R i.val).tensor_eq] using refGeo
    have clock : (d:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage) := by
      apply Real.sqrt_le_sqrt
      apply Real.rpow_le_rpow_of_exponent_ge site.positive h1
      rcases bandLaw band with e|e
      · rw [e]
      · rw [e]
        linarith only [par.beta_pos]
    obtain ⟨freq,right,left,loss⟩ :=
      (trace i.val).ordinary_price_at_sample (anchors:=installedBank) enterA gramPay j c hc t
    have paidLoss := loss ε (Real.rpow_pos_of_pos site.positive _)
    simp only [CriticalEmbedding.Convergence.ReachedNormal.ordinaryDoubleLoss] at paidLoss
    have sameLeft (l:Fin 2) :
        ‖(⟨field.angular.left pt l, ((field.angular.physical pt (field.inside c hc t)).2.1 l).1⟩ : K)‖≤marks := left l
    have tape := tapes par owner R partition trace enterA sectionNN sectionPay step order (degreeAt stage) slots arity shape
      packets halo haloNN safe std gauss band i slot l
    obtain ⟨src,A,B,a,z,srcZero,zero,start,srcSupport,nested,wideB,unitB,narrow,gainWidth,χwide,readback,evolves,sourceFee,profiles⟩ :=
      use site owner R partition h1 (he.trans (min_le_left _ _)) σpos σunit d u uUnit clock width roomWidth bumps scaleSmall
        i order (step band) slot atoms l (std i) hc6 sameLeft paidLoss right freq (gauss i) tape ampCost 2 1 geo
    have enterStartAt : h≤(enterStart:ℝ) :=
      (he.trans (min_le_right _ _)).trans (min_le_left _ _)
    have enterMatchAt : p.amplitude≤(enterMatch:ℝ) :=
      ((he.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have startPrice := startPay h site.positive enterStartAt d clock
    refine ⟨src,A,B,a,z,srcZero,zero,start,srcSupport,nested,wideB,unitB,startPrice,χwide,readback,evolves,sourceFee,profiles,?_⟩
    have inRoom : c∈(R i.val).active :=
      ((partition.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step band) _).mp key.2.property)).1
    intro e G idn carrier rightMark K₀ Ksel ampPrice cut lift ρ oldG originalBand powered θ mark amp old
      jac W mag A₁ box total price
    obtain ⟨markExact,oldPosition⟩ := partition.charged_plain_position_at_first_mark R i order par originalBand j
      ⟨c,inRoom⟩ atoms l admitted
    have oldNominal : SlowPair J b c ξ O (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) nominal := by
      have form := gauss i c hc j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t (d:ℝ)
      have scaled : (h^par.β)∈Icc (0:ℝ) 1 :=
        ⟨(Real.rpow_pos_of_pos site.positive _).le,Real.rpow_le_one site.positive.le site.small par.beta_pos.le⟩
      have d1 : (d:ℝ)≤1 := (clock.trans (Real.sqrt_le_sqrt
        (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le))).trans_eq (by norm_num)
      have frequency : mark.frequency=ξ := by
        simp only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,ξ] <;> rfl
      have read := charged_gaussian_position_slow_pair J d c (h^par.β) floor cap lower scaled d1 mark
        rfl form.2 form.1 (old.realPosition θ∘(e.symm:X→M)) (old.imagPosition θ∘(e.symm:X→M)) O (by
          intro y hy
          have hyT := N.inside (P.inDomain (obs hy))
          simpa only [Function.comp_apply,amp,oldG,
            show (groundParameterMenu n floor cap lower).cutoff=(oldG.menu j).cutoff from (cutEq i).symm]
            using oldPosition y hyT)
      simpa only [frequency,nominal] using read
    refine ⟨oldPosition,oldNominal,?_⟩
    have sameScene : PhysicalSourceRowGeometry N.stress site.σ
        (site.reference∘((site.chart (owner i.val)).symm:X→M)) N.frame
        (fun _ : X↦ContinuousLinearMap.id ℝ (E qFrame)) O (Metric.closedBall c (u:ℝ))
        u u (need+2) cG G₀ R₀ R_B 2 1 := by
      rw [(R i.val).tensor_eq]
      exact geo
    obtain ⟨F,H,plainF,plainH,placed,plain,projection⟩ := partition.place_first_material_return R i par order ℓ need
      (need+2) h1 j ⟨c,inRoom⟩ d atoms l A B a z O (Metric.closedBall c (u:ℝ))
      Metric.isOpen_ball obs (isCompact_closedBall _ _) inside χwide sameScene
    let bill := solution 0*h^(-par.η)*((b:ℝ)^3*initial)
    have bNN : 0≤bill := by dsimp only [bill]; exact mul_nonneg
      (mul_nonneg (paid 0).1 (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (pow_nonneg b.property.le _) init)
    have paidStart : RegisteredProfileCosts (grade 0) 0 (A 0) 0 (a 0) (z 0) bill := by
      simpa only [Fin.val_zero,registeredFineValues,zero,bill] using profiles 0 0 (Nat.zero_le _)
    have sameStart : ∀ y:X,A 0 y=registeredPrimaryScale b*
        (physicalSchwartzChirp 2 0 mark.chirp y*(Real.exp (-mark.damping y y):ℂ)) := by
      simpa only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,Q,chirp,H₀] using start
    have pStart : RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame idn e O (χ 0)
        (ordinaryReturnCovectors c b rightMark carrier (A 0) 0 (a 0) (z 0)) carrier 0 0 plainF plainH := by
      simpa only [zero] using plain.2.2.2.2
    have startMatch := ReachedGaussianPartition.paid_plain_first_position_match par enterMatch (matchPay qFrame Unit)
      ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos p
      phase wave source.1 enterMatchAt R partition i order ℓ (grade 0) need pTail moments j ⟨c,inRoom⟩
      atoms l originalBand admitted (cutEq i) u width clock narrow Metric.isOpen_ball (observed i.val) obs
      (inside.trans obs) (need+2) (by omega) rowFee inverseFee Bmatch floor cap lower (purchased i)
      oneMatch invMatch gradMatch feeMatch capMatch cutMatch (gauss i) (A 0) (a 0) (z 0) plainF plainH
      bill bNN (freq.trans freqMatch) (right.trans rightMatch) paidStart sameStart startPrice pStart
    have first : ∀ y∈O,
        ‖plainF (e.symm y)-old.realPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
        ‖plainH (e.symm y)-old.imagPosition θ (e.symm y)‖≤firstCost*(d:ℝ)^2*h^(blockExponent stage/1024) := by
      simpa only [(R i.val).tensor_eq,firstCost] using startMatch
    have defect : ∀ y∈O,
        ‖F 0 (e.symm y)-α y • plainF (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) ∧
        ‖H 0 (e.symm y)-α y • plainH (e.symm y)‖≤projectionCost*(d:ℝ)^2*h^(blockExponent stage/1024) := by
      let cov := ordinaryReturnCovectors c b rightMark carrier (A 0) (B 0) (a 0) (z 0)
      let f := fun y:X↦χ 0 y • (cov y).1
      let g := fun y:X↦χ 0 y • (cov y).2
      let T₀:=solution 0*initial*h^(-par.η)
      have payA : RegisteredProfileCosts (grade 0) 0 (A 0) (B 0) (a 0) (z 0) ((b:ℝ)^3*T₀) := by
        have eq : (b:ℝ)^3*T₀=bill := by dsimp only [T₀,bill]; ring
        simpa only [zero,eq] using paidStart
      have βp : 0<h^par.β := Real.rpow_pos_of_pos site.positive _
      have β1 : h^par.β≤1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
      obtain ⟨_,_,_,reg,paidχ,_,_,_,_,_⟩ :=
        (history_fine_masks n ℓ need).choose_spec.2 (fun _↦grade 0) (fun _↦hgrades 0 (by omega))
          c d (h^par.β) βp β1
      obtain ⟨uw,_,bought⟩ := partition.owner_amplitude_forcing_jet R (u:ℝ) bumps scaleSmall (need+1) i
      have sameWidth : (⟨(u:ℝ),uw⟩ : {v:ℝ // 0<v})=u := Subtype.ext rfl
      rw [sameWidth] at bought
      have phase := (history_carrier_smooth d c ξ).contDiffOn (s:=O)
      have sm := ordinaryReturnCovectors_smooth c (b:ℝ) rightMark carrier (A 0) (B 0) (a 0) (z 0) phase
      obtain ⟨_,_,frameJet⟩ := (purchased i).2 u roomFit O obs
      intro y hy
      have hr : ‖N.frame y‖≤2 :=
        by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
          frameJet.2 0 (Nat.zero_le _) y hy
      have ha : DifferentiableAt ℝ α y := (bought.smooth.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt (by simp)
      have ampBound : ‖fderiv ℝ α y‖≤αCost (need+1)/(u:ℝ) := by
        apply (le_div_iff₀ u.property).2
        rw [mul_comm]
        have read : (u:ℝ)*‖fderiv ℝ α y‖ ≤
            materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1) := by
          simpa only [pow_one,norm_iteratedFDeriv_one] using
            bought.budget.2.2 1 (by omega : 1≤need+1) y trivial
        exact read.trans ampCost
      have freeF : DifferentiableAt ℝ f y :=
        (((reg 0).contDiffOn.smul sm.1).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
      have freeG : DifferentiableAt ℝ g y :=
        (((reg 0).contDiffOn.smul sm.2).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
      have unit : ‖carrier y‖≤1 := (materialIntegerPhase_unit _ _ _ y).le
      obtain ⟨rawF,rawG⟩ := first_material_raw_covector_position c b rightMark (χ 0) (A 0) (B 0) (a 0) (z 0) carrier
        Metric.isOpen_ball le_rfl unitB right (paidχ 0 O) payA y hy unit
      have expand : (‖Complex.reCLM‖+‖Complex.imCLM‖)*
          (registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(b:ℝ)^4*T₀)
          =startupSlot*((b:ℝ)^4*h^(-par.η)) := by dsimp only [T₀,startupSlot]; ring
      have priceF : ‖f y‖≤startupSlot*((b:ℝ)^4*h^(-par.η)) := rawF.trans_eq expand
      have priceG : ‖g y‖≤startupSlot*((b:ℝ)^4*h^(-par.η)) := rawG.trans_eq expand
      have raw := (purchased i).section_at (obs hy)
      have sameRow : N.row y = physicalMaterialShapeRow N.stress site.σ G N.frame idn y :=
        normalChart_physical_shape N y (P.inDomain (obs hy))
          (sameScene.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
      have invAt : ‖metricRowRightInverse (N.metric c) (physicalMaterialShapeRow N.stress site.σ G N.frame idn y)‖≤
          max 0 inverseFee := by
        rw [←sameRow,congrFun (R i.val).metric_eq c]
        exact raw.2.trans (le_max_right _ _)
      have payF := registeredSlotVector_first_material_price par site.positive h1 angle d u unitB gainWidth
        N.stress (N.metric c) site.σ G N.frame α f y ha freeF 2 (max 0 inverseFee)
        (αCost (need+1)) startupSlot (by norm_num) (le_max_left _ _) (αNN _) slotNN hr ampBound priceF invAt
      have payG := registeredSlotVector_first_material_price par site.positive h1 angle d u unitB gainWidth
        N.stress (N.metric c) site.σ G N.frame α g y ha freeG 2 (max 0 inverseFee)
        (αCost (need+1)) startupSlot (by norm_num) (le_max_left _ _) (αNN _) slotNN hr ampBound priceG invAt
      have newRead := (placed (0:Fin (ℓ+1))).2.2.2.2.1
      have base := plain.2.2.2.2
      have fNew := newRead.1 hy
      have hNew := newRead.2 hy
      have fBase := base.1 hy
      have hBase := base.2 hy
      change F 0 (e.symm y)=_ at fNew
      change H 0 (e.symm y)=_ at hNew
      change plainF (e.symm y)=_ at fBase
      change plainH (e.symm y)=_ at hBase
      rw [fNew,hNew,fBase,hBase]
      simpa only [weighted,firstMaterialHistoryMask,if_pos rfl,Fin.val_zero,mul_smul,cov,f,g,
        Pi.zero_apply,smul_zero,sub_zero,zero_add,(R i.val).tensor_eq,projectionCost] using And.intro payF payG
    have billVisits : ∀ q:Fin (ℓ+1),SlowPair J b c ξ O (F q.val∘(e.symm:X→M)) (H q.val∘(e.symm:X→M))
        (lift*revisitBill par fee solution h initial q) := by
      simpa only [lift,(R i.val).tensor_eq] using partition.paid_material_return_slow_pairs R i par J (need+2)
        need velOrder grade hiOrder hgrades order j ⟨c,inRoom⟩ atoms l d u wideB unitB bumps scaleSmall
        fee solution initial (fun p↦(paid p).1.trans (paid p).2) (fun p↦(paid p).1) init
        (α₀^2) (max L₀ 1) ((∑ k:Fin qFrame,‖physicalNormalColumnRead N.stress k‖)*rowFee)
        (1+inverseFee) 2 1 (128*(u:ℝ)) 1 rowFee inverseFee ν V (sq_pos_of_pos αpos)
        (zero_le_one.trans (le_max_right _ _)) roomFit Metric.isOpen_ball obs Subset.rfl (purchased i)
        A B a z F H freq right fastGeo profiles (fun p↦(placed p).2.2.2.2.1)
    have placedBase (p:Fin (ℓ+1)) :=
      And.intro (placed p).1 (And.intro (placed p).2.1 (And.intro (placed p).2.2.1
        (And.intro (placed p).2.2.2.1 (placed p).2.2.2.2.1)))
    have signed (y:X) (hy:y∈O) (u v:X) (q:K) :
        let t := N.stress.symm (symmetricSquareProduct X u v)
        let read := fun f:M→Y↦quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference f) y
        metricKernelProjection (N.metric y) (N.row y) t=
          metricKernelProjection (N.metric y) (N.row y) q.val →
        (∑ p:Fin (ℓ+1),(read (F p.val):ℂ)+Complex.I*(read (H p.val):ℂ)) =
          -(2:ℂ)*carrier y*src (Fin.last (ℓ+1)) ((b:ℝ)⁻¹ • (y-c)) q := by
      intro t read liftTest
      let y₀:=(b:ℝ)⁻¹ • (y-c)
      have zoom : c+(b:ℝ) • y₀=y := by
        dsimp only [y₀]
        rw [smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
        abel
      have regG : ContDiffAt ℝ ∞ G y := sameScene.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
      have rowEq : physicalMaterialShapeRow N.stress site.σ G N.frame idn y=N.row y :=
        (normalChart_physical_shape N y (P.inDomain (obs hy)) regG).symm
      have metricEq : N.metric c=N.metric y := by rw [congrFun (R i.val).metric_eq c,congrFun (R i.val).metric_eq y]
      have per (p:Fin (ℓ+1)) :
          (read (F p.val):ℂ)+Complex.I*(read (H p.val):ℂ)=
            (2:ℂ)*carrier y*((weighted p.val y:ℂ)*src p.castSucc y₀ q-src p.succ y₀ q) := by
        have row := (placed p).2.2.2.2.2 y hy u v
        dsimp only at row
        rw [rowEq,metricEq,liftTest] at row
        have step := evolves p y₀ q
        dsimp only at step
        rw [zoom] at step
        dsimp only [carrier,doubleVisitPhase] at row ⊢
        rw [row,step]
        ring
      have terminal := native_material_cut_telescope ℓ weighted c b src srcZero srcSupport nested y₀ q
      rw [zoom] at terminal
      simp_rw [per]
      rw [←Finset.mul_sum,terminal]
      ring
    let Π := fun x↦metricKernelProjection (N.metric x) (N.row x)
    have sameΠ (y:X) (hy:y∈O) :
        Π y=metricKernelProjection met (physicalMaterialShapeRow j₀ site.σ G N.frame idn y) := by
      have localRow := normalChart_physical_shape N y (P.inDomain (obs hy))
        (geo.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
      change metricKernelProjection (N.metric y) (N.row y)=_
      rw [congrFun (R i.val).metric_eq y,localRow,(R i.val).tensor_eq]
    have boughtProjection := projectBuy u uUnit site.σ cG G₀ 2 1 G N.frame idn O K₀ Metric.isOpen_ball inside geo
    have Pjet : ForcingJet (need+1) u O K₀ Π projectFee :=
      ForcingJet.congr Metric.isOpen_ball inside boughtProjection.1 sameΠ
    have Djet : ForcingJet (need+2) u O K₀ (fderiv ℝ Π) derFee :=
      ForcingJet.congr Metric.isOpen_ball inside boughtProjection.2 (fun y hy↦
        ((show EqOn Π (fun x↦metricKernelProjection met
          (physicalMaterialShapeRow j₀ site.σ G N.frame idn x)) O from sameΠ).eventuallyEq_of_mem
            (Metric.isOpen_ball.mem_nhds hy)).fderiv_eq)
    have Πsize := native_return_projection_window u c Metric.isOpen_ball inside Π projectFee derFee
      (need+1) Pjet Djet projectSmall
    have fullSigned (y:X) (hy:y∈K₀) (u v:X) :
        let t := N.stress.symm (symmetricSquareProduct X u v)
        let read := fun f:M→Y↦quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference f) y
        ∃ q:K,(q:S)=(nativeProjectionIntertwiner (Π c) (Π y)).inverse (Π y t) ∧
          (∑ p:Fin (ℓ+1),(read (F p.val):ℂ)+Complex.I*(read (H p.val):ℂ)) =
            -(2:ℂ)*carrier y*src (Fin.last (ℓ+1)) ((b:ℝ)⁻¹ • (y-c)) q := by
      intro t read
      have fixed (x:X):N.metric x=met := congrFun (R i.val).metric_eq x
      have cDomain : c∈N.domain := P.inDomain hc
      have yDomain : y∈N.domain := P.inDomain (obs (inside hy))
      have raw := native_return_center_kernel_lift met positive (N.row c) (N.row y)
        (N.onto c cDomain) (N.onto y yDomain)
      have hold := raw (by simpa only [Π,fixed] using Πsize y hy)
      obtain ⟨ker,test⟩:=hold.2.2 t
      let Q := (nativeProjectionIntertwiner (Π c) (Π y)).inverse (Π y t)
      have belongs : Q∈(N.row c).ker := by simpa only [Q,Π,fixed,ContinuousLinearMap.mem_ker] using ker
      refine ⟨⟨Q,belongs⟩,rfl,signed y (inside hy) u v ⟨Q,belongs⟩ ?_⟩
      simpa only [Q,Π,fixed] using test.symm
    refine ⟨F,H,plainF,plainH,placedBase,plain,first,defect,billVisits,signed,fullSigned,projection,?_⟩
    have sourceSeen : O⊆CenteredGaussianMenu.sourceInterior site (owner i.val) := by
      intro y hy
      apply sourceCollar i.val
      rw [roomWidth]
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).le.trans (by linarith only [u.property]))
    have keyFreq : ((powered.menu j).mark θ ((d:ℝ),c)).frequency=ξ := by
      change ((oldG.menu j).mark θ ((d:ℝ),c)).frequency=ξ
      rw [markExact]
      simp only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,ξ] <;> rfl
    have hLift : 0≤lift := by dsimp only [lift,registeredFineSlowLiftPrice]; exact abs_nonneg _
    have hNominal : 0≤nominal := by dsimp only [nominal]; positivity
    have hJac : 0≤jac := pow_nonneg (div_nonneg (step band).property.le d.property.le) _
    have βp : 0<h^par.β := Real.rpow_pos_of_pos site.positive _
    have β1:h^par.β≤1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
    obtain ⟨compactχ,_,rawThin,regχ,_,nestedχ,_,_,_,_⟩ :=
      (history_fine_masks n ℓ 0).choose_spec.2 (fun _↦0) (fun _↦le_rfl) c d (h^par.β) βp β1
    have ampReg : ContDiff ℝ ∞ α := ((partition.amplitude_data R).2.2.1 i).1
    obtain ⟨supportWeighted,_,_,_,_⟩ := first_material_history_mask_receipts α χ ampReg regχ compactχ
      (fun p↦(χwide p).trans inside) ℓ nestedχ
    have thin (q:ℕ) : tsupport (weighted q)⊆Ksel :=
      (supportWeighted q).trans ((rawThin q).trans (charged_ground_thin_support c d βp))
    have dB : (d:ℝ)≤(b:ℝ) := by
      apply (sq_le_sq₀ d.property.le b.property.le).mp
      rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
      linarith only [sq_nonneg (d:ℝ)]
    have thinInside : Ksel⊆K₀ := by
      apply Metric.closedBall_subset_closedBall
      calc
        2*((d:ℝ)/(h^par.β))≤2*((b:ℝ)/(h^par.β)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dB βp.le) (by norm_num)
        _≤2*((u:ℝ)/8) := mul_le_mul_of_nonneg_left narrow (by norm_num)
        _≤(u:ℝ) := by linarith only [u.property]
    have target : O⊆e.target := fun y hy↦N.inside (P.inDomain (obs hy))
    have thinClosed : IsClosed (e.symm '' Ksel) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (e.continuousOn_symm.mono (thinInside.trans (inside.trans target)))).isClosed
    have narrowSlots (q:Fin (ℓ+1)) :
        tsupport (F q.val)⊆e.symm '' Ksel ∧ tsupport (H q.val)⊆e.symm '' Ksel := by
      have absent (y:X) (hy:y∈K₀) (outside:y∉Ksel) :
          F q.val (e.symm y)=0 ∧ H q.val (e.symm y)=0 := by
        have no : y∉tsupport (weighted q.val) := fun bad↦outside (thin _ bad)
        obtain ⟨r,i⟩ := slot_pair_off N.stress (N.metric c) site.σ G N.frame idn e O (weighted q.val)
          _ carrier (F q.val) (H q.val) (placed q).2.2.2.2
          (Metric.isOpen_ball.mem_nhds (inside hy)) no
        exact ⟨r.eq_of_nhds,i.eq_of_nhds⟩
      have squeeze (f:M→Y) (held:tsupport f⊆e.symm '' K₀)
          (dead:∀ y∈K₀,y∉Ksel→f (e.symm y)=0) : tsupport f⊆e.symm '' Ksel := by
        apply closure_minimal _ thinClosed
        intro x hx
        obtain ⟨y,hy,rfl⟩ := held (subset_tsupport _ hx)
        have yThin : y∈Ksel := by
          by_contra off
          exact hx (dead y hy off)
        exact ⟨y,yThin,rfl⟩
      exact ⟨squeeze _ (placed q).2.2.1 (fun y hy off↦(absent y hy off).1),
        squeeze _ (placed q).2.2.2.1 (fun y hy off↦(absent y hy off).2)⟩
    have result := partition.charged_return_atom_gram R i par angle originalBand order pLayer m ℓ densityFee
      j ⟨c,inRoom⟩ u bumps scaleSmall atoms l jac hJac admitted (cutEq i) floor cap lower (gauss i)
      fee solution (fun p↦(paid p).1.trans (paid p).2) (fun p↦(paid p).1) initial lift nominal firstCost projectionCost ν
      init hLift hNominal firstNN projectionNN Metric.isOpen_ball sourceSeen obs inside F H plainF plainH clock unitB
      narrow (by simpa only [keyFreq] using freq)
      (fun p↦⟨(placed p).1,(placed p).2.1,(narrowSlots p).1,(narrowSlots p).2⟩)
      (by simpa only [keyFreq] using oldNominal) (by simpa only [keyFreq] using billVisits) first defect
    obtain ⟨V,k,one,wave,fRead,iRead,suppF,suppH,gram⟩:=result
    refine ⟨V,k,one,wave,fRead,iRead,suppF,suppH,gram,?_⟩
    let O₀:=Metric.ball c (u:ℝ)
    have centerO:c∈O₀:=Metric.mem_ball_self u.property
    have body : O₀⊆K₀:=Metric.ball_subset_closedBall
    let qLift:=fun y↦(nativeProjectionIntertwiner (Π c) (Π y)).inverse.comp (Π y)
    have projected : ForcingJet m u O₀ O₀ Π projectFee :=
      ⟨Pjet.smooth.mono (body.trans inside),Pjet.budget.1.mono (body.trans inside),Pjet.budget.2.1,
        fun k hk x hx↦Pjet.budget.2.2 k (hk.trans (by have h:=hiOrder 0; have H:=hgrades 0 (by omega); dsimp only [J] at h; omega)) x (body hx)⟩
    have controls : ForcingJet m b O₀ O₀ qLift testFee := by
      have genuine := testBuy u Metric.isOpen_ball c centerO Π projected (fun y hy↦Πsize y (body hy))
      simpa only [max_eq_left ((div_le_one u.property).2 wideB),one_pow,one_mul] using
        genuine.change_width (v:=b) (le_refl m) (Subset.rfl : O₀⊆O₀) (Subset.rfl : O₀⊆O₀)
    have liftKer (y:X) (hy:y∈O₀) (t:S) : qLift y t∈(N.row c).ker := by
      have sameMet (x:X) : N.metric x=met := congrFun (R i.val).metric_eq x
      have raw := native_return_center_kernel_lift met positive (N.row c) (N.row y)
        (N.onto c (P.inDomain hc)) (N.onto y (P.inDomain (obs (inside (body hy)))))
      have cert:=raw (by simpa only [Π,sameMet] using Πsize y (body hy))
      simpa only [qLift,ContinuousLinearMap.comp_apply,Π,sameMet,ContinuousLinearMap.mem_ker] using (cert.2.2 t).1
    let dst:=src (Fin.last (ℓ+1))
    have paidTail := native_registered_terminal_prefix par angle fee feeNN h initial site.positive h1 init
    have dstPrice (l:ℕ) (hl:l≤m) : SchwartzMap.seminorm ℝ 0 l dst≤terminalBase*h^2 := by
      have horder : m≤grade (ℓ+1) := by
        have j:=hiOrder (ℓ+1)
        dsimp only [J] at j
        omega
      have good : (0,l)∈ordinaryNativeProfileRequest inverse action (grade (ℓ+1)) :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_Iic.mpr ⟨Nat.zero_le _,
          (hl.trans horder).trans (Nat.le_succ _)⟩))
      have read := sourceFee (Fin.last (ℓ+1)) 0 l good
      refine read.trans ((mul_le_mul_of_nonneg_left paidTail.2 (pow_nonneg b.property.le _)).trans ?_)
      exact mul_le_of_le_one_left (mul_nonneg terminalNN (sq_nonneg _)) (pow_le_one₀ b.property.le unitB)
    have terminal := native_registered_terminal_zoom (n:=n) m b c dst (terminalBase*h^2)
      (mul_nonneg terminalNN (sq_nonneg _)) dstPrice
    intro u' v' _ δ₀ read
    refine ⟨?_,?_⟩
    · let test:=N.stress.symm (symmetricSquareProduct X u' v')
      have rm : 0≤mag := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      let means : Fin (ℓ+1)→QuarticMeanField n M := fun p↦⟨F p.val,(placed p).1⟩
      have fieldEq : V.realField k=mag • (finiteNormalMean Finset.univ means).field := by
        rw [fRead,←Fin.sum_univ_eq_sum_range]
        simp only [finiteNormalMean,means,Finset.smul_sum]
      have signal (y:X) (hy:y∈O₀) :
          read y=Real.sqrt (mag^2)*(2*-(carrier y*dst ((b:ℝ)⁻¹ • (y-c)) ⟨qLift y test,liftKer y hy test⟩).re) := by
        have exactPath:=fullSigned y (body hy) u' v'
        obtain ⟨Q,Qeq,all⟩:=exactPath
        have same : Q=(⟨qLift y test,liftKer y hy test⟩:(N.row c).ker) :=
          Subtype.ext Qeq
        have all' : (∑ p:Fin (ℓ+1),(quarticPacketComponent e u' v'
            (linearStrain (I:=IM) site.σ site.reference (F p.val)) y:ℂ)+
              Complex.I*(quarticPacketComponent e u' v' (linearStrain (I:=IM) site.σ site.reference (H p.val)) y:ℂ)) =
            (-2:ℂ)*(carrier y*dst ((b:ℝ)⁻¹ • (y-c)) ⟨qLift y test,liftKer y hy test⟩) := by
          rw [same] at all
          exact all.trans (by dsimp only [dst]; ring)
        have signedReal := congrArg Complex.re all'
        rw [Real.sqrt_sq_eq_abs,abs_of_nonneg rm]
        change quarticPacketComponent e u' v' (linearStrain (I:=IM) site.σ site.reference (V.realField k)) y = _
        rw [fieldEq,primary_strain_smul site.reference _ (finiteNormalMean Finset.univ means).smooth]
        apply congrArg (fun r:ℝ↦mag*r)
        have sum := (finite_normal_mean_strain Finset.univ means site.reference site.σ).2
          (e.symm y) (inverseChartTangent e y u') (inverseChartTangent e y v')
        refine sum.trans ?_
        change (∑ p:Fin (ℓ+1),quarticPacketComponent e u' v'
          (linearStrain (I:=IM) site.σ site.reference (F p.val)) y) = _
        norm_num [Complex.re_sum,Complex.add_re,Complex.mul_re] at signedReal ⊢
        linarith only [signedReal]
      have measured := native_terminal_lift (N.row c).ker Metric.isOpen_ball c b unitB ξ ν freq test
        qLift (fun y hy↦liftKer y hy test) controls dst terminal read signal
      have width : (δ₀:ℝ)≤(b:ℝ)^2 := pow_le_pow_left₀ d.property.le dB 2
      have retune := measured.change_width (v:=δ₀) (le_rfl : m≤m) (Subset.rfl : O₀⊆O₀) (Subset.rfl : O₀⊆O₀)
      have fit : (δ₀:ℝ)/(b:ℝ)^2≤1 := (div_le_one (sq_pos_of_pos b.property)).mpr width
      simp only [max_eq_left fit,one_pow,one_mul,Real.sqrt_sq_eq_abs,abs_of_nonneg rm] at retune
      have normed : ‖test‖≤‖nativeStressTestProduct j₀‖*(‖u'‖*‖v'‖) := by
        simpa only [test,(R i.val).tensor_eq] using native_stress_test_bound j₀ u' v'
      apply retune.increase
      calc
        _ = (mag*(unsignedCost*h^2))*‖test‖ := by dsimp only [unsignedCost,phaseFee]; ring
        _ ≤ (mag*(unsignedCost*h^2))*(‖nativeStressTestProduct j₀‖*(‖u'‖*‖v'‖)) :=
          mul_le_mul_of_nonneg_left normed (mul_nonneg rm (mul_nonneg unsignedNN (sq_nonneg _)))
        _ = _ := by dsimp only [signCost]; ring
    · have aggregate := slow_visits par angle fee solution feeNN (fun q↦(paid q).1) initial lift init hLift
        site.positive h1 e F H b c ξ Metric.isOpen_ball billVisits
      let base := revisitBase par fee solution initial lift
      have raw := aggregate.2.1
      have mNN : 0≤mag := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have weight : ForcingJet (J+1) b O O (fun _↦mag) mag := by
        simpa only [Real.norm_eq_abs,abs_of_nonneg mNN] using
          (ForcingJet.const (N:=J+1) (ell:=b) (U:=O) (Z:=O) mag)
      have weightedPair := slowPair_material_scalar Metric.isOpen_ball (fun _↦mag) weight raw
      have fExact : (V.realField k ∘ (e.symm:X→M)) =
          (fun y↦mag • ((∑ p∈Finset.range (ℓ+1),F p) ∘ (e.symm:X→M)) y) := by
        rw [fRead]
        funext y
        simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
      have hExact : (V.imagField k ∘ (e.symm:X→M)) =
          (fun y↦mag • ((∑ p∈Finset.range (ℓ+1),H p) ∘ (e.symm:X→M)) y) := by
        rw [iRead]
        funext y
        simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
      have read := native_charged_slow_position (m+3) J (by dsimp only [J]; omega)
        b unitB c ξ ν freq Metric.isOpen_ball _ _ _ weightedPair
      have r := read.1
      rw [←fExact] at r
      have cost : (b:ℝ)^2*((2:ℝ)^(m+3)*(‖Complex.reCLM‖+‖Complex.imCLM‖)*movementPhase*
          ((2:ℝ)^(J+1)*mag*(base*h^(-par.η))))=(b:ℝ)^2*(mag*movementCost*h^(-par.η)) := by
        have same : base=core := by simp only [base,core,lift,liftFee,cut,gateFee,ampPrice,amplitudeFee]
        rw [same]
        dsimp only [movementCost,movementFactor]
        ring
      exact ⟨r.smooth.mono (body.trans inside),r.budget.1.mono (body.trans inside),
        by rw [←cost]; exact r.budget.2.1,fun p hp y hy↦(r.budget.2.2 p hp y (body.trans inside hy)).trans_eq cost⟩


  refine ⟨paidNodes,?_⟩
  intro band originalBand h d b Station Address c atoms jac U keep support amp cut lift A scale total H budget admitted ampPaid intensity reserve spatial
  have hp:0<h := site.positive
  have βp : 0<h^par.β := Real.rpow_pos_of_pos hp _
  have β1 : h^par.β≤1 := Real.rpow_le_one hp.le site.small par.beta_pos.le
  have dw : (d:ℝ)≤Real.sqrt (h^blockExponent stage) := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp site.small
    rcases originalBand with same|same
    · rw [same]
    · rw [same]
      linarith only [par.beta_pos]
  have ds : (d:ℝ)≤(b:ℝ) := by
    apply (sq_le_sq₀ d.property.le b.property.le).mp
    rw [show (b:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    linarith only [sq_nonneg (d:ℝ)]
  have d2 : (b:ℝ)≤2*(d:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have sqrtEq : Real.sqrt (h^blockExponent stage)=h^(blockExponent stage/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1 <;> ring
  have thinEntered : h≤enterThin :=
    (((he.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have thin := thinPay h b u hp thinEntered
    (d2.trans (mul_le_mul_of_nonneg_left (dw.trans_eq sqrtEq) (by norm_num))) width
  have fit : (b:ℝ)≤(u:ℝ) :=
    ((le_div_iff₀ βp).mpr (mul_le_of_le_one_right b.property.le β1)).trans
      (thin.trans (by linarith only [u.property]))
  have thinRad : 2*((d:ℝ)/(h^par.β))≤(u:ℝ) :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ds βp.le) (by norm_num : (0:ℝ)≤2)).trans
      (mul_le_mul_of_nonneg_left thin (by norm_num))).trans (by linarith only [u.property])
  have mesh : (step band:ℝ)≤(d:ℝ) := by
    rw [spacing]
    exact mul_le_of_le_one_right d.property.le β1
  have cActive (a:Station) : c a∈(R a.1.val).active :=
    ((partition.buffer a.1.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step band) _).mp a.2.2.property)).1
  have roomRead (a:Station) (ha:keep a) :
      Metric.closedBall (c a) (2*((d:ℝ)/(h^par.β)))⊆
        CenteredGaussianMenu.sourceInterior site (owner a.1.val) := by
    intro y hy
    have a0:=Metric.mem_closedBall.mp ha
    have t0:dist y (c a)≤(u:ℝ):=(Metric.mem_closedBall.mp hy).trans thinRad
    apply sourceCollar a.1.val
    rw [roomWidth]
    exact Metric.mem_closedBall.mpr ((dist_triangle y (c a) (R a.1.val).center).trans
      (by linarith only [a0,t0,u.property]))
  have target (a:Station) (ha:keep a) :
      Metric.closedBall (c a) (2*((d:ℝ)/(h^par.β)))⊆(site.chart (owner a.1.val)).target :=
    fun y hy↦(interior_subset (roomRead a ha hy)).1
  have owned (a:Address) : support a.1⊆site.window (owner a.1.1.val) := by
    by_cases ha:keep a.1
    · rw [support,if_pos ha]
      rintro _ ⟨y,hy,rfl⟩
      exact (interior_subset (roomRead a.1 ha hy)).2
    · simpa only [support,if_neg ha] using (empty_subset (site.window (owner a.1.1.val)))
  have close (a:Address) : IsClosed (support a.1) := by
    by_cases ha:keep a.1
    · rw [support,if_pos ha]
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((site.chart (owner a.1.1.val)).continuousOn_symm.mono (target a.1 ha))).isClosed
    · simpa only [support,if_neg ha] using (isClosed_empty : IsClosed (∅:Set M))
  let prim := fun a:Station↦partition.chargedBandPrimary R order pLayer densityFee par originalBand a.1 a.2.1 d jac (c a)
  have regular (a:Address) : ContMDiff IM 𝓘(ℝ,Y) ∞ ((U a.1).imagField a.2) :=
    ((atoms a.1).positions (prim a.1)).imagSmooth a.2
  have previous (a:Address) :
      tsupport ((U a.1).realField a.2)⊆support a.1 ∧ tsupport ((U a.1).imagField a.2)⊆support a.1 := by
    by_cases ha:keep a.1
    · let j:=a.1.2.1
      let K:=partition.chargedGridBody R order par (x:=x band) hp a.1.1 j (c a.1)
      have law := partition.charged_grid_position_body R order pLayer densityFee par originalBand hp
        a.1.1 j (admitted a.1) (c a.1) (cActive a.1) jac (atoms a.1) a.2
      have thinK : K⊆Metric.closedBall (c a.1) (2*((d:ℝ)/(h^par.β))) := by
        intro y hy
        have active : y∈primaryCutoffBody (fun v:X↦(R a.1.1.val).ground.cut ((h^par.β) • v)) (c a.1) d:=hy.1
        rw [cutEq] at active
        exact charged_ground_thin_support (c a.1) d βp active
      rw [support,if_pos ha]
      exact ⟨law.2.2.1.trans (image_mono thinK),law.2.2.2.1.trans (image_mono thinK)⟩
    · have off := partition.far_charged_material_return_zero R a.1.1 order pLayer ℓ densityFee par originalBand
        site.small u bumps scaleSmall a.1.2.1 (cutEq a.1.1) (admitted a.1) (c a.1) (cActive a.1)
        jac (atoms a.1) a.2 thin ha
      change tsupport (((atoms a.1).positions (prim a.1)).realPosition a.2)⊆_ ∧
        tsupport (((atoms a.1).positions (prim a.1)).imagPosition a.2)⊆_
      rw [off.1,off.2,tsupport_zero,tsupport_zero]
      exact ⟨empty_subset _,empty_subset _⟩
  let atomMass := fun a:Address↦(atoms a.1).weight a.2 *
    (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*
      max 0 (partition.actualStrength R order pLayer densityFee a.1.1 a.1.2.1 d (c a.1)))
  have massPrice := partition.charged_return_mass_occupancy R par order pLayer densityFee densityFees u d
    (step band) bumps partitionWidth (ds.trans fit) mesh shape sheets counted massCap sheetCap lawPaid densityPaid
    densityOrder (fun i a k hk↦baseStrength i a k (hk.trans (by omega))) atoms keep target
  have massNN (a:Address):0≤atomMass a := massPrice.1 ⟨a.1,a.2⟩
  have amount (x:M) : (∑ a:Address with x∈support a.1,|atomMass a|)≤budget*h^(-(n:ℝ)*par.β) := by
    have read := massPrice.2.2 x
    rw [Finset.sum_filter,Fintype.sum_sigma] at read
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    exact read
  have hH : 0≤H := by
    dsimp only [H,visitOrderMass,visitGramPrice]
    positivity
  have actual (a:Address) : ∃ (W:QuarticWeight n M) (k:Fin W.count),
        W.count=1 ∧ W.wavelength k=(d:ℝ)^2 ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField k) ∧
        tsupport (W.realField k)⊆support a.1 ∧ tsupport (W.imagField k)⊆support a.1 ∧
        let e:=site.chart (owner a.1.1.val)
        ForcingJet m b e.target (e '' support a.1)
          (chartTensorField e (gramChange (W:=U a.1) (U:=W) a.2 k)) (atomMass a*(H*h^incomingExponent par)) ∧
        (∃ O:Set X,IsOpen O ∧ (∀ y∈support a.1,e y∈O) ∧
           ∀ u' v':X,ForcingJet m (⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩:{v:ℝ // 0<v}) O O
             (quarticPacketComponent e u' v' (linearStrain (I:=IM) site.σ site.reference (W.realField k)))
             (Real.sqrt (atomMass a)*(signCost*h^2*(‖u'‖*‖v'‖))) ∧
           ForcingJet (m+3) ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ O O (W.realField k∘(e.symm:X→M))
             ((b:ℝ)^2*(Real.sqrt (atomMass a)*movementCost*h^(-par.η)))) := by
    by_cases ha:keep a.1
    · have read := paidNodes band a.1.1 ((Fintype.equivFin _) a.1.2) a.2
      dsimp only at read
      simp only [Equiv.symm_apply_apply] at read
      obtain ⟨src,A₀,B₀,a₀,z₀,srcZero,zero,start,srcSupport,nested,wideB,unitB,startPrice,χwide,readback,evolves,
        sourceFee,profiles,oldPosition,oldPair,F,Gvisit,plainF,plainH,placed,plain,first,defect,billVisits,signed,fullSigned,projection,
        V,k,count,wave,rf,ifield,suppR,suppI,gram,signedJet⟩ := read ha (admitted a.1) ampPaid
      have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField k) := by
        rw [ifield]
        exact ContMDiff.sum (fun t ht↦((placed ⟨t,Finset.mem_range.mp ht⟩).2.1).const_smul _)
      have gainEq : (Real.sqrt ((atoms a.1).weight a.2)*
          Real.sqrt (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*
            max 0 (partition.actualStrength R order pLayer densityFee a.1.1 a.1.2.1 d (c a.1))))^2=atomMass a := by
        rw [mul_pow,Real.sq_sqrt ((atoms a.1).positive a.2).le,Real.sq_sqrt]
        · rfl
        · dsimp only [jac]; positivity
      refine ⟨V,k,count,wave,smooth,?_,?_,?_⟩
      · simpa only [support,if_pos ha] using suppR
      · simpa only [support,if_pos ha] using suppI
      · refine ⟨?_,?_⟩
        · rw [gainEq] at gram
          simpa only [support,if_pos ha,prim,U,H,scale,total,atoms,c,jac] using gram
        · refine ⟨Metric.ball (c a.1) (u:ℝ),Metric.isOpen_ball,?_,?_⟩
          · intro y hy
            rw [support,if_pos ha] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            rw [(site.chart (owner a.1.1.val)).right_inv (target a.1 ha hx)]
            have narrow : 2*((d:ℝ)/(h^par.β))<(u:ℝ) := by
              have bound:=mul_le_mul_of_nonneg_left
                ((div_le_div_of_nonneg_right ds βp.le).trans thin) (by norm_num : (0:ℝ)≤2)
              linarith only [bound,u.property]
            exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt narrow)
          · intro u' v'
            have mg : 0≤Real.sqrt ((atoms a.1).weight a.2)*
                Real.sqrt (jac*((R a.1.1.val).packet.density a.1.2.1:ℝ)*
                  max 0 (partition.actualStrength R order pLayer densityFee a.1.1 a.1.2.1 d (c a.1))) :=
              mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            have same := congrArg Real.sqrt gainEq
            rw [Real.sqrt_sq_eq_abs,abs_of_nonneg mg] at same
            simpa only [same,atoms,c,jac] using signedJet u' v'
    · let V : QuarticWeight n M := ⟨1,0,fun _↦0,fun _↦0,contMDiff_const,fun _↦contMDiff_const,fun _↦(d:ℝ)^2⟩
      let k:Fin V.count:=0
      have ns : tsupport (V.realField k)⊆support a.1 ∧ tsupport (V.imagField k)⊆support a.1 := by
        simp only [V,tsupport_zero,empty_subset,and_self]
      let e:=site.chart (owner a.1.1.val)
      have he : e∈maximalAtlas IM ∞ M :=
        nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner a.1.1.val)) (site.center _) site.scale
      have state := gram_change_chart a.2 k (regular a) (show ContMDiff IM 𝓘(ℝ,Y) ∞ (V.imagField k) from contMDiff_const)
        e he (support a.1) (close a) (previous a) ns
      let val:=chartTensorField e (gramChange (W:=U a.1) (U:=V) a.2 k)
      have nn : 0≤atomMass a*(H*h^incomingExponent par) :=
        mul_nonneg (massNN a) (mul_nonneg hH (Real.rpow_nonneg hp.le _))
      refine ⟨V,k,rfl,rfl,contMDiff_const,ns.1,ns.2,⟨state.1,state.1.of_le (by simp),nn,?_⟩,?_⟩
      · intro q hq z hz
        exfalso
        simpa only [support,if_neg ha,Set.image_empty,Set.mem_empty_iff_false] using hz
      · refine ⟨e.target,e.open_target,?_,?_⟩
        · intro y hy
          exfalso
          simpa only [support,if_neg ha,Set.mem_empty_iff_false] using hy
        · intro u' v'
          refine ⟨?_,?_⟩
          · have zero : linearStrain (I:=IM) site.σ site.reference (V.realField k)=0 := by
              funext x; ext a b
              have vel : actualVelocity (I:=IM) (V.realField k) x=0 := by
                simp [actualVelocity,V,Pi.zero_def,mfderiv_const]
              simp [linearStrain,vel]
            rw [zero]
            simpa only [quarticPacketComponent,Pi.zero_apply,ContinuousLinearMap.zero_apply] using
              (ForcingJet.zero (N:=m) (ell:=⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩)
                (U:=e.target) (Z:=e.target) (V:=ℝ)).increase
                  (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg signNN (sq_nonneg _))
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
          · have zero : (V.realField k∘(e.symm:X→M))=(0:X→Y) := rfl
            rw [zero]
            exact (ForcingJet.zero (N:=m+3) (ell:=⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩)
              (U:=e.target) (Z:=e.target) (V:=Y)).increase
                (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) moveNN)
                  (Real.rpow_nonneg hp.le _)))
  choose replacement slot exactCount exactWave imagSmooth realSupport imagSupport bound using actual
  have rows (a:Address) := (bound a).1
  refine ⟨replacement,slot,imagSmooth,fun a↦⟨exactCount a,exactWave a,realSupport a,imagSupport a⟩,?_⟩
  have actualSigns : ∃error:L→X→Address→ℝ,
      (∀ o z,z∈site.obs o → |Real.sqrt h|*(∑ a,error o z a)≤h^(17/8:ℝ)/2) ∧
      ∀ o z,z∈site.obs o → ∀ k≤m,∀ a u' v',
        Nonempty (QuarticComponentJet
          (quarticPacketComponent (site.chart o) u' v'
            (linearStrain (I:=IM) site.σ site.reference ((replacement a).realField (slot a))))
          z k site.δ (error o z a*(‖u'‖*‖v'‖))) := by
    let error := fun (o:L) (z:X) (a:Address)↦
        if (site.chart o).symm z∈support a.1 then
          ownerFee*(Real.sqrt (atomMass a)*(signCost*h^2)) else 0
    refine ⟨error,?_,?_⟩
    · intro o z hz
      let x:=(site.chart o).symm z
      let active:=Finset.univ.filter fun a:Address↦x∈support a.1
      have count := partition.charged_return_atom_count R par u d (step band) bumps partitionWidth
        (spacing band) sheets slots counted (thinRad) (fun a↦decide (keep a))
        (fun a h↦target a (of_decide_eq_true h)) x
      have cc : (active.card:ℝ)≤countFee*h^(-2*((n:ℝ)*par.β)) := by
        simpa only [active,keep,support,x,countFee,decide_eq_true_eq,neg_mul,mul_assoc] using count
      have total : (∑ a∈active,|atomMass a|)≤occupancyFee*h^(-((n:ℝ)*par.β)) := by
        simpa only [active,occupancyFee,budget,mul_assoc,neg_mul] using amount x
      have cs := charged_return_sqrt_mass active atomMass massNN h ((n:ℝ)*par.β)
        occupancyFee countFee hp site.small (mul_nonneg (Nat.cast_nonneg n) par.beta_pos.le)
        massPrice.2.1 (by positivity) cc total
      have eq : (∑ a:Address,error o z a)=ownerFee*signCost*h^2*
          (∑ a∈active,Real.sqrt (atomMass a)) := by
        rw [Finset.mul_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [error,x]
        split <;> ring
      rw [eq]
      have pay := mul_le_mul_of_nonneg_left cs
        (mul_nonneg (mul_nonneg ownerNN signNN) (sq_nonneg h))
      calc
        _≤ |Real.sqrt h|*(ownerFee*signCost*h^2*
              (Real.sqrt (countFee*occupancyFee)*h^(-2*((n:ℝ)*par.β)))) :=
          mul_le_mul_of_nonneg_left pay (abs_nonneg _)
        _= |Real.sqrt h|*(signedTotal*h^2*h^(-2*((n:ℝ)*par.β))) := by dsimp only [signedTotal]; ring
        _≤_ := paySigns h hp (basicEnter.trans (min_le_right _ _))
    · intro o z hz k hk a u' v'
      obtain ⟨O,op,seen,charge⟩:=(bound a).2
      have exponentFit : site.δ≤(d:ℝ)^2 := by
        change h^(blockExponent stage+2*par.β)≤(Real.sqrt (h^(x band)))^2
        rw [Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
        apply Real.rpow_le_rpow_of_exponent_ge hp site.small
        rcases originalBand with same|same
        · rw [same]; linarith only [par.beta_pos]
        · rw [same]
      have bodyPrice (v w:X) :
          ForcingJet m (⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩:{v:ℝ // 0<v}) O O
            (quarticPacketComponent (site.chart (owner a.1.1.val)) v w
              (linearStrain (I:=IM) site.σ site.reference ((replacement a).realField (slot a))))
            ((Real.sqrt (atomMass a)*(signCost*h^2))*(‖v‖*‖w‖)) := by
        simpa only [mul_assoc] using (charge v w).1
      have priceNN : 0≤Real.sqrt (atomMass a)*(signCost*h^2) := by positivity
      have row := native_charged_observed_strain site (owner a.1.1.val) ((replacement a).realField (slot a))
        ((replacement a).realSmooth (slot a)) (support a.1) (realSupport a) (owned a) O seen m
        ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩ exponentFit
        (Real.sqrt (atomMass a)*(signCost*h^2)) priceNN bodyPrice o z hz k hk u' v'
      simpa only [error,ownerFee] using row

  have actualMotion : ∃move:L→X→Address→ℝ,
      (∀ o z,z∈site.obs o→|Real.sqrt h|*(∑ a,move o z a)≤h^(1/2-1/40:ℝ)) ∧
      ∀ o z,z∈site.obs o→∀ a:Address,
        NativePacketBound (site.chart o) z (m+2) site.δ
          ((replacement a).realField (slot a)) (move o z a) := by
    let movePrice := fun (o:L) (z:X) (a:Address)↦
        if (site.chart o).symm z∈support a.1 then
          movementAtlas*(Real.sqrt (atomMass a)*movementCost*h^(-par.η)) else 0
    refine ⟨movePrice,?_,?_⟩
    · intro o z hz
      let x:=(site.chart o).symm z
      let active:=Finset.univ.filter fun a:Address↦x∈support a.1
      have count := partition.charged_return_atom_count R par u d (step band) bumps partitionWidth
        (spacing band) sheets slots counted thinRad (fun a↦decide (keep a))
        (fun a h↦target a (of_decide_eq_true h)) x
      have cc : (active.card:ℝ)≤countFee*h^(-2*((n:ℝ)*par.β)) := by
        simpa only [active,keep,support,x,countFee,decide_eq_true_eq,neg_mul,mul_assoc] using count
      have massPay : (∑ a∈active,|atomMass a|)≤occupancyFee*h^(-((n:ℝ)*par.β)) := by
        simpa only [active,occupancyFee,budget,mul_assoc,neg_mul] using amount x
      have cs := charged_return_sqrt_mass active atomMass massNN h ((n:ℝ)*par.β)
        occupancyFee countFee hp site.small (mul_nonneg (Nat.cast_nonneg n) par.beta_pos.le)
        massPrice.2.1 (by positivity) cc massPay
      have eq : (∑ a:Address,movePrice o z a)=movementAtlas*movementCost*h^(-par.η)*
          (∑ a∈active,Real.sqrt (atomMass a)) := by
        rw [Finset.mul_sum,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [movePrice,x]
        split <;> ring
      rw [eq]
      have factor : 0≤movementAtlas*movementCost*h^(-par.η) :=
        mul_nonneg (mul_nonneg chartNN moveNN) (Real.rpow_nonneg hp.le _)
      calc
        _≤|Real.sqrt h|*(movementAtlas*movementCost*h^(-par.η)*
          (Real.sqrt (countFee*occupancyFee)*h^(-2*((n:ℝ)*par.β)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cs factor) (abs_nonneg _)
        _=|Real.sqrt h|*(motionTotal*h^(-par.η)*h^(-2*((n:ℝ)*par.β))) := by
          dsimp only [motionTotal]; ring
        _≤_ := payMotion h hp (basicEnter.trans (min_le_right _ _))
    · intro o z hz a
      obtain ⟨O,op,seen,charge⟩:=(bound a).2
      have exponentFit : site.δ≤(d:ℝ)^2 := by
        change h^(blockExponent stage+2*par.β)≤(Real.sqrt (h^(x band)))^2
        rw [Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
        apply Real.rpow_le_rpow_of_exponent_ge hp site.small
        rcases originalBand with same|same
        · rw [same]; linarith only [par.beta_pos]
        · rw [same]
      have clockFit : site.δ≤(b:ℝ)^2 :=
        exponentFit.trans (pow_le_pow_left₀ d.property.le ds _)
      have clockOne : (b:ℝ)^2≤1 :=
        pow_le_one₀ b.property.le (fit.trans uUnit)
      have feeNonnegative : 0≤Real.sqrt (atomMass a)*movementCost*h^(-par.η) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) moveNN) (Real.rpow_nonneg hp.le _)
      have result := native_charged_observed_motion site (owner a.1.1.val) (m+2)
        ⟨(b:ℝ)^2,sq_pos_of_pos b.property⟩ clockOne clockFit ((replacement a).realField (slot a))
        ((replacement a).realSmooth (slot a)) (support a.1) (realSupport a) (owned a) O seen
        (Real.sqrt (atomMass a)*movementCost*h^(-par.η)) feeNonnegative ((charge 0 0).2) o z hz
      have same : nativeMotionAtlasPrice site (m+2)=movementAtlas := rfl
      rw [same] at result
      simpa only [movePrice,mul_assoc] using result

  have actualStageZero :
      QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt h) site.σ h site.δ 1 1
        {(chargedReturnedPrimary replacement slot).weight} := by
    obtain ⟨error,comparison,strain⟩ := actualSigns
    obtain ⟨move,movement,native⟩ := actualMotion
    exact charged_returned_primary_component site m replacement slot
      (fun a↦by rw [exactWave a]; exact (sq_pos_of_pos d.property).ne')
      move error native strain movement comparison
  have actualCover (phase':Key→M→ℝ) (wave':Key→ℝ) :
      let Q:=chargedReturnedPrimary replacement slot
      let ix:Fin Q.weight.count≃Address:=(Fintype.equivFin Address).symm
      ∃ cover : MixedPrimaryCover (site.withMaterialPhases phase' wave') Q,
        (∀ a,cover.primary a=Sum.inl a.val ∧
          cover.source a=owner (ix a).1.1.val ∧
          (site.chart (cover.source a)).symm '' cover.body a=support (ix a).1 ∧
          support (ix a).1⊆site.window (cover.source a) ∧
          ContMDiff IM 𝓘(ℝ,Y) ∞ (Q.weight.imagField a) ∧
          Q.weight.wavelength a=(d:ℝ)^2) ∧
        (cover.countRate:ℝ)=(((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n) ∧
        (cover.loss:ℝ)=2*(n:ℝ)*par.β := by
    intro Q ix
    let src := fun a:Fin Q.weight.count↦owner (ix a).1.1.val
    let body := fun a:Fin Q.weight.count↦if keep (ix a).1 then
      Metric.closedBall (c (ix a).1) (2*((d:ℝ)/(h^par.β))) else ∅
    have supportEq (a:Fin Q.weight.count) :
        (site.chart (src a)).symm '' body a=support (ix a).1 := by
      by_cases ha:keep (ix a).1
      · simp only [body,src,support,if_pos ha]
      · simp only [body,src,support,if_neg ha,Set.image_empty]
    let count : ℝ≥0 := countFee.toNNReal
    let loss : ℝ≥0 := (2*(n:ℝ)*par.β).toNNReal
    have countEq : (count:ℝ)=countFee :=
      Real.coe_toNNReal _ (by dsimp only [countFee]; positivity)
    have lossEq : (loss:ℝ)=2*(n:ℝ)*par.β :=
      Real.coe_toNNReal _ (by positivity)
    have countedCover (o:L) (z:X) :
        ((activeIntegerPacketModes site.chart src body o z).card:ℝ)≤
          (count:ℝ)*h^(-(loss:ℝ)) := by
      let used := activeIntegerPacketModes site.chart src body o z
      let native := Finset.univ.filter fun a:Address↦(site.chart o).symm z∈support a.1
      have mapEq : used.map ix.toEmbedding=native := by
        ext a
        constructor
        · intro ha
          obtain ⟨l,hl,rfl⟩:=Finset.mem_map.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          change (site.chart o).symm z∈support (ix l).1
          rw [←supportEq l]
          exact (Finset.mem_filter.mp hl).2
        · intro ha
          refine Finset.mem_map.mpr ⟨ix.symm a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,ix.apply_symm_apply a⟩
          change (site.chart o).symm z∈(site.chart (src (ix.symm a))).symm '' body (ix.symm a)
          rw [supportEq,ix.apply_symm_apply]
          exact (Finset.mem_filter.mp ha).2
      have cardEq : used.card=native.card := by rw [←mapEq,Finset.card_map]
      have original := partition.charged_return_atom_count R par u d (step band) bumps partitionWidth
        (spacing band) sheets slots counted thinRad (fun a↦decide (keep a))
        (fun a aTrue↦target a (of_decide_eq_true aTrue)) ((site.chart o).symm z)
      change (used.card:ℝ)≤_
      rw [cardEq,countEq,lossEq]
      simpa only [native,keep,support,countFee,decide_eq_true_eq,neg_mul,mul_assoc] using original
    let cover : MixedPrimaryCover (site.withMaterialPhases phase' wave') Q :=
      { source:=src, body:=body, primary:=fun a↦Sum.inl a.val
        closed:=fun a↦by
          change IsClosed ((site.chart (src a)).symm '' body a)
          rw [supportEq]
          exact close (ix a)
        realBody:=fun a↦by
          change tsupport (Q.weight.realField a)⊆(site.chart (src a)).symm '' body a
          rw [supportEq]
          exact realSupport (ix a)
        imagBody:=fun a↦by
          change tsupport (Q.weight.imagField a)⊆(site.chart (src a)).symm '' body a
          rw [supportEq]
          exact imagSupport (ix a)
        label:=fun _↦Or.inl rfl
        countRate:=count,loss:=loss,count:=fun o z _↦countedCover o z }
    refine ⟨cover,?_,countEq,lossEq⟩
    intro a
    exact ⟨rfl,rfl,supportEq a,owned (ix a),imagSmooth (ix a),exactWave (ix a)⟩
  refine ⟨?_,actualSigns,actualMotion,actualStageZero,actualCover⟩
  · have joined := charged_gram_owner_sum par angle m site (fun a:Address↦owner a.1.1.val) (fun a↦U a.1)
      replacement (fun a↦a.2) slot regular imagSmooth (fun a↦support a.1) close owned previous
      (fun a↦⟨realSupport a,imagSupport a⟩) b (fit.trans uUnit) atomMass massNN H budget hH massPrice.2.1 amount rows
    have exactGram (o:L) : let e:=site.chart o
        ForcingJet m b e.target (site.obs o)
          (fun z↦∑ a:Address,chartTensorField e
            (gramChange (W:=U a.1) (U:=replacement a) a.2 (slot a)) z)
          (commonCost*h^(3*blockExponent stage/8192)) := by
      simpa only [commonCost,occupancyFee,gramCost,returnFee,scalarFee,liftFee,gateFee,amplitudeFee,add_assoc] using joined o
    let eqFin (i:↥partition.labels) := Fintype.equivFin (partition.chargedGridIndex R i (step band))
    have admittedBook : ∀ i a,partition.admitsBand R order par (x band) h i a := by
      intro i a
      /- The original analytic positivity is on each sheet, not only the finite grid. -/
      exact bandAdmitted band i a
    have original := inventory.primary_return_on_registered_atoms_at_refinement_width (R:=R) par hp partition order pLayer densityOrder slots
      orderShape densityFee rate value mass ratePos εobs densityFees countedBook
      (fun y↦(trace y).to_unregistered) oldValues u bumps scaleSmall uUnit
      (fun k hk i a↦baseStrength i a k hk) (x band) originalBand admittedBook intensity
      (ds.trans fit) (step band) (spacing band) arity shape
      (fun i l↦packets band ⟨i,(eqFin i).symm l⟩) reserve joint oldJoint massOne site.small
      (by simpa only [show (1+32:ℝ)=33 by norm_num] using width) chartId chartCover spatial
    have spent := ((gate h hp enterSmall).2.2 0).2
    have oldPower : h^(9/8:ℝ)≤h^(3*blockExponent stage/8192) :=
      Real.rpow_le_rpow_of_exponent_ge hp site.small (by linarith only [blockExponent_le stage])
    have hδ : (Real.sqrt (h^(x band)))^2=h^(x band) :=
      Real.sq_sqrt (Real.rpow_nonneg hp.le _)
    let δ : {v:ℝ // 0<v}:=⟨h^(x band),Real.rpow_pos_of_pos hp _⟩
    have δd:(δ:ℝ)≤(d:ℝ) := by
      calc
        (δ:ℝ)=(d:ℝ)^2 := hδ.symm
        _≤(d:ℝ) := by
          rw [pow_two]
          exact mul_le_of_le_one_right d.property.le (ds.trans (fit.trans uUnit))
    have diagonalAtD : ∀ o:L,let e:=site.chart o
        let correction:=fun z↦∑ a:Address,chartTensorField e
          (gramChange (W:=U a.1) (U:=replacement a) a.2 (slot a)) z
        let old:=fun z↦∑ a:Station,(atoms a).diagonal
          (partition.chargedBandPrimary R order pLayer densityFee par originalBand a.1 a.2.1 d jac (c a)) e z
        let leading:=chartTensorField e site.demand.val-chartTensorField e
          (linearStrain (I:=IM) site.σ site.reference (partition.triangleMean R order pLayer densityFee d).field)
        ForcingJet m b e.target (site.obs o) correction (commonCost*h^(3*blockExponent stage/8192)) ∧
        ForcingJet m d e.target (site.obs o)
          (fun y↦leading y-∑ a:Address,bandGram (replacement a) (slot a) e y)
          (h^(blockExponent stage/4096)) := by
      intro o e correction old leading
      refine ⟨exactGram o,?_⟩
      have inside : site.obs o⊆e.target := fun y hy↦
        (interior_subset (observed_inside_physical_source site chart chartId chartCover o hy)).1
      have oldRead (y:X) : (∑i:↥partition.labels,∑l,(partition.radialSiteMomentAtoms R order i
            (arity i) (shape i) (packets band ⟨i,(eqFin i).symm l⟩)).diagonal
            (partition.chargedGridPrimary R order pLayer densityFee par originalBand i d (step band) l) e y)=old y := by
        dsimp only [old]
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro i _
        change (∑ l,(atoms ⟨i,(eqFin i).symm l⟩).diagonal (prim ⟨i,(eqFin i).symm l⟩) e y)=
          ∑ a,(atoms ⟨i,a⟩).diagonal (prim ⟨i,a⟩) e y
        exact (eqFin i).symm.sum_comp _
      have commonNN : 0≤commonCost := by
        by_contra! bad
        exact (not_lt_of_ge (exactGram o).budget.2.1) (mul_neg_of_neg_of_pos bad (Real.rpow_pos_of_pos hp _))
      have total : εobs*h^(9/8:ℝ)+2*εobs*h^(9/8:ℝ)+commonCost*h^(3*blockExponent stage/8192)≤
          h^(blockExponent stage/4096) := by
        calc
          _ ≤ (3*εobs+2*commonCost)*h^(3*blockExponent stage/8192) := by
            have x := mul_le_mul_of_nonneg_left oldPower entranceNN
            have y := mul_nonneg commonNN (Real.rpow_nonneg hp.le (3*blockExponent stage/8192))
            nlinarith only [x,y]
          _ ≤ _ := spent
      have actualDiagonal (y:X) : old y+correction y=∑ a:Address,bandGram (replacement a) (slot a) e y := by
        have oldGram : old y=∑ a:Address,bandGram (U a.1) a.2 e y := by
          dsimp only [old]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          unfold OriginalAngularAtoms.diagonal
          apply Finset.sum_congr rfl
          intro l _
          rfl
        have diff : correction y=∑ a:Address,(bandGram (replacement a) (slot a) e y-bandGram (U a.1) a.2 e y) := by
          simp only [correction,gram_change_formula,Pi.sub_apply]
        rw [oldGram,diff,Finset.sum_sub_distrib]
        abel
      let phys := fun z↦∑i:↥partition.labels,chartTensorField e
        (partition.integratedRoomTensor R order pLayer densityFee par originalBand i d).val z
      let nativeSample := fun z↦∑i:↥partition.labels,∑l,(partition.radialSiteMomentAtoms R order i
        (arity i) (shape i) (packets band ⟨i,(eqFin i).symm l⟩)).diagonal
        (partition.chargedGridPrimary R order pLayer densityFee par originalBand i d (step band) l) e z
      have sameClock:max 1 ((d:ℝ)/(d:ℝ))=1 :=
        max_eq_left ((div_le_one d.property).mpr le_rfl)
      have left₀ : ForcingJet m d e.target (site.obs o) (phys-nativeSample) (2*εobs*h^(9/8:ℝ)) := by
        simpa only [sameClock,one_pow,one_mul] using
          ((original o).1.change_width (v:=d) observerFit Subset.rfl Subset.rfl)
      have left : ForcingJet m d e.target (site.obs o) (phys-old) (2*εobs*h^(9/8:ℝ)) :=
        left₀.congr e.open_target inside (fun z _↦by
          simp only [Pi.sub_apply]
          rw [show nativeSample z=old z from oldRead z])
      have right : ForcingJet m d e.target (site.obs o) (leading-phys) (εobs*h^(9/8:ℝ)) := by
        simpa only [sameClock,one_pow,one_mul] using
          ((original o).2.change_width (v:=d) observerFit Subset.rfl Subset.rfl)
      have changePaid : ForcingJet m d e.target (site.obs o) correction (commonCost*h^(3*blockExponent stage/8192)) := by
        simpa only [max_eq_left ((div_le_one b.property).mpr ds),one_pow,one_mul] using
          ((exactGram o).change_width (v:=d) (le_refl m) Subset.rfl Subset.rfl)
      have paid := (((right.add e.open_target inside left).sub e.open_target inside changePaid).increase total)
      refine paid.congr e.open_target inside ?_
      intro z _
      simp only [Pi.sub_apply,Pi.add_apply]
      rw [←actualDiagonal z]
      abel
    refine ⟨?_,?_⟩
    · intro o e correction old leading
      refine ⟨(diagonalAtD o).1,?_⟩
      intro z hz k hk v w
      have inside : site.obs o⊆e.target := fun y hy↦
        (interior_subset (observed_inside_physical_source site chart chartId chartCover o hy)).1
      have jet : ForcingJet m δ e.target (site.obs o)
          (fun y↦leading y-∑ a:Address,bandGram (replacement a) (slot a) e y)
          (h^(blockExponent stage/4096)) := by
        simpa only [max_eq_left ((div_le_one d.property).mpr δd),one_pow,one_mul] using
          (((diagonalAtD o).2).change_width (v:=δ) (le_refl m) Subset.rfl Subset.rfl)
      have row := jet.bilinear_component e.open_target inside v w
      have atObs := row.smooth.contDiffAt (e.open_target.mem_nhds (inside hz))
      refine ⟨⟨e.target,e.open_target,inside hz,(atObs.of_le (by simp)).contDiffWithinAt,?_⟩⟩
      rw [iteratedFDerivWithin_of_isOpen k e.open_target (inside hz)]
      exact row.budget.2.2 k hk z hz
    · intro P v
      let mean := partition.triangleMean R order pLayer densityFee d
      let defect := P.defect site site.demand
      let r₀ := h^(blockExponent stage/4096)
      have rp₀ : 0<r₀ := Real.rpow_pos_of_pos hp _
      let next := PhysicalBand.renormalize defect r₀
      have demandSmooth (e:OpenPartialHomeomorph M X) (he:e∈maximalAtlas IM ∞ M) :
          ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target := by
        let B₀:=TransferAtlas.ofBufferedScalarAtlas ag centers scale scaleSmall
        let w:=p.width*p.amplitude^(blocks stage).ε
        let σ:=(scale:ℝ)*μ
        let F₀:=installedPosition Fstar p.position σ
        let D₀:=originalTransferDemand metric F₀ σ p.amplitude
        let Q:=smoothedCorrectionPair (blocks stage).grade w B₀.part B₀.chart B₀.cutoff p.position D₀
        have smooth₀ : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀ :=
          smooth.add (contMDiff_const_rescale p.position p.smooth σ)
        have regular₀ := incoming_tensor_total_contMDiff metric F₀ smooth₀ p.positive.ne' D₀
          (originalTransferDemand_spec metric F₀ σ p.amplitude p.positive)
        have sf := (smoothedCorrectionPair_spec (blocks stage).grade w B₀.part B₀.chart
          B₀.maximal B₀.subordinate B₀.cutoff (fun i↦(B₀.regular i).1)
          (fun i↦(B₀.regular i).2.1) (fun i↦(B₀.regular i).2.2)
          p.position p.smooth D₀ regular₀).2.2.2
        change ContDiffOn ℝ ∞ (chartTensorField e Q.2.val) e.target
        exact chartTensorField_contDiffOn e he Q.2.val sf
      have defectSmooth (e:OpenPartialHomeomorph M X) (he:e∈maximalAtlas IM ∞ M) :
          ContDiffOn ℝ ∞ (chartTensorField e defect.val) e.target :=
        (charged_returned_band_defect_read site site.demand replacement slot imagSmooth mean e he).2 (demandSmooth e he)
      have nextSmooth (e:OpenPartialHomeomorph M X) (he:e∈maximalAtlas IM ∞ M) :
          ContDiffOn ℝ ∞ (chartTensorField e next.val) e.target := by
        change ContDiffOn ℝ ∞ (chartTensorField e (r₀⁻¹ • defect.val)) e.target
        rw [chartTensorField_smul]
        exact (defectSmooth e he).const_smul _
      have fitDefect : PhysicalBand.Priced site defect m v r₀ := by
        intro o
        let e:=site.chart o
        have he:e∈maximalAtlas IM ∞ M :=
          nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
        let f:=fun y↦chartTensorField e site.demand.val y-
          chartTensorField e (linearStrain (I:=IM) site.σ site.reference mean.field) y-
          ∑ a:Address,bandGram (replacement a) (slot a) e y
        have read : EqOn (chartTensorField e defect.val) f e.target :=
          (charged_returned_band_defect_read site site.demand replacement slot imagSmooth mean e he).1
        have inside : site.obs o⊆e.target := fun y hy↦
          (interior_subset (observed_inside_physical_source site chart chartId chartCover o hy)).1
        have jet : ForcingJet m v e.target (site.obs o) f r₀ := (diagonalAtD o).2
        exact jet.congr e.open_target inside read
      refine ⟨partition.readTarget R next nextSmooth,rfl,?_⟩
      exact PhysicalBand.reduce_price site defect m v r₀ rp₀ fitDefect

#print axioms OriginalTerminalTemplates.Anchors.prepaid_charged_material_profile_tape


noncomputable def nativeScheduledClockWidth {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (h:ℝ) (hp:0<h) (i:Fin levels) : OffsetPos :=
  ⟨CriticalEmbedding.Feedback.bandWidth par levels h i.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩

noncomputable def nativeScheduledClockStep {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (h:ℝ) (hp:0<h) (i:Fin levels) : OffsetPos :=
  ⟨(nativeScheduledClockWidth par h hp i:ℝ)*h^par.β,
    mul_pos (nativeScheduledClockWidth par h hp i).property (Real.rpow_pos_of_pos hp _)⟩

noncomputable def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistory [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage levels:ℕ} (levelsPos:0<levels)
    (par:PhysicalFeedbackParameters n stage) (ℓ J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1)
    (initial:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (enter:OffsetPos)
    (read:installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par ℓ J grade need pTail
      cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice ag win centers scale scaleSmall blocks
      metric Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter)
    (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (entered:p.amplitude≤(enter:ℝ)) :=
  let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
    par.β par.beta_pos.le par.fine_width p phase wave
  let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par site.amplitude site.positive
  let step:Fin levels→OffsetPos:=nativeScheduledClockStep par site.amplitude site.positive
  let bandExp:=fun i:Fin levels=>blockExponent stage+2*CriticalEmbedding.Feedback.stepExponent par levels*i.val
  have coarse (i:Fin levels):blockExponent stage≤bandExp i :=
    (Endpoint.scheduled_wave_bounds par levelsPos site.positive site.small i.castSucc).1.1
  have width (i:Fin levels):(d i:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (coarse i))
  fun (owner:M→L)
      (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
        (r*site.amplitude^par.β) x)
      (partition:ReachedGaussianPartition R)
      (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      (u:OffsetPos) (uUnit:(u:ℝ)≤1)
      (roomScale:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
      (bumps:partition.PhysicalBumps R u)
      (rows:∀i:↥partition.labels,
        PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
      (order degree slots:ℕ)
      (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
      (packets:∀i:Fin levels,∀v:Σo:↥partition.labels,partition.chargedGridIndex R o (step i),
        RadialFixedMomentPacket (arity v.1) degree slots)
      (halo:ℝ) (haloNN:0≤halo) =>
  let Node:=Σi:Fin levels,Σo:↥partition.labels,partition.chargedGridIndex R o (step i)×Fin slots
  let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let own:=fun a:Node=>owner a.2.1.val
  let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
  let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
    (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
      (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
  let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
  fun (safe:∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η))
      (std:∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (gauss:∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (cut:∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
      (coarseAdmission:∀i:↥partition.labels,∀a,
        partition.admitsBand R order par (blockExponent stage) site.amplitude i a) =>
  have admitted (i:Fin levels) (o:↥partition.labels) (a:Fin (R o.val).packet.count) :
      partition.admitsBand R order par (bandExp i) site.amplitude o a := by
    have radius : site.amplitude^(bandExp i/2-par.β)≤site.amplitude^(blockExponent stage/2-par.β) :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [coarse i])
    have native := coarseAdmission o a
    exact ⟨(width i).trans native.1,(width i).trans native.2.1,radius.trans native.2.2.1,
      (mul_le_mul_of_nonneg_right radius (zero_le_one.trans (materialCutoffBound_one _ _))).trans native.2.2.2⟩
  read p phase wave analytic owner R partition trace site.small entered
    (mul_pos scale.property μpos) (mul_le_one₀ scaleSmall μpos.le μunit)
    (Clock:=Fin levels) d bandExp coarse (fun _=>rfl) width u uUnit roomScale roomWidth bumps scaleSmall rows
    step order degree slots arity shape packets halo haloNN safe std gauss cut admitted

noncomputable def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryAddresses [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage levels:ℕ} (levelsPos:0<levels)
    (par:PhysicalFeedbackParameters n stage) (ℓ J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1)
    (initial:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (enter:OffsetPos)
    (read:installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par ℓ J grade need pTail
      cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice ag win centers scale scaleSmall blocks
      metric Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter)
    (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (entered:p.amplitude≤(enter:ℝ)) :=
  let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
    par.β par.beta_pos.le par.fine_width p phase wave
  let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par site.amplitude site.positive
  let step:Fin levels→OffsetPos:=nativeScheduledClockStep par site.amplitude site.positive
  let bandExp:=fun i:Fin levels=>blockExponent stage+2*CriticalEmbedding.Feedback.stepExponent par levels*i.val
  have coarse (i:Fin levels):blockExponent stage≤bandExp i :=
    (Endpoint.scheduled_wave_bounds par levelsPos site.positive site.small i.castSucc).1.1
  have width (i:Fin levels):(d i:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (coarse i))
  fun (owner:M→L)
      (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
        (r*site.amplitude^par.β) x)
      (partition:ReachedGaussianPartition R)
      (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      (u:OffsetPos) (uUnit:(u:ℝ)≤1)
      (roomScale:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
      (bumps:partition.PhysicalBumps R u)
      (rows:∀i:↥partition.labels,
        PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
      (order degree slots:ℕ)
      (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
      (packets:∀i:Fin levels,∀v:Σo:↥partition.labels,partition.chargedGridIndex R o (step i),
        RadialFixedMomentPacket (arity v.1) degree slots)
      (halo:ℝ) (haloNN:0≤halo) =>
  let Node:=Σi:Fin levels,Σo:↥partition.labels,partition.chargedGridIndex R o (step i)×Fin slots
  let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let own:=fun a:Node=>owner a.2.1.val
  let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
  let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
    (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
      (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
  let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
  fun (safe:∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η))
      (std:∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (gauss:∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (cut:∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
      (coarseAdmission:∀i:↥partition.labels,∀a,
        partition.admitsBand R order par (blockExponent stage) site.amplitude i a) =>
  let raw:=OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistory installedBank
    gramFee αCost floor cap lower levelsPos par ℓ J grade need pTail
    cG G₀ R₀ R_B fastCG fastG fastR fastInv row invoice ag win centers scale scaleSmall blocks metric Fstar smooth
    μ L₀ α₀ guard μpos μunit initial fee solution enter read p phase wave analytic entered
    owner R partition trace u uUnit roomScale roomWidth bumps rows order degree slots arity shape packets halo haloNN
    safe std gauss cut coarseAdmission
  fun (band:Fin levels) (a:(Σi:↥partition.labels,partition.chargedGridIndex R i (step band))×Fin slots) =>
    let eqFin:=Fintype.equivFin (partition.chargedGridIndex R a.1.1 (step band))
    raw band a.1.1 (eqFin a.1.2) a.2




noncomputable def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryPlacedAddresses [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage levels:ℕ} (levelsPos:0<levels)
    (par:PhysicalFeedbackParameters n stage) (ℓ J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀)
    (initial:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (enter:OffsetPos)
    (read:installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par ℓ J grade need pTail
      ((scale:ℝ)^2*α₀^2) ((scale:ℝ)*max L₀ 1)
      ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      (α₀^2) (max L₀ 1) ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      row invoice ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter)
    (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (entered:p.amplitude≤(enter:ℝ))
    (high:ℕ) (ord:need+2≤high)
    (source:PhysicalCorrectionOrderAt ag centers scale blocks metric Fstar μ L₀ α₀ guard stage high p) :=
  let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
    par.β par.beta_pos.le par.fine_width p phase wave
  let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par site.amplitude site.positive
  let step:Fin levels→OffsetPos:=nativeScheduledClockStep par site.amplitude site.positive
  let bandExp:=fun i:Fin levels=>blockExponent stage+2*CriticalEmbedding.Feedback.stepExponent par levels*i.val
  have coarse (i:Fin levels):blockExponent stage≤bandExp i :=
    (Endpoint.scheduled_wave_bounds par levelsPos site.positive site.small i.castSucc).1.1
  have width (i:Fin levels):(d i:ℝ)≤Real.sqrt (site.amplitude^blockExponent stage) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (coarse i))
  fun (owner:M→L)
      (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
        (r*site.amplitude^par.β) x)
      (partition:ReachedGaussianPartition R)
      (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      (u:OffsetPos) (uUnit:(u:ℝ)≤1)
      (roomScale:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
      (bumps:partition.PhysicalBumps R u)
      (rows:∀i:↥partition.labels,
        PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
      (order degree slots:ℕ)
      (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
      (packets:∀i:Fin levels,∀v:Σo:↥partition.labels,partition.chargedGridIndex R o (step i),
        RadialFixedMomentPacket (arity v.1) degree slots)
      (halo:ℝ) (haloNN:0≤halo) =>
  let Node:=Σi:Fin levels,Σo:↥partition.labels,partition.chargedGridIndex R o (step i)×Fin slots
  let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let own:=fun a:Node=>owner a.2.1.val
  let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
  let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
    (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
      (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
  let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
  fun (safe:∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η))
      (std:∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (gauss:∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (cut:∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
      (coarseAdmission:∀i:↥partition.labels,∀a,
        partition.admitsBand R order par (blockExponent stage) site.amplitude i a) =>
  let cG:=(scale:ℝ)^2*α₀^2
  let G₀:=(scale:ℝ)*max L₀ 1
  let R₀:=(∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row
  let R_B:=1+invoice
  let raw:=OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryAddresses installedBank
    gramFee αCost floor cap lower levelsPos par ℓ J grade need pTail
    cG G₀ R₀ R_B (α₀^2) (max L₀ 1) R₀ R_B row invoice ag win centers scale scaleSmall blocks metric Fstar smooth
    μ L₀ α₀ guard μpos μunit initial fee solution enter read p phase wave analytic entered
    owner R partition trace u uUnit roomScale roomWidth bumps rows order degree slots arity shape packets halo haloNN
    safe std gauss cut coarseAdmission
  fun (fitWidth:(u:ℝ)≤p.width*p.amplitude^(blocks stage).ε)
      (roomAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆(R i.val).packet.window)
      (observedAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆site.obs (owner i.val))
      (amp:materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1))
      (band:Fin levels) (address:(Σi:↥partition.labels,partition.chargedGridIndex R i (step band))×Fin slots) =>
  let i:=address.1.1
  let c:=physicalLatticeSite (step band:ℝ) address.1.2.2.val
  let N:=(R i.val).normal
  let P:=(R i.val).packet
  let O:=Metric.ball (R i.val).center (8*(u:ℝ))
  let plate:=Metric.closedBall c (u:ℝ)
  fun (kept:c∈Metric.closedBall (R i.val).center (6*(u:ℝ))) =>
  have into:plate⊆O:=by
    intro y hy
    have h₁:=Metric.mem_closedBall.mp hy
    have h₂:=Metric.mem_closedBall.mp kept
    exact Metric.mem_ball.mpr ((dist_triangle y c (R i.val).center).trans_lt
      (by linarith only [h₁,h₂,u.property]))
  have fit:(u:ℝ)≤2*(128*(u:ℝ)):=by linarith only [u.property]
  have reference:=reached_reference_wide_geometry_at_source_order ag win centers scale scaleSmall blocks metric Fstar smooth
    μ L₀ α₀ guard μpos μunit αpos stage p par phase wave high (need+2) ord source (owner i.val) N met P.window O plate
    Metric.isOpen_ball into (roomAt i) P.inDomain (observedAt i)
    (128*(u:ℝ)) row invoice (rows i) u fit fitWidth
  have divided:=reached_owner_geometry_at_source_order ag win centers scale scaleSmall blocks metric Fstar smooth
    μ L₀ α₀ guard μpos μunit αpos stage p par phase wave high (need+2) ord source (owner i.val) N met P.window O
    Metric.isOpen_ball (roomAt i) P.inDomain (observedAt i)
    (128*(u:ℝ)) row invoice (rows i) u fit fitWidth
  have refGeo:PhysicalSourceRowGeometry j₀ site.σ (site.reference∘((site.chart (owner i.val)).symm:X→M))
    N.frame (fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame)) O plate u u (need+2) cG G₀ R₀ R_B 2 1:=by
    simpa only [cG,G₀,R₀,R_B,(R i.val).tensor_eq] using reference
  have fastGeo:PhysicalSourceRowGeometry N.stress site.slope (site.G∘((site.chart (owner i.val)).symm:X→M))
    N.frame (fun _ : X=>ContinuousLinearMap.id ℝ (E qFrame)) O O u 1 (need+2) (α₀^2) (max L₀ 1) R₀ R_B 2 1:=by
    simpa only [R₀,R_B,(R i.val).tensor_eq] using divided
  have result:=raw band address
  dsimp only [i,c,O,P] at kept
  simp only [Equiv.symm_apply_apply] at result
  And.intro refGeo (And.intro fastGeo (result kept amp (roomAt i) (observedAt i) 2 1 refGeo fastGeo))



/-- Spend the original signed and motion quote at the selected history
address. The two geometries, original tape and both placed arrays are
retained. Only the norm bound of the same arrays is restricted to the
packet order; the observer, clock and moment atom are not re-elected. -/
noncomputable def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryPaidSignedAddresses [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage levels:ℕ} (levelsPos:0<levels)
    (par:PhysicalFeedbackParameters n stage) (m J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (angle:par.η<blockExponent stage/400000) (lowerSlow:8*(m+1)≤J)
    (mNeed:m≤need) (terminalOrder:m≤grade (2*nativeGridFeedbackDepth n stage+1+1))
    (row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀)
    (initial:ℝ) (fee solution:Fin (2*nativeGridFeedbackDepth n stage+1+1)→ℝ) (enter:OffsetPos)
    (positive:∀ x:S,x≠0→0<met x x) (init:0≤initial) (paid:∀ p,0≤solution p ∧ solution p≤fee p)
    (read:installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par (2*nativeGridFeedbackDepth n stage+1) J grade need pTail
      ((scale:ℝ)^2*α₀^2) ((scale:ℝ)*max L₀ 1)
      ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      (α₀^2) (max L₀ 1) ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      row invoice ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter)
    (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (entered:p.amplitude≤(enter:ℝ))
    (high:ℕ) (ord:need+2≤high)
    (source:PhysicalCorrectionOrderAt ag centers scale blocks metric Fstar μ L₀ α₀ guard stage high p)
    (projectFee derivativeFee testFee:ℝ)
    (projectSmall:((2*projectFee+1)*derivativeFee)*
      (33*p.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)≤1/2)
    (projectAt:∀ (u:OffsetPos), (u:ℝ)≤1→∀ (σ₁ F₀ E₀:ℝ) (G:X→Y)
      (frame:X→E qFrame→L[ℝ]Y) (strength:X→E qFrame→L[ℝ]E qFrame)
      (O K:Set X),IsOpen O→K⊆O→
      PhysicalSourceRowGeometry j₀ σ₁ G frame strength O K u u (need+2)
        ((scale:ℝ)^2*α₀^2) ((scale:ℝ)*max L₀ 1)
        ((∑ k:Fin qFrame,‖physicalNormalColumnRead j₀ k‖)*row) (1+invoice) F₀ E₀ →
      let Π:=fun x↦metricKernelProjection met (physicalMaterialShapeRow j₀ σ₁ G frame strength x)
      ForcingJet (need+1) u O K Π projectFee ∧
        ForcingJet (need+1) u O K (fderiv ℝ Π) derivativeFee)
    (testAt:∀ b:OffsetPos,∀ {O:Set X},IsOpen O→∀ c∈O,
      ∀ Π:X→S→L[ℝ]S,ForcingJet m b O O Π projectFee →
      (∀ y∈O,‖Π y-Π c‖*(2*‖Π c‖+1)≤1/2) →
      ForcingJet m b O O (fun y↦(nativeProjectionIntertwiner (Π c) (Π y)).inverse.comp (Π y)) testFee) :=
  let ℓ:=2*nativeGridFeedbackDepth n stage+1
  let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
    par.β par.beta_pos.le par.fine_width p phase wave
  let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par site.amplitude site.positive
  let step:Fin levels→OffsetPos:=nativeScheduledClockStep par site.amplitude site.positive
  fun (owner:M→L)
      (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
        (r*site.amplitude^par.β) x)
      (partition:ReachedGaussianPartition R)
      (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      (u:OffsetPos) (uUnit:(u:ℝ)≤1)
      (roomScale:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
      (bumps:partition.PhysicalBumps R u)
      (rows:∀i:↥partition.labels,
        PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
      (order degree slots:ℕ)
      (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
      (packets:∀i:Fin levels,∀v:Σo:↥partition.labels,partition.chargedGridIndex R o (step i),
        RadialFixedMomentPacket (arity v.1) degree slots)
      (halo:ℝ) (haloNN:0≤halo) =>
  let Node:=Σi:Fin levels,Σo:↥partition.labels,partition.chargedGridIndex R o (step i)×Fin slots
  let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let own:=fun a:Node=>owner a.2.1.val
  let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
  let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
    (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
      (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
  let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
  fun (safe:∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η))
      (std:∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (gauss:∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (cut:∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
      (coarseAdmission:∀i:↥partition.labels,∀a,
        partition.admitsBand R order par (blockExponent stage) site.amplitude i a) =>
  let placedAt:=OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryPlacedAddresses installedBank
    gramFee αCost floor cap lower levelsPos par ℓ J grade need pTail row invoice ag win centers scale scaleSmall
    blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos initial fee solution enter read p phase wave
    analytic entered high ord source owner R partition trace u uUnit roomScale roomWidth bumps rows order degree
    slots arity shape packets halo haloNN safe std gauss cut coarseAdmission
  fun (fitWidth:(u:ℝ)≤p.width*p.amplitude^(blocks stage).ε)
      (roomAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆(R i.val).packet.window)
      (observedAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆site.obs (owner i.val))
      (amp:materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1))
      (band:Fin levels) (address:(Σi:↥partition.labels,partition.chargedGridIndex R i (step band))×Fin slots) =>
  let i:=address.1.1
  let c:=physicalLatticeSite (step band:ℝ) address.1.2.2.val
  let N:=(R i.val).normal
  let P:=(R i.val).packet
  let O:=Metric.ball (R i.val).center (8*(u:ℝ))
  let plate:=Metric.closedBall c (u:ℝ)
  fun (kept:c∈Metric.closedBall (R i.val).center (6*(u:ℝ))) =>
  let got:=placedAt fitWidth roomAt observedAt amp band address kept
  let e:=site.chart (owner i.val)
  let G:=site.reference∘(e.symm:X→M)
  let ident:=fun _ : X↦ContinuousLinearMap.id ℝ (E qFrame)
  let h:=site.amplitude
  let v:=d band
  let b:=registeredPrimaryWidth v
  let j:=address.1.2.1
  let atoms:=partition.radialSiteMomentAtoms R order i (arity i) (shape i) (packets band address.1)
  let θ:=atoms.point address.2
  let t:=P.key j θ
  let field:=P.original j
  let pt:=(c,field.offset c+P.samplingRadius • t.val)
  let ξ:=field.frequency pt
  let χ:=historyFineMask ℓ c v (h^par.β)
  let α:=materialChartPart e (partition.amplitude R i)
  let weighted:=firstMaterialHistoryMask α χ
  let carrier:=doubleVisitPhase b c ξ
  let inverse:=ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
  let action:=ordinaryEarlyActionRequest (n:=n) (M:=M) S qFrame
  let ν:=(1+r)*gramFee
  let Vscale:=Real.sqrt (Real.sqrt ((1+r)^n))*gramFee
  let cutCost:=(history_fine_masks n ℓ need).choose*
    max 1 ((2:ℝ)^(need+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1))
  let lift:=registeredFineSlowLiftPrice j₀ qFrame (J+1) (α₀^2) (max L₀ 1) cutCost ν Vscale row invoice
  have into:plate⊆O:=by
    intro y hy
    have h₁:=Metric.mem_closedBall.mp hy
    have h₂:=Metric.mem_closedBall.mp kept
    exact Metric.mem_ball.mpr ((dist_triangle y c (R i.val).center).trans_lt
      (by linarith only [h₁,h₂,u.property]))
  have domain:O⊆N.domain:=fun y hy↦P.inDomain (roomAt i hy)
  have hc:c∈N.domain:=domain (into (Metric.mem_closedBall_self u.property.le))
  have fixed (y:X):N.metric y=met:=congrFun (R i.val).metric_eq y
  let Π:=fun x↦metricKernelProjection (N.metric x) (N.row x)
  let Π₀:=fun x↦metricKernelProjection met (physicalMaterialShapeRow j₀ site.σ G N.frame ident x)
  have sameΠ:EqOn Π Π₀ O:=by
    intro y hy
    have localRow:=normalChart_physical_shape N y (domain hy)
      (got.1.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    change metricKernelProjection (N.metric y) (N.row y)=_
    rw [fixed y,localRow,(R i.val).tensor_eq]
  have proj:=projectAt u uUnit site.σ 2 1 G N.frame ident O plate Metric.isOpen_ball into got.1
  have proj₀:ForcingJet m u O plate Π₀ projectFee :=
    ⟨proj.1.smooth,proj.1.budget.1,proj.1.budget.2.1,fun k hk y hy↦
      proj.1.budget.2.2 k (hk.trans (mNeed.trans (Nat.le_succ _))) y hy⟩
  have deriv₀:ForcingJet (m+1) u O plate (fderiv ℝ Π₀) derivativeFee :=
    ⟨proj.2.smooth,proj.2.budget.1,proj.2.budget.2.1,fun k hk y hy↦
      proj.2.budget.2.2 k (hk.trans (Nat.succ_le_succ mNeed)) y hy⟩
  have boughtΠ:=ForcingJet.congr Metric.isOpen_ball into proj₀ sameΠ
  have boughtD:=ForcingJet.congr Metric.isOpen_ball into deriv₀ (fun y hy↦
    (sameΠ.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)).fderiv_eq)
  have half:((2*projectFee+1)*derivativeFee)*(u:ℝ)≤1/2:=by
    rw [roomScale]
    exact projectSmall
  have fit:(v:ℝ)≤(b:ℝ):=by
    apply (sq_le_sq₀ v.property.le b.property.le).mp
    rw [show (b:ℝ)^2=2*(v:ℝ)^2 from registeredPrimaryWidth_sq v]
    linarith only [sq_nonneg (v:ℝ)]
  have liftNN:0≤lift:=by dsimp only [lift,registeredFineSlowLiftPrice]; exact abs_nonneg _
  have feeNN:∀ k,0≤fee k:=fun k↦(paid k).1.trans (paid k).2
  have lowerOrder:m+3≤8*(m+1)+1:=by omega
  -- Change only the observer order: the price, profile, and physical clock are unchanged.
  let lowerPair:=fun (F H:ℕ→M→Y) (k:Fin (ℓ+1))
      (gotPair:SlowPair J b c ξ O (F k.val∘(e.symm:X→M)) (H k.val∘(e.symm:X→M))
        (lift*revisitBill par fee solution h initial k)) =>
    show SlowPair (8*(m+1)) b c ξ O (F k.val∘(e.symm:X→M)) (H k.val∘(e.symm:X→M))
      (lift*revisitBill par fee solution h initial k) from by
      obtain ⟨a₁,a₂,paid₁,paid₂,readPair⟩:=gotPair
      refine ⟨a₁,a₂,?_,?_,readPair⟩
      · exact ⟨paid₁.smooth,paid₁.budget.1,paid₁.budget.2.1,fun k hk y hy↦
          paid₁.budget.2.2 k (hk.trans (Nat.succ_le_succ lowerSlow)) y hy⟩
      · exact ⟨paid₂.smooth,paid₂.budget.1,paid₂.budget.2.1,fun k hk y hy↦
          paid₂.budget.2.2 k (hk.trans (Nat.succ_le_succ lowerSlow)) y hy⟩
  -- Map the one existential read. The terminal receipt and the owner both use these arrays.
  And.intro got.1 (And.intro got.2.1 <|
    got.2.2.imp fun src hsrc↦hsrc.imp fun A hA↦hA.imp fun B hB↦hB.imp fun a ha↦ha.imp fun z tape↦
      let zeroSrc:=tape.1
      let zeroSecond:=tape.2.1
      let startField:=tape.2.2.1
      let srcSupport:=tape.2.2.2.1
      let nested:=tape.2.2.2.2.1
      let wideB:=tape.2.2.2.2.2.1
      let unitB:=tape.2.2.2.2.2.2.1
      let thinB:=tape.2.2.2.2.2.2.2.1
      let gainB:=tape.2.2.2.2.2.2.2.2.1
      let χWide:=tape.2.2.2.2.2.2.2.2.2.1
      let readBack:=tape.2.2.2.2.2.2.2.2.2.2.1
      let evolves:=tape.2.2.2.2.2.2.2.2.2.2.2.1
      let sourceFee:=tape.2.2.2.2.2.2.2.2.2.2.2.2.1
      let paidProfiles:=tape.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let receipts:=And.intro zeroSrc <| And.intro zeroSecond <| And.intro startField <|
        And.intro srcSupport <| And.intro nested <| And.intro wideB <| And.intro unitB <|
        And.intro thinB <| And.intro gainB <| And.intro χWide <| And.intro readBack <|
        And.intro evolves <| And.intro sourceFee paidProfiles
      let placed:=tape.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let columns:=fun k↦ordinaryReturnCovectors c b (field.angular.right pt) carrier (A k) (B k) (a k) (z k)
      let thinInside:Metric.closedBall c (2*((v:ℝ)/(h^par.β)))⊆Metric.ball c (u:ℝ):=by
        intro y hy
        have beta:0<h^par.β:=Real.rpow_pos_of_pos site.positive _
        have narrow:(b:ℝ)/(h^par.β)≤(u:ℝ)/8:=thinB
        exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (calc
          2*((v:ℝ)/(h^par.β))≤2*((b:ℝ)/(h^par.β)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fit beta.le) (by norm_num)
          _≤2*((u:ℝ)/8):=mul_le_mul_of_nonneg_left narrow (by norm_num)
          _<(u:ℝ):=by linarith only [u.property]))
      And.intro receipts <|
        placed.imp fun F hF↦hF.imp fun H hH↦hH.imp fun plainF hf↦hf.imp fun plainH actual↦
          let terminal:=charged_retuned_tape_terminal_of_placed_history site (owner i.val) N met positive fixed
            par angle m (8*(m+1)) lowerOrder grade inverse action c hc v b u fit wideB unitB
            O Metric.isOpen_ball domain into ξ ν actual.2.2.2.2.1 weighted columns F H terminalOrder
            fee solution feeNN (fun k↦(paid k).1) initial lift init liftNN
            (fun k↦(actual.1 k).1) (fun k↦lowerPair F H k (actual.2.2.2.2.2.2.2.2.1 k)) src zeroSrc
            srcSupport nested got.1.smooth
            (fun k↦(actual.1 k).2.2.2.2) evolves sourceFee
            projectFee derivativeFee testFee boughtΠ boughtD half
            (testAt u Metric.isOpen_ball c (Metric.mem_ball_self u.property))
          And.intro actual (And.intro thinInside terminal))

#print axioms OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryPaidSignedAddresses

open scoped Classical in
/-- Freeze the native solved histories at each paid address before an
adaptive target is read. Absent addresses keep the zero field; changing
the target later can only change the scalar mass of these same arrays. -/
noncomputable def OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryFrozenTapeArrays [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (gramFee:ℝ) (αCost:ℕ→ℝ) (floor cap:ℝ) (lower:0<floor)
    {stage levels:ℕ} (levelsPos:0<levels)
    (par:PhysicalFeedbackParameters n stage) (m J:ℕ) (grade:ℕ→ℕ) (need pTail:ℕ)
    (angle:par.η<blockExponent stage/400000) (lowerSlow:8*(m+1)≤J)
    (mNeed:m≤need) (terminalOrder:m≤grade (2*nativeGridFeedbackDepth n stage+1+1))
    (row invoice:ℝ)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:OffsetPos) (scaleSmall:(scale:ℝ)≤1) (blocks:ℕ→TransferBlock)
    (metric:Reference.Draft.Metric n M) (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀)
    (initial:ℝ) (fee solution:Fin (2*nativeGridFeedbackDepth n stage+1+1)→ℝ) (enter:OffsetPos)
    (positive:∀ x:S,x≠0→0<met x x) (init:0≤initial) (paid:∀ p,0≤solution p ∧ solution p≤fee p)
    (read:installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par (2*nativeGridFeedbackDepth n stage+1) J grade need pTail
      ((scale:ℝ)^2*α₀^2) ((scale:ℝ)*max L₀ 1)
      ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      (α₀^2) (max L₀ 1) ((∑j:Fin qFrame,‖physicalNormalColumnRead j₀ j‖)*row) (1+invoice)
      row invoice ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution enter)
    (p:PhysicalIterationState (n:=n) (M:=M)) (phase:L→Key→X→ℝ) (wave:L→Key→ℝ)
    (analytic:PhysicalAnalyticState ag centers scale blocks metric Fstar μ L₀ α₀ guard stage p)
    (entered:p.amplitude≤(enter:ℝ))
    (high:ℕ) (ord:need+2≤high)
    (source:PhysicalCorrectionOrderAt ag centers scale blocks metric Fstar μ L₀ α₀ guard stage high p)
    (projectFee derivativeFee testFee:ℝ)
    (projectSmall:((2*projectFee+1)*derivativeFee)*
      (33*p.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)≤1/2)
    (projectAt:∀ (u:OffsetPos), (u:ℝ)≤1→∀ (σ₁ F₀ E₀:ℝ) (G:X→Y)
      (frame:X→E qFrame→L[ℝ]Y) (strength:X→E qFrame→L[ℝ]E qFrame)
      (O K:Set X),IsOpen O→K⊆O→
      PhysicalSourceRowGeometry j₀ σ₁ G frame strength O K u u (need+2)
        ((scale:ℝ)^2*α₀^2) ((scale:ℝ)*max L₀ 1)
        ((∑ k:Fin qFrame,‖physicalNormalColumnRead j₀ k‖)*row) (1+invoice) F₀ E₀ →
      let Π:=fun x↦metricKernelProjection met (physicalMaterialShapeRow j₀ σ₁ G frame strength x)
      ForcingJet (need+1) u O K Π projectFee ∧
        ForcingJet (need+1) u O K (fderiv ℝ Π) derivativeFee)
    (testAt:∀ b:OffsetPos,∀ {O:Set X},IsOpen O→∀ c∈O,
      ∀ Π:X→S→L[ℝ]S,ForcingJet m b O O Π projectFee →
      (∀ y∈O,‖Π y-Π c‖*(2*‖Π c‖+1)≤1/2) →
      ForcingJet m b O O (fun y↦(nativeProjectionIntertwiner (Π c) (Π y)).inverse.comp (Π y)) testFee) :=
  let ℓ:=2*nativeGridFeedbackDepth n stage+1
  let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
    par.β par.beta_pos.le par.fine_width p phase wave
  let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par site.amplitude site.positive
  let step:Fin levels→OffsetPos:=nativeScheduledClockStep par site.amplitude site.positive
  fun (owner:M→L)
      (R:∀x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
        (r*site.amplitude^par.β) x)
      (partition:ReachedGaussianPartition R)
      (trace:∀x,OriginalRadialRoomTrace (δ₁:=δ₁) installedBank (R x) true true)
      (u:OffsetPos) (uUnit:(u:ℝ)≤1)
      (roomScale:(u:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      (roomWidth:∀x:M,(R x).radius=32*(u:ℝ))
      (bumps:partition.PhysicalBumps R u)
      (rows:∀i:↥partition.labels,
        PurchasedNormalRowBounds (R i.val).normal met (need+2) (R i.val).packet.window (128*(u:ℝ)) row invoice)
      (order degree slots:ℕ)
      (arity:∀i:↥partition.labels,Fin (R i.val).packet.count→ℕ)
      (shape:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
      (packets:∀i:Fin levels,∀v:Σo:↥partition.labels,partition.chargedGridIndex R o (step i),
        RadialFixedMomentPacket (arity v.1) degree slots)
      (halo:ℝ) (haloNN:0≤halo) =>
  let Node:=Σi:Fin levels,Σo:↥partition.labels,partition.chargedGridIndex R o (step i)×Fin slots
  let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
  let own:=fun a:Node=>owner a.2.1.val
  let zone:=chargedVisibleClusterZone site.chart own center (fun a=>(R a.2.1.val).packet.window) halo
  let ratio:=fun a:Node=>(R a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
    (R a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
      (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
  let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
  fun (safe:∀a,a∈zone a→draw a∉spectralFailure (ratio a) (site.amplitude^par.η))
      (std:∀i:↥partition.labels,(R i.val).packet.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (gauss:∀i:↥partition.labels,(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius floor cap)
      (cut:∀i:↥partition.labels,(R i.val).ground.cut=physicalGroundCutoff n)
      (coarseAdmission:∀i:↥partition.labels,∀a,
        partition.admitsBand R order par (blockExponent stage) site.amplitude i a) =>
  let readAddress:=OriginalTerminalTemplates.Anchors.ScheduledChargedProfileRead.onHistoryPaidSignedAddresses
    installedBank gramFee αCost floor cap lower levelsPos par m J grade need pTail angle lowerSlow mNeed terminalOrder
    row invoice ag win centers scale scaleSmall blocks metric Fstar smooth μ L₀ α₀ guard μpos μunit αpos
    initial fee solution enter positive init paid read p phase wave analytic entered high ord source
    projectFee derivativeFee testFee projectSmall projectAt testAt
    owner R partition trace u uUnit roomScale roomWidth bumps rows order degree slots arity shape packets
    halo haloNN safe std gauss cut coarseAdmission
  fun (fitWidth:(u:ℝ)≤p.width*p.amplitude^(blocks stage).ε)
      (roomAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆(R i.val).packet.window)
      (observedAt:∀i:↥partition.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆site.obs (owner i.val))
      (amp:materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (need+1)≤αCost (need+1))
      (band:Fin levels) =>
  let Station:=Σ i:↥partition.labels,partition.chargedGridIndex R i (step band)
  let atoms:=fun a:Station=>partition.radialSiteMomentAtoms R order a.1 (arity a.1) (shape a.1) (packets band a)
  let Address:=Σ a:Station,Fin (atoms a).count
  let keep:=fun a:Address=>physicalLatticeSite (step band:ℝ) a.1.2.2.val∈
    Metric.closedBall (R a.1.1.val).center (6*(u:ℝ))
  let selected:=fun a:{a:Address // keep a} =>
    let proof:=(readAddress fitWidth roomAt observedAt amp band (a.val.1,a.val.2) a.property).2.2
    proof.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
  let F:=fun a:Address=>if ha:keep a then (selected ⟨a,ha⟩).choose else (0:ℕ→M→Y)
  let D:=fun a:Address=>if ha:keep a then (selected ⟨a,ha⟩).choose_spec.choose else (0:ℕ→M→Y)
  let plainF:=fun a:Address=>if ha:keep a then (selected ⟨a,ha⟩).choose_spec.choose_spec.choose else (0:M→Y)
  let plainD:=fun a:Address=>if ha:keep a then (selected ⟨a,ha⟩).choose_spec.choose_spec.choose_spec.choose else (0:M→Y)
  (F,D,plainF,plainD,fun (a:Address) (ha:keep a) =>
    let got:=selected ⟨a,ha⟩
    PLift.up (And.intro
      (show F a=got.choose from dif_pos ha)
      (And.intro (show D a=got.choose_spec.choose from dif_pos ha)
        (And.intro (show plainF a=got.choose_spec.choose_spec.choose from dif_pos ha)
          (And.intro (show plainD a=got.choose_spec.choose_spec.choose_spec.choose from dif_pos ha)
            got.choose_spec.choose_spec.choose_spec.choose_spec)))))





theorem ReachedGaussianPartition.charged_scheduled_total_cover_after_guarded_mean
    {L:Type*} [Fintype L] {Hh:L→Type*}
    {site:MixedPhysicalSite Key L n M} {owner:M→L}
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {tensor:S≃ₗ[ℝ]SymmetricSquare X} {met:S≃L[ℝ]StrongDual ℝ S} {rank:ℕ}
    {law:∀ i:L,Hh i→∀k,Measure (NativeMarkSource 96 k)}
    {body:∀ i:L,Hh i→∀k,Set (NativeMarkSource 96 k)} {radius:ℝ}
    (R:∀ x:M,OriginalSpatialSiteRoom (h:=rank) site (owner x) tensor met (law (owner x)) (body (owner x)) radius x)
    (E₀:ReachedGaussianPartition R) {stage levels:ℕ} (par:PhysicalFeedbackParameters n stage)
    (u:OffsetPos) (bumps:E₀.PhysicalBumps R u) (whole:∀ x,E₀.width x≤16*(u:ℝ))
    (collar:∀ i:↥E₀.labels,Metric.ball (R i.val).center (8*(u:ℝ))⊆
      CenteredGaussianMenu.sourceInterior site (owner i.val))
    (sheets slots:ℕ) (counted:∀ i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (family:Fin levels→PhysicalBand n M) (phase:Key→M→ℝ) (wave:Key→ℝ) :
    let h:=site.amplitude
    let d:Fin levels→OffsetPos:=nativeScheduledClockWidth par h site.positive
    let step:Fin levels→OffsetPos:=nativeScheduledClockStep par h site.positive
    let Station:=fun i:Fin levels↦Σ j:↥E₀.labels,E₀.chargedGridIndex R j (step i)
    let Address:=fun i:Fin levels↦Σ _a:Station i,Fin slots
    let own:=fun (i:Fin levels) (a:Station i)↦owner a.1.val
    let center:=fun (i:Fin levels) (a:Station i)↦physicalLatticeSite (step i:ℝ) a.2.2.val
    let keep:=fun (i:Fin levels) (a:Station i)↦center i a∈Metric.closedBall (R a.1.val).center (6*(u:ℝ))
    let halo:=fun i:Fin levels↦2*((d i:ℝ)/(h^par.β))
    let room:=fun (i:Fin levels) (a:Station i)↦if keep i a then Metric.closedBall (center i a) (halo i) else ∅
    let support:=fun (i:Fin levels) (a:Station i)↦if keep i a then
      (site.chart (own i a)).symm '' Metric.closedBall (center i a) (halo i) else ∅
    (∀ i,halo i≤(u:ℝ)) →
    ∀ (replacement:∀ i,Address i→QuarticWeight n M)
      (slot:∀ i a,Fin (replacement i a).count)
      (imag:∀ i a,ContMDiff IM 𝓘(ℝ,Y) ∞ ((replacement i a).imagField (slot i a))),
    (∀ i,∃ (mean:QuarticMeanField n M) (count:ℕ) (fields:Fin count→QuarticMeanField n M),
      family i=PhysicalBand.withNormalFields (chargedReturnedBand (replacement i) (slot i) (imag i) mean) fields) →
    (∀ i a,(replacement i a).wavelength (slot i a)=(d i:ℝ)^2) →
    (∀ i a,tsupport ((replacement i a).realField (slot i a))⊆support i a.1 ∧
         tsupport ((replacement i a).imagField (slot i a))⊆support i a.1) →
    let U:=PhysicalBand.total family (fun i:Fin levels↦(h^(blockExponent stage/4096))^i.val)
    ∃ (ix:∀ i,Fin (family i).count≃Address i) (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U),
      (∀ i,∃ eq:(family i).count=Fintype.card (Address i),ix i=(finCongr eq).trans (Fintype.equivFin (Address i)).symm) ∧
      (∀ i a,(family i).primary.realPosition a=(replacement i (ix i a)).realField (slot i (ix i a)) ∧
        (family i).primary.imagPosition a=(replacement i (ix i a)).imagField (slot i (ix i a))) ∧
      (∀ a:Fin U.weight.count,let z:=PhysicalBand.read family a
        cover.primary a=Sum.inl a.val ∧ cover.source a=own z.1 (ix z.1 z.2).1 ∧
        cover.body a=room z.1 (ix z.1 z.2).1 ∧
        (site.chart (cover.source a)).symm '' cover.body a⊆site.window (cover.source a) ∧
        U.weight.wavelength a=(d z.1:ℝ)^2) ∧
      (cover.countRate:ℝ)=(levels:ℝ)*(((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n) ∧
      (cover.loss:ℝ)=2*(n:ℝ)*par.β := by
  classical
  intro h d step Station Address own center keep halo room support thin replacement slot imag retained clock held U
  let s:=fun i:Fin levels↦(h^(blockExponent stage/4096))^i.val
  have positive (i:Fin levels):0≤s i:=pow_nonneg (Real.rpow_nonneg site.positive.le _) _
  have naddr (i:Fin levels):(family i).count=Fintype.card (Address i):=by
    obtain ⟨mean,count,fields,same⟩:=retained i
    exact congrArg PhysicalBand.count same
  let ix (i:Fin levels):Fin (family i).count≃Address i:=
    (finCongr (naddr i)).trans (Fintype.equivFin (Address i)).symm
  have readEq (i:Fin levels) (a:Fin (family i).count) :
      (family i).primary.realPosition a=(replacement i (ix i a)).realField (slot i (ix i a)) ∧
      (family i).primary.imagPosition a=(replacement i (ix i a)).imagField (slot i (ix i a)) ∧
      (family i).wavelength a=(replacement i (ix i a)).wavelength (slot i (ix i a)) := by
    obtain ⟨mean,count,fields,same⟩:=retained i
    exact native_charged_band_canonical_index (replacement i) (slot i) (imag i) (family i) mean fields same a
  have visible (i:Fin levels) (a:Station i) (ha:keep i a) :
      Metric.closedBall (center i a) (halo i)⊆CenteredGaussianMenu.sourceInterior site (own i a) := by
    intro y hy
    have h₁:dist y (center i a)≤(u:ℝ):=(Metric.mem_closedBall.mp hy).trans (thin i)
    have h₂:=Metric.mem_closedBall.mp ha
    exact collar a.1 (Metric.mem_ball.mpr ((dist_triangle y (center i a) (R a.1.val).center).trans_lt
      (by linarith only [h₁,h₂,u.property])))
  have target (i:Fin levels) (a:Station i) (ha:keep i a) :
      Metric.closedBall (center i a) (halo i)⊆(site.chart (own i a)).target:=
    fun y hy↦(interior_subset (visible i a ha hy)).1
  have image (i:Fin levels) (a:Station i):(site.chart (own i a)).symm '' room i a=support i a:=by
    by_cases ha:keep i a <;> simp only [room,support,ha,if_true,if_false,Set.image_empty]
  have closed (i:Fin levels) (a:Station i):IsClosed (support i a):=by
    by_cases ha:keep i a
    · rw [support,if_pos ha]
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((site.chart (own i a)).continuousOn_symm.mono (target i a ha))).isClosed
    · simpa only [support,if_neg ha] using (isClosed_empty : IsClosed (∅:Set M))
  have inside (i:Fin levels) (a:Station i):support i a⊆site.window (own i a):=by
    by_cases ha:keep i a
    · rw [support,if_pos ha]
      rintro x ⟨y,hy,rfl⟩
      exact (interior_subset (visible i a ha hy)).2
    · simp only [support,if_neg ha,empty_subset]
  let ownerAt (i:Fin levels) (a:Fin (family i).count):=own i (ix i a).1
  let bodyAt (i:Fin levels) (a:Fin (family i).count):=room i (ix i a).1
  let ssite:=site.withMaterialPhases phase wave
  let fee:=((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n
  let rate:ℝ≥0:=fee.toNNReal
  let loss:ℝ≥0:=(2*(n:ℝ)*par.β).toNNReal
  have rateEq:(rate:ℝ)=fee:=Real.coe_toNNReal _ (by dsimp only [fee]; positivity)
  have lossEq:(loss:ℝ)=2*(n:ℝ)*par.β:=Real.coe_toNNReal _ (by positivity)
  have countAt (i:Fin levels) (o:L) (z:X) :
      ((activeIntegerPacketModes ssite.chart (ownerAt i) (bodyAt i) o z).card:ℝ)≤
        (rate:ℝ)*site.amplitude^(-(loss:ℝ)) := by
    let countRead:Address i≃Station i×Fin slots:=
      ⟨fun a↦(a.1,a.2),fun a↦⟨a.1,a.2⟩,fun a↦by cases a; rfl,fun a↦by cases a; rfl⟩
    let index:Fin (family i).count≃Station i×Fin slots:=(ix i).trans countRead
    let used:=activeIntegerPacketModes ssite.chart (ownerAt i) (bodyAt i) o z
    let x:=(site.chart o).symm z
    let original:=Finset.univ.filter (fun a:Station i×Fin slots↦x∈support i a.1)
    have same : used.map index.toEmbedding=original:=by
      ext a
      constructor
      · intro ha
        obtain ⟨k,hk,rfl⟩:=Finset.mem_map.mp ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        change x∈support i (ix i k).1
        rw [←image i (ix i k).1]
        exact (Finset.mem_filter.mp hk).2
      · intro ha
        refine Finset.mem_map.mpr ⟨index.symm a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
          index.apply_symm_apply a⟩
        change x∈(site.chart (own i (ix i (index.symm a)).1)).symm '' room i (ix i (index.symm a)).1
        rw [image]
        change x∈support i (index (index.symm a)).1
        rw [index.apply_symm_apply]
        exact (Finset.mem_filter.mp ha).2
    have cardEq:used.card=original.card:=by rw [←same,Finset.card_map]
    have book:=E₀.charged_return_atom_count R par u (d i) (step i) bumps whole (by rfl)
      sheets slots counted (thin i) (fun a↦decide (keep i a)) (fun a ha↦target i a (of_decide_eq_true ha)) x
    change (used.card:ℝ)≤_
    rw [cardEq,rateEq,lossEq]
    simpa only [original,support,decide_eq_true_eq,fee,neg_mul,mul_assoc] using book
  obtain ⟨cover,actual,countRate,actualLoss⟩:=PhysicalBand.total_cover_of_original_bodies family s ssite positive
    (fun i↦(d i:ℝ)^2) (fun i a↦(readEq i a).2.2.trans (clock i _))
    ownerAt bodyAt
    (fun i a↦by simpa only [ssite,ownerAt,bodyAt,image] using closed i (ix i a).1)
    (fun i a↦by simpa only [ssite,ownerAt,bodyAt,image] using inside i (ix i a).1)
    (fun i a↦by simpa only [ssite,ownerAt,bodyAt,image,(readEq i a).1] using (held i (ix i a)).1)
    (fun i a↦by simpa only [ssite,ownerAt,bodyAt,image,(readEq i a).2.1] using (held i (ix i a)).2)
    (fun _↦rate) loss (fun i o z _↦countAt i o z)
  refine ⟨ix,cover,(fun i↦⟨naddr i,rfl⟩),(fun i a↦⟨(readEq i a).1,(readEq i a).2.1⟩),actual,?_,?_⟩
  · rw [countRate,NNReal.coe_sum]
    simp only [rateEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · rw [actualLoss,lossEq]


theorem native_retuned_history_order_lower {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal i:ℕ) :
    terminal≤nativeRetunedHistoryOrder par levelsPos terminal i := by
  let ladder := fun fuel:ℕ=>Nat.rec terminal
    (fun _ out=>out+(native_retuned_taylor_degree_exists par levelsPos out).choose+5) fuel
  have bought (k:ℕ) : terminal≤ladder k := by
    induction k with
    | zero => exact le_rfl
    | succ k previous =>
      change terminal≤ladder k+(native_retuned_taylor_degree_exists par levelsPos (ladder k)).choose+5
      omega
  exact bought (levels-i)

noncomputable def nativeRetunedFirstReceiverRequest {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) : ℕ :=
  let d:=nativeGridFeedbackDepth n stage
  let sourceOrder:=quarticFeedbackSourceOrder m d 0
  let meanN:=quarticFeedbackBase m d 0
  let terminal:=max meanN (max m sourceOrder)
  max (sourceOrder+1) (8*(nativeRetunedHistoryOrder par levelsPos terminal 0+1))

/-- Install this exact spatial observer for the scheduled returned
profiles. The moment degree and the material density order are independent,
and no room, field or sampled node is used in this choice. -/
noncomputable def nativeRetunedSpatialObserver (Vg:Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (frame:ℕ)
    {stage levels:ℕ} (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) : ℕ :=
  let ℓ:=2*nativeGridFeedbackDepth n stage+1
  let receiver:=max (8*(m+1)) (nativeRetunedFirstReceiverRequest par levelsPos m)
  let pTail:=registeredRoomThinMoments stage (ℓ+1) par.β (par.η+7*(blockExponent stage/5120))
  let request:=ordinaryNativeProfileLadder
    (ordinaryEarlyInverseRequest (n:=n) (M:=M) Vg frame)
    (ordinaryEarlyActionRequest (n:=n) (M:=M) Vg frame)
  historyProfileOrder request pTail (receiver+1) (ℓ+2)+2

theorem quarticFeedbackOrder_le_nativeRetunedFirstReceiverRequest {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) :
    quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) ≤
      nativeRetunedFirstReceiverRequest par levelsPos m := by
  have eq := (quarticFeedbackSourceOrder_values m (nativeGridFeedbackDepth n stage)).1
  change m+5+3*nativeGridFeedbackDepth n stage≤_
  rw [←eq]
  exact (Nat.le_succ _).trans (le_max_left _ _)

/-- Use the same native two-price expenditure on the executed predecessor
width. At birth the wide room receives the separate original purchase;
this clock ratio is valid only after the first returned band. -/
private theorem native_predecessor_spatial_history_entry {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (terminal:ℕ)
    (materialPrice latticePrice:Fin levels→ℕ→ℝ)
    (nonnegMaterial:∀ i G,0≤materialPrice i G) (nonnegLattice:∀ i G,0≤latticePrice i G)
    (ε:ℝ) (εpos:0<ε) :
    ∃ gridOrder:Fin levels→ℕ,∃ enter:{x:ℝ//0<x},(enter:ℝ)≤1 ∧
      ∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,0<i.val→
        let out:=nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)
        let p:=nativeRetunedHistoryTaylor par levelsPos terminal i
        let v:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val-1)
        let d:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
        let step:=d*h^par.β
        materialPrice i (gridOrder i)*(d/v)^(p+1)+latticePrice i (gridOrder i)*(step/d)^(gridOrder i)≤
          ε*h^(nativeRetunedOutputPower par out) := by
  classical
  let out:=fun i:Fin levels=>nativeRetunedHistoryOrder par levelsPos terminal (i.val+1)
  let p:=nativeRetunedHistoryTaylor par levelsPos terminal
  let gap:=CriticalEmbedding.Feedback.stepExponent par levels
  have gapPos:0<gap:=(CriticalEmbedding.Feedback.step_range par levelsPos).1
  choose gridOrder gridPay using fun i:Fin levels=>exists_nat_gt (nativeRetunedOutputPower par (out i)/par.β)
  have priceMat (i:Fin levels) : nativeRetunedOutputPower par (out i)<gap*((p i+1:ℕ):ℝ) :=
    (native_retuned_taylor_degree_exists par levelsPos (out i)).choose_spec
  have priceGrid (i:Fin levels) : nativeRetunedOutputPower par (out i)<par.β*(gridOrder i:ℝ) :=
    ((div_lt_iff₀ par.beta_pos).mp (gridPay i)).trans_eq (mul_comm _ _)
  choose matCap matOne payMat using fun i:Fin levels=>
    native_charged_power_price (materialPrice i (gridOrder i)) (gap*((p i+1:ℕ):ℝ)) (nativeRetunedOutputPower par (out i))
      (ε/2) (nonnegMaterial i (gridOrder i)) (priceMat i) (half_pos εpos)
  choose gridCap gridOne payGrid using fun i:Fin levels=>
    native_charged_power_price (latticePrice i (gridOrder i)) (par.β*(gridOrder i:ℝ)) (nativeRetunedOutputPower par (out i))
      (ε/2) (nonnegLattice i (gridOrder i)) (priceGrid i) (half_pos εpos)
  let enter:{x:ℝ//0<x}:= ⟨min 1
    (CriticalEmbedding.Endpoint.commonHistoryRatio (fun i:Fin levels=>min (matCap i:ℝ) (gridCap i:ℝ))),
    lt_min one_pos (CriticalEmbedding.Endpoint.common_history_ratio _
      (fun i=>lt_min (matCap i).property (gridCap i).property)).1⟩
  have small:(enter:ℝ)≤1:=min_le_left _ _
  refine ⟨gridOrder,enter,small,?_⟩
  intro h hp fit i later outAt pAt v d step
  have chosen := (CriticalEmbedding.Endpoint.common_history_ratio
    (fun a:Fin levels=>min (matCap a:ℝ) (gridCap a:ℝ))
    (fun a=>lt_min (matCap a).property (gridCap a).property)).2.2 i
  have both:h≤min (matCap i:ℝ) (gridCap i:ℝ) :=
    fit.trans ((min_le_right _ _).trans chosen)
  have width:(d/v)=h^gap := by
    have vp:0<v:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
    have index : i.val-1+1=i.val:=Nat.sub_add_cancel (Nat.succ_le_of_lt later)
    have adj := (CriticalEmbedding.Feedback.band_step par levelsPos hp (fit.trans small) (i.val-1)).2.2.2.2.2
    rw [index] at adj
    change CriticalEmbedding.Feedback.bandWidth par levels h i.val/v=h^gap
    rw [adj]
    change (v*h^gap)/v=h^gap
    field_simp [vp.ne'] <;> ring
  have pitch:step/d=h^par.β := by
    have dp:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
    dsimp only [step]
    field_simp [dp.ne']
  rw [width,pitch,←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le]
  exact (add_le_add (payMat i h hp (both.trans (min_le_left _ _)))
    (payGrid i h hp (both.trans (min_le_right _ _)))).trans_eq (by ring)


/-- Transport only the scalar tail exponent to the analytic clock used by
the same return. The lattice pitch and determinant still belong to h. -/
private theorem native_predecessor_spatial_allowance {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels)
    (h:ℝ) (hp:0<h) (small:h≤1) (i:Fin levels) (N:ℕ) :
    let s:=CriticalEmbedding.Feedback.localPower par levels i.val
    let t:=h^s
    let P:=CriticalEmbedding.Feedback.commonDrawParameters par levelsPos i.val
    h^(nativeRetunedOutputPower par N)≤t^(9/8+(N:ℝ)*(blockExponent stage/2+P.β)) ∧
      t^(9/8:ℝ)≤h^(9/8:ℝ) := by
  intro s t P
  have Epos:=blockExponent_pos stage
  have so:1≤s:=CriticalEmbedding.Feedback.localPower_one par levelsPos i.val
  have sp:0<s:=zero_lt_one.trans_le so
  have xmax: blockExponent stage+2*CriticalEmbedding.Feedback.stepExponent par levels*i.val
      ≤blockExponent stage+2*par.β :=
    (Endpoint.scheduled_wave_bounds par levelsPos hp small i.castSucc).1.2
  have srange : s≤1+2*par.β/blockExponent stage := by
    have rest : 2*CriticalEmbedding.Feedback.stepExponent par levels*i.val≤2*par.β := by linarith only [xmax]
    exact add_le_add_left (div_le_div_of_nonneg_right rest Epos.le) 1
  have rate : P.β≤par.β := div_le_self par.beta_pos.le so
  have compare : (9/8:ℝ)+(N:ℝ)*(blockExponent stage/2+P.β)≤
      (9/8:ℝ)+(N:ℝ)*(blockExponent stage/2+par.β) :=
    add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left rate _) (Nat.cast_nonneg _)) _
  have nonneg:0≤(9/8:ℝ)+(N:ℝ)*(blockExponent stage/2+par.β) := by
    have beta:=par.beta_pos
    positivity
  have analytic : 0<t ∧ t≤h := by
    refine ⟨Real.rpow_pos_of_pos hp _,?_⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp small so
  constructor
  · change h^(nativeRetunedOutputPower par N)≤(h^s)^(9/8+(N:ℝ)*(blockExponent stage/2+P.β))
    rw [←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small
      ((mul_le_mul_of_nonneg_left compare sp.le).trans (mul_le_mul_of_nonneg_right srange nonneg))
  · exact Real.rpow_le_rpow analytic.1.le analytic.2 (by norm_num)


/-- At the birth the original target is read at its paid wide-room
scale, not at the previous clock (there is no previous clock). Buy its
Taylor degree from the requested output order, then the independent
lattice degree, and only then spend the actual early tariffs. -/
theorem native_retuned_birth_spatial_entry_ordered {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) (N:ℕ) :
    ∃ p G:ℕ,∀ (materialPrice latticePrice:ℕ→ℕ→ℝ),
      (∀ p G,0≤materialPrice p G) → (∀ p G,0≤latticePrice p G) → ∀ (ε:ℝ),0<ε →
      ∃ enter:{x:ℝ//0<x},(enter:ℝ)≤1 ∧
      ∀h:ℝ,0<h→h≤(enter:ℝ)→
      let d:=Real.sqrt (h^blockExponent stage)
      let u:=33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step:=d*h^par.β
      materialPrice p G*(d/u)^(p+1)+latticePrice p G*(step/d)^G≤ε*h^(nativeRetunedOutputPower par N) := by
  let τ:=blockExponent stage/640
  let exponent:=nativeRetunedOutputPower par N
  have τp:0<τ:=div_pos (blockExponent_pos stage) (by norm_num)
  obtain ⟨p,ap⟩:=exists_nat_gt (exponent/τ)
  obtain ⟨G,aG⟩:=exists_nat_gt (exponent/par.β)
  have paidP:exponent<τ*((p+1:ℕ):ℝ):=
    ((div_lt_iff₀ τp).mp ap).trans_le (by
      rw [mul_comm (p:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ p) τp.le)
  have paidG:exponent<par.β*(G:ℝ):=by
    simpa only [mul_comm (G:ℝ) par.β] using (div_lt_iff₀ par.beta_pos).mp aG
  refine ⟨p,G,?_⟩
  intro materialPrice latticePrice nonnegMaterial nonnegLattice ε εpos
  let pref:ℝ:=128/33
  have prefNN:0≤pref:=by dsimp only [pref]; norm_num
  obtain ⟨A,Aone,mat⟩:=native_charged_power_price
    (materialPrice p G*pref^(p+1)) (τ*((p+1:ℕ):ℝ)) exponent (ε/2)
    (mul_nonneg (nonnegMaterial _ _) (pow_nonneg prefNN _)) paidP (half_pos εpos)
  obtain ⟨B,Bone,grid⟩:=native_charged_power_price
    (latticePrice p G) (par.β*(G:ℝ)) exponent (ε/2)
    (nonnegLattice _ _) paidG (half_pos εpos)
  let enter:{x:ℝ//0<x}:=⟨min (A:ℝ) (B:ℝ),lt_min A.property B.property⟩
  refine ⟨enter,(min_le_left _ _).trans Aone,?_⟩
  intro h hp fits d u step
  have hs:d=h^(blockExponent stage/2):=by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1 <;> ring
  have width:d/u=pref*h^τ:=by
    dsimp only [u,τ,pref]
    rw [hs,Real.rpow_sub hp]
    field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/640)).ne',
      (Real.rpow_pos_of_pos hp (blockExponent stage/2)).ne'] <;> ring
  have dp:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have mesh:step/d=h^par.β:=by dsimp only [step]; field_simp [dp.ne']
  rw [width,mesh,mul_pow,←mul_assoc,←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le]
  exact (add_le_add (mat h hp (fits.trans (min_le_left _ _))) (grid h hp (fits.trans (min_le_right _ _)))).trans_eq
    (by dsimp only [exponent]; ring)

/-- Fix both birth degrees as projections of the pure, already selected
prestate powers. These projections are shared by the spatial observer and
the birth pricing callback. -/
noncomputable def nativeRetunedBirthDegrees {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) : ℕ×ℕ :=
  let depth:=nativeGridFeedbackDepth n stage
  let terminal:=max (quarticFeedbackBase m depth 0) (max m (quarticFeedbackSourceOrder m depth 0))
  let birthN:=nativeRetunedHistoryOrder par levelsPos terminal 1
  let plan:=native_retuned_birth_spatial_entry_ordered par birthN
  (plan.choose,plan.choose_spec.choose)

noncomputable def nativeRetunedBirthDemandOrder {stage levels:ℕ}
    (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) : ℕ :=
  let depth:=nativeGridFeedbackDepth n stage
  let terminal:=max (quarticFeedbackBase m depth 0) (max m (quarticFeedbackSourceOrder m depth 0))
  let order:=nativeRetunedHistoryOrder par levelsPos terminal
  max (order 0) (order 1+(nativeRetunedBirthDegrees par levelsPos m).1+5)

/-- Both spatial order requests are evaluated on the same pre-amplitude
sampler. The shape/pivot order and material stencil are not increased. -/
noncomputable def nativeRetunedInstalledObserver (Vg:Type) [NormedAddCommGroup Vg]
    [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg] (frame:ℕ)
    {stage levels:ℕ} (par:PhysicalFeedbackParameters n stage) (levelsPos:0<levels) (m:ℕ) : ℕ :=
  max (nativeRetunedSpatialObserver (M:=M) Vg frame par levelsPos m)
    (nativeRetunedBirthDemandOrder par levelsPos m)

/-- Purchase the original second packet's window before the first native draw.
The backwards observer and the finite aggregate of all motion/sign costs
are fixed on the same sampler. The coefficient reserved for the first mean
is read at half its value at each clock, without changing any loss. -/
theorem OriginalTerminalTemplates.Anchors.prepaid_scheduled_profile_tape_for_quadratic_receiver [DecidableEq L]
    (installedBank:cbk.Anchors δ₁ δpos δsmall)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (gridBasis : Module.Basis (Fin n) ℝ X)
    (rPos:0<r) (positive:∀ q:S,q≠0→0<met q q) {aperture sectionFee gramFee:ℝ}
    (enterA:δ₁≤aperture) (sectionNN:0≤sectionFee)
    (sectionPay:cbk.RadialSectionPrice aperture sectionFee)
    (gramNN:0≤gramFee) (gramPay:cbk.RadialOrdinaryPrice aperture gramFee true)
    (αCost:ℕ→ℝ) (αNN:∀ J,0≤αCost J)
    (floor cap:ℝ) (lower:0<floor) (upper:0≤cap)
    (ag:BufferedScalarAtlas L n M) (win:MixedPriceGeometry ag) (centers:L→X)
    (scale:{v:ℝ // 0<v}) (scaleSmall:(scale:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (metric:Reference.Draft.Metric n M)
    (Fstar:M→Y) (smooth:ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ L₀ α₀ guard:ℝ) (μpos:0<μ) (μunit:μ≤1) (αpos:0<α₀)
    (rowFee inverseFee:ℝ) (rowNN:0≤rowFee) :
    let inverse := ordinaryEarlyInverseRequest (n:=n) (M:=M) S qFrame
    let action := ordinaryEarlyActionRequest (n:=n) (M:=M) S qFrame
    ∀ {stage : ℕ} (rawRates:Fin 3→MixedInverseRates)
      (primary countLoss:ℝ≥0) (hprimary:0<primary) (hloss:2≤countLoss)
      (bookFee:ℝ) (bookFeeOne:1≤bookFee) (sheets slots levels:ℕ)
      (levelsPositive:0<levels) (depthPaid:(9/8:ℝ)≤(blockExponent stage/4096)*levels)
      (birthGrade:(blocks stage).grade=Checks.outputGrade (blockExponent stage))
      (birthExponent:(blocks stage).ε=blockExponent stage/2048),
    let m:=Checks.outputGrade (blockExponent (stage+1))
    let par:=nativeRegisteredTwoTierSampling n stage m countLoss
    let meanN:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0
    let meanOrder:=meanN+3
    let mean₀:ℝ≥0 := ((meanOrder:ℕ):ℝ≥0)⁻¹
    let meanPos:0<(mean₀:ℝ)/2:=by
      dsimp only [mean₀,NNReal.coe_inv,NNReal.coe_natCast]
      exact half_pos (inv_pos.mpr (by dsimp only [meanOrder]; positivity))
    let meanPitch:(meanOrder:ℝ)*par.β≤blockExponent stage/160:=by
      obtain ⟨_,_,angle,paidPitch⟩:=nativeRegisteredTwoTierAngularBounds n stage m countLoss
      have fit : meanOrder≤quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) :=
        (Nat.le_add_right (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0+3) _).trans
          (quarticFeedbackSourceOrder_le m (nativeGridFeedbackDepth n stage) 0)
      exact (paidPitch meanOrder fit).trans (by linarith only [angle,blockExponent_pos stage])
    let countFee:=((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*(9:ℝ)^n
    let allCount:=(levels:ℝ)*countFee
    let nativeCost:=nativeFundedFirstSplitBook n stage m primary allCount.toNNReal countLoss mean₀ bookFee bookFeeOne
    let clockMean:ℝ≥0:=mean₀/2
    let clockNormalBook:=nativeFundedFirstSplitBook n stage m primary allCount.toNNReal countLoss clockMean bookFee bookFeeOne
    let ℓ:=2*nativeGridFeedbackDepth n stage+1
    let J:=8*(m+1)
    let sourceOrder:=quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n stage) 0
    let terminal:=max meanN (max m sourceOrder)
    let historyOrder:=fun i:Fin (levels+1)=>nativeRetunedHistoryOrder par levelsPositive terminal i.val
    let historyTaylor:=nativeRetunedHistoryTaylor par levelsPositive terminal
    let birthN:=historyOrder (⟨0,levelsPositive⟩ : Fin levels).succ
    let pLayer:=(nativeRetunedBirthDegrees par levelsPositive m).1
    let birthGrid:=(nativeRetunedBirthDegrees par levelsPositive m).2
    let birthOrder:=nativeRetunedBirthDemandOrder par levelsPositive m
    let meanDegree:=fun i:Fin levels=>if i.val=0 then pLayer else historyTaylor i
    let receiver:=max J (nativeRetunedFirstReceiverRequest par levelsPositive m)
    let orderPositive:1≤sourceOrder:=by rw [(quarticFeedbackSourceOrder_values _ _).1]; omega
    let primaryPositive:0<nativeCost.primary.coefficient:=hprimary
    let primaryLoss:nativeCost.primaryCount.loss+(sourceOrder:ℝ≥0)≤nativeCost.primary.loss:=by
      change countLoss+((sourceOrder:ℕ):ℝ≥0)≤countLoss+
        ((quarticFeedbackOrder m (nativeGridFeedbackDepth n stage):ℕ):ℝ≥0)
      exact add_le_add_left (by exact_mod_cast
        (quarticFeedbackSourceOrder_le m (nativeGridFeedbackDepth n stage) 0)) countLoss
    let pTail:=registeredRoomThinMoments stage (ℓ+1) par.β (par.η+7*(blockExponent stage/5120))
    let request:=ordinaryNativeProfileLadder inverse action
    let grade:=fun p:ℕ↦historyProfileOrder request pTail (receiver+1) (ℓ+1-p)
    let need:=historyProfileOrder request pTail (receiver+1) (ℓ+2)
    let cG := (scale:ℝ)^2*α₀^2
    let G₀ := (scale:ℝ)*max L₀ 1
    let R₀ := (∑ k:Fin qFrame,‖physicalNormalColumnRead j₀ k‖)*rowFee
    let R_B := 1+inverseFee
    let marks := (1+r)^2*gramFee
    let V := Real.sqrt (Real.sqrt ((1+r)^n))*gramFee
    let ν := (1+r)*gramFee
    let Bmatch := 1+|α₀⁻¹|+|α₀⁻¹*L₀|+|2*inverseFee*(1+rowFee)|+|2*cap|+
      |(history_fine_masks n ℓ need).choose|+|V|+|ν|
    let firstCost := positionGatePrice pTail floor (1/4:ℝ) 1
      (symbolErrorCost ‖integerFeedbackStressRead j₀‖ (max Bmatch (complementaryPrice Bmatch))) Bmatch Bmatch Bmatch
    let nominal := (2:ℝ)^(receiver+1)*((groundParameterMenu n floor cap lower).positionPrice (receiver+1):ℝ)
    ∀ (massCap sheetCap : ℝ≥0) (degreeAt observerAt : ℕ→ℕ) (coord : ℝ) (angularFee : ℕ→ℝ)
        (rate value mass joint:ℝ) (ratePos:0<rate) (massOne:1≤mass)
        (meanBound meanMargin rawSlow birthScalar meanScalar meanFrame:ℝ) (meanMarginPos:0<meanMargin)
        (inventory : installedBank.RadialAngularInventory degreeAt observerAt coord angularFee)
        (observerFit : birthN≤observerAt stage)
        (degreePaid:⌈6/CriticalEmbedding.Feedback.stepExponent par levels⌉₊≤degreeAt stage),
    let εobs:ℝ:=1/8
    let birthObserver:=fun k:ℕ=>if k=stage then birthN else observerAt k
    let meanJ:=meanN+2
    let meanCount:=∑o:L,Fintype.card (installedBank.Label o true)
    let normalAtlas:=returnedVelocityChartPrice
      (ag.returnedVelocityTransition win.window win.closed win.inside meanJ) meanJ
    let meanSlow:=max 1 rawSlow
    let densityFees:=physicalSolvedSourcePrices ag win j₀ birthOrder meanCount
      (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee ag stage birthOrder) mass joint rate value
      meanBound meanMargin meanSlow birthScalar ratePos meanMarginPos
    let retunedPrices:=fun i:Fin levels=>physicalSolvedSourcePrices ag win j₀ (historyOrder i.castSucc) meanCount
      (‖integerFeedbackStressRead j₀‖*1) mass joint rate value meanBound meanMargin meanSlow meanScalar ratePos meanMarginPos
    let sourcePrices:=fun i:Fin levels=>if i.val=0 then densityFees else retunedPrices i
    let retunedTail:=fun i:Fin levels=>physicalSharedTailPrice (historyOrder i.castSucc) (sourcePrices i)
    let tailBudget:=∑i:Fin levels,max 0 (retunedTail i)
    let Amean:=materialNativeAmplitudePrice ag win (meanJ+2)
    let primaryPrice:=fun (i:Fin levels) (j:ℕ)=>
      (1+mass*|(sourcePrices i j).2|)*nativeMaterialCoefficientPrice n meanCount (meanJ+1) 0
        Amean mass joint rate value ratePos
    let slotUnit:=fun (i:Fin levels) (j:Fin (meanDegree i+1))=>
      max 0 (originalMeanGeometryFee (h:=qFrame) j₀ meanJ rowFee meanFrame inverseFee*
        ((2:ℝ)^(meanJ+1)*((2:ℝ)^(meanJ+1)*Amean*Amean)*(sourcePrices i j.val).1+
          ‖integerFeedbackStressRead j₀‖*primaryPrice i j.val))
    let clockMeanUnit:=fun i:Fin levels=>(physicalMaterialOverlap (n:=n) M L:ℝ)*(normalAtlas:ℝ)*(∑j,slotUnit i j)
    let meanPreliminary:=∑i,clockMeanUnit i
    let clockPar:=fun i:Fin levels=>CriticalEmbedding.Feedback.commonDrawParameters par levelsPositive i.val
    let continuumFee:=fun i:Fin levels=>physicalPositivePrimaryPairFee ag win (historyTaylor i) (historyOrder i.succ)
      meanCount (clockPar i) mass joint rate value ratePos (fun k=>(sourcePrices i k).2)
    let latticeFee:=fun (i:Fin levels) (G:ℕ)=>physicalFrozenGridPairFee ag win (historyTaylor i) (historyOrder i.succ)
      G meanCount (clockPar i) mass joint rate value ratePos (fun k=>(sourcePrices i k).2)
    let birthContinuum:=fun p=>physicalPositivePrimaryPairFee ag win p birthN
      meanCount par mass joint rate value ratePos (fun k=>(densityFees k).2)
    let birthLattice:=fun p G=>physicalFrozenGridPairFee ag win p birthN
      G meanCount par mass joint rate value ratePos (fun k=>(densityFees k).2)
    ∃ (initial : ℝ) (fee solution : Fin (ℓ+1)→ℝ) (signCost movementCost:ℝ)
      (projectFee derivativeFee testFee:ℝ)
      (gridOrder:Fin levels→ℕ) (profileEnter enter : {v:ℝ // 0<v}),
      let startupSlot := (‖Complex.reCLM‖+‖Complex.imCLM‖)*
        registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
      let projectionCost := 16*2*max 0 inverseFee*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
        αCost (need+1)*startupSlot
      let amplitudeFee := fun k:ℕ↦materialNativeAmplitudePrice ag ⟨win.window,win.closed,win.inside⟩ k
      let gateFee := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amplitudeFee (need+1))
      let liftFee := registeredFineSlowLiftPrice j₀ qFrame (receiver+1) (α₀^2) (max L₀ 1) gateFee ν V rowFee inverseFee
      let gramOrder:=fun i:Fin levels=>8*(historyOrder i.succ+1)
      let scalarFee:=fun i:Fin levels=>(2:ℝ)^(gramOrder i+1)*max 1 (amplitudeFee (gramOrder i+1))
      let returnFee:=fun i:Fin levels=>revisitBase par fee solution initial (scalarFee i*liftFee)
      let gramCost:=fun i:Fin levels=>visitOrderMass (historyOrder i.succ)
        (matchedVelocityPrice (gramOrder i) (max (scalarFee i*nominal) (returnFee i))
          (2*returnFee i+firstCost+projectionCost) ν)
      let occupancyFee := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
        ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee pLayer 0 densityFees)
      let clockOccupancy:=fun i:Fin levels=>((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
        ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee (meanDegree i) 0 (sourcePrices i))
      let occupancyBudget:=∑ i:Fin levels,max 0 (clockOccupancy i)
      let nativeUnit := (Real.sqrt occupancyBudget*((1+(2:ℝ)^(receiver+1)*(2*ν))*revisitBase par fee solution initial liftFee)).toNNReal
      let nativeChart := returnedVelocityChartPrice (ag.returnedVelocityTransition win.window win.closed win.inside sourceOrder) sourceOrder
      let primaryEntry := (buy_returned_primary_velocity_entry nativeCost.primaryCount nativeUnit nativeChart nativeCost.primary
        sourceOrder orderPositive (par.β+par.η) (add_pos par.beta_pos par.eta_pos) primaryPositive primaryLoss).choose
      let splitEntry := (buy_quadratic_split_entry (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates nativeCost).choose
      let clockCompare:=fun i:Fin levels=>clockOccupancy i*
        (forcingTransitionPrice (ag.integerPacketTransitionCost win.window win.closed win.inside (historyOrder i.succ))
          (historyOrder i.succ)*gramCost i)
      let commonCost:=∑ i:Fin levels,max 0 (clockCompare i)
      let ownerFee := gaussianProjectionFactor ag win.window win.closed win.inside m
      let movementAtlas := (∑ j∈Finset.range (m+4),(j.factorial:ℝ))*
        (gaussianProjectionTransition ag win.window win.closed win.inside (m+2))^(m+3)
      let clockSigns := ownerFee*signCost*Real.sqrt (countFee*occupancyBudget)
      let clockMotion := movementAtlas*movementCost*Real.sqrt (countFee*occupancyBudget)
      let initialTail:=physicalSharedTailPrice birthOrder densityFees
      pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates nativeCost=par ∧
      pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates clockNormalBook=par ∧
      ((nativeCost.mean 0).loss=0 ∧ (clockNormalBook.mean 0).loss=0 ∧
        ((clockNormalBook.mean 0).coefficient:ℝ)=(mean₀:ℝ)/2 ∧
        1≤(nativeCost.meanError 0:ℝ)) ∧
      ((9/8:ℝ)≤(blockExponent stage/4096)*levels ∧ 0<floor ∧ meanN≤historyOrder (Fin.last levels) ∧
        (∀ i:Fin levels, historyOrder i.castSucc=historyOrder i.succ+historyTaylor i+5) ∧
        (∀ i:Fin (levels+1), historyOrder i+2≤need+2) ∧
        (∀ i:Fin levels,8*(historyOrder i.succ+1)≤receiver) ∧
        birthObserver stage+pLayer+5≤birthOrder ∧
        installedBank.RadialAngularInventory degreeAt birthObserver coord angularFee ∧
        (∀i:Fin levels,historyOrder i.succ≤birthObserver stage) ∧
        ∀i:Fin levels,0<i.val→meanJ+1+meanDegree i≤historyOrder i.castSucc) ∧
      (meanOrder:ℝ)*par.β≤blockExponent stage/160 ∧
      ((meanOrder:ℕ):ℝ≥0)*(nativeCost.mean 0).coefficient≤nativeCost.meanMovement 0 ∧
      allCount≤(nativeCost.primaryCount.coefficient:ℝ) ∧
      (∀i:Fin levels,clockOccupancy i≤occupancyBudget) ∧
      (∀i:Fin levels,clockCompare i≤commonCost) ∧
      0≤initial ∧ (∀ p,0≤solution p ∧ solution p≤fee p) ∧ 0≤firstCost ∧ 0≤projectionCost ∧ 0≤signCost ∧ 0≤movementCost ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→h≤1 ∧ h^(blockExponent stage/4096)≤1/2 ∧
        (3*εobs+2*commonCost)*h^(3*blockExponent stage/8192)≤h^(blockExponent stage/4096) ∧
        h≤(primaryEntry:ℝ) ∧ h≤(splitEntry:ℝ) ∧
        (Real.sqrt (h^blockExponent stage)/(33*h^(blockExponent stage/2-blockExponent stage/640)/128))
          *initialTail≤1/2 ∧
        h≤fixedSourceThreshold tailBudget (CriticalEmbedding.Feedback.stepExponent par levels) (min 1 (1/2:ℝ)) ∧
        (∀ i:Fin levels,
          let x:=blockExponent stage+2*CriticalEmbedding.Feedback.stepExponent par levels*i.val
          let d:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
          let prev:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val-1)
          let t:=h^(CriticalEmbedding.Feedback.localPower par levels i.val)
          let P:=CriticalEmbedding.Feedback.commonDrawParameters par levelsPositive i.val
          x∈Icc (blockExponent stage) (blockExponent stage+2*par.β) ∧
          0<d*h^par.β ∧ d^2=h^x ∧ d^2∈Icc (h^(blockExponent stage+2*par.β)) (h^blockExponent stage) ∧
          0<t ∧ t≤h ∧ d=Real.sqrt (t^blockExponent stage) ∧
          t^P.β=h^par.β ∧ t^P.η=h^par.η ∧ t^P.detLoss=h^par.detLoss ∧
          (i.val=0→d/prev=1) ∧ (0<i.val→d/prev=h^CriticalEmbedding.Feedback.stepExponent par levels ∧
            (d/prev)*retunedTail i≤min 1 (1/2:ℝ))) ∧
        ((∀ gain:ℝ,0<gain→0<gain*h^par.detLoss) ∧
          |Real.sqrt h|*(((levels:ℝ)*clockSigns)*h^2*h^(-2*((n:ℝ)*par.β)))≤h^(17/8:ℝ)/2 ∧
          |Real.sqrt h|*(((levels:ℝ)*clockMotion)*h^(-par.η)*h^(-2*((n:ℝ)*par.β)))≤h^(1/2-1/40:ℝ) ∧
          (∀ signed:Fin levels→ℝ,
            (∀ i,signed i≤clockSigns*h^2*h^(-2*((n:ℝ)*par.β))) →
            |Real.sqrt h|*(∑ i,signed i)≤h^(17/8:ℝ)/2) ∧
          ∀ motion:Fin levels→ℝ,
            (∀ i,motion i≤clockMotion*h^(-par.η)*h^(-2*((n:ℝ)*par.β))) →
            |Real.sqrt h|*(∑ i,motion i)≤h^(1/2-1/40:ℝ)) ∧
        ∀ i:Fin (levels+1),
          meanPreliminary*(max 1 (Real.sqrt (h^blockExponent stage)/CriticalEmbedding.Feedback.bandWidth par levels h i.val))^meanOrder
          ≤ ((mean₀:ℝ)/2)*(h^(blockExponent stage+2*par.β))^(-1:ℝ)) ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,
        let pred:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val-1)
        let lift:=(max 1 (Real.sqrt (h^blockExponent stage)/pred))^(meanJ+1)
        let fee:=fun j:Fin (meanDegree i+1)=>slotUnit i j*lift
        (∀j,0≤fee j) ∧
        (∀j,originalMeanGeometryFee (h:=qFrame) j₀ meanJ rowFee meanFrame inverseFee*
          (((2:ℝ)^(meanJ+1)*((2:ℝ)^(meanJ+1)*Amean*Amean)*(sourcePrices i j.val).1+
            ‖integerFeedbackStressRead j₀‖*primaryPrice i j.val)*lift)≤fee j) ∧
        (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalAtlas:ℝ)*(∑j,fee j)
          ≤ ((clockNormalBook.mean 0).coefficient:ℝ)*(h^(blockExponent stage+2*par.β))^(-1:ℝ)) ∧
      gridOrder ⟨0,levelsPositive⟩=birthGrid ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→
        let d:=Real.sqrt (h^blockExponent stage)
        let u:=33*h^(blockExponent stage/2-blockExponent stage/640)/128
        let step:=d*h^par.β
        (birthContinuum pLayer+birthLattice pLayer birthGrid)*(d/u)^(pLayer+1)+
          birthLattice pLayer birthGrid*(step/d)^birthGrid≤(1/8:ℝ)*h^(nativeRetunedOutputPower par birthN)) ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,0<i.val→
        let v:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val-1)
        let d:=CriticalEmbedding.Feedback.bandWidth par levels h i.val
        let step:=d*h^par.β
        let t:=h^(CriticalEmbedding.Feedback.localPower par levels i.val)
        let needed:ℝ:=9/8+((historyOrder i.succ:ℕ):ℝ)*(blockExponent stage/2+(clockPar i).β)
        (continuumFee i+latticeFee i (gridOrder i))*(d/v)^(historyTaylor i+1)+
          latticeFee i (gridOrder i)*(step/d)^(gridOrder i)≤(1/8:ℝ)*t^needed ∧
        t^(9/8:ℝ)≤h^(9/8:ℝ)) ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→∀ i:Fin levels,
        let t:=h^CriticalEmbedding.Feedback.localPower par levels i.val
        (r*h^par.β)^(degreeAt stage+1)*
          physicalMomentPairFee ag win (meanDegree i) (historyOrder i.succ) (degreeAt stage) meanCount
            (clockPar i) rate value mass (angularFee stage) coord ratePos (sourcePrices i)≤εobs*t^(9/8:ℝ)) ∧
      (0≤projectFee ∧ 0≤derivativeFee ∧ 0≤testFee ∧
        let terminalBase:=registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial (ℓ+1)
        let phaseFee:=‖Complex.ofRealCLM‖*(max 1 (2*ν))^m+(2:ℝ)^m*(max 1 (2*ν))^m*‖Complex.I‖
        signCost=(2*(‖Complex.reCLM‖*((2:ℝ)^m*phaseFee*((2:ℝ)^m*terminalBase*testFee))))*
          ‖nativeStressTestProduct j₀‖) ∧
      (∀ h:ℝ,0<h→h≤(enter:ℝ)→
        ((2*projectFee+1)*derivativeFee)*(33*h^(blockExponent stage/2-blockExponent stage/640)/128)≤1/2) ∧
      (∀ (u:OffsetPos), (u:ℝ)≤1→∀ (σ₁ F₀ E₀:ℝ) (G:X→Y)
        (frame:X→E qFrame→L[ℝ]Y) (strength:X→E qFrame→L[ℝ]E qFrame)
        (O K:Set X), IsOpen O→K⊆O →
        PhysicalSourceRowGeometry j₀ σ₁ G frame strength O K u u (need+2) cG G₀ R₀ R_B F₀ E₀ →
        let P:=fun y↦metricKernelProjection met (physicalMaterialShapeRow j₀ σ₁ G frame strength y)
        ForcingJet (need+1) u O K P projectFee ∧
          ForcingJet (need+1) u O K (fderiv ℝ P) derivativeFee) ∧
      (∀ b:OffsetPos,∀ {O:Set X},IsOpen O→∀ c∈O,
        ∀ P:X→S→L[ℝ]S,ForcingJet m b O O P projectFee →
        (∀ y∈O,‖P y-P c‖*(2*‖P c‖+1)≤1/2) →
        ForcingJet m b O O (fun y↦(nativeProjectionIntertwiner (P c) (P y)).inverse.comp (P y)) testFee) ∧
      (enter:ℝ)≤(profileEnter:ℝ) ∧
      installedBank.ScheduledChargedProfileRead gramFee αCost floor cap lower par ℓ receiver grade need pTail
        cG G₀ R₀ R_B (α₀^2) (max L₀ 1) R₀ R_B rowFee inverseFee ag win centers scale scaleSmall blocks metric
        Fstar smooth μ L₀ α₀ guard μpos μunit initial fee solution profileEnter ∧
      ∀ (p:PhysicalIterationState (n:=n) (M:=M))
        (phase:L→Key→X→ℝ) (wave:L→Key→ℝ) (high:ℕ),
       nativeRetunedInstalledObserver (M:=M) S qFrame par levelsPositive m≤high →
      PhysicalCorrectionOrderAt ag centers scale blocks metric Fstar μ L₀ α₀ guard stage high p →
      PhysicalIterationStandard ag centers scale scaleSmall blocks metric Fstar ((scale:ℝ)*μ) stage p →
      p.amplitude≤(enter:ℝ) →
      let site:=physicalMixedSite ag win centers scale scaleSmall (blocks stage) metric Fstar smooth μ μpos μunit stage
        par.β par.beta_pos.le par.fine_width p phase wave
      let birthWidth:OffsetPos:=⟨Real.sqrt (p.amplitude^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      (0≤physicalDemandJetFee ag stage birthOrder ∧
        (∀ o,ForcingJet birthOrder birthWidth (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) (physicalDemandJetFee ag stage birthOrder)) ∧
        PhysicalBand.Priced site site.demand (historyOrder 0) birthWidth (physicalDemandJetFee ag stage birthOrder)) ∧
      ∀ (owner:M→L)
        (R:∀ x:M,OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
          (r*site.amplitude^par.β) x)
        (partition:ReachedGaussianPartition R),
      let actualMeanTrade := ∀ i:Fin levels,
        let pred:=CriticalEmbedding.Feedback.bandWidth par levels site.amplitude (i.val-1)
        let lift:=(max 1 (Real.sqrt (site.amplitude^blockExponent stage)/pred))^(meanJ+1)
        let fee:=fun j:Fin (meanDegree i+1)=>slotUnit i j*lift
        (∀j,0≤fee j) ∧
        (∀j (room:↥partition.labels),
          originalMeanGeometryFee (h:=qFrame) (partition.equation R room).stress meanJ rowFee meanFrame inverseFee*
          (((2:ℝ)^(meanJ+1)*((2:ℝ)^(meanJ+1)*Amean*Amean)*(sourcePrices i j.val).1+
            ‖integerFeedbackStressRead (partition.equation R room).stress‖*primaryPrice i j.val)*lift)≤fee j) ∧
        (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site meanJ:ℝ)*(∑j,fee j)
          ≤ ((clockNormalBook.mean 0).coefficient:ℝ)*site.δ^(-1:ℝ)
      actualMeanTrade := by
  intro inverse action
  intro stage rawRates primary countLoss hprimary hloss bookFee bookFeeOne sheets slots levels
    levelsPositive depthPaid birthGrade birthExponent
    m par meanN meanOrder mean₀ meanPos meanPitch countFee allCount nativeCost clockMean clockNormalBook
    ℓ J sourceOrder terminal historyOrder historyTaylor birthN pLayer birthGrid birthOrder
    meanDegree receiver orderPositive primaryPositive primaryLoss pTail request grade need
    cG G₀ R₀ R_B marks V ν Bmatch firstCost nominal massCap sheetCap degreeAt observerAt coord angularFee
    rate value mass joint ratePos massOne meanBound meanMargin rawSlow birthScalar meanScalar meanFrame meanMarginPos
    inventory observerFit degreePaid εobs
    birthObserver meanJ meanCount normalAtlas meanSlow densityFees retunedPrices sourcePrices retunedTail tailBudget
    Amean primaryPrice slotUnit clockMeanUnit meanPreliminary
    clockPar continuumFee latticeFee birthContinuum birthLattice
  let plan := native_retuned_birth_spatial_entry_ordered par birthN
  have payBirth := plan.choose_spec.choose_spec
  obtain ⟨meshLoss,pitch,angle,_⟩:=nativeRegisteredTwoTierAngularBounds n stage m countLoss
  have meanMotion : ((meanOrder:ℕ):ℝ≥0)*(nativeCost.mean 0).coefficient≤nativeCost.meanMovement 0 := by
    change ((meanOrder:ℕ):ℝ≥0)*(((meanOrder:ℕ):ℝ≥0)⁻¹)≤3
    rw [mul_inv_cancel₀ (by dsimp only [meanOrder]; positivity)] <;> norm_num
  have countLossTwo:2≤nativeCost.primaryCount.loss:=hloss
  have eachCountNN:0≤countFee:=by dsimp only [countFee]; positivity
  have allCountPaid:allCount≤(nativeCost.primaryCount.coefficient:ℝ) := by
    have cp:0≤allCount:=mul_nonneg (Nat.cast_nonneg _) eachCountNN
    change allCount≤((max 2 allCount.toNNReal:ℝ≥0):ℝ)
    exact (Real.coe_toNNReal allCount cp).symm.le.trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have countFits:countFee≤(nativeCost.primaryCount.coefficient:ℝ) :=
    (le_mul_of_one_le_left eachCountNN (by exact_mod_cast (Nat.succ_le_of_lt levelsPositive))).trans allCountPaid
  have parPaid:pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates nativeCost=par :=
    pricedGridParameters_nativeFundedFirstSplitBook (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates
      primary allCount.toNNReal countLoss mean₀ bookFee bookFeeOne
  have paidOrders := ordinary_native_profile_ladder_paid inverse action pTail (receiver+1) (ℓ+1)
  have hgrades (p:ℕ) (_:p≤ℓ+1) : grade p≤need := paidOrders.1 p
  have ladder : ∀ p<ℓ+1, ordinaryNativeProfileSourceOrder inverse action (grade (p+1))+2+pTail≤grade p :=
    paidOrders.2
  have chain := history_profile_chain request pTail (receiver+1) (ℓ+1)
  have hiOrder (p:ℕ) : receiver+1≤grade p := (chain.2.1 p).1
  have velOrder : receiver+2≤need+2 := by
    have high := (hiOrder 0).trans (hgrades 0 (Nat.zero_le _))
    omega
  have sourceRequest : sourceOrder+1≤nativeRetunedFirstReceiverRequest par levelsPositive m :=
    le_max_left _ _
  have usesSource : sourceOrder+1≤receiver := sourceRequest.trans (le_max_right _ _)
  have lowRead : J≤receiver := le_max_left _ _
  have schedule := native_retuned_history_order_bound par levelsPositive terminal
  have past : meanN≤historyOrder (Fin.last levels) := by
    change meanN≤nativeRetunedHistoryOrder par levelsPositive terminal levels
    rw [schedule.1]
    exact le_max_left _ _
  have descending (i:Fin levels) : historyOrder i.castSucc=historyOrder i.succ+historyTaylor i+5 :=
    native_retuned_history_order_at_transition par levelsPositive terminal i
  have wholeRequest : 8*(historyOrder 0+1)≤nativeRetunedFirstReceiverRequest par levelsPositive m :=
    le_max_right _ _
  have clockOrders (i:Fin levels) : 8*(historyOrder i.succ+1)≤receiver := by
    have old := schedule.2 i.succ
    have quoted := wholeRequest.trans (le_max_right J (nativeRetunedFirstReceiverRequest par levelsPositive m))
    omega
  have observedOrder (i:Fin (levels+1)) : historyOrder i+2≤need+2 := by
    have read : historyOrder i≤historyOrder 0 := schedule.2 i
    have fits := wholeRequest.trans (le_max_right J (nativeRetunedFirstReceiverRequest par levelsPositive m))
    have above:=hiOrder 0
    have holds:=hgrades 0 (Nat.zero_le _)
    omega
  have birthObserverFit : birthObserver stage+pLayer+5≤birthOrder := by
    rw [show birthObserver stage=birthN from if_pos rfl]
    change birthN+pLayer+5≤max (historyOrder 0) (birthN+pLayer+5)
    exact le_max_right _ _
  have sameInventory : installedBank.RadialAngularInventory degreeAt birthObserver coord angularFee := by
    refine ⟨inventory.1,inventory.2.1,inventory.2.2.1,?_⟩
    intro k i site xm radius R trace body m hm
    have paid : birthObserver k≤observerAt k := by
      by_cases eq:k=stage
      · subst k
        simpa only [birthObserver,if_pos rfl] using observerFit
      · exact (if_neg eq : birthObserver k=observerAt k).le
    exact inventory.2.2.2 k i site xm radius R trace body m (hm.trans paid)
  have angularCover (i:Fin levels) : historyOrder i.succ≤birthObserver stage := by
    rw [show birthObserver stage=birthN from if_pos rfl]
    let ladder := fun fuel:ℕ=>Nat.rec terminal
      (fun _ out=>out+(native_retuned_taylor_degree_exists par levelsPositive out).choose+5) fuel
    have mono : Monotone ladder := by
      apply monotone_nat_of_le_succ
      intro t
      change ladder t≤ladder t+(native_retuned_taylor_degree_exists par levelsPositive (ladder t)).choose+5
      omega
    change ladder (levels-(i.val+1))≤ladder (levels-1)
    exact mono (Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le i.val)) levels)
  have budgetOrder (i:Fin levels) (later:0<i.val) : meanJ+1+meanDegree i≤historyOrder i.castSucc := by
    have minimum : terminal≤historyOrder i.succ :=
      native_retuned_history_order_lower par levelsPositive terminal i.succ.val
    have base : meanJ+1≤sourceOrder := by
      dsimp only [meanJ,meanN,sourceOrder,quarticFeedbackSourceOrder]
      omega
    have point : sourceOrder≤terminal := (le_max_right _ _).trans (le_max_right _ _)
    have h := descending i
    have p : meanDegree i=historyTaylor i := if_neg (Nat.ne_of_gt later)
    omega
  have normalPar :
      pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates clockNormalBook=par :=
    pricedGridParameters_nativeFundedFirstSplitBook (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates
      primary allCount.toNNReal countLoss clockMean bookFee bookFeeOne
  have mainLoss : (nativeCost.mean 0).loss=0 := by simp [nativeCost,nativeFundedFirstSplitBook]
  have clockLoss : (clockNormalBook.mean 0).loss=0 := by simp [clockNormalBook,nativeFundedFirstSplitBook]
  have clockPrice : ((clockNormalBook.mean 0).coefficient:ℝ)=(mean₀:ℝ)/2 := by
    simp [clockNormalBook,nativeFundedFirstSplitBook,clockMean]
  have mainError : 1≤(nativeCost.meanError 0:ℝ) := by
    norm_num [nativeCost,nativeFundedFirstSplitBook]
  have lowerPair {b:OffsetPos} {c:X} {ξ:StrongDual ℝ X} {O:Set X} {F H:X→Y} {C:ℝ}
      (price:SlowPair receiver b c ξ O F H C) : SlowPair J b c ξ O F H C := by
    obtain ⟨A,B,pa,pb,read⟩:=price
    have lower {f:X→Y} (ticket:ForcingJet (receiver+1) b O O f ((b:ℝ)^2*C)) :
        ForcingJet (J+1) b O O f ((b:ℝ)^2*C) :=
      ⟨ticket.smooth,ticket.smooth.of_le (by simp),ticket.budget.2.1,
        fun j hj x hx=>ticket.budget.2.2 j (hj.trans (Nat.succ_le_succ lowRead)) x hx⟩
    exact ⟨A,B,lower pa,lower pb,read⟩
  have moments : blockExponent stage/640 ≤ (pTail:ℝ)*par.β :=
    (registered_room_thin_moments stage (ℓ+1) par.β
      (par.η+7*(blockExponent stage/5120)) par.beta_pos).1.le
  have imm:0<cG := mul_pos (sq_pos_of_pos scale.property) (sq_pos_of_pos αpos)
  have g0:0≤G₀ := mul_nonneg scale.property.le (zero_le_one.trans (le_max_right _ _))
  have r0:0≤R₀ := mul_nonneg (Finset.sum_nonneg fun _ _↦norm_nonneg _) rowNN
  have nnV : 0≤V := mul_nonneg (Real.sqrt_nonneg _) gramNN
  have nnν : 0≤ν := mul_nonneg (by linarith only [rPos]) gramNN
  have nmarks : 0≤marks := mul_nonneg (sq_nonneg _) gramNN
  obtain ⟨projectFee,derFee,projectNN,derNN,projectBuy⟩ :=
    Convergence.ReachedNormal.exists_paid_material_projection_jets
      (q:=qFrame) j₀ met positive (need+1) R₀ R_B r0
  obtain ⟨enterProject,projectEntry⟩ := native_return_projection_entry stage ((2*projectFee+1)*derFee)
    (mul_nonneg (by linarith only [projectNN]) derNN)
  obtain ⟨initial,fee,solution,profileEnter,init,paid,profileRead⟩ :=
    installedBank.prepaid_scheduled_charged_profile_nodes rPos positive enterA sectionNN sectionPay gramNN gramPay
      αCost αNN floor cap lower upper par angle ℓ receiver grade need pTail hiOrder hgrades ladder moments
      cG G₀ R₀ R_B (α₀^2) (max L₀ 1) R₀ R_B rowFee inverseFee imm g0 r0 (sq_pos_of_pos αpos)
      (zero_le_one.trans (le_max_right _ _)) ag win centers scale scaleSmall blocks metric Fstar smooth
      μ L₀ α₀ guard μpos μunit αpos
  obtain ⟨testFee,testNN,testBuy⟩ := exists_native_return_test_jets (S:=S) (n:=n) m projectFee projectNN
  let terminalBase := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial (ℓ+1)
  have feeNN (p:Fin (ℓ+1)) : 0≤fee p := (paid p).1.trans (paid p).2
  have terminalNN : 0≤terminalBase :=
    (registered_fine_prefix fee feeNN 1 par.η (7*(blockExponent stage/5120)) initial init (ℓ+1) le_rfl).1
  let phaseFee := ‖Complex.ofRealCLM‖*(max 1 (2*ν))^m+
    (2:ℝ)^m*(max 1 (2*ν))^m*‖Complex.I‖
  let unsignedCost := 2*(‖Complex.reCLM‖*((2:ℝ)^m*phaseFee*((2:ℝ)^m*terminalBase*testFee)))
  let signCost := unsignedCost*‖nativeStressTestProduct j₀‖
  have unsignedNN : 0≤unsignedCost := by dsimp only [unsignedCost,phaseFee]; positivity
  have signNN : 0≤signCost := mul_nonneg unsignedNN (norm_nonneg _)
  obtain ⟨enterThin,thinPay⟩:=native_history_wide_clearance par
  let before : {v:ℝ // 0<v} := ⟨min (profileEnter:ℝ) enterThin,lt_min profileEnter.property enterThin.property⟩
  let beforeSigns : {v:ℝ // 0<v} := ⟨min (before:ℝ) enterProject,lt_min before.property enterProject.property⟩
  let amplitudeFee:=fun k:ℕ↦materialNativeAmplitudePrice ag ⟨win.window,win.closed,win.inside⟩ k
  let gateFee := (history_fine_masks n ℓ need).choose*max 1 ((2:ℝ)^(need+1)*amplitudeFee (need+1))
  let liftFee := registeredFineSlowLiftPrice j₀ qFrame (receiver+1) (α₀^2) (max L₀ 1) gateFee ν V rowFee inverseFee
  let movementPhase := ‖Complex.ofRealCLM‖*(max 1 (2*ν))^(m+3)+
    (2:ℝ)^(m+3)*(max 1 (2*ν))^(m+3)*‖Complex.I‖
  let movementFactor := (2:ℝ)^(m+3)*(‖Complex.reCLM‖+‖Complex.imCLM‖)*movementPhase
  let core := revisitBase par fee solution initial liftFee
  let movementCost := movementFactor*((2:ℝ)^(J+1)*core)
  have moveNN : 0≤movementCost := by
    have liftNN : 0≤liftFee := by dsimp only [liftFee,registeredFineSlowLiftPrice]; exact abs_nonneg _
    have coreNN := (registered_fine_tail_sharp par angle fee solution feeNN (fun q↦(paid q).1) 1 initial
      one_pos le_rfl init).2.1
    dsimp only [movementCost,movementFactor,movementPhase,core,revisitBase]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg liftNN coreNN))
  let gramOrder:=fun i:Fin levels=>8*(historyOrder i.succ+1)
  let scalarFee:=fun i:Fin levels=>(2:ℝ)^(gramOrder i+1)*max 1 (amplitudeFee (gramOrder i+1))
  let returnFee:=fun i:Fin levels=>revisitBase par fee solution initial (scalarFee i*liftFee)
  let startupSlot := (‖Complex.reCLM‖+‖Complex.imCLM‖)*
    registeredFineGatedPrice 0 (history_fine_masks n ℓ need).choose ‖(1:ℂ)‖ V*(solution 0*initial)
  let projectionCost := 16*2*max 0 inverseFee*‖contractionKernelCovectorOperator j₀.toLinearMap‖*
    αCost (need+1)*startupSlot
  let gramCost:=fun i:Fin levels=>visitOrderMass (historyOrder i.succ)
    (matchedVelocityPrice (gramOrder i) (max (scalarFee i*nominal) (returnFee i))
      (2*returnFee i+firstCost+projectionCost) ν)
  let occupancyFee := ((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
    ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee pLayer 0 densityFees)
  let clockOccupancy:=fun i:Fin levels=>((materialClusterRoomPrice (n:=n) M L*sheets:ℕ):ℝ)*(9:ℝ)^n*
    ((massCap:ℝ)*(sheetCap:ℝ)*physicalDensityPolynomialFee (meanDegree i) 0 (sourcePrices i))
  let occupancyBudget:=∑i:Fin levels,max 0 (clockOccupancy i)
  let clockCompare:=fun i:Fin levels=>clockOccupancy i*
    (forcingTransitionPrice (ag.integerPacketTransitionCost win.window win.closed win.inside (historyOrder i.succ))
      (historyOrder i.succ)*gramCost i)
  let commonCost:=∑ i:Fin levels,max 0 (clockCompare i)
  have clockComparePaid (i:Fin levels) : clockCompare i≤commonCost :=
    (le_max_right _ _).trans
      (Finset.single_le_sum (fun j _=>le_max_left (0:ℝ) (clockCompare j)) (Finset.mem_univ i))
  have clockOccupancyPaid (i:Fin levels) : clockOccupancy i≤occupancyBudget :=
    (le_max_right _ _).trans
      (Finset.single_le_sum (fun j _=>le_max_left (0:ℝ) (clockOccupancy j)) (Finset.mem_univ i))
  let birth : Fin levels := ⟨0,levelsPositive⟩
  have bornOccupancy : occupancyFee=clockOccupancy birth := by
    simp [occupancyFee,clockOccupancy,meanDegree,sourcePrices,birth]
  have birthOccupancyPaid : occupancyFee≤occupancyBudget :=
    bornOccupancy.le.trans (clockOccupancyPaid birth)
  let ownerFee := gaussianProjectionFactor ag win.window win.closed win.inside m
  have ownerNN : 0≤ownerFee := (gaussianProjectionFactor_spec ag win.window win.closed win.inside m).2.1
  let signedTotal := ownerFee*signCost*Real.sqrt (countFee*occupancyFee)
  let signedBudget := ownerFee*signCost*Real.sqrt (countFee*occupancyBudget)
  have signedNN : 0≤signedBudget := mul_nonneg (mul_nonneg ownerNN signNN) (Real.sqrt_nonneg _)
  have signedPaid : signedTotal≤signedBudget :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left birthOccupancyPaid eachCountNN)) (mul_nonneg ownerNN signNN)
  have clocksOne : (1:ℝ)≤levels := by exact_mod_cast (Nat.succ_le_of_lt levelsPositive)
  obtain ⟨enterSigns,payAllSigns⟩ := native_signed_sum_entry par ((levels:ℝ)*signedBudget)
    (mul_nonneg (Nat.cast_nonneg _) signedNN)
  have paySigns (h:ℝ) (hp:0<h) (fit:h≤(enterSigns:ℝ)) :
      |Real.sqrt h|*(signedTotal*h^2*h^(-2*((n:ℝ)*par.β)))≤h^(17/8:ℝ)/2 := by
    refine le_trans ?_ (payAllSigns h hp fit)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (signedPaid.trans (le_mul_of_one_le_left signedNN clocksOne)) (sq_nonneg h))
      (Real.rpow_nonneg hp.le _)) (abs_nonneg _)
  let beforeMotion : {v:ℝ // 0<v} := ⟨min (beforeSigns:ℝ) enterSigns,lt_min beforeSigns.property enterSigns.property⟩
  let movementAtlas := (∑ j∈Finset.range (m+4),(j.factorial:ℝ))*
    (gaussianProjectionTransition ag win.window win.closed win.inside (m+2))^(m+3)
  have chartNN : 0≤movementAtlas := by
    have pos := (gaussianProjectionFactor_spec ag win.window win.closed win.inside (m+2)).1
    dsimp only [movementAtlas]; positivity
  let motionTotal := movementAtlas*movementCost*Real.sqrt (countFee*occupancyFee)
  let motionBudget := movementAtlas*movementCost*Real.sqrt (countFee*occupancyBudget)
  have motionNN : 0≤motionBudget := mul_nonneg (mul_nonneg chartNN moveNN) (Real.sqrt_nonneg _)
  have motionPaid : motionTotal≤motionBudget :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left birthOccupancyPaid eachCountNN)) (mul_nonneg chartNN moveNN)
  obtain ⟨enterMotion,payAllMotion⟩:=native_movement_sum_entry par ((levels:ℝ)*motionBudget)
    (mul_nonneg (Nat.cast_nonneg _) motionNN)
  have payMotion (h:ℝ) (hp:0<h) (fit:h≤(enterMotion:ℝ)) :
      |Real.sqrt h|*(motionTotal*h^(-par.η)*h^(-2*((n:ℝ)*par.β)))≤h^(1/2-1/40:ℝ) := by
    refine le_trans ?_ (payAllMotion h hp fit)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (motionPaid.trans (le_mul_of_one_le_left motionNN clocksOne)) (Real.rpow_nonneg hp.le _))
      (Real.rpow_nonneg hp.le _)) (abs_nonneg _)
  let basic : {v:ℝ // 0<v} := ⟨min (beforeMotion:ℝ) enterMotion,lt_min beforeMotion.property enterMotion.property⟩
  obtain ⟨enter,gate⟩ := refinement_gate stage (fun _ : Fin 1↦3*εobs+2*commonCost) (fun _↦basic)
  let nativeUnit := (Real.sqrt occupancyBudget*((1+(2:ℝ)^(receiver+1)*(2*ν))*revisitBase par fee solution initial liftFee)).toNNReal
  let nativeChart := returnedVelocityChartPrice (ag.returnedVelocityTransition win.window win.closed win.inside sourceOrder) sourceOrder
  let primaryEntry := (buy_returned_primary_velocity_entry nativeCost.primaryCount nativeUnit nativeChart nativeCost.primary
    sourceOrder orderPositive (par.β+par.η) (add_pos par.beta_pos par.eta_pos) primaryPositive primaryLoss).choose
  let splitEntry := (buy_quadratic_split_entry (κ:=Key) (q:=qFrame) j₀ dual gridBasis ag win stage m rawRates nativeCost).choose
  have slotUnitNN (i:Fin levels) (j:Fin (meanDegree i+1)) : 0≤slotUnit i j := le_max_left _ _
  have clockMeanUnitNN (i:Fin levels) : 0≤clockMeanUnit i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) normalAtlas.property)
      (Finset.sum_nonneg (fun j _=>slotUnitNN i j))
  have meanNN : 0≤meanPreliminary := Finset.sum_nonneg (fun i _=>clockMeanUnitNN i)
  obtain ⟨meanEntry,meanPaid⟩ := Endpoint.history_normal_promotion_entry par levelsPositive meanOrder
    meanPitch meanPreliminary ((mean₀:ℝ)/2) meanNN meanPos
  obtain ⟨birthNN,birthEntry,birthPaid⟩ := exists_physicalDemandJetFee_at_history_birth ag win centers scale scaleSmall
    blocks metric Fstar smooth μ μpos μunit stage birthOrder par 32 (by norm_num) densityFees
    birthGrade birthExponent
  let initialTail:=physicalSharedTailPrice birthOrder densityFees
  have initialTailNN : 0≤initialTail := zero_le_one.trans (by
    simpa using physicalSharedTailPrice_prefix birthOrder densityFees (p:=0) (Nat.zero_le _))
  have wideGain : 0<blockExponent stage/640 := div_pos (blockExponent_pos _) (by norm_num)
  have initialGate:=fixedSourceThreshold_spec (show 0≤(128/33:ℝ)*initialTail by positivity)
    wideGain (by norm_num : (0:ℝ)<1/2)
  let initialEntry : {v:ℝ // 0<v} := ⟨_,initialGate.1⟩
  let birthCap : {v:ℝ // 0<v} := ⟨min (birthEntry:ℝ) initialEntry,lt_min birthEntry.property initialEntry.property⟩
  have tailBudgetNN : 0≤tailBudget:=Finset.sum_nonneg (fun i _=>le_max_left (0:ℝ) (retunedTail i))
  have tailPaid (i:Fin levels) : retunedTail i≤tailBudget :=
    (le_max_right _ _).trans
      (Finset.single_le_sum (fun j _=>le_max_left (0:ℝ) (retunedTail j)) (Finset.mem_univ i))
  have adjacentPitch := (CriticalEmbedding.Feedback.step_range par levelsPositive).1
  have adjacentGate:=fixedSourceThreshold_spec tailBudgetNN adjacentPitch
    (lt_min one_pos (by norm_num : (0:ℝ)<1/2))
  let adjacentEntry : {v:ℝ // 0<v} := ⟨_,adjacentGate.1⟩
  let spatialEntry : {v:ℝ // 0<v} := ⟨min (birthCap:ℝ) adjacentEntry,lt_min birthCap.property adjacentEntry.property⟩
  have contNN (i:Fin levels) : 0≤continuumFee i := zero_le_one.trans (le_max_left _ _)
  have gridNN (i:Fin levels) (G:ℕ) : 0≤latticeFee i G := zero_le_one.trans (le_max_left _ _)
  obtain ⟨laterGrid,gridEntry,gridOne,gridPaid⟩ := native_predecessor_spatial_history_entry par levelsPositive terminal
    (fun i G=>continuumFee i+latticeFee i G) latticeFee
    (fun i G=>add_nonneg (contNN i) (gridNN i G)) gridNN (1/8) (by norm_num)
  have birthContNN (p:ℕ):0≤birthContinuum p:=zero_le_one.trans (le_max_left _ _)
  have birthLatticeNN (p G:ℕ):0≤birthLattice p G:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨birthGridEntry,birthGridOne,birthGridPaid⟩ := payBirth
    (fun p G=>birthContinuum p+birthLattice p G) birthLattice
    (fun p G=>add_nonneg (birthContNN p) (birthLatticeNN p G)) birthLatticeNN (1/8) (by norm_num)
  let gridOrder:=fun i:Fin levels=>if i.val=0 then birthGrid else laterGrid i
  have gridAtBirth : gridOrder ⟨0,levelsPositive⟩=birthGrid:=if_pos rfl
  obtain ⟨angularEntry,angularOne,angularPaid⟩ := native_scheduled_angular_entry ag win par levelsPositive
    meanDegree (fun i=>historyOrder i.succ) (degreeAt stage) meanCount degreePaid
    r rate value mass (angularFee stage) coord ratePos rPos.le sourcePrices εobs (by dsimp only [εobs]; norm_num)
  let nativeGridEntry : {v:ℝ // 0<v}:=
    ⟨min (gridEntry:ℝ) birthGridEntry,lt_min gridEntry.property birthGridEntry.property⟩
  let signedGridEntry : {v:ℝ // 0<v}:=
    ⟨min (nativeGridEntry:ℝ) angularEntry,lt_min nativeGridEntry.property angularEntry.property⟩
  let geometryEntry : {v:ℝ // 0<v} :=
    ⟨min (spatialEntry:ℝ) signedGridEntry,lt_min spatialEntry.property signedGridEntry.property⟩
  let tailEntry : {v:ℝ // 0<v} := ⟨min (meanEntry:ℝ) geometryEntry,lt_min meanEntry.property geometryEntry.property⟩
  let fullEntry: {v:ℝ // 0<v} :=
    ⟨min (enter:ℝ) (min (primaryEntry:ℝ) (min (splitEntry:ℝ) (tailEntry:ℝ))),
      lt_min enter.property (lt_min primaryEntry.property (lt_min splitEntry.property tailEntry.property))⟩
  have paidBirthDensity (h:ℝ) (hp:0<h) (initialFit:h≤(initialEntry:ℝ)) :
      (Real.sqrt (h^blockExponent stage)/(33*h^(blockExponent stage/2-blockExponent stage/640)/128))
        *initialTail≤1/2 := by
    have initialCash:((128/33:ℝ)*initialTail)*h^(blockExponent stage/640)≤1/2 := by
      simpa only [one_mul,pow_one,mul_one,mul_comm] using
        initialGate.2.2 h 1 hp initialFit one_pos le_rfl 1 le_rfl _ (by positivity) le_rfl
    have trueRatio:Real.sqrt (h^blockExponent stage)/(33*h^(blockExponent stage/2-blockExponent stage/640)/128)=
        (128/33:ℝ)*h^(blockExponent stage/640) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
      rw [show blockExponent stage*(1/2:ℝ)=
        (blockExponent stage/2-blockExponent stage/640)+(blockExponent stage/640) by ring,Real.rpow_add hp]
      field_simp [(Real.rpow_pos_of_pos hp (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
    rw [trueRatio]
    calc
      _ = ((128/33:ℝ)*initialTail)*h^(blockExponent stage/640) := by ring
      _ ≤ _ := initialCash
  refine ⟨initial,fee,solution,signCost,movementCost,projectFee,derFee,testFee,gridOrder,profileEnter,fullEntry,?_⟩
  have capBefore : (enter:ℝ)≤(basic:ℝ) := ((gate enter enter.property le_rfl).2.2 0).1
  have signsLimit : (fullEntry:ℝ)≤(beforeSigns:ℝ) :=
    ((((min_le_left (enter:ℝ) _).trans capBefore).trans (min_le_left _ _)).trans (min_le_left _ _))
  have profileLimit : (fullEntry:ℝ)≤(profileEnter:ℝ) :=
    (signsLimit.trans (min_le_left _ _)).trans (min_le_left _ _)
  have projectLimit : (fullEntry:ℝ)≤(enterProject:ℝ) := signsLimit.trans (min_le_right _ _)
  have projectSmall (h:ℝ) (hp:0<h) (entered:h≤(fullEntry:ℝ)):
      ((2*projectFee+1)*derFee)*(33*h^(blockExponent stage/2-blockExponent stage/640)/128)≤1/2 :=
    projectEntry h hp (entered.trans projectLimit)
  dsimp only

  have χNN : 0≤(history_fine_masks n ℓ need).choose :=
    zero_le_one.trans (history_fine_masks n ℓ need).choose_spec.1
  have slotNN : 0≤startupSlot := by
    dsimp only [startupSlot,registeredFineGatedPrice,registeredFineCovectorPrice]
    have solutionNN := (paid 0).1
    positivity
  have projectionNN : 0≤projectionCost := by
    dsimp only [projectionCost]
    have paidA:=αNN (need+1)
    positivity
  have oneMatch : 1≤Bmatch := by
    dsimp only [Bmatch]; linarith only [abs_nonneg α₀⁻¹,abs_nonneg (α₀⁻¹*L₀),
      abs_nonneg (2*inverseFee*(1+rowFee)),abs_nonneg (2*cap),
      abs_nonneg ((history_fine_masks n ℓ need).choose),abs_nonneg V,abs_nonneg ν]
  have boundMatch (a b c d e f g : ℝ) : let total := 1+|a|+|b|+|c|+|d|+|e|+|f|+|g|
      a≤total ∧ b≤total ∧ c≤total ∧ d≤total ∧ e≤total ∧ f≤total ∧ g≤total := by
    intro total
    dsimp only [total]
    have ha := le_abs_self a
    have hb := le_abs_self b
    have hc := le_abs_self c
    have hd := le_abs_self d
    have he := le_abs_self e
    have hf := le_abs_self f
    have hg := le_abs_self g
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d,abs_nonneg e,abs_nonneg f,abs_nonneg g]
  obtain ⟨invMatch,gradMatch,feeMatch,capMatch,cutMatch,rightMatch,freqMatch⟩ :=
    boundMatch α₀⁻¹ (α₀⁻¹*L₀) (2*inverseFee*(1+rowFee)) (2*cap)
      (history_fine_masks n ℓ need).choose V ν
  have firstNN : 0≤firstCost := by
    have mNN : 0≤max Bmatch (complementaryPrice Bmatch) := (zero_le_one.trans oneMatch).trans (le_max_left _ _)
    have bNN : 0≤Bmatch := zero_le_one.trans oneMatch
    dsimp only [firstCost,positionGatePrice,gaussianCutPrice,symbolErrorCost]
    positivity
  have clockTrades : (∀ h:ℝ,0<h→h≤(fullEntry:ℝ)→∀ i:Fin levels,
        let pred:=CriticalEmbedding.Feedback.bandWidth par levels h (i.val-1)
        let lift:=(max 1 (Real.sqrt (h^blockExponent stage)/pred))^(meanJ+1)
        let fee:=fun j:Fin (meanDegree i+1)=>slotUnit i j*lift
        (∀j,0≤fee j) ∧
        (∀j,originalMeanGeometryFee (h:=qFrame) j₀ meanJ rowFee meanFrame inverseFee*
          (((2:ℝ)^(meanJ+1)*((2:ℝ)^(meanJ+1)*Amean*Amean)*(sourcePrices i j.val).1+
            ‖integerFeedbackStressRead j₀‖*primaryPrice i j.val)*lift)≤fee j) ∧
        (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalAtlas:ℝ)*(∑j,fee j)
          ≤ ((clockNormalBook.mean 0).coefficient:ℝ)*(h^(blockExponent stage+2*par.β))^(-1:ℝ)) := by
    intro h hp small i pred lift feeAt
    have native : h≤min (primaryEntry:ℝ) (min (splitEntry:ℝ) (tailEntry:ℝ)):=small.trans (min_le_right _ _)
    have hmean : h≤(meanEntry:ℝ):=
      ((native.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    let k : Fin (levels+1) := ⟨i.val-1,(Nat.sub_le _ _).trans_lt (i.isLt.trans (Nat.lt_succ_self _))⟩
    have paid := (meanPaid h hp hmean).2 k
    have liftNN : 0≤lift := by dsimp only [lift]; positivity
    have each (j:Fin (meanDegree i+1)) :
        originalMeanGeometryFee (h:=qFrame) j₀ meanJ rowFee meanFrame inverseFee*
          (((2:ℝ)^(meanJ+1)*((2:ℝ)^(meanJ+1)*Amean*Amean)*(sourcePrices i j.val).1+
            ‖integerFeedbackStressRead j₀‖*primaryPrice i j.val)*lift)≤feeAt j := by
      change _≤slotUnit i j*lift
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) liftNN
    have priceSum : clockMeanUnit i≤meanPreliminary :=
      Finset.single_le_sum (fun j _=>clockMeanUnitNN j) (Finset.mem_univ i)
    have spends : meanPreliminary*lift≤((mean₀:ℝ)/2)*(h^(blockExponent stage+2*par.β))^(-1:ℝ) := paid
    refine ⟨fun j=>mul_nonneg (slotUnitNN i j) liftNN,each,?_⟩
    rw [clockPrice]
    calc
      _ = clockMeanUnit i*lift := by
        dsimp only [feeAt,clockMeanUnit]
        rw [←Finset.sum_mul]
        ring
      _ ≤ meanPreliminary*lift := mul_le_mul_of_nonneg_right priceSum liftNN
      _ ≤ _ := spends
  refine ⟨parPaid,normalPar,⟨mainLoss,clockLoss,clockPrice,mainError⟩,
    ⟨depthPaid,lower,past,descending,observedOrder,clockOrders,birthObserverFit,sameInventory,angularCover,budgetOrder⟩,meanPitch,meanMotion,allCountPaid,
    clockOccupancyPaid,clockComparePaid,init,paid,firstNN,projectionNN,signNN,moveNN,?_,clockTrades,gridAtBirth,?_,?_,?_,
    ⟨projectNN,derNN,testNN,rfl⟩,projectSmall,?_,testBuy,profileLimit,profileRead,?_⟩
  · intro h hp small
    obtain ⟨one,half,spent⟩:=gate h hp (small.trans (min_le_left _ _))
    have next : h≤(basic:ℝ):=(spent 0).1
    have motion : h≤(enterMotion:ℝ):=next.trans (min_le_right _ _)
    have signs : h≤(enterSigns:ℝ):=(next.trans (min_le_left _ _)).trans (min_le_right _ _)
    have native : h≤min (primaryEntry:ℝ) (min (splitEntry:ℝ) (tailEntry:ℝ)):=small.trans (min_le_right _ _)
    have rest : h≤min (splitEntry:ℝ) (tailEntry:ℝ):=native.trans (min_le_right _ _)
    have geoFit:h≤(geometryEntry:ℝ):=(rest.trans (min_le_right _ _)).trans (min_le_right _ _)
    have spaceFit:h≤(spatialEntry:ℝ):=geoFit.trans (min_le_left _ _)
    have birthFit:h≤(birthCap:ℝ):=spaceFit.trans (min_le_left _ _)
    have adjFit:h≤(adjacentEntry:ℝ):=spaceFit.trans (min_le_right _ _)
    have initialFit:h≤(initialEntry:ℝ):=birthFit.trans (min_le_right _ _)
    have initialFloorCash:=paidBirthDensity h hp initialFit
    have adjCash : h^(CriticalEmbedding.Feedback.stepExponent par levels)*tailBudget≤min 1 (1/2:ℝ) := by
      simpa only [one_mul,mul_one,pow_one] using
        adjacentGate.2.2 h 1 hp adjFit one_pos le_rfl 1 le_rfl tailBudget tailBudgetNN le_rfl
    refine ⟨one,half,(spent 0).2,native.trans (min_le_left _ _),rest.trans (min_le_left _ _),initialFloorCash,adjFit,?_,
      ⟨fun gain hg=>mul_pos hg (Real.rpow_pos_of_pos hp _),payAllSigns h hp signs,payAllMotion h hp motion,?_,?_⟩,
      (meanPaid h hp ((rest.trans (min_le_right _ _)).trans (min_le_left _ _))).2⟩
    · intro i x d prev t P
      let k : Fin (levels+1) := i.castSucc
      obtain ⟨ranged,pitchPos,squared,wavelength⟩ := Endpoint.scheduled_wave_bounds par levelsPositive hp one k
      obtain ⟨tpos,tle,clock,beta,eta,det⟩ :=
        CriticalEmbedding.Feedback.commonDraw_band par levelsPositive hp one i.val
      have prevPos : 0<prev := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
      refine ⟨ranged,pitchPos,squared,wavelength,tpos,tle,clock,beta,eta,det,?_,?_⟩
      · intro birth
        have widths : d=prev := by simp only [d,prev,birth,Nat.zero_sub]
        rw [widths,div_self prevPos.ne']
      · intro later
        have index : i.val-1+1=i.val := Nat.sub_add_cancel (Nat.succ_le_of_lt later)
        have path := (CriticalEmbedding.Feedback.band_step par levelsPositive hp one (i.val-1)).2.2.2.2.2
        have eq : d=prev*h^CriticalEmbedding.Feedback.stepExponent par levels := by
          rw [index] at path
          exact path
        have ratio : d/prev=h^CriticalEmbedding.Feedback.stepExponent par levels := by
          rw [eq]
          field_simp [prevPos.ne'] <;> ring
        refine ⟨ratio,?_⟩
        rw [ratio]
        exact (mul_le_mul_of_nonneg_left (tailPaid i) (Real.rpow_nonneg hp.le _)).trans adjCash
    · intro signed each
      have total : (∑ i,signed i)≤(levels:ℝ)*signedBudget*h^2*h^(-2*((n:ℝ)*par.β)) := by
        calc
          _ ≤ ∑ _i:Fin levels,signedBudget*h^2*h^(-2*((n:ℝ)*par.β)) :=
              Finset.sum_le_sum (fun i _=>each i)
          _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
      exact (mul_le_mul_of_nonneg_left total (abs_nonneg _)).trans (payAllSigns h hp signs)
    · intro moves each
      have total : (∑ i,moves i)≤(levels:ℝ)*motionBudget*h^(-par.η)*h^(-2*((n:ℝ)*par.β)) := by
        calc
          _ ≤ ∑ _i:Fin levels,motionBudget*h^(-par.η)*h^(-2*((n:ℝ)*par.β)) :=
              Finset.sum_le_sum (fun i _=>each i)
          _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
      exact (mul_le_mul_of_nonneg_left total (abs_nonneg _)).trans (payAllMotion h hp motion)
  · intro h hp entered
    have budget : h≤(tailEntry:ℝ) :=
      ((entered.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have geometry : h≤(geometryEntry:ℝ) := budget.trans (min_le_right _ _)
    have hg : h≤(birthGridEntry:ℝ):=
      ((geometry.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact birthGridPaid h hp hg
  · intro h hp entered
    have budget : h≤(tailEntry:ℝ) :=
      ((entered.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have geometry : h≤(geometryEntry:ℝ) := budget.trans (min_le_right _ _)
    have hg : h≤(gridEntry:ℝ):=
      ((geometry.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    intro i later v d step t needed
    have ordered := gridPaid h hp hg i later
    have allowance := native_predecessor_spatial_allowance par levelsPositive h hp (hg.trans gridOne)
      i (historyOrder i.succ)
    have same : gridOrder i=laterGrid i:=if_neg (Nat.ne_of_gt later)
    rw [same]
    exact ⟨ordered.trans (mul_le_mul_of_nonneg_left allowance.1 (by norm_num)),allowance.2⟩
  · intro h hp entered
    have budget : h≤(tailEntry:ℝ) :=
      ((entered.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have geometry : h≤(geometryEntry:ℝ) := budget.trans (min_le_right _ _)
    have hg : h≤(angularEntry:ℝ):=(geometry.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact angularPaid h hp hg
  · intro u small σ₁ F₀ E₀ G frame strength O K op inside geo
    exact projectBuy u small σ₁ cG G₀ F₀ E₀ G frame strength O K op inside geo
  intro p phase wave high highFit source standard fullEnter site birthWidth
  have enteredTail : p.amplitude≤(tailEntry:ℝ) :=
    ((fullEnter.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have enteredGeometry : p.amplitude≤(geometryEntry:ℝ) := enteredTail.trans (min_le_right _ _)
  have enteredSpatial : p.amplitude≤(spatialEntry:ℝ) := enteredGeometry.trans (min_le_left _ _)
  have enteredBirthCap : p.amplitude≤(birthCap:ℝ) := enteredSpatial.trans (min_le_left _ _)
  have enteredBirth : p.amplitude≤(birthEntry:ℝ) := enteredBirthCap.trans (min_le_left _ _)
  have birthRead := birthPaid p phase wave standard enteredBirth
  refine ⟨⟨birthNN,birthRead,?_⟩,?_⟩
  · intro o
    have paid := birthRead o
    exact ⟨paid.smooth,paid.budget.1.of_le (by exact_mod_cast
      (show historyOrder 0≤birthOrder from le_max_left _ _)),paid.budget.2.1,
      fun k hk y hy=>paid.budget.2.2 k (hk.trans (le_max_left _ _)) y hy⟩
  intro owner R partition actualMeanTrade i pred lift fee
  have paid := clockTrades site.amplitude site.positive fullEnter i
  refine ⟨paid.1,?_,?_⟩
  · intro j room
    have stress : (partition.equation R room).stress=j₀ := (R room.val).tensor_eq
    simpa only [stress] using paid.2.1 j
  · simpa only [normalMeanChartPrice,normalAtlas] using paid.2.2


end OriginalMixedMomentCost

end RegisteredMixedCenterPlacement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

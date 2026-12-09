import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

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
    (g : Reference.Draft.Metric n M) (horizontal : Reference.Draft.horizontalStart n M)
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
      (requestedJ:=requestedJ) dimension horizontal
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
    (g : Reference.Draft.Metric n M) (horizontal : Reference.Draft.horizontalStart n M)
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
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension horizontal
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
    (g : Reference.Draft.Metric n M) (horizontal : Reference.Draft.horizontalStart n M)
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
    Endpoint.absoluteEndpoint_spatial_grid_installation (q:=q) j dual basis dimension g horizontal requestedJ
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
    (other : Key → M → ℝ) (later : Key → ℝ) (D : MixedIntegerWord Key ι S F n q)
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
    ∀ (slot : Fin U.weight.count), D.label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      D.source = cover.source slot →
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
    let j := key.1
    let c := physicalLatticeSite (step : ℝ) key.2.val
    let N := (R i.val).normal
    let P := (R i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let e := site.chart (owner i.val)
    let W := D.withFoldedSource tensor L U U U 0 mask
    let ξ := (src slot).frequency
    let symbol := mixedStressPencil tensor (N.row c) ξ
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    ∀ {ε floor cap : ℝ}, 0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    0 < floor → 0 ≤ cap → P.PolynomialGaussianBounds P.samplingRadius floor cap →
    tsupport mask ⊆ P.window ∩ e.target →
    finrank ℝ (mixedStressPencil N.stress (N.row c) ((P.original j).frequency
       (c,(P.original j).offset c+P.samplingRadius • t.val))).ker = 2 →
    fderiv ℝ (L.phase D.source (.inl slot.val)) c = ξ ∧
    L.wavelength D.source (.inl slot.val) = d^2 ∧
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
  have ownerEq : D.source = owner i.val :=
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
  have source : D.source = mat.source := actual.trans (receipt.1 slot).2.1.symm
  have grad : fderiv ℝ (L.phase D.source (.inl slot.val)) c = ξ := by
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
    (D : MixedIntegerWord Key ι S F n q) (N : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ : ℝ)
    (raw : D.Raw tensor β basis (site.chart D.source) site.G site.slope site.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ N)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart D.source
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let rawProj := fun x ↦ metricKernelProjection (D.H x) (D.B x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse (D.H x) (D.B x)
    ∀ z ∈ D.domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ v : (D.B D.center).ker,
      let error := fun x ↦ transport x (rawProj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((D.B x-D.B D.center) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖D.B z-D.B D.center‖*‖v.val‖ := by
  intro ob own C back transport rawProj ownProj inv z hz overlap reached v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun v : Y ↦ (site.scale:ℝ)⁻¹ • v) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have physical := (reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn
  have rows : ContDiffOn ℝ ∞ D.B D.domain := by
    apply (physicalMaterialShapeRow_smooth tensor site.slope (site.G ∘ (ob.symm : X → M))
      D.frame D.strength raw.rowSmooth).congr
    intro y hy
    exact PhysicalRowReading.eq_material (j:=tensor) (μ:=site.slope) (G:=site.G ∘ (ob.symm : X → M))
      (frame:=D.frame) (strength:=D.strength) (B:=D.B) (raw.shape y hy)
      (physical.contDiffAt (ob.open_target.mem_nhds (raw.inChart hy)))
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := D.domain, openDomain := raw.openDomain, inside := raw.inChart,
      support := ∅, compact := isCompact_empty, buffered := empty_subset _,
      stress := tensor, metric := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv,
      row := D.B, frame := fun x ↦ (D.frame x).comp (D.strength x), forcing := 0,
      metricSmooth := contDiffOn_const, rowSmooth := rows, frameSmooth := raw.frameSmooth.clm_comp raw.strengthSmooth,
      forcingSmooth := contDiffOn_const, positive := fun _ _ _ hn ↦ real_inner_self_pos.mpr hn,
      onto := raw.surj, vanishes := fun _ _ _ ↦ rfl, normal := raw.normal, shape := raw.shape }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have localError := normal_room_projection_germ reg hob hown actual C D.H met raw.positive dim
    raw.immersion z hz overlap reached D.center v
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
    (k : Fin 3) (mask : M → ℝ) (D : MixedIntegerWord Key ι S F n q)
    (inside : D.domain ⊆ (site.chart D.source).target) (owner : ι) :
    let L := site.withMaterialPhases phase wave
    let ob := site.chart D.source
    let own := site.chart owner
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let W := D.withFoldedSource tensor L U V Z k (mask ∘ (ob.symm : X → M))
    let DW := ({D with source := owner} : MixedIntegerWord Key ι S F n q)
    let O := DW.withFoldedSource tensor L U V Z k (mask ∘ (own.symm : X → M))
    ∀ z ∈ D.domain, ob.symm z ∈ own.source →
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
    have raw := D.withFoldedSource_reads tensor site phase wave U V Z k (mask ∘ (ob.symm : X → M))
      inside owner z hz hit u v
    have material := quarticFoldedSourceRows_principal tensor KU KV KZ own own D.label k
      (mask ∘ (own.symm : X → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)
    change integerReturnPrincipal tensor W.forcing u v z =
      (mask (ob.symm z) : ℂ)*(foldedIntegerSource (L.forcing U V Z k owner (fderiv ℝ back z u)
        (fderiv ℝ back z v) (back z)) D.label + foldedIntegerSource (L.forcing U V Z k owner
        (fderiv ℝ back z v) (fderiv ℝ back z u) (back z)) D.label)/2 at raw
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
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (D : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : M → ℝ) (op : IsOpen D.domain) (inside : D.domain ⊆ (site.chart D.source).target)
    {samples : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart D.source).symm : X → M))
      D.frame D.strength D.domain samples ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart D.source
    let own := site.chart (owner i.val)
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) D.frame D.strength
    let P := fun x ↦ metricKernelProjection met (row x)
    let P₁ := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    let L := site.withMaterialPhases phase wave
    let W := D.withFoldedSource tensor L U V Z grade (mask ∘ (ob.symm : X → M))
    let O := ({D with source := owner i.val} : MixedIntegerWord Key ι S F n q).withFoldedSource tensor L U V Z grade
      (mask ∘ (own.symm : X → M))
    let half := fun x ↦ (2:ℂ)⁻¹ • ((Complex.ofRealCLM.comp (O.forcing.1 (back x))) +
      Complex.I • (Complex.ofRealCLM.comp (O.forcing.2 (back x))))
    ∀ z ∈ D.domain, ob.symm z ∈ own.source → back z ∈ (E₀.collarEquation R i).domain →
      ∀ c (v : (row c).ker),
        let raw := fun x ↦ (((W.forcing.1 x (P x v.val):ℝ):ℂ)+Complex.I*((W.forcing.2 x (P x v.val):ℝ):ℂ))/2
        let principal := fun x ↦ half x (P₁ x (T x v.val))
        (raw =ᶠ[𝓝 z] fun x ↦ principal x-half x (P₁ x (T x (inv x ((row x-row c) v.val))))) ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ D.domain → K ⊆ samples → c ∈ K → z ∈ K →
          ‖raw z-principal z‖ ≤ ‖half z‖*(‖P₁ z‖*‖T z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*‖integerFeedbackStressRead tensor‖*
              (R₀*Δ/ell)*‖z-c‖)*‖v.val‖) := by
  intro ob own back T row P P₁ inv L W O half z hz hit live c v raw principal
  have pulled (x : X) (hx : x ∈ D.domain) (ho : ob.symm x ∈ own.source) :
      raw x = half x (T x (P x v.val)) := by
    obtain ⟨re,im⟩ := Endpoint.folded_rows_in_owner_chart tensor site phase wave U V Z grade mask D inside
      (owner i.val) x hx ho
    change W.forcing.1 x = (O.forcing.1 (back x)).comp (T x) at re
    change W.forcing.2 x = (O.forcing.2 (back x)).comp (T x) at im
    dsimp only [raw]
    rw [re,im]
    simp only [half,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  obtain ⟨germ,_,price⟩ := Endpoint.charged_room_carrier_projection_germ R E₀ i D.source D.frame D.strength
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

/-- The selected lower fields pay the actual folded word in its source chart,
before a determinant or an inverse on that word is considered. -/
theorem _root_.CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {L : MixedPhysicalSite Key ι n M}
    {D : MixedIntegerWord Key ι S F n q} {U V Z : MixedPhysicalWeight Key n M}
    {grade : Fin 3} {N : ℕ} {mask : X → ℝ}
    (native : MixedWordNativeSource tensor D L U V Z grade N mask)
    (op : IsOpen D.domain) (inside : D.domain ⊆ (L.chart D.source).target)
    (sample : D.samples ⊆ D.domain) (small : L.amplitude^D.exponent ≤ 1) :
    let W := D.withFoldedSource tensor L U V Z grade mask
    IntegerReturnInput D.domain D.samples D.outerBody (Real.sqrt (L.amplitude^D.exponent)) N D.seed W.forcing := by
  intro W
  let e := L.chart D.source
  let ell : {a : ℝ // 0 < a} := ⟨Real.sqrt (L.amplitude^D.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  let T := (e : M → X) ∘ (e.symm : X → M)
  have same : EqOn T id D.domain := fun x hx ↦ e.right_inv (inside hx)
  have maps : MapsTo T D.domain D.domain := fun x hx ↦ by rw [same hx]; exact hx
  have image : T '' D.samples = D.samples := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [same (sample hy)] using hy
    · intro hx
      exact ⟨x,hx,same (sample hx)⟩
  have tr (x : X) (hx : x ∈ D.samples) (k : ℕ) (h₁ : 1 ≤ k) (_ : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k T x‖ ≤ (1:ℝ)^k := by
    have germ := same.eventuallyEq_of_mem (op.mem_nhds (sample hx))
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,one_pow]
    rcases eq_or_lt_of_le h₁ with h | h
    · subst k
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    · have one : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X := funext fun _ ↦ fderiv_id
      rw [←show k-1+1 = k by omega,←norm_iteratedFDeriv_fderiv,one,
        iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
      exact zero_le_one
  obtain ⟨cut,off,first,second,third,seed⟩ := native.bounds
  let ku := U.carriers (L.phase D.source) (L.wavelength D.source)
  let kv := V.carriers (L.phase D.source) (L.wavelength D.source)
  let kz := Z.carriers (L.phase D.source) (L.wavelength D.source)
  have one : (ell:ℝ) ≤ 1 := by simpa only [ell,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have raw := quarticFoldedSourceRows_input tensor ku kv kz e e D.label grade mask N ell one
    D.domain D.domain D.samples D.outerBody op op sample native.first native.second native.third 1 native.cutoffPrice
    zero_le_one cut off (contDiffOn_id.congr same) maps tr
  have rows := raw (by change FullVelocityJetTable _ e N ell D.domain (T '' D.samples) _; rwa [image])
    (fun h ↦ by change FullVelocityJetTable _ e N ell D.domain (T '' D.samples) _; rw [image]; exact second h)
    (fun h ↦ by change FullVelocityJetTable _ e N ell D.domain (T '' D.samples) _; rw [image]; exact third h)
  exact ⟨rows.1,rows.2.1,rows.2.2.1,fun k hk x hx ↦
    ⟨(rows.2.2.2 k hk x hx).1.trans seed,(rows.2.2.2 k hk x hx).2.trans seed⟩⟩

#print axioms CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input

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
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (D : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : X → ℝ) (N : ℕ)
    (native : MixedWordNativeSource tensor D (site.withMaterialPhases phase wave) U V Z grade N mask)
    (op : IsOpen D.domain) (inside : D.domain ⊆ (site.chart D.source).target)
    (sample : D.samples ⊆ D.domain) (compact : IsCompact D.outerBody) (buffer : D.outerBody ⊆ D.domain)
    (small : site.amplitude^D.exponent ≤ 1)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart D.source).symm : X → M))
      D.frame D.strength D.domain D.samples ell Δ N cG G₀ R₀ R_B F₀ E₁) :
    let e := site.chart D.source
    let L := site.withMaterialPhases phase wave
    let W := D.withFoldedSource tensor L U V Z grade mask
    let a := materialIntegerPhase D.label (L.phase D.source) (L.wavelength D.source)
    let B := physicalMaterialShapeRow tensor site.slope (site.G ∘ (e.symm : X → M)) D.frame D.strength
    let P := fun y ↦ metricKernelProjection met (B y)
    let rhs := fun (im : Bool) (y : X) ↦ if im then
      (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
      (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
    let ν := fun (im : Bool) (y : X) ↦ D.frame y (D.strength y
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
        ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
    ContDiffOn ℝ ∞ a D.domain →
    ∃ mode : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField ∧
      tsupport mode.realField ⊆ e.symm '' W.body ∧ tsupport mode.imagField ⊆ e.symm '' W.body ∧
      (∀ y ∈ D.domain, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
        mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true) ∧
      ∀ y ∈ D.domain, ∀ u v : X,
        let t := tensor.symm (symmetricSquareProduct X u v)
        let full := ((W.forcing.1 y t : ℝ):ℂ)+Complex.I*((W.forcing.2 y t : ℝ):ℂ)
        let ker := ((W.forcing.1 y (P y t) : ℝ):ℂ)+Complex.I*((W.forcing.2 y (P y t) : ℝ):ℂ)
        let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
        ((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ) = a y*(full-ker) := by
  classical
  intro e L W a B P rhs ν reg
  have input := native.folded_input op inside sample small
  change IntegerReturnInput D.domain D.samples D.outerBody (Real.sqrt (site.amplitude^D.exponent)) N D.seed W.forcing at input
  have sub : W.body ⊆ D.outerBody := mixedWordBody_subset W.forcing compact.isClosed input.2.2.1
  have cc : IsCompact W.body := compact.of_isClosed_subset isClosed_closure sub
  have positive (s : S) (hs : s ≠ 0) : 0 < met s s := by
    simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside s hs
  have re : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) D.domain := Complex.reCLM.contDiff.comp_contDiffOn reg
  have im : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) D.domain := Complex.imCLM.contDiff.comp_contDiffOn reg
  let C (b : Bool) : NormalMeanChart S q site.G e site.slope :=
    { domain := D.domain, openDomain := op, inside := inside, support := W.body, compact := cc,
      buffered := sub.trans buffer, stress := tensor, metric := fun _ ↦ met, row := B,
      frame := fun x ↦ (D.frame x).comp (D.strength x), forcing := rhs b,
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

end SampledPureReturn

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


import CriticalEmbedding.Convergence.PhysicalChargedDouble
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

/-- The same priced installation with an additional early gate for each
stage. The gate restricts the requests, not the grid selector or the
velocity and error books. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationAtEntry
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (entry : ℕ → {t : ℝ // 0 < t}) : Prop :=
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
  let cap := fun r ↦ min (pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)) (entry r:ℝ)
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

/-- Install below the minimum of the material cap and an independently
prepaid entry. Choose the single installed map and first amplitude only
once, after that minimum has been imposed on the native request. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_at_entry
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
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts)
        (entry : ℕ → {t : ℝ // 0 < t}),
        Endpoint.NativeSpatialGridInstallationAtEntry (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed entry := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,?_⟩
  intro primaryK primaryFee inverse kernel seed entry grade rates sampling book K fee fraction cap
  have positive (r : ℕ) : 0 < cap r :=
    lt_min
      (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
        (rates r) (seed r) (fraction r)).1 (entry r).2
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


#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_at_entry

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

/-- Read a formal determinant in the actual registered kernel without
identifying the angular radius with the pivot radius. A separately prepaid
pivot buffer supports the unchanged template, cell and receiver frame. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_at_pivot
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
    (pivotRadius : ℝ) (pivotPos : 0 < pivotRadius) (paid : T.ShapePivotRadius pivotRadius)
    (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ pivotRadius/2 →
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
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a pivotRadius) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    exact paid cell z hz B (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact pivotRadius pivotPos guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩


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
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| :=
  T.registered_material_center_price_at_pivot r T.positive
    (T.shapePivotRadius_smaller windows r T.positive le_rfl) cell onto boundedNominals
    dual registeredDual basis registeredRows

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

variable (rp : 0 < r) {δhalf : δ₁ ≤ r/2} (bank : (cbk.halfRadius rp).Anchors δ₁ δpos δhalf)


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
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost_at_pivot
    (actualPos : 0 < r) (actualBook : cbk.Anchors δ₁ δpos δsmall)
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
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) actualBook R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) actualBook R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=actualBook) j
      let B₂:=tr₂.registered_sheet (anchors:=actualBook) k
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
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    actualBook.registered_moment_word_cost windows actualPos spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price_at_pivot (2*r) (by positivity) (pivot _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ (by linarith only [close])⟩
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


/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=(r/2)*h^par.β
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
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) :=
  registered_material_moment_word_cost_at_pivot (cbk:=cbk.halfRadius rp)
    (actualPos:=half_pos rp) (actualBook:=bank) dual basis
    (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
      (r/2) (half_pos rp) (half_le_self rp.le))
    (fun i side room ↦ by
      rw [show 2*(r/2)=r by ring]
      exact (cbk.template i side room).shapePivotRadius_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) smoothShape spatial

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
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price_at_pivot
    (actualPos : 0 < r) (actualBook : cbk.Anchors δ₁ δpos δsmall)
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
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) actualBook (R a) true)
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
          (((trace k).registered_sheet (anchors:=actualBook) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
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
    registered_material_moment_word_cost_at_pivot (actualPos:=actualPos) (actualBook:=actualBook)
      dual basis windows pivot smoothShape spatial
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
          (((trace k).registered_sheet (anchors:=actualBook) (sheet k)).measurable_momentFrequency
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


/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) ((r/2)*h₀^par.β) (anchor a))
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
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) :=
  charged_mixed_test_price_at_pivot (cbk:=cbk.halfRadius rp)
    (actualPos:=half_pos rp) (actualBook:=bank) dual basis
    (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
      (r/2) (half_pos rp) (half_le_self rp.le))
    (fun i side room ↦ by
      rw [show 2*(r/2)=r by ring]
      exact (cbk.template i side room).shapePivotRadius_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) smoothShape spatial

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_at_pivot [DecidableEq L]
    (actualPos : 0 < r) (actualBook : cbk.Anchors δ₁ δpos δsmall)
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
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) actualBook (R p) true)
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
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=actualBook) (ticket a)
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
    charged_mixed_test_price_at_pivot (actualPos:=actualPos) (actualBook:=actualBook)
      dual basis windows pivot smoothShape spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(actualBook.ordinaryRatioBudget/r)).toNNReal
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
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (actualBook:=actualBook) par site.positive site.small
      actualPos (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ actualBook.ordinaryRatioBudget/r :=
      div_nonneg (zero_le_one.trans actualBook.ordinaryRatioBudget_spec.1) actualPos.le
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


/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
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
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| :=
  exists_charged_mixed_grid_packets_at_pivot (cbk:=cbk.halfRadius rp)
    (actualPos:=half_pos rp) (actualBook:=bank) dual basis
    (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
      (r/2) (half_pos rp) (half_le_self rp.le))
    (fun i side room ↦ by
      rw [show 2*(r/2)=r by ring]
      exact (cbk.template i side room).shapePivotRadius_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) smoothShape spatial sheets arityCap inverseBound gain boundOne gainNN

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets

/-- Buy the native radial moment degree, the common mass floor and the small
amplitude gate before any active grid site exists. In the continuation the
actual packets are selected once, on the original two lattices and with
the exponent of the installed book. Only their coefficients and finite
counts are allowed to change the subsequent invoice. -/
theorem OriginalTerminalTemplates.Anchors.prepaid_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain)
    (geometry : MixedPriceGeometry atlas) (stage grade required : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (span : ℝ≥0) :
    ∃ (par : PhysicalFeedbackParameters n stage) (degree slots : ℕ) (reserve : ℝ≥0)
      (entry : {t : ℝ // 0 < t}),
      required ≤ degree ∧ (9/8:ℝ) < ((degree+1:ℕ):ℝ)*par.β ∧ 0 < slots ∧ 0 < reserve ∧
      (entry:ℝ) ≤ 1 ∧
      (∃ (dv : ℕ) (power : {s : ℝ // 0 < s}),
        ∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
          pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage grade rates
            (calibratedSpatialMomentGaussianSeedCosts raw atlas geometry stage grade N nodes
              (fun _:Unit ↦ dv) (fun _:Unit ↦ power) mass intensity shape frequency) = par) ∧
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude ≤ (entry:ℝ) →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        let h₀ := site.amplitude
        let E := blockExponent stage
        let w := 33*h₀^(E/2-E/640)/128
        let halo := (span:ℝ)*h₀^(E/2-par.β)
        let fineExp := fun t:Fin 2 ↦ if t=0 then E else E+2*par.β
        let step := fun t:Fin 2 ↦
          (⟨Real.sqrt (h₀^(fineExp t))*h₀^par.β,
            mul_pos (Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _))
              (Real.rpow_pos_of_pos site.positive _)⟩ : {s:ℝ // 0<s})
        ∀ (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w),
        (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) →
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
  obtain ⟨ε,hε,order,dv,_,_,ep,single,pair,draw⟩ :=
    bank.exists_charged_mixed_grid_packets rp dual basis windows smoothShape spatial
      sheets arityCap inverseBound gain boundOne gainNN
  let power : {s : ℝ // 0 < s} := ⟨min (1/(2*(order:ℝ))) (1/(4*(n:ℝ))),ep⟩
  let cost := calibratedSpatialMomentGaussianSeedCosts raw atlas geometry stage grade 1 1
    (fun _:Unit ↦ dv) (fun _:Unit ↦ power) 1 1 1 1
  let par := pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage grade rates cost
  let degree := max required ⌈(9/8:ℝ)/par.β⌉₊
  have angle : (9/8:ℝ) < ((degree+1:ℕ):ℝ)*par.β := by
    apply (div_lt_iff₀ par.beta_pos).mp
    have le : (9/8:ℝ)/par.β ≤ (degree:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact le.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  obtain ⟨slots,slotsPos,res,resPos,_,_,layouts⟩ :=
    finite_radial_moment_layouts sheets arityCap degree
  let reserve : ℝ≥0 := ⟨res,resPos.le⟩
  have reservePos : 0 < reserve := by exact_mod_cast resPos
  obtain ⟨fixed,gate,hg,unit,spend⟩ :=
    calibrated_quartic_cluster_entry (j₀:=j₀) (codim₁:=qFrame) dual basis geometry stage grade rates
      raw dv power ε hε (materialClusterRoomPrice (n:=n) M L) sheets slots span single pair reserve reservePos
  refine ⟨par,degree,slots,reserve,⟨gate,hg⟩,le_max_left _ _,angle,slotsPos,reservePos,unit,
    ⟨dv,power,fixed⟩,?_⟩
  intro site entered own R E₀ trace h₀ E w halo fineExp step bumps widths count arity shape size
  obtain ⟨thin,haloNN,haloFits,_,dependency⟩ := spend site.amplitude site.positive entered
  exact draw stage par thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    size (fun i ↦ ((layouts (R i.val).packet.count (count i) (arity i) (size i)).1)) halo haloNN haloFits dependency

#print axioms OriginalTerminalTemplates.Anchors.prepaid_charged_mixed_grid_packets

/-- The native chart, cluster allowance and two clocks are selected on the
same atlas before the first physical request. The charged room uses the
caller's original moment strata and Haar law, and chooses a single packet. -/
theorem OriginalTerminalTemplates.Anchors.charged_packets_on_registered_budget_at_pivot [DecidableEq L]
    (actualPos : 0 < r) (actualBook : cbk.Anchors δ₁ δpos δsmall)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain)
    (geometry : MixedPriceGeometry atlas) (grade : ℕ→ℕ)
    (rates : ℕ→Fin 3→MixedInverseRates) (costs : ℕ→NativeGridSeedCosts) :
    ∃ (dv : ℕ) (power : {s : ℝ // 0 < s}) (parAt : ∀ stage,PhysicalFeedbackParameters n stage),
      (∀ stage N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
        pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage (grade stage) (rates stage)
          (calibratedSpatialMomentGaussianSeedCosts (costs stage) atlas geometry stage (grade stage) N nodes
            (fun _:Unit ↦ dv) (fun _:Unit ↦ power) mass intensity shape frequency) = parAt stage) ∧
      let chart := original_charged_chart_displacement_near atlas geometry
      let A := chart.choose_spec.2.choose
      let span := (A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      ∀ (degree slots : ℕ→ℕ) (reserve : ℕ→{v : ℝ≥0 // 0 < v})
        (transfer : ℕ→ℝ→ℝ→ℝ→ℝ≥0) (tolerance : ℕ→ℝ→ℝ→ℝ→{v:ℝ // 0<v}),
      ∃ charge : RegisteredRadialCharges, charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀ (stage : ℕ) (slow joint eps : ℝ), let par := parAt stage
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M},
        site.amplitude ≤ (charge.cap atlas geometry par slow joint eps:ℝ) →
      site.amplitude ≤ (exists_charged_lattice_reference_entry_with_span par A chart.choose
        (transfer stage slow joint eps) (tolerance stage slow joint eps)
        chart.choose_spec.2.choose_spec.1 chart.choose_spec.1
        (transfer stage slow joint eps).property (tolerance stage slow joint eps).property).choose ∧
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) actualBook (R p) true)
        let h₀ := site.amplitude
        let E := blockExponent stage
        let w := 33*h₀^(E/2-E/640)/128
        let halo := span*h₀^(E/2-par.β)
        let fineExp := fun t:Fin 2 ↦ if t=0 then E else E+2*par.β
        let step := fun t:Fin 2 ↦
          (⟨Real.sqrt (h₀^(fineExp t))*h₀^par.β,
            mul_pos (Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _))
              (Real.rpow_pos_of_pos site.positive _)⟩ : {s:ℝ // 0<s})
        ∀ (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w),
        (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) →
          (∀i,RadialMomentStrata (arity i) (degree stage) (slots stage) (reserve stage).val) →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin (slots stage)
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=actualBook) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degree stage) (slots stage),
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
  obtain ⟨ε,hε,order,dv,_,_,ep,single,pair,draw⟩ :=
    exists_charged_mixed_grid_packets_at_pivot (actualPos:=actualPos) (actualBook:=actualBook)
      dual basis windows pivot smoothShape spatial
      sheets arityCap inverseBound gain boundOne gainNN
  let power : {s : ℝ // 0 < s} := ⟨min (1/(2*(order:ℝ))) (1/(4*(n:ℝ))),ep⟩
  let dim := fun _:Unit ↦ dv
  let exp := fun _:Unit ↦ power
  let parAt := fun stage ↦ pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage (grade stage)
    (rates stage) (calibratedSpatialMomentGaussianSeedCosts (costs stage) atlas geometry stage (grade stage)
      1 1 dim exp 1 1 1 1)
  refine ⟨dv,power,parAt,?_,?_⟩
  · intro stage N nodes mass intensity shape frequency
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=Key) (codim₁:=qFrame)
      j₀ dual basis atlas geometry stage (grade stage) (rates stage) (costs stage) (costs stage)
      dim exp (fun _ ↦ rfl) N nodes 1 1 mass intensity shape frequency 1 1 1 1
  intro chart A span degree slots reserve transfer tolerance
  obtain ⟨charge,sameFee,sameTolerance,ready⟩ :=
    exists_calibrated_radial_charges (j₀:=j₀) (codim₁:=qFrame)
      dual basis geometry grade rates costs dv power ε hε sheets slots reserve
      (fun _ _ _ _ ↦ single) (fun _ _ _ _ ↦ pair) transfer tolerance
  refine ⟨charge,sameFee,sameTolerance,?_⟩
  intro stage slow joint eps par site entered
  obtain ⟨reference,thin,haloNN,haloFits,_,dependency⟩ :=
    (ready stage).2 slow joint eps site.amplitude site.positive entered
  refine ⟨reference,?_⟩
  intro own R E₀ trace h₀ E w halo fineExp step bumps widths count arity shape size strata
  exact draw stage par thin own R E₀ trace w bumps widths step (degree stage) (slots stage) (reserve stage).val
    (reserve stage).property count arity shape size strata halo haloNN haloFits dependency


/-- Use the pre-budgeted atlas transitions on the exact joint packet. -/
theorem OriginalTerminalTemplates.Anchors.charged_packets_on_registered_budget_at_pivot_with_owner_transport [DecidableEq L]
    (actualPos : 0 < r) (actualBook : cbk.Anchors δ₁ δpos δsmall)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivot : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (gain : ℝ) (gainNN : 0 ≤ gain)
    (geometry : MixedPriceGeometry atlas) (grade : ℕ→ℕ)
    (rates : ℕ→Fin 3→MixedInverseRates) (costs : ℕ→NativeGridSeedCosts) :
    ∃ (dv : ℕ) (power : {s : ℝ // 0 < s}) (parAt : ∀ stage,PhysicalFeedbackParameters n stage),
      (∀ stage N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
        pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage (grade stage) (rates stage)
          (calibratedSpatialMomentGaussianSeedCosts (costs stage) atlas geometry stage (grade stage) N nodes
            (fun _:Unit ↦ dv) (fun _:Unit ↦ power) mass intensity shape frequency) = parAt stage) ∧
      let chart := original_charged_chart_displacement_near atlas geometry
      let A := chart.choose_spec.2.choose
      let span := (A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      ∀ (degree slots : ℕ→ℕ) (reserve : ℕ→{v : ℝ≥0 // 0 < v})
        (transfer : ℕ→ℝ→ℝ→ℝ→ℝ≥0) (tolerance : ℕ→ℝ→ℝ→ℝ→{v:ℝ // 0<v}),
      ∃ charge : RegisteredRadialCharges, charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀ (stage : ℕ) (slow joint eps : ℝ), let par := parAt stage
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M},
        site.amplitude ≤ (charge.cap atlas geometry par slow joint eps:ℝ) →
      site.amplitude ≤ (exists_charged_lattice_reference_entry_with_span par A chart.choose
        (transfer stage slow joint eps) (tolerance stage slow joint eps)
        chart.choose_spec.2.choose_spec.1 chart.choose_spec.1
        (transfer stage slow joint eps).property (tolerance stage slow joint eps).property).choose ∧
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) actualBook (R p) true)
        let h₀ := site.amplitude
        let E := blockExponent stage
        let w := 33*h₀^(E/2-E/640)/128
        let halo := span*h₀^(E/2-par.β)
        let fineExp := fun t:Fin 2 ↦ if t=0 then E else E+2*par.β
        let step := fun t:Fin 2 ↦
          (⟨Real.sqrt (h₀^(fineExp t))*h₀^par.β,
            mul_pos (Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _))
              (Real.rpow_pos_of_pos site.positive _)⟩ : {s:ℝ // 0<s})
        ∀ (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w),
        (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
         (∀i:↥E₀.labels,E₀.width i.val + w < (R i.val).radius) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) →
          (∀i,RadialMomentStrata (arity i) (degree stage) (slots stage) (reserve stage).val) →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin (slots stage)
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=actualBook) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degree stage) (slots stage),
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
  let inverseBound:=max 1 (chargedReferenceJacobianPrice atlas geometry)
  have boundOne:1≤inverseBound:=le_max_left _ _
  obtain ⟨ε,hε,order,dv,_,_,ep,single,pair,draw⟩ :=
    exists_charged_mixed_grid_packets_at_pivot (actualPos:=actualPos) (actualBook:=actualBook)
      dual basis windows pivot smoothShape spatial
      sheets arityCap inverseBound gain boundOne gainNN
  let power : {s : ℝ // 0 < s} := ⟨min (1/(2*(order:ℝ))) (1/(4*(n:ℝ))),ep⟩
  let dim := fun _:Unit ↦ dv
  let exp := fun _:Unit ↦ power
  let parAt := fun stage ↦ pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage (grade stage)
    (rates stage) (calibratedSpatialMomentGaussianSeedCosts (costs stage) atlas geometry stage (grade stage)
      1 1 dim exp 1 1 1 1)
  refine ⟨dv,power,parAt,?_,?_⟩
  · intro stage N nodes mass intensity shape frequency
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=Key) (codim₁:=qFrame)
      j₀ dual basis atlas geometry stage (grade stage) (rates stage) (costs stage) (costs stage)
      dim exp (fun _ ↦ rfl) N nodes 1 1 mass intensity shape frequency 1 1 1 1
  intro _ chart A span degree slots reserve transfer tolerance
  obtain ⟨charge,sameFee,sameTolerance,ready⟩ :=
    exists_calibrated_radial_charges (j₀:=j₀) (codim₁:=qFrame)
      dual basis geometry grade rates costs dv power ε hε sheets slots reserve
      (fun _ _ _ _ ↦ single) (fun _ _ _ _ ↦ pair) transfer tolerance
  refine ⟨charge,sameFee,sameTolerance,?_⟩
  intro stage slow joint eps par site sameAtlas sameWindow entered
  obtain ⟨reference,thin,haloNN,haloFits,_,dependency⟩ :=
    (ready stage).2 slow joint eps site.amplitude site.positive entered
  refine ⟨reference,?_⟩
  intro own R E₀ trace h₀ E w halo fineExp step bumps widths count roomGap arity shape size strata
  have boundAt : chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩ ≤ inverseBound := by
    subst atlas
    have same : (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)=geometry := by
      cases geometry
      cases sameWindow
      rfl
    rw [same]
    exact le_max_right _ _
  obtain ⟨coord,_,chartPaid⟩ := E₀.charged_visible_grid_cotangent R step (slots stage) halo
    (fun i ↦ lt_of_le_of_lt (add_le_add_left haloFits _) (roomGap i)) inverseBound boundOne boundAt
  refine ⟨coord,chartPaid,?_⟩
  exact draw stage par thin own R E₀ trace w bumps widths step (degree stage) (slots stage) (reserve stage).val
    (reserve stage).property count arity shape size strata halo haloNN haloFits dependency coord
    (fun a ↦ decide (a.1≠0))


/-- The native chart, cluster allowance and two clocks are selected on the
same atlas before the first physical request. The charged room uses the
caller's original moment strata and Haar law, and chooses a single packet. -/
theorem OriginalTerminalTemplates.Anchors.charged_packets_on_registered_budget [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain)
    (geometry : MixedPriceGeometry atlas) (grade : ℕ→ℕ)
    (rates : ℕ→Fin 3→MixedInverseRates) (costs : ℕ→NativeGridSeedCosts) :
    ∃ (dv : ℕ) (power : {s : ℝ // 0 < s}) (parAt : ∀ stage,PhysicalFeedbackParameters n stage),
      (∀ stage N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
        pricedGridParameters (κ:=Key) (q:=qFrame) j₀ dual basis atlas geometry stage (grade stage) (rates stage)
          (calibratedSpatialMomentGaussianSeedCosts (costs stage) atlas geometry stage (grade stage) N nodes
            (fun _:Unit ↦ dv) (fun _:Unit ↦ power) mass intensity shape frequency) = parAt stage) ∧
      let chart := original_charged_chart_displacement_near atlas geometry
      let A := chart.choose_spec.2.choose
      let span := (A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
      ∀ (degree slots : ℕ→ℕ) (reserve : ℕ→{v : ℝ≥0 // 0 < v})
        (transfer : ℕ→ℝ→ℝ→ℝ→ℝ≥0) (tolerance : ℕ→ℝ→ℝ→ℝ→{v:ℝ // 0<v}),
      ∃ charge : RegisteredRadialCharges, charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀ (stage : ℕ) (slow joint eps : ℝ), let par := parAt stage
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M},
        site.amplitude ≤ (charge.cap atlas geometry par slow joint eps:ℝ) →
      site.amplitude ≤ (exists_charged_lattice_reference_entry_with_span par A chart.choose
        (transfer stage slow joint eps) (tolerance stage slow joint eps)
        chart.choose_spec.2.choose_spec.1 chart.choose_spec.1
        (transfer stage slow joint eps).property (tolerance stage slow joint eps).property).choose ∧
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        let h₀ := site.amplitude
        let E := blockExponent stage
        let w := 33*h₀^(E/2-E/640)/128
        let halo := span*h₀^(E/2-par.β)
        let fineExp := fun t:Fin 2 ↦ if t=0 then E else E+2*par.β
        let step := fun t:Fin 2 ↦
          (⟨Real.sqrt (h₀^(fineExp t))*h₀^par.β,
            mul_pos (Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _))
              (Real.rpow_pos_of_pos site.positive _)⟩ : {s:ℝ // 0<s})
        ∀ (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w),
        (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) →
          (∀i,RadialMomentStrata (arity i) (degree stage) (slots stage) (reserve stage).val) →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin (slots stage)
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
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degree stage) (slots stage),
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| :=
  charged_packets_on_registered_budget_at_pivot (cbk:=cbk.halfRadius rp)
    (actualPos:=half_pos rp) (actualBook:=bank) dual basis
    (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
      (r/2) (half_pos rp) (half_le_self rp.le))
    (fun i side room ↦ by
      rw [show 2*(r/2)=r by ring]
      exact (cbk.template i side room).shapePivotRadius_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) smoothShape spatial sheets arityCap inverseBound gain boundOne gainNN geometry grade rates costs

#print axioms OriginalTerminalTemplates.Anchors.charged_packets_on_registered_budget
#print axioms OriginalTerminalTemplates.Anchors.charged_packets_on_registered_budget_at_pivot

end OriginalMixedMomentCost

end RegisteredMixedCenterPlacement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

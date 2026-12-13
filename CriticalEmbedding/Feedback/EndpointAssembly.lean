import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Endpoint.NativeOriginalCubature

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

@[reducible] private local instance (priority := 2500) registeredRootRiemannianENorm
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

/-- Use the installation's own budget and the next block's recorded grade at
every reached prefix. The primary and three returns are taken from one
history on this site, after the amplitude bound has been transported to
the priced grid. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.exists_of_spatial_histories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (installed : Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed)
    (c : idx → X) :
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
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  (∀ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K → ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) →
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
          g Fstar μ L α h budget guard hg →
        let β := fun r ↦ (sampling r).β
        let σ := (s:ℝ)*μ
        let limitAt := finiteExitCap ag blocks budget guard hg
        let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
        let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
        ∀ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p →
          sys.standard r p → p.amplitude ≤ limitAt r → p.amplitude ≤ cap r → ‖p.low ag c s‖ < guard →
          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p →
          QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
          IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
          FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
          let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
          let m := (blocks.block (r+1)).grade
          ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
            (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (primaryK r) (primaryFee r))
            (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
              cover.countRate ≤ (seed r).primaryCount.coefficient ∧
              Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (inverse r) (seed r)
                box primary.selected cover)) →
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  intro grade rates sampling book K fee fraction cap depth windows histories
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩ := installed
  obtain ⟨hs,budget,rowPrice,bounded,reader,run⟩ := atCenter c
  apply run
  intro β σ limitAt sys record r p reached std small low correction pass incoming hess
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ :=
    histories blocks ticket h hp hsmall Fstar smooth s μ hμ hμ₁ I length hs budget rowPrice bounded reader
      r p reached std small (small.trans (bounded r).2) low correction pass incoming hess
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=q) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (inverse r) (seed r)
    (primaryK r) (primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r m (inverse r) (seed r)
  let kAt := fun m ↦ Fin.cases (primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt := fun m ↦ Fin.cases (primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.exists_of_spatial_histories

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
  exact ((CriticalEmbedding.Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r).trans
    (min_le_left _ _)).trans ((bounded r).2.trans (min_le_left _ _))

section FundedGrid
set_option backward.isDefEq.respectTransparency false

/-- The same terminal map, scale and slope support both the updated room
rows and the component continuation. The row bound is fixed before the
choice of any of the four prices. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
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
      2 ≤ I.K ∧ Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound ∧
      ∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s hs
          g Fstar μ L α h budget guard hg ∧
        (ReachedFeedbackComponents (κ:=Key) ag blocks (nativeGridFeedbackDepth n) g Fstar smooth μ hμ hμ₁ c s hs
          K fee budget sampling guard hg h hp hsmall L α rowPrice → ∃ F : M → Y, PrescribedMetricWitness g F)

/-- Project the funded installation onto its original grid continuation. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.toGrid
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (installed : Endpoint.NativeSpatialGridInstallationWithRows (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound primaryK primaryFee inverse kernel seed) :
    Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed := by
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,_,atCenter⟩ := installed
  exact ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.toGrid

section FundedRowPurchase
open MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
  Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
  Installation.FirstJetClass Installation.PolarGap Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 GlobalEmbedding.NormalPolar SignedPencilScratch
  DirectedMasterFunding Installation.PulseStageMetricBudget Installation.NativeAccelerationJets
open scoped AtlasParameterInstances MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000

/-- Select the grouped atlas, its coordinate frame and its row bound on
the prescribed metric. The same atlas and bound serve every subsequent
choice of four prices and sampling parameters. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
    {κ : Type*} [DecidableEq κ] {g : Reference.Draft.Metric n M} (requestedJ : ℕ)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos)
      (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (Tg : NativeCompactMarkAtlas inventory.atlas n (materialPulseLower 4) (materialPulseUpper 4))
      (ag : BufferedScalarAtlas Tg.ids n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
        (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
    ∃ rowBound : ℝ, 0 ≤ rowBound ∧ ∀ K fee sampling,
      Endpoint.NativePricedComponentRunWith ag g h7 (fun x ↦ scale • height x) chord gap L α guard hg
        κ K fee sampling (fun F e μ run ↦
          Endpoint.FundedUpdatedRoomRows ag (NativeStress.coordinateEquiv b).toLinearEquiv.symm
            (Fintype.card (Fin inventory.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))) F e μ guard rowBound ∧ run) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hlarge : exactNativeGroupThreshold ≤ n := (le_max_left _ _).trans dimension
  have hg₀ : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg₀))
  obtain ⟨b₀,smoothHeight,_,scale,posScale,reserved,chord,gap,_,_,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg₀ g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let height := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ :=
    Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨_,_,_,_,refSmooth,refImm,_,_,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,_,_,hpos,inventory,_,C,_,_,_,_,_,_,library,w,t,_,_,atRegion⟩ :=
    material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex
    (finCongr (show Module.finrank ℝ (CriticalEmbedding.E n) = n by simp [CriticalEmbedding.E]))
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ ↦ 0
  have hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j) := fun _ ↦ contMDiff_const
  let raw' := affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) j)
  let baseCoords : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) :=
    ((w,fun _ ↦ 1),initialMasterChoices n)
  obtain ⟨ρ,_,sf,_,θ,hθ,sw,_,prog,tubes,_,core,outerSet,d,ds,dw,sites,copies,χ,inner,layer,_,
    code,_,_,pick⟩ := atRegion univ room
  obtain ⟨z,m,_,candidate,main,_,_,coupled,_,_⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have window := NativeMainlineWindow.basic inventory raw' z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) 1 C code main
  obtain ⟨upper,positive,installRows⟩ :=
    Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price
      (κ:=κ) (requestedJ:=requestedJ) («D»:=inventory) (raw:=raw')
      (seed:=seed) (hh:=hh) (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
      (g₀:=reserved) (g:=g) (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields)
      (h₇:=h7) (height:=height) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap)
      (b:=b) (hlarge:=hlarge) (sw:=sw) (choices:=baseCoords) (K₀:=core) (O₀:=outerSet) (dw:=dw)
      (sites:=sites) (rankWindow:=window) (refSmooth:=refSmooth) (refImm:=refImm)
      (regular:=fun i ↦ (inner i).1) (ranged:=fun i ↦ (inner i).2) (hsf:=prog.switch_smooth)
      (hds:=sites.layout.selector_smooth) (hd:=sites.layout.donor_smooth)
      (outer:=sites.layout.selector_plateau) (layer:=layer) (hn:=hn) (hz:=hz) (margins:=bounds) rfl
  obtain ⟨ε,hε,⟨solved,_,program,debits⟩,firsts⟩ :=
    original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
      baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
      code C candidate copies coupled upper positive
  exact ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,
    installRows ε ⟨hε.1,hε.2.le⟩ firsts solved debits program⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price

/-- Use the stress basis and the number of frame columns selected by the
original grouped atlas in the grid prices. Keep its uniform row estimate
on the very map installed at the resulting amplitude cap. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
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
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg rowBound primaryK primaryFee inverse kernel seed := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,
    within,rowBound,nonneg,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
      (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,b,inventory.beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  constructor
  · have slots : qFrame = inventory.beforePulse+(1+((2*n-1)-n)) := by simp [qFrame]
    have held := inventory.heldCount
    have total := CriticalEmbedding.Coefficients.stressHeldCount hpos
    have count := CriticalEmbedding.Coefficients.stressCoordinateCount n
    omega
  intro primaryK primaryFee inverse kernel seed grade rates sampling book K fee fraction cap
  have positive (r : ℕ) : 0 < cap r :=
    (pricedGridAmplitudeCap_spec (κ:=Key) (q:=qFrame) j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).1
  obtain ⟨blocks,ticket,mc,mcPos,_,install⟩ := buy K fee sampling
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := install cap positive
  let initial := weightInitialAllowance cap mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  refine ⟨blocks,ticket.1,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,?_⟩
  intro c
  obtain ⟨hs,budget,rowPrice,bounded,_,_,_,_,_,reader,_,run⟩ := atCenter c
  refine ⟨hs,budget,rowPrice,fun r ↦ ⟨(bounded r).1,?_⟩,reader,fun parts ↦ (run parts).exists_prescribed_metric⟩
  exact ((CriticalEmbedding.Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r).trans
    (min_le_left _ _)).trans ((bounded r).2.trans (min_le_left _ _))

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price

end FundedRowPurchase

/-- The four weights of the iteration are charged before the transfer
blocks and the terminal amplitude are chosen. -/
structure SpatialGridPriceBook where
  primaryK : ℕ → ℝ≥0
  primaryFee : ℕ → ℝ≥0
  inverse : ℕ → Fin 3 → MixedInverseRates
  kernel : ℕ → Fin 3 → MaterialGridKernelCosts
  seed : ℕ → NativeGridSeedCosts

/-- The finite installation fixes its map, slope and the priced rows first.
Only then are the chart origins selected. The observer must work at every
state actually reached by the recorded four weights. -/
def _root_.CriticalEmbedding.Endpoint.FundedSpatialGridHistories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (plan : SpatialGridPriceBook) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (plan.seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (plan.seed r) (fraction r)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  ∀ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K → Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound →
      ∃ c : idx → X, ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) →
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
          g Fstar μ L α h budget guard hg →
        let β := fun r ↦ (sampling r).β
        let σ := (s:ℝ)*μ
        let limitAt := finiteExitCap ag blocks budget guard hg
        let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
        let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
        ∀ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p →
          sys.standard r p → p.amplitude ≤ limitAt r → p.amplitude ≤ cap r → ‖p.low ag c s‖ < guard →
          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p →
          QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
          IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
          FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
          let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
          let m := (blocks.block (r+1)).grade
          ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
            (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (plan.primaryK r) (plan.primaryFee r))
            (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
              cover.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
              Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
                box primary.selected cover)

/-- Keep the room estimate on the same installed map through the
selection of centers and every reached state. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (plan : SpatialGridPriceBook)
    (installed : Endpoint.NativeSpatialGridInstallationWithRows (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed)
    (priced : Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound plan) :
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (plan.seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (plan.seed r) (fraction r)
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := installed
  obtain ⟨c,histories⟩ := priced blocks ticket h hp hsmall Fstar smooth s μ hμ hμ₁ I length rows
  obtain ⟨hs,budget,rowPrice,bounded,reader,run⟩ := atCenter c
  apply run
  intro β σ limitAt sys record r p reached std small low correction pass incoming hess
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ :=
    histories hs budget rowPrice bounded reader
      r p reached std small (small.trans (bounded r).2) low correction pass incoming hess
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=q) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (plan.inverse r) (plan.seed r)
    (plan.primaryK r) (plan.primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
  let kAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories

/-- Required uniform purchase at the particular atlas that admits the
funded schedule. This asks for local histories on reached states, with
the price book selected before the terminal map. -/
def _root_.CriticalEmbedding.Endpoint.FundedSpatialPriceSelection
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  ∀ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (chord gap : ℝ)
    (bounds : Reference.Draft.heightMargins height distance chord gap)
    (idx : Type u) [Fintype idx] [DecidableEq idx]
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (L α guard : ℝ) (hg : 0 < guard), 0 < L → 0 < α →
    guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
      (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose →
    let geometry := spatialObservedPriceGeometry ag
    ∀ (collar : MaterialPhaseCollar ag geometry.window)
      (b : Module.Basis (Fin n) ℝ X) (qFrame : ℕ) (rowBound : ℝ),
    0 ≤ rowBound → qFrame+n = criticalDim n →
    let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
    (∀ plan : SpatialGridPriceBook,
      Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g
        h7 height chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) →
    ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=qFrame) j dual basis ag geometry collar g
        h7 height chord gap L α guard hg rowBound plan

/-- Buy the four weights on the installed atlas and run the corresponding
iteration using that exact terminal map and the selected chart origins. -/
theorem _root_.CriticalEmbedding.Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (buy : Endpoint.FundedSpatialPriceSelection dual basis g) :
    ∃ f : M → Y, PrescribedMetricWitness g f := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,_,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,install⟩ :=
      Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price dual basis dimension g 0
  letI := finite
  letI := decideIdx
  let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
  obtain ⟨plan,prices⟩ := buy h7 (fun x ↦ scale • height x) chord gap bounds idx ag cut
    L α guard hg hL hα within collar b qFrame rowBound nonneg dim
    (fun plan ↦ install plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed)
  exact Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories
    (q:=qFrame) j dual basis ag (spatialObservedPriceGeometry ag) collar g h7 (fun x ↦ scale • height x)
    chord gap L α guard hg rowBound plan
    (install plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) prices

#print axioms CriticalEmbedding.Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric

/-- Reduction of the public target, including disconnected and empty
sources, to a uniform selection of funded histories on connected sources. -/
theorem _root_.CriticalEmbedding.Endpoint.prescribedMetricTarget_of_funded_spatial_selection
    (selection : ∀ d : ℕ, max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ d →
      ∀ (A : Type u) [TopologicalSpace A] [T2Space A] [CompactSpace A]
        [ChartedSpace (CriticalEmbedding.E d) A] [IsManifold 𝓘(ℝ,CriticalEmbedding.E d) ∞ A]
        [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E d) A] [ConnectedSpace A],
      ∀ g : Reference.Draft.Metric d A,
        ∃ (dual : Module.Basis (Fin d) ℝ (StrongDual ℝ (CriticalEmbedding.E d)))
          (basis : Module.Basis (Fin d) ℝ (CriticalEmbedding.E d)),
          Endpoint.FundedSpatialPriceSelection dual basis g) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  apply Endpoint.prescribedMetricTarget_iff_connected_tail.mpr
  refine ⟨max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold),?_⟩
  intro d hd A top haus compact charts smooth closed connected g
  obtain ⟨dual,basis,buy⟩ := selection d hd A g
  exact Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric dual basis g hd buy

#print axioms CriticalEmbedding.Endpoint.prescribedMetricTarget_of_funded_spatial_selection

section FundedReferenceRows
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
open IsManifold Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {idx : Type*} [Fintype idx]

/-- This coefficient is fixed by the atlas alone, for all moment orders. -/
def fundedReferenceSmoothingPrice (ag : BufferedScalarAtlas idx n M) : ℝ :=
  (ag.exists_lowPosition_smoothing_bound (F:=Y)).choose

/-- The observation concerns the original reference. Subtract the smoothed
displacement at the same scale from the comparison, retaining the slope. -/
theorem funded_reference_low_jets
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hg : 0 < guard) {budget : ℕ → ℝ}
    {r N : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (low : ‖p.low ag c s‖ ≤ guard)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r N p)
    (i : idx) (z : X) (hz : z ∈ ag.observationSet c s i) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap ag c s Fstar i)) z‖ ≤
      L + μ * (fundedReferenceSmoothingPrice ag * guard) := by
  let m := (blocks.block r).grade
  let b := p.width * p.amplitude^(blocks.block r).ε
  let σ := (s:ℝ)*μ
  let D₀ := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair m ((s:ℝ)*b) ag.part ag.chart ag.cutoff p.position D₀
  let U := ag.smoothMap c s m b p.position
  let Fbar := installedPosition Fstar U σ
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have eq : pair.1 = U := (ag.smoothMap_eq_physical c s m width.1 p.position).symm
  have hU : ContMDiff IM 𝓘(ℝ,Y) ∞ U := ag.smoothMap_contMDiff c s m b p.smooth
  have hFbar : ContMDiff IM 𝓘(ℝ,Y) ∞ Fbar := smooth.add (contMDiff_const_rescale _ hU σ)
  have paid : ‖iteratedFDeriv ℝ (j+1) (nativeReferenceMap ag c s Fbar i) z‖ ≤ L := by
    rw [nativeReferenceMap_eq_centered_jet ag c s Fbar hFbar i z hz (j+1) (Nat.succ_ne_zero _)]
    have raw := source.1.2.1.array i z hz j hj
    change ‖iteratedFDeriv ℝ j (fderiv ℝ (nativePosition
      (installedPosition Fstar pair.1 σ ∘ ((ag.chart i).symm : X → M)) (c i) s)) z‖ ≤ L at raw
    rw [eq, norm_iteratedFDeriv_fderiv] at raw
    exact raw
  let v := U ∘ ((ag.nativeCharts c s i).symm : X → M)
  have hC : 0 < fundedReferenceSmoothingPrice ag :=
    (ag.exists_lowPosition_smoothing_bound (F:=Y)).choose_spec.1
  have moved : ‖ag.lowPosition c s U hU‖ ≤ fundedReferenceSmoothingPrice ag * guard :=
    ((ag.exists_lowPosition_smoothing_bound (F:=Y)).choose_spec.2
      c s hs m b width.1 width.2.2 p.position p.smooth).trans
      (mul_le_mul_of_nonneg_left low hC.le)
  have bill : ‖iteratedFDeriv ℝ (j+1) v z‖ ≤ fundedReferenceSmoothingPrice ag * guard :=
    (ag.lowPosition_norm_le_iff c s U hU (mul_nonneg hC.le hg.le)).mp moved i (j+1) (by omega) z hz
  have target := nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hz
  have chart := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s) target
  have hv : ContDiffAt ℝ (j+1 : ℕ) v z := ((hU.contMDiffAt.comp z chart).contDiffAt).of_le (by simp)
  have hr : ContDiffAt ℝ (j+1 : ℕ) (nativeReferenceMap ag c s Fbar i) z :=
    (nativeReferenceMap_smooth ag c s Fbar hFbar i z hz).of_le (by simp)
  have identity : nativeReferenceMap ag c s Fstar i = nativeReferenceMap ag c s Fbar i - μ • v :=
    eq_sub_iff_add_eq.mpr (nativeReferenceMap_installed_step ag c s Fstar Fbar U μ rfl i).symm
  rw [norm_iteratedFDeriv_fderiv, identity, iteratedFDeriv_sub_apply (g:=μ • v) hr (hv.const_smul μ),
    iteratedFDeriv_const_smul_apply (a:=μ) (f:=v) hv]
  refine (norm_sub_le _ _).trans (add_le_add paid ?_)
  apply (ContinuousMultilinearMap.opNorm_smul_le μ (iteratedFDeriv ℝ (j+1) v z)).trans
  rw [Real.norm_eq_abs, abs_of_pos hμ]
  exact mul_le_mul_of_nonneg_left bill hμ.le

/-- Uniform prices for the actual incoming reference. At the first block
the high entries use the half budget, and later high entries retain one. -/
theorem funded_incoming_reference_rows
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ L α guard rowPrice : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    {depth : ℕ → ℕ}
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (low : ‖p.low ag c s‖ ≤ guard)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
      (allQuarticOrders blocks depth r) p)
    (incoming : IncomingReferenceRows ag blocks.block c s Fstar
      (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p)
    (hess : FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p) :
    IncomingReferenceRows ag blocks.block c s Fstar
      (fun _ _ ↦ L + fundedReferenceSmoothingPrice ag * guard) (fun _ _ ↦ 1/2) r p := by
  intro i j grade z hz
  by_cases small : j ≤ 1
  · rw [installedReferenceRowPrice, if_pos small, Nat.sub_eq_zero_of_le small, pow_zero, one_mul]
    have hC : 0 < fundedReferenceSmoothingPrice ag :=
      (ag.exists_lowPosition_smoothing_bound (F:=Y)).choose_spec.1
    exact (funded_reference_low_jets hs smooth hμ hg entry low source i z hz j (by omega)).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hC.le hg.le) hμ₁))
  rw [installedReferenceRowPrice, if_neg small]
  by_cases first : r = 0
  · rw [if_pos first]
    have enough : j ≤ allQuarticOrders blocks depth r := by
      unfold allQuarticOrders quarticFeedbackOrder
      omega
    exact (hess first i z hz j enough).1 (by omega)
  rw [if_neg first]
  simpa only [installedReferenceRowPrice, if_neg small, if_neg first] using incoming i j grade z hz

#print axioms funded_reference_low_jets
#print axioms funded_incoming_reference_rows

/-- Enlarging an invoice does not change any of the measured jets. -/
theorem funded_reference_rows_mono
    {ag : BufferedScalarAtlas idx n M} {blocks : ℕ → TransferBlock}
    {c : idx → X} {s : {v : ℝ // 0 < v}} {Fstar : M → Y}
    {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)} {a b t : ℝ}
    (rows : IncomingReferenceRows ag blocks c s Fstar (fun _ _ ↦ a) (fun _ _ ↦ b) r p)
    (ha : a ≤ t) (hb : b ≤ t) :
    IncomingReferenceRows ag blocks c s Fstar (fun _ _ ↦ t) (fun _ _ ↦ t) r p := by
  intro i j grade z hz
  refine (rows i j grade z hz).trans ?_
  unfold installedReferenceRowPrice
  by_cases small : j ≤ 1
  · simpa only [if_pos small] using ha
  by_cases initial : r = 0
  · simpa only [if_neg small, if_pos initial] using hb
  simp only [if_neg small, if_neg initial, le_refl]

/-- The same real price works at every stage and every reached state. -/
def fundedReferencePrice (ag : BufferedScalarAtlas idx n M) (L guard : ℝ) : ℝ :=
  max (L + fundedReferenceSmoothingPrice ag * guard) 1

theorem funded_reference_price_uniform
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ L α guard rowPrice : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    {depth : ℕ → ℕ}
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (low : ‖p.low ag c s‖ ≤ guard)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r
      (allQuarticOrders blocks depth r) p)
    (incoming : IncomingReferenceRows ag blocks.block c s Fstar
      (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p)
    (hess : FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p) :
    let t := fundedReferencePrice ag L guard
    IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ t) (fun _ _ ↦ t) r p := by
  intro t
  exact funded_reference_rows_mono
    (funded_incoming_reference_rows hs smooth hμ hμ₁ hg entry low source incoming hess)
    (le_max_left _ _) ((show (1/2:ℝ) ≤ 1 by norm_num).trans (le_max_right _ _))

#print axioms funded_reference_rows_mono
#print axioms funded_reference_price_uniform
end FundedReferenceRows

/-- Failure on the schedule sold for one price book. The blocks and the
metric allowance precede the entire request. The terminal map precedes
the chart centers. The failed state uses the measured, nonnegative row
price of that very continuation. -/
def _root_.CriticalEmbedding.Endpoint.InstalledSpatialBookFailure
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (plan : SpatialGridPriceBook) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  ∃ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    (∀ r, CorrectionSourceObservation ag (blocks.block r) (allQuarticOrders blocks depth r)) ∧
    ∃ (mc : ℝ) (mcPos : 0 < mc), WeightMetricAllowance g ag mc ∧
    ∀ (request : ℕ → ℝ) (positive : ∀ r, 0 < request r),
      let initial := weightInitialAllowance request mc
      let h := installedQuarticAmplitude ag blocks initial guard hg
      let spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
      h ≤ request 0 ∧
      ∃ (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
        (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
        (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
        2 ≤ I.K ∧ Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound ∧
        ∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
          (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
          installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
          EndpointReferenceTable ag blocks c s Fstar budget guard hg ∧
          InstalledReferenceRows ag blocks.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
          EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
            g Fstar μ L α h budget guard hg ∧
          FeedbackReferenceTables ag c s Fstar h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
          let β := fun r ↦ (sampling r).β
          let σ := (s:ℝ)*μ
          let limitAt := finiteExitCap ag blocks budget guard hg
          let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
          let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
          (∀ r, limitAt r ≤ request r) ∧
          ∃ r p, sys.Reached record (PhysicalIterationState.first h spec.1 spec.2.1) r p ∧
            sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ limitAt r ∧ p.amplitude ≤ request r ∧
            ‖p.low ag c s‖ < guard ∧
            PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
            QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
            IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p ∧
            FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
            (¬ ∃ actual : FeedbackMaterialWindows ag Key,
              Nonempty (FeedbackComponentWeights
                (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p actual)
                (blocks.block (r+1)).grade (K r) (fee r))) ∧
            let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
            let m := (blocks.block (r+1)).grade
            ¬ ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
              (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (plan.primaryK r) (plan.primaryFee r))
              (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
                cover.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
                Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
                  box primary.selected cover)

set_option maxHeartbeats 4000000 in
/-- A missing metric forces a failed reached state for every price book
on one common atlas. After the blocks are fixed one can intersect the grid
cap with any strictly positive request before the finite installation. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_failed_spatial_books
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
      ∀ plan : SpatialGridPriceBook,
        Endpoint.InstalledSpatialBookFailure (q:=qFrame) j dual basis ag geometry g h7
          (fun x ↦ scale • height x) chord gap L α guard hg rowBound plan := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,
    within,rowBound,nonneg,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
      (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,b,inventory.beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  constructor
  · have slots : qFrame = inventory.beforePulse+(1+((2*n-1)-n)) := by simp [qFrame]
    have held := inventory.heldCount
    have total := CriticalEmbedding.Coefficients.stressHeldCount hpos
    have count := CriticalEmbedding.Coefficients.stressCoordinateCount n
    omega
  intro plan
  unfold Endpoint.InstalledSpatialBookFailure
  intro grade rates sampling book K fee depth windows
  obtain ⟨blocks,⟨ticket,observed⟩,mc,mcPos,allowance,install⟩ := buy K fee sampling
  refine ⟨blocks,ticket,observed,mc,mcPos,allowance,?_⟩
  intro request positive initial h spec
  have first : h ≤ request 0 := spec.2.2.trans
    (((CriticalEmbedding.Endpoint.finiteExitCap_le_uniform ag blocks initial guard hg 0).trans
      (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := install request positive
  refine ⟨first,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,?_⟩
  intro c
  obtain ⟨hs,budget,rowPrice,under,atZero,same,rowPos,reference,measured,reader,hessian,run⟩ := atCenter c
  refine ⟨hs,budget,rowPrice,under,atZero,same,rowPos,reference,measured,reader,hessian,?_⟩
  intro β σ limitAt sys record
  have bounded (r : ℕ) : limitAt r ≤ request r :=
    ((CriticalEmbedding.Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r).trans
      (min_le_left _ _)).trans ((under r).2.trans (min_le_left _ _))
  refine ⟨bounded,?_⟩
  by_contra noFailure
  apply absent
  refine (run ?_).exists_prescribed_metric
  unfold ReachedFeedbackComponents
  intro β' σ' limitAt' sys' record' r p reached std small low correction pass incoming hess
  by_contra missing
  apply noFailure
  have startBound : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=guard) (hρ:=hg)
    (h:=h) (hp:=spec.1) (hsmall:=spec.2.1) (analytic:=budget) (β:=β)
    (record:=record) (r:=r) (p:=p) reached
  refine ⟨r,p,reached,std,startBound,small,small.trans (bounded r),low,correction,pass,incoming,hess,missing,?_⟩
  intro site m possible
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ := possible
  apply missing
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=qFrame) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (plan.inverse r) (plan.seed r)
    (plan.primaryK r) (plan.primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=qFrame) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
  let kAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_failed_spatial_books

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

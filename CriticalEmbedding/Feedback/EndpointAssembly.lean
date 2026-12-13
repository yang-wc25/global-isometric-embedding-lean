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
  let K := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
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
  let K := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (plan.seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (plan.seed r) (fraction r)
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
  let kAt := fun m ↦ Fin.cases (plan.primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt := fun m ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (price m i).2.toNNReal)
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

end FundedGrid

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

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

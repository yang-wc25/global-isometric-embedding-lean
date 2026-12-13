import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
private abbrev registeredRadialRawDecode :
    (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) ≃L[ℝ]
      (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) :=
  (Module.finBasis ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)).equivFun.toContinuousLinearEquiv.symm

local notation "radialOrder" => (materialPulseInterval 4).2.1.le
local notation "radialUnitRadius" => (fun (_ : OldLine n) (_ : M × ℝ) ↦ (1 : ℝ))

/-- The norm from the given Riemannian bundle. Importers enable
this definition locally at their existing priorities. -/
@[reducible] def registeredRootRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

attribute [local instance 2500] registeredRootRiemannianENorm

/-- One elected pulse on a preferred atlas. Its quadratic sampling and registered
installation share the spray, rotation, material basis, radius and tolerance. -/
structure RegisteredRadialData (g : Reference.Draft.Metric n M) (distance : M → M → ℝ) where
  h7 : 7 ≤ n
  heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2)
  hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap
  scale : ℝ
  posScale : 0 < scale
  reserved : Reference.Draft.Metric n M
  chord : ℝ
  gap : ℝ
  bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap
  lim : M → ReferenceAmbient n
  P : M → ReferenceAmbient n
  refSmooth : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ P
  refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) P x)
  seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) P
  weight : Fin 4 → M → ℝ
  weak : Fin 4 → M → ReferenceAmbient n
  fields : ReferencePulseFields (f:=P) weight weak
  r : ℝ
  rpos : 0 < r
  hpos : 0 < n
  inventory : NativeInventory IM M n hpos
  b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)
  C : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  raw' : inventory.Inputs → M → ℝ
  smoothRaw : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j)
  ρ : OldLine n → M → ℝ
  sf : OldLine n → M → ℝ
  θ : Fin 2 → M → ℝ
  core : RetainedSite n (inventory.beforePulse+1) → Set M
  d : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  ds : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  copies : ClosedCopyPrograms inventory.name core d ds
  χ : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  code : Fin ((inventory.beforePulse+1)*colors n) → ℝ
  z : NativeInteger n hpos (fun _ : Fin 2 ↦ 0)
  m : MasterChoices n
  ε : ℝ
  hε : ε ∈ Ioo (0:ℝ) 1
  pulseGeometry : ElectedPulseGeometry inventory raw' z seed m ρ sf θ d ds ε 1 C code b g weight r
  indices : Finset M
  preferredAtlas : BufferedScalarAtlas (↥indices) n M
  unitCut : ∀ i y, |preferredAtlas.cutoff i y| ≤ 1
  charted : ∀ i : ↥indices, (preferredAtlas.chart i).toPartialEquiv = extChartAt IM (i:M)
  B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)
  live : NativePhysicalSprayAt inventory raw' z m ρ sf θ d ds ε 1 C code (f:=P)
    radialOrder radialUnitRadius B'
  p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ
  inBall : p ∈ Metric.ball 0 1
  regular : OriginalRegularSignedGroupRotation b inventory raw' z m ρ sf θ d ds ε 1 C code
    radialOrder radialUnitRadius B' refImm p
  rot : OriginalFourRotation b inventory raw' z m ρ sf θ d ds 1 C code ε
    radialOrder radialUnitRadius B' refImm p
  unit : ∀ (y : M × Icc (materialPulseLower 4) (materialPulseUpper 4)) (i : Fin (4*n)),
    seedColumnEnergy (materialSpray (f:=P) radialUnitRadius B' (registeredRadialRawDecode (n:=n) p) y i) = 1
  reads : OriginalGaussianReads («D»:=inventory) (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=1) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) live p
  pair : MaterialPairRegular z (f:=P) radialOrder radialUnitRadius B' p
  complex : OriginalSignedComplexCharts b inventory raw' z m ρ sf θ d ds 1 C code ε
    radialOrder radialUnitRadius B' refImm p
  radius : ℝ
  posRadius : 0 < radius
  tolerance : ℝ
  posTol : 0 < tolerance
  fit : tolerance ≤ radius
  sampling : OriginalQuadraticFixedMomentSamplingAt
    (j₀:=registeredMaterialTensor n) (basis₀:=b) (chart:=fun i : ↥indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (names:=inventoryMeasuredRowNames inventory) (atlas:=preferredAtlas) (g:=g)
    (spray:=live) (q:=p) (fields:=fields) radius tolerance
  installation : OriginalRadialPrimaryInstallationFor true (tol:=tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=b) (chart:=fun i : ↥indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (g:=g) (g₀:=reserved) (h₇:=h7) (height:=heightMap) (s:=scale) (dist:=distance)
    (cb:=chord) (db:=gap) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
    (atlas:=preferredAtlas) (names:=inventoryMeasuredRowNames inventory) radius

/-- Additional pivot evidence for this specific elected atlas and spray. -/
abbrev RegisteredRadialData.PivotInstallation
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationAt true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius

/-- The same rotation and installed chart with the original template
and collar at each point retained. -/
abbrev RegisteredRadialData.RoomPivot
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationAtWithWitnesses true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius

theorem RegisteredRadialData.RoomPivot.to_pivot
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    {elected : RegisteredRadialData g distance} (provided : elected.RoomPivot) :
    elected.PivotInstallation :=
  OriginalRadialPrimaryInstallationAtWithWitnesses.to_original
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) provided

abbrev RegisteredRadialData.RoomPivotWithShell
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationWithShellReceipt true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius
    (fun book => book.originalOuterShell)

theorem RegisteredRadialData.RoomPivotWithShell.to_rooms
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    {elected : RegisteredRadialData g distance} (provided : elected.RoomPivotWithShell) :
    elected.RoomPivot := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,_,installed⟩ := provided
  exact ⟨book,δ₁,hδ,small,bank,fit,cash,installed⟩

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_outer_rooms
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.RoomPivotWithShell := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hg
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,embedHeight,scale,posScale,reserved,chord,gap,metricEq,half,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨P,a,apos,asmall,refSmooth,refImm,approx,derBound,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,rpos,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ :=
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
  obtain ⟨z,m,_,candidate,_,_,_,coupled,_,_⟩ := pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
    code C candidate copies coupled
  obtain ⟨indices,preferredAtlas,unitCut,charted⟩ :=
    exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  let parent : ↥indices → M := fun i ↦ i.val
  let rowNames := inventoryMeasuredRowNames inventory
  let tensor := registeredMaterialTensor n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let met := registeredStressCoordinateMetric n
  obtain ⟨ε,hε,⟨solved,pulseGeometry,rotation,prices⟩,firsts⟩ := buy 1 zero_lt_one
  have measured := BufferedGaussianProgram.to_measured_pencil
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames) (material:=tensor)
    unitCut refSmooth refImm inner prog.switch_smooth sites.layout.selector_smooth
    sites.layout.donor_smooth sites.layout.selector_plateau layer (@firsts) hn hz solved prices
    hSchur pulseGeometry rotation
  have preferred := BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    tensor parent charted refSmooth refImm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solved pulseGeometry measured
  have registered := PreferredMeasuredGaussianProgram.installed_radial_registered_budgets_with_outer_shell
    (keepWitnesses:=true)
    (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent)
    (registeredStressCoordinateMetric_positive n) refSmooth refImm solved r pulseGeometry
    sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
    charted unitCut (fun i ↦ (inner i).1) (fun i ↦ (inner i).2) layer (@firsts) hn hz prices preferred
  obtain ⟨B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,installation⟩ := registered
  refine ⟨⟨h7,heightMap,hh,scale,posScale,reserved,chord,gap,bounds,lim,P,refSmooth,refImm,
    seed,weight,weak,fields,r,rpos,hpos,inventory,b,C,raw',smoothRaw,ρ,sf,θ,core,d,ds,copies,χ,code,
    z,m,ε,hε,pulseGeometry,indices,preferredAtlas,unitCut,charted,
    B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,?_⟩,?_⟩
  · obtain ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,_,tail₀⟩ := installation
    have ordinary := OriginalRadialPrimaryInstallationAtWithWitnesses.to_original
      (holdPivot:=true) (registered:=true) (tol:=tolerance) (r:=radius)
      (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k) (g:=g) (g₀:=reserved) (h₇:=h7)
      (height:=heightMap) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
      (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
      (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent) (spray:=live) (q:=p)
      ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,tail₀⟩
    obtain ⟨book,δ₁,hδ,small,anchors,within,cash,tail⟩ := ordinary
    exact ⟨book,δ₁,hδ,small,anchors,within,⟨cash.1,cash.2.1⟩,tail⟩
  · exact installation

abbrev RegisteredRadialData.JointInstallation
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationAtJoint false true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_joint_prices
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.RoomPivotWithShell ∧ elected.JointInstallation := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hg
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,embedHeight,scale,posScale,reserved,chord,gap,metricEq,half,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨P,a,apos,asmall,refSmooth,refImm,approx,derBound,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,rpos,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ :=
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
  obtain ⟨z,m,_,candidate,_,_,_,coupled,_,_⟩ := pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
    code C candidate copies coupled
  obtain ⟨indices,preferredAtlas,unitCut,charted⟩ :=
    exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  let parent : ↥indices → M := fun i ↦ i.val
  let rowNames := inventoryMeasuredRowNames inventory
  let tensor := registeredMaterialTensor n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let met := registeredStressCoordinateMetric n
  obtain ⟨ε,hε,⟨solved,pulseGeometry,rotation,prices⟩,firsts⟩ := buy 1 zero_lt_one
  have measured := BufferedGaussianProgram.to_measured_pencil
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames) (material:=tensor)
    unitCut refSmooth refImm inner prog.switch_smooth sites.layout.selector_smooth
    sites.layout.donor_smooth sites.layout.selector_plateau layer (@firsts) hn hz solved prices
    hSchur pulseGeometry rotation
  have preferred := BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    tensor parent charted refSmooth refImm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solved pulseGeometry measured
  have registered := PreferredMeasuredGaussianProgram.installed_radial_registered_budgets_with_joint_prices
    (keepWitnesses:=true)
    (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent)
    (registeredStressCoordinateMetric_positive n) refSmooth refImm solved r pulseGeometry
    sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
    charted unitCut (fun i ↦ (inner i).1) (fun i ↦ (inner i).2) layer (@firsts) hn hz prices preferred
  obtain ⟨B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,installation,highInstallation⟩ := registered
  refine ⟨⟨h7,heightMap,hh,scale,posScale,reserved,chord,gap,bounds,lim,P,refSmooth,refImm,
    seed,weight,weak,fields,r,rpos,hpos,inventory,b,C,raw',smoothRaw,ρ,sf,θ,core,d,ds,copies,χ,code,
    z,m,ε,hε,pulseGeometry,indices,preferredAtlas,unitCut,charted,
    B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,?_⟩,?_⟩
  · obtain ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,_,tail₀⟩ := installation
    have ordinary := OriginalRadialPrimaryInstallationAtWithWitnesses.to_original
      (holdPivot:=true) (registered:=true) (tol:=tolerance) (r:=radius)
      (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k) (g:=g) (g₀:=reserved) (h₇:=h7)
      (height:=heightMap) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
      (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
      (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent) (spray:=live) (q:=p)
      ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,tail₀⟩
    obtain ⟨book,δ₁,hδ,small,anchors,within,cash,tail⟩ := ordinary
    exact ⟨book,δ₁,hδ,small,anchors,within,⟨cash.1,cash.2.1⟩,tail⟩
  · exact ⟨installation,highInstallation⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_joint_prices

abbrev RegisteredRadialData.JointShellInstallation
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationWithJointShell true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius (fun book => book.originalOuterShell)

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_joint_shell
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.RoomPivotWithShell ∧ elected.JointShellInstallation := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hg
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,embedHeight,scale,posScale,reserved,chord,gap,metricEq,half,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨P,a,apos,asmall,refSmooth,refImm,approx,derBound,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,rpos,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ :=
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
  obtain ⟨z,m,_,candidate,_,_,_,coupled,_,_⟩ := pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
    code C candidate copies coupled
  obtain ⟨indices,preferredAtlas,unitCut,charted⟩ :=
    exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  let parent : ↥indices → M := fun i ↦ i.val
  let rowNames := inventoryMeasuredRowNames inventory
  let tensor := registeredMaterialTensor n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let met := registeredStressCoordinateMetric n
  obtain ⟨ε,hε,⟨solved,pulseGeometry,rotation,prices⟩,firsts⟩ := buy 1 zero_lt_one
  have measured := BufferedGaussianProgram.to_measured_pencil
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames) (material:=tensor)
    unitCut refSmooth refImm inner prog.switch_smooth sites.layout.selector_smooth
    sites.layout.donor_smooth sites.layout.selector_plateau layer (@firsts) hn hz solved prices
    hSchur pulseGeometry rotation
  have preferred := BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    tensor parent charted refSmooth refImm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solved pulseGeometry measured
  have registered := PreferredMeasuredGaussianProgram.installed_radial_registered_budgets_with_joint_shell
    (keepWitnesses:=true)
    (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent)
    (registeredStressCoordinateMetric_positive n) refSmooth refImm solved r pulseGeometry
    sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
    charted unitCut (fun i ↦ (inner i).1) (fun i ↦ (inner i).2) layer (@firsts) hn hz prices preferred
  obtain ⟨B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,installation,highInstallation⟩ := registered
  refine ⟨⟨h7,heightMap,hh,scale,posScale,reserved,chord,gap,bounds,lim,P,refSmooth,refImm,
    seed,weight,weak,fields,r,rpos,hpos,inventory,b,C,raw',smoothRaw,ρ,sf,θ,core,d,ds,copies,χ,code,
    z,m,ε,hε,pulseGeometry,indices,preferredAtlas,unitCut,charted,
    B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,?_⟩,?_⟩
  · obtain ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,_,tail₀⟩ := installation
    have ordinary := OriginalRadialPrimaryInstallationAtWithWitnesses.to_original
      (holdPivot:=true) (registered:=true) (tol:=tolerance) (r:=radius)
      (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k) (g:=g) (g₀:=reserved) (h₇:=h7)
      (height:=heightMap) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
      (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
      (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent) (spray:=live) (q:=p)
      ⟨book₀,δ₀,pos₀,small₀,bank₀,fit₀,cash₀,tail₀⟩
    obtain ⟨book,δ₁,hδ,small,anchors,within,cash,tail⟩ := ordinary
    exact ⟨book,δ₁,hδ,small,anchors,within,⟨cash.1,cash.2.1⟩,tail⟩
  · exact ⟨installation,highInstallation⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_joint_shell

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_rooms
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.RoomPivot := by
  obtain ⟨elected,paid⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_outer_rooms g dimension
  exact ⟨elected,RegisteredRadialData.RoomPivotWithShell.to_rooms (elected:=elected) paid⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_rooms
#print axioms RegisteredRadialData.RoomPivot.to_pivot

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.PivotInstallation := by
  obtain ⟨elected,rooms⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_rooms g dimension
  exact ⟨elected,RegisteredRadialData.RoomPivot.to_pivot (elected:=elected) rooms⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Nonempty (RegisteredRadialData g distance) := by
  obtain ⟨elected,_⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot g dimension
  exact ⟨elected⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation
open scoped BigOperators Classical ContDiff NNReal

variable {n k : ℕ}

/-- Pay two copies of the flight error for the observed projection
and one copy for the extra square in the masked Taylor error. -/
private theorem flight_three_powers {h θ d : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (nn : 0 ≤ θ) (one : θ ≤ 1) (d1 : d^2 ≤ 1) (lower : h^(9/8:ℝ) ≤ d^2)
    (P Q : ℕ) (order : 3*P ≤ Q+1) (cost : θ^P ≤ h^(9/8:ℝ)) :
    d^2*θ^(2*P) ≤ h^(2:ℝ) ∧ θ^(Q+1) ≤ θ^(2*P)*d^2 := by
  have two : θ^(2*P) ≤ h^(2:ℝ) := calc
    _ = θ^P*θ^P := by rw [two_mul,pow_add]
    _ ≤ h^(9/8:ℝ)*h^(9/8:ℝ) :=
      mul_le_mul cost cost (pow_nonneg nn _) (Real.rpow_nonneg hp.le _)
    _ = h^((9/8:ℝ)+9/8) := (Real.rpow_add hp _ _).symm
    _ ≤ h^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hp small (by norm_num)
  refine ⟨(mul_le_of_le_one_left (pow_nonneg nn (2*P)) d1).trans two,?_⟩
  calc
    θ^(Q+1) ≤ θ^(2*P+P) := pow_le_pow_of_le_one nn one (by omega)
    _ = θ^(2*P)*θ^P := pow_add _ _ _
    _ ≤ θ^(2*P)*d^2 := mul_le_mul_of_nonneg_left (cost.trans lower) (pow_nonneg nn _)

/-- The flight window is narrower than the standard-state buffer.
The two readings below use its actual radius on both bands. -/
def RegisteredFlightGain (par : PhysicalFeedbackParameters n k) (h : ℝ) : Prop :=
  let «D» := nativeGridFeedbackDepth n k
  let P := «D»-520+1
  let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
  0 < b ∧ b ≤ 1 ∧ ∀ x : ℝ, (x=blockExponent k ∨ x=blockExponent k+2*par.β) →
    let d := Real.sqrt (h^x)
    let θ := d/b
    0 < d ∧ d ≤ b ∧ d^2*θ^(2*P) ≤ h^(2:ℝ) ∧
    (∀ m : ℕ,
    let Q := m+3*«D»+2
    Q+1 ≤ quarticFeedbackOrder m «D» ∧ θ^(Q+1) ≤ θ^(2*P)*d^2) ∧
    ∀ m : ℕ,
    let Q := m+3*P
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k m) «D» (0:Fin 2).castSucc+3
    m+1 ≤ Q ∧ Q+1 ≤ quarticFeedbackOrder m «D» ∧ Q+2 ≤ J ∧ θ^(Q+1) ≤ θ^(2*P)*d^2

theorem exists_registered_flight_gain (par : PhysicalFeedbackParameters n k) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ cap → RegisteredFlightGain par h := by
  obtain ⟨cap,positive,small,spend⟩ :=
    exists_fixed_positive_primary_entry n k par 1 1 le_rfl zero_lt_one
  refine ⟨cap,positive,?_⟩
  intro h hp hcap
  unfold RegisteredFlightGain
  intro «D» P b
  have h1 := hcap.trans small
  have ep := blockExponent_pos k
  have bp : 0 < b := by dsimp only [b]; positivity
  have b1 : b ≤ 1 := by
    have low := Real.rpow_le_one hp.le h1 (show 0 ≤ blockExponent k/2-blockExponent k/640 by linarith only [ep])
    dsimp only [b]
    linarith only [low]
  refine ⟨bp,b1,?_⟩
  intro x band d θ
  have det : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have upper : x ≤ 9/8 := by
    have gap := par.sampling_ratio_gap
    unfold physicalFeedbackMargin at gap
    rcases band with eq | eq <;> rw [eq] <;> linarith only [det,gap,blockExponent_le k]
  have dp : 0 < d := Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)
  have wave : d^2 = h^x := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have lower : h^(9/8:ℝ) ≤ d^2 := (Real.rpow_le_rpow_of_exponent_ge hp h1 upper).trans_eq wave.symm
  obtain ⟨bill,db⟩ := spend h hp hcap x band
  have cost : θ^P ≤ h^(9/8:ℝ) := by simpa only [one_mul] using bill
  have d1 : d^2 ≤ 1 := pow_le_one₀ dp.le (db.trans b1)
  have paid (m : ℕ) := flight_three_powers hp h1 (div_nonneg dp.le bp.le) ((div_le_one bp).2 db)
    d1 lower P (m+3*«D»+2) (by dsimp only [P]; omega) cost
  refine ⟨dp,db,(paid 0).1,?_,?_⟩
  · intro m Q
    refine ⟨?_,(paid m).2⟩
    change m+3*«D»+2+1 ≤ m+5+3*«D»
    omega
  intro m Q J
  have bound := flight_three_powers hp h1 (div_nonneg dp.le bp.le)
    ((div_le_one bp).2 db) d1 lower P Q (by dsimp only [Q]; omega) cost
  refine ⟨?_,?_,?_,bound.2⟩
  · dsimp only [Q,P]
    omega
  · change m+3*(«D»-520+1)+1 ≤ m+5+3*«D»
    omega
  · change m+3*(«D»-520+1)+2 ≤ m+(«D»-520)+3+2*(«D»+1)+3
    omega

/-- Decrease only the cluster allowance. All lattice, displacement
and collision receipts that used the original charges remain available. -/
theorem RegisteredRadialCharges.with_flight_gain (c : RegisteredRadialCharges)
    (par : ∀ k, PhysicalFeedbackParameters n k) :
    ∃ refined : RegisteredRadialCharges, refined.transferFee = c.transferFee ∧
      refined.tolerance = c.tolerance ∧
      ∀ {M I : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
        [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
        [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype I]
        (atlas : BufferedScalarAtlas I n M) (geometry : MixedPriceGeometry atlas)
        (k : ℕ) (slow joint eps h : ℝ), 0 < h →
        h ≤ (refined.cap atlas geometry (par k) slow joint eps : ℝ) →
        h ≤ (c.cap atlas geometry (par k) slow joint eps : ℝ) ∧ RegisteredFlightGain (par k) h := by
  choose threshold pos spend using fun k => exists_registered_flight_gain (par k)
  let refined : RegisteredRadialCharges := ⟨c.transferFee,c.tolerance,fun k slow joint eps =>
    ⟨min (c.clusterEntry k slow joint eps : ℝ) (threshold k),
      lt_min (c.clusterEntry k slow joint eps).property (pos k)⟩⟩
  refine ⟨refined,rfl,rfl,?_⟩
  intro M I top charts smooth haus compact closed finite atlas geometry k slow joint eps h hp paid
  have read := (refined.cap_iff atlas geometry (par k) slow joint eps h).mp paid
  have both : h ≤ (c.clusterEntry k slow joint eps : ℝ) ∧ h ≤ threshold k :=
    le_min_iff.mp read.1
  exact ⟨(c.cap_iff atlas geometry (par k) slow joint eps h).mpr ⟨both.1,read.2⟩,
    spend k h hp both.2⟩

#print axioms RegisteredRadialCharges.with_flight_gain

/-- A power loss strictly below seven eighths can be reserved before
the individual prices are read. Only the final numerical ceiling is chosen
after the price. -/
private theorem registered_pay_tail
    {h u a W mass : ℝ} (hp : 0 < h) (pos : 0 < u) (loss : a < 7/8)
    (small : h ≤ u^((2:ℝ)/(7/8-a))) (nn : 0 ≤ W)
    (budget : W*u ≤ 1) (bound : mass ≤ W*h^(-a)) :
    mass*h^(7/8:ℝ) ≤ u := by
  have gap : 0 < (7/8:ℝ)-a := sub_pos.mpr loss
  have pay := Real.rpow_le_rpow hp.le small gap.le
  rw [← Real.rpow_mul pos.le,div_mul_cancel₀ _ gap.ne',
    show (2:ℝ)=(1:ℝ)+1 by norm_num,Real.rpow_add pos,Real.rpow_one] at pay
  calc
    _ ≤ (W*h^(-a))*h^(7/8:ℝ) :=
      mul_le_mul_of_nonneg_right bound (Real.rpow_pos_of_pos hp _).le
    _ = W*h^((7/8:ℝ)-a) := by
      rw [mul_assoc,← Real.rpow_add hp,sub_eq_add_neg,add_comm (-a)]
    _ ≤ W*(u*u) := mul_le_mul_of_nonneg_left pay nn
    _ = (W*u)*u := (mul_assoc _ _ _).symm
    _ ≤ u := mul_le_of_le_one_left pos.le budget

/-- A tighter cluster entry leaves the lattice tariff and the displacement
tolerance unchanged. The new power is paid at the same stage and angle. -/
def RegisteredRadialCharges.reserve_mass (c : RegisteredRadialCharges) (a : ℕ → ℝ) :
    RegisteredRadialCharges :=
  ⟨c.transferFee,c.tolerance,fun k slow joint u =>
    if hu : 0 < u then
      ⟨min (c.clusterEntry k slow joint u : ℝ) (u^((2:ℝ)/(7/8-a k))),
        lt_min (c.clusterEntry k slow joint u).property (Real.rpow_pos_of_pos hu _)⟩
    else c.clusterEntry k slow joint u⟩

theorem RegisteredRadialCharges.read_reserved_mass (c : RegisteredRadialCharges) (a : ℕ → ℝ)
    {M I : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype I]
    (atlas : BufferedScalarAtlas I n M) (geometry : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n k) (slow joint u h : ℝ)
    (hu : 0 < u) (hp : 0 < h) (loss : a k < 7/8)
    (entry : h ≤ ((c.reserve_mass a).cap atlas geometry par slow joint u : ℝ)) :
    h ≤ (c.cap atlas geometry par slow joint u : ℝ) ∧
    ∀ W mass : ℝ, 0 ≤ W → W*u ≤ 1 → mass ≤ W*h^(-a k) → mass*h^(7/8:ℝ) ≤ u := by
  obtain ⟨start,lattice⟩ := ((c.reserve_mass a).cap_iff atlas geometry par slow joint u h).mp entry
  simp only [reserve_mass,dif_pos hu] at start
  obtain ⟨first,second⟩ := le_min_iff.mp start
  refine ⟨(c.cap_iff atlas geometry par slow joint u h).mpr ⟨first,lattice⟩,?_⟩
  exact fun _ _ nn fits bound => registered_pay_tail hp hu loss second nn fits bound

#print axioms RegisteredRadialCharges.read_reserved_mass

/-- The zeroth price is already known. Later ceilings may be picked
after receiving the corresponding rows and inverse costs. -/
theorem registered_price_ceilings (W : ℕ → ℝ) {eps : ℝ} (pos : 0 < eps)
    (first : W 0 * eps ≤ 1) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ u 0 = eps ∧ ∀ k, W k * u k ≤ 1 := by
  let u := fun k : ℕ => if k = 0 then eps else 1 / max 1 (W k)
  have good (k : ℕ) : 0 < max 1 (W k) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨u,?_,if_pos rfl,?_⟩
  · intro k
    by_cases h : k = 0
    · simpa only [u,if_pos h] using pos
    · simp only [u,if_neg h]
      exact div_pos zero_lt_one (good k)
  · intro k
    by_cases h : k = 0
    · subst k
      simpa only [u,if_pos rfl] using first
    · simp only [u,if_neg h,← mul_div_assoc,mul_one]
      exact (div_le_one (good k)).mpr (le_max_right _ _)

#print axioms registered_price_ceilings

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

import CriticalEmbedding.Coefficients.NativeRegisteredHaarChoice
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Feedback.ChargedAtlasComparison

/-!
# Nominal visits for the parameter used in the installed history

Both signs, the outer windows, the weak tests and the half-radius anchor
family are chosen for a single parameter. The recovery accuracy uses
the actual radius of this family. All fees and reader tolerances precede
the choice of a held frame.
-/

noncomputable section
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

open Installation.FiniteInstallationFamily CriticalEmbedding.Reference
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.PolarGap Installation.FiniteStageMetricBudget Installation.PulseStageMetricBudget
open SignedPencils.P04 GlobalEmbedding.NormalPolar GlobalEmbedding.Upgrade
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory Correction.Phase1 GlobalEmbedding.Offline
open scoped MeasureTheory
open Module MeasureTheory.Measure CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
variable
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
local notation "Nrm" => normalSpace (I := IM) f
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι»→M}
  {met : Fibre≃L[ℝ] StrongDual ℝ Fibre} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
local notation "ObsHost" => HeldChartMark Model (n/20) × Fibre
local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation:max "unitShell" b₀:arg c:arg k:arg =>
  nominalUnitChartCore (f := f) b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation:max "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation:max "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

local notation:max "regShell" i:arg => unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)
local notation:max "regShape" i:arg => (fun w : ObsHost => nominalShape basis₀ (chart i) w.1)
local notation:max "regJet" i:arg => (fun w : ObsHost => nominalJet basis₀ (chart i) w.1)

variable {laws : (i:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g
    (originalCutoffBody atlas chart i))→∀ d,Measure (NativeMarkSource 96 d)}
  {bodies : (i:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g
    (originalCutoffBody atlas chart i))→∀ d,Set (NativeMarkSource 96 d)} {R : ℝ}

/-- A single outer template, its half-radius cells and their full payment.
The first-order reader and the kernel accuracy refer to the very same
anchor radius. The frame bound affects only the final coordinate margin
and the physical lower bound. -/
def RegisteredNominalVisits : Prop :=
    ∃ R:ℝ, ∃ hR:0<R,
    ∃ large:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart met eb laws bodies R,
    (∀ i side a,(large.template i side a).WeakFloor (nativeWeakOutputRead names)) ∧
    (∀ i side a,(large.template i side a).QuadraticWindows) ∧
    let book := large.registeredHalf hR
    (∀ i side a,(book.template i side a).WeakFloor (nativeWeakOutputRead names)) ∧
    (∀ i side a,(book.template i side a).QuadraticWindows) ∧
    (∀ i side a,(book.template i side a).ShapePivotRadius (2*(R/2))) ∧
    (∀ i, ContinuousOn (regShape i) (regShell i)) ∧
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤R/2,∃ bank:book.Anchors δ₁ hδ small,
      bank.PrepaidGaussianBounds 3 ∧
      (∀ J:ℕ,∃ cost>0,∀ scale∈Icc (0:ℝ) (R/2),book.AngularHaarJets δ₁ 3 scale J cost) ∧
      ∃ V>0,book.PositiveColumnRatio δ₁ 3 V ∧
      (∃ damping>0,∃ amplitude>0,book.GaussianBounds δ₁ 3 damping amplitude ∧
        V=bareAngularStressPrice tensor amplitude/(R/2)) ∧
      ∃ K₀>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀) ∧
      ∃ K₁>0,(∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame met 1 δread K₁) ∧
      ∃ U>0,(∀ i x,∀ hx:x∈(extChartAt IM (chart i)).source,
        x∈originalCutoffBody atlas chart i → ∀ v:Fibre,
        let Q:=(originalChartTensorEquiv tensor hx).symm v
        stressMetricForm g x Q Q=1 → ‖v‖≤U) ∧
      ∃ osc>0,(∀ move∈Icc (0:ℝ) osc,((‖met.symm.toContinuousLinearMap‖*K₁)*move)*V≤
        (2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))⁻¹) ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ 3 0 M₀ ∧
      ∃ δkernel>0,
        (∀ i,NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
          (originalCutoffBody atlas chart i) qFrame δkernel) ∧
        (∀ i,NominalUnitKernelRecoveryAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
          (originalCutoffBody atlas chart i) qFrame δkernel δ₁) ∧
        0 < min δkernel (min δ₁ (osc/2)) ∧
        ∀ held:ℝ,0<held → ∃ physical>0,∃ γ>0,
          bank.CoordinateMargin physical γ ∧ book.WholeHaarFloor δ₁ held 3 physical ∧
          book.AngularHaarBounds δ₁ held 3 M₀ physical

/-- The two menus come from one parameter election. Choose the weak
quadratic windows once, retain their rooms when shrinking and compute
the kernel allowance at the radius purchased by these actual anchors. -/
theorem registered_nominal_visits
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Fibre,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    RegisteredNominalVisits (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) (tensor:=tensor) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) := by
  obtain ⟨R,hR,buy⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry rawPos hk chart charts
    menus geom smooth hf hd hsf hds solved met positive eb laws haar bodies compact
  obtain ⟨large,weakLarge,windowsLarge⟩ := buy R hR le_rfl
  have cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have positiveR := half_pos hR
  have smallR := half_le_self hR.le
  refine ⟨R,hR,large,weakLarge,windowsLarge,?_,?_,?_,?_,?_⟩
  · exact fun i side a => (large.template i side a).weakFloor_smaller (nativeWeakOutputRead names)
      (weakLarge i side a) (R/2) positiveR smallR
  · exact fun i side a => (large.template i side a).quadraticWindows_smaller
      (windowsLarge i side a) (R/2) positiveR smallR
  · intro i side a
    rw [show 2*(R/2)=R by ring]
    exact (large.template i side a).shapePivotRadius_smaller
      (windowsLarge i side a) (R/2) positiveR smallR
  · intro i
    have shape := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
      (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
      (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
      (bounded:=fun h x=>(fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ
      jets total geometry rawPos hk chart (originalCutoffBody atlas chart)
      (fun i=>originalCutoffBody_compact atlas chart i (cut i))
      (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus i geom smooth hf hd hsf hds solved
      names met positive eb
    exact shape.2.2.1
  obtain ⟨δ₁,hδ,small,bank,cash,allJets,V,hV,ratio,charged,K₀,hK₀,zero,K₁,hK₁,one,U,hU,
      bounded,osc,hOsc,motion,M₀,hM₀,value,held⟩ :=
    registered_haar_half_all_scales (seed:=seed) (q:=q) large hR charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass
  obtain ⟨δkernel,kpos,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old href regular order rawRadius κ
    jets total geometry rawPos hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names met positive eb δ₁ hδ
  exact ⟨δ₁,hδ,small,bank,cash,allJets,V,hV,ratio,charged,K₀,hK₀,zero,K₁,hK₁,one,U,hU,
    bounded,osc,hOsc,motion,M₀,hM₀,value,δkernel,kpos,fun i=>(keep i).1,fun i=>(keep i).2,
    lt_min kpos (lt_min hδ (half_pos hOsc)),held⟩

#print axioms RegisteredNominalVisits
#print axioms registered_nominal_visits

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

/-- Build both signed reader bounds and the common geometry directly
from the finite rooms of the election. In particular no Gaussian
parameter is chosen again to obtain the quadratics. -/
theorem registered_nominal_visits_of_rooms
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (rooms:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g
        orderₚ radius₁ B imm old q sg order rawRadius κ jets)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Fibre,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ total>0,∃ geometry>0,
      (∀ sg:ℝ,sg=1 ∨ sg= -1 →
        FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart
          (originalCutoffBody atlas chart)
          (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
          orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry) ∧
    RegisteredNominalVisits (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) (tensor:=tensor) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) := by
  have onto (k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) :
      Surjective (originalIntegerHeld (I:=IM) (M:=M) (n:=n) (pos:=pos) (Nmin:=Nmin)
        (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) (code:=code)
        «D» raw z m ρ θ d ds δ C ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  have paid (sg:ℝ) (hs:sg=1 ∨ sg= -1) :=
    (rooms sg hs).with_original_reader_bound href (materialPulseInterval 4).2.1 spray hf hsf
      hds hd solved onto
  obtain ⟨plus,hp,payPlus⟩ := paid 1 (Or.inl rfl)
  obtain ⟨minus,hm,payMinus⟩ := paid (-1) (Or.inr rfl)
  let total := max plus minus
  have both (sg:ℝ) (hs:sg=1 ∨ sg= -1) :
      FiniteGaussianReaderRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total := by
    rcases hs with rfl | rfl
    · exact payPlus total (le_max_left _ _)
    · exact payMinus total (le_max_right _ _)
  have cut (i : «ι») : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨geometry,hG,menus⟩ := finite_signed_chart_geometry tensor chart
    (originalCutoffBody atlas chart) (fun i => originalCutoffBody_source atlas chart i (cut i))
    (fun i => originalCutoffBody_compact atlas chart i (cut i)) both
  refine ⟨total,hp.trans_le (le_max_left _ _),geometry,hG,menus,?_⟩
  exact registered_nominal_visits (names:=names) (fields:=fields) (seed:=seed)
    (spray:=spray) (q:=q) (eb:=eb) charts href imm old regular order rawRadius κ jets
    total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass

#print axioms registered_nominal_visits_of_rooms

/-- Enlarge the physical support of the *original* outer cutoff inside
its own chart. The partition is already carried by that support, by the
plateau equality at the point itself. The displacement tolerance is
paid on the enlarged windows, before choosing any native center. -/
theorem registered_visit_geometry
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i)) :
    ∃ geometry : MixedPriceGeometry atlas,
      (∀ i, tsupport (atlas.part i) ⊆ geometry.window i) ∧
      (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
      (∀ i, atlas.observationBody i ⊆ interior (geometry.window i)) ∧
      ∃ collar : MaterialPhaseCollar atlas geometry.window,
      ∃ δₐ > 0, δₐ ≤ (collar.radius:ℝ) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ChargedAtlasComparisonNear atlas geometry δₐ A := by
  have same (i : «ι») : originalCutoffBody atlas chart i = atlas.observationBody i := by
    change (extChartAt IM (chart i)).symm '' tsupport (atlas.cutoff i) =
      (atlas.chart i).toPartialEquiv.symm '' tsupport (atlas.cutoff i)
    rw [charted i]
  have carried (i : «ι») : tsupport (atlas.part i) ⊆ atlas.observationBody i := by
    intro x hx
    have one : atlas.cutoff i (atlas.chart i x) = 1 :=
      atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
    exact ⟨atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),
      (atlas.chart i).left_inv (atlas.subordinate i hx)⟩
  choose W compact pad contained using fun i =>
    exists_compact_between (atlas.compact_observationBody i)
      (atlas.chart i).open_source (atlas.observationBody_subset_source i)
  let geometry : MixedPriceGeometry atlas := ⟨W,fun i => (compact i).isClosed,contained⟩
  obtain ⟨collar⟩ := exists_materialPhaseCollar atlas geometry.window geometry.closed geometry.inside
  obtain ⟨δ,hδ,A,hA,compare⟩ := original_charged_chart_displacement_near atlas geometry
  refine ⟨geometry,fun i => (carried i).trans ((pad i).trans interior_subset),?_,pad,
    collar,min δ (collar.radius:ℝ),lt_min hδ collar.radius.property,min_le_right _ _,A,hA,?_⟩
  · intro i
    rw [same i]
    exact pad i
  · intro centers scale o i p x y
    exact fun hp hx hy hpo dx dy =>
      compare centers scale o i p x y hp hx hy hpo
        (dx.trans (min_le_left _ _)) (dy.trans (min_le_left _ _))

/-- Pick one preferred atlas, including its actual chart centers, for
the signed room election, the price book and subsequent installation. -/
theorem exists_registered_visit_atlas :
    ∃ (indices : Finset M) (A : BufferedScalarAtlas indices n M),
      (∀ i w, |A.cutoff i w| ≤ 1) ∧
      (∀ i : indices, (A.chart i).toPartialEquiv = extChartAt IM (i : M)) ∧
      ∃ geometry : MixedPriceGeometry A,
        (∀ i, tsupport (A.part i) ⊆ geometry.window i) ∧
        (∀ i, originalCutoffBody A (fun i : indices => (i:M)) i ⊆ interior (geometry.window i)) ∧
        (∀ i, A.observationBody i ⊆ interior (geometry.window i)) ∧
        ∃ collar : MaterialPhaseCollar A geometry.window,
        ∃ δₐ > 0, δₐ ≤ (collar.radius:ℝ) ∧
        ∃ price : ℝ, 1 ≤ price ∧ ChargedAtlasComparisonNear A geometry δₐ price := by
  obtain ⟨indices,A,cut,charted⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  exact ⟨indices,A,cut,charted,registered_visit_geometry
    (chart:=fun i : indices => (i:M)) (atlas:=A) charted⟩

#print axioms registered_visit_geometry
#print axioms exists_registered_visit_atlas

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

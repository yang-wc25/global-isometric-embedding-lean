import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Coefficients.NativeRegisteredSignedVisits

/-!
# One paid Gaussian family and its measured signed nodes

The outer rooms and all their cells are fixed. Restrict their radius, buy
an anchor family and a relative reader tolerance, and retain the same
family when the frame bound is eventually supplied. Both signs refer to
one recovered unit stress in one chart.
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

/-- The room indices, measures, actions and real cells are unchanged. -/
def OriginalTerminalTemplates.registeredHalf
    (large : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart met eb laws bodies R) (hR : 0<R) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart met eb laws bodies (R/2) where
  rooms := large.rooms
  cover := large.cover
  margin := fun i side room => (half_le_self hR.le).trans (large.margin i side room)
  template := fun i side room =>
    (large.template i side room).smaller (R/2) (half_pos hR) (half_le_self hR.le)

/-- Both signs and all orders use one radius. The relative tolerance is
fixed before the price of the actual held frame. The latter is charged
on the existing family, including its original coordinate margin. -/
theorem registered_haar_half_all_scales
    (large : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart met eb laws bodies R) (hR:0<R)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    :
    let book := large.registeredHalf hR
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
        ∀ held:ℝ,0<held → ∃ physical>0,∃ γ>0,
          bank.CoordinateMargin physical γ ∧ book.WholeHaarFloor δ₁ held 3 physical ∧
          book.AngularHaarBounds δ₁ held 3 M₀ physical := by
  intro book
  have hr := half_pos hR
  obtain ⟨δ₁,hδ,small,bank,readers,M₀,hM,floorAt,jetsAll,gauss⟩ :=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass 3
  obtain ⟨_,_,_,_,_,upper⟩ := floorAt 1 zero_lt_one
  have value : book.WholeHaarPrice δ₁ 3 0 M₀ := by
    intro i side a stem move row jet «near» frame fit
    have bound := (upper i side a stem move row jet «near» frame fit).1 (R/2) ⟨hr.le,le_rfl⟩
    refine ⟨bound,?_⟩
    intro k hk
    have zero : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [zero,norm_iteratedFDeriv_zero] using bound
  have allFloors (held:ℝ) (hheld:0<held) :
      ∃ physical>0,∃ γ>0,bank.CoordinateMargin physical γ ∧
        book.WholeHaarFloor δ₁ held 3 physical ∧ book.AngularHaarBounds δ₁ held 3 M₀ physical := by
    obtain ⟨physical,hphysical,γ,hγ,margin,paid⟩ := floorAt held hheld
    refine ⟨physical,hphysical,γ,hγ,margin,?_,paid⟩
    intro i side a stem move row jet «near» frame fit gain v tested
    exact (paid i side a stem move row jet «near» frame fit).2 gain (R/2) ⟨hr,le_rfl⟩ v tested
  have cash : bank.PrepaidGaussianBounds 3 := by
    refine ⟨readers,M₀,hM,value,?_,?_,gauss⟩
    · intro held hheld
      obtain ⟨physical,hphysical,γ,hγ,margin,whole,_⟩ := allFloors held hheld
      exact ⟨physical,hphysical,whole,γ,hγ,margin⟩
    · intro J
      obtain ⟨p,hp,all⟩ := jetsAll J
      have bought := all (R/2) ⟨hr.le,le_rfl⟩
      refine ⟨p,hp,?_⟩
      intro i side a stem move row jet «near» frame fit
      have atJet := bought i side a stem move row jet «near» frame fit
      refine ⟨?_,atJet⟩
      simpa only [norm_iteratedFDeriv_zero] using atJet 0 (Nat.zero_le J)
  refine ⟨δ₁,hδ,small,bank,cash,jetsAll,?_⟩
  obtain ⟨damping,hdamping,amplitude,hamplitude,bounds,_⟩ := gauss
  let V := bareAngularStressPrice tensor amplitude/(R/2)
  have hV : 0<V := div_pos (bareAngularStressPrice_pos tensor amplitude) hr
  have ratio := book.positive_column_ratio_of_gaussian positive haar compact small bounds
  obtain ⟨K₀,hK₀,zero⟩ := readers 0
  obtain ⟨K₁,hK₁,one⟩ := readers 1
  obtain ⟨U,hU,unit,osc,hOsc,fits⟩ :=
    original_relative_reader_price (atlas:=atlas) (g:=g) basis₀ tensor chart charts met
      V K₁ hV.le hK₁.le
  exact ⟨V,hV,ratio,⟨damping,hdamping,amplitude,hamplitude,bounds,rfl⟩,
    K₀,hK₀,zero δ₁ le_rfl,K₁,hK₁,one,U,hU,unit,osc,hOsc,fits,M₀,hM,value,allFloors⟩

theorem registered_haar_half_price
    (large : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart met eb laws bodies R) (hR:0<R)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    :
    let book := large.registeredHalf hR
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤R/2,∃ bank:book.Anchors δ₁ hδ small,
      bank.PrepaidGaussianBounds 3 ∧
      (∀ J:ℕ,∃ cost>0,∀ scale∈Icc (0:ℝ) (R/2),book.AngularHaarJets δ₁ 3 scale J cost) ∧
      ∃ V>0,book.PositiveColumnRatio δ₁ 3 V ∧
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
        ∀ held:ℝ,0<held → ∃ physical>0,book.WholeHaarFloor δ₁ held 3 physical ∧
          ∃ γ>0,bank.CoordinateMargin physical γ := by
  intro book
  obtain ⟨δ₁,hδ,small,bank,cash,jetsAll,V,hV,ratio,_,K₀,hK₀,zero,K₁,hK₁,one,U,hU,unit,
      osc,hOsc,fits,M₀,hM,value,allFloors⟩ :=
    registered_haar_half_all_scales large hR charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass
  refine ⟨δ₁,hδ,small,bank,cash,jetsAll,V,hV,ratio,K₀,hK₀,zero,K₁,hK₁,one,U,hU,unit,
      osc,hOsc,fits,M₀,hM,value,?_⟩
  intro held hheld
  obtain ⟨physical,hphysical,γ,hγ,margin,whole,_⟩ := allFloors held hheld
  exact ⟨physical,hphysical,whole,γ,hγ,margin⟩

section FrozenChoice

variable {r δ₁ : ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) tensor basis₀ chart met eb laws bodies r}
  {i:«ι»} {side:Bool}

local notation:max "active" l:arg => (l.1.val.core ×ˢ orthogonalOutputActions ObsOut)
local notation:max "polarity" s₀:arg => (if s₀ then (1:ℝ) else -1)

/-- The witness belongs to the support of the cell named by this label.
The original signed margin is available even though the anchors use δ₁. -/
theorem registered_irrational_sample_on_anchor
    (bank:book.Anchors δ₁ δpos δsmall)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (l:bank.Label i side) (live:active l)
    (member:live∈(bank.family i side l.1).window l.2)
    (row:Fibre→L[ℝ]ObsOut) (jet:Model→L[ℝ]Fibre→L[ℝ]ObsOut)
    (hrow:‖row-outputOrbitShape (l.1.val.shape (regShape i)) live‖≤r)
    (hjet:‖jet-outputOrbitJet (l.1.val.jet (regJet i)) live‖≤r)
    (v:Fibre) (hv:‖v-live.val.1.2‖≤r) :
    let H := bank.family i side l.1
    let T := book.template i side l.1
    let c := T.cell (H.index l.2)
    let src := T.source (H.index l.2).val
    let data := (H.stem l.2,(row,jet))
    ∃ t∈bodies i (H.nomination l.2) c.d,
      let node := (data,c.sectionPoint data+(r/2) • t)
      let angle := src.chart (1,c.angle node)
      let pair := nativePhysicalPair tensor met eb row jet angle (c.right node) (c.left node)
      let rate := nativePhysicalRatio tensor met eb row jet angle (c.right node) (c.left node) (c.hessian node)
      r<polarity side*mixedStressCovector tensor angle angle v ∧
      finrank ℝ (mixedStressPencil tensor row angle).ker=2 ∧
      NativePhysicalSampleAt tensor met eb row jet angle (c.right node) (c.left node) (c.hessian node) ∧
      (phaseImaginaryWeight (c.hessian node)).PosDef ∧ (phaseRowGram pair.1 pair.2).PosDef ∧
      Irrational rate ∧ OpenedScalarCorrection eb angle (c.hessian node) pair.1 pair.2 := by
  intro H T c src data
  have hr : 0<r := δpos.trans_le δsmall
  have gap : _root_.Dist.dist (H.stem l.2) live.val≤r :=
    (H.stem_near l.2 live member).le.trans (by linarith only [δpos,δsmall])
  have exactBox := T.haar_box (H.index l.2) live (H.inside l.2 member)
    (H.stem l.2) gap row hrow jet hjet v hv (polarity side) (by simpa using hr.le)
  obtain ⟨rows,source⟩ := exactBox.2 (r/2) (half_pos hr) (half_le_self hr.le)
  let center := H.nomination l.2
  let law := laws i center c.d
  let support := bodies i center c.d
  have meas : MeasurableSet support := (compact i center c.d).measurableSet
  have pos : law support≠0 := (mass i center c.d).ne'
  letI : (ae (law.restrict support)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp pos)
  let oneLaw := (law.restrict support).withDensity (fun _ => (1:ENNReal))
  have same : oneLaw=law.restrict support := by simp [oneLaw,withDensity_const]
  have allowed : (fun _ : NativeMarkSource 96 c.d => (1:ENNReal)) ≤ᵐ[law.restrict support]
      fun _ => ((1:ℝ≥0):ENNReal) := Filter.Eventually.of_forall (fun _ => by simp)
  have corrected := (source support meas Subset.rfl (fun _ => 1) 1 allowed).2.2.1
  rw [show (law.restrict support).withDensity (fun _ => (1:ENNReal))=law.restrict support from same] at corrected
  obtain ⟨t,ht,hc⟩ := ((ae_restrict_mem meas).and corrected).exists
  obtain ⟨signed,rank,_,original,imag,gram⟩ := rows t ht
  exact ⟨t,ht,signed,rank,original,imag,gram,hc.1,hc.2⟩

/-- A single address is chosen for the chart mark. Its nominated support
supplies the signed node. The late-jet tests use the same room and frame. -/
theorem registered_anchored_signed_reading_of_live
    (bank:book.Anchors δ₁ δpos δsmall)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (i:«ι») (side:Bool) (w:ObsHost)
    (frames:(x:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x)
    (row:Fibre→L[ℝ]ObsOut) (jet:Model→L[ℝ]Fibre→L[ℝ]ObsOut)
    (v:Fibre) (hv:‖v-w.2‖<δ₁)
    (close:let x₀ := (extChartAt IM (chart i)).symm w.1.1
           let fr := completeObservationMap names (Nrm x₀) (frames x₀)
           _root_.Dist.dist (row,jet)
             (fr.comp ((regShape i) w),((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp
               ((regJet i) w)) < δ₁)
    (l:bank.Label i side) (live:active l)
    (member:live∈(bank.family i side l.1).window l.2)
    (marked:(bank.matched l live member).mark=w)
    (read:(bank.matched l live member).readsFrame book frames) :
      w∈l.1.val.core ∧ r≤l.1.val.margin ∧
      l.1.val.sampled tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r ∧
      l.1.val.serves tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r w row jet ∧
      OriginalMeasuredSignedNode tensor met eb row jet v (polarity side) r ∧
      l.1.val.servesNear tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r w row jet v := by
  let addr := bank.matched l live member
  have hit : w∈l.1.val.core := by
    rw [← marked]
    exact addr.inCore
  let T := book.template i side l.1
  have sampled : l.1.val.sampled tensor met eb (regShape i) (regJet i) Prod.snd
      (fun _=>polarity side) (laws i) (bodies i) r :=
    ⟨T.null,T.covector,T.source,T.specified,T.centers,T.cell,T.window,T.positive,T.cover,T.paid⟩
  let home := (extChartAt IM (chart i)).symm w.1.1
  have signed := registered_signed_visit_at (sg:=polarity side) l.1.val sampled
    (compact i) (mass i) w hit home rfl names (frames home) row jet v
    (hv.trans_le δsmall) (close.trans_le δsmall)
  refine ⟨hit,book.margin i side l.1,sampled,signed.1,?_,signed.2.2⟩
  have orbit : _root_.Dist.dist (row,jet)
      (outputOrbitShape (l.1.val.shape (regShape i)) live,
       outputOrbitJet (l.1.val.jet (regJet i)) live) < δ₁ := by
    change _root_.Dist.dist (row,jet)
      (outputOrbitShape ((bank.matched l live member).room.val.shape (regShape i)) ((bank.matched l live member).mark,(bank.matched l live member).action),
       outputOrbitJet ((bank.matched l live member).room.val.jet (regJet i)) ((bank.matched l live member).mark,(bank.matched l live member).action)) < δ₁
    rw [read.1,read.2,marked]
    exact close
  have pair : max (_root_.Dist.dist row (outputOrbitShape (l.1.val.shape (regShape i)) live))
      (_root_.Dist.dist jet (outputOrbitJet (l.1.val.jet (regJet i)) live)) ≤ r :=
    orbit.le.trans δsmall
  obtain ⟨hrow,hjet⟩ := max_le_iff.mp pair
  rw [dist_eq_norm] at hrow hjet
  have hs : ‖v-live.val.1.2‖≤r := by
    change ‖v-(bank.matched l live member).mark.2‖≤r
    rw [marked]
    exact hv.le.trans δsmall
  obtain ⟨t,_,tested⟩ := registered_irrational_sample_on_anchor bank compact mass
    l live member row jet hrow hjet v hs
  let H := bank.family i side l.1
  let c := T.cell (H.index l.2)
  let src := T.source (H.index l.2).val
  let data := (H.stem l.2,(row,jet))
  let node := (data,c.sectionPoint data+(r/2) • t)
  exact ⟨src.chart (1,c.angle node),c.right node,c.left node,c.hessian node,tested⟩

theorem registered_anchored_signed_reading
    (bank:book.Anchors δ₁ δpos δsmall)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (i:«ι») (side:Bool) (w:ObsHost) (shell:w∈regShell i)
    (frames:(x:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x)
    (row:Fibre→L[ℝ]ObsOut) (jet:Model→L[ℝ]Fibre→L[ℝ]ObsOut)
    (v:Fibre) (hv:‖v-w.2‖<δ₁)
    (close:let x₀ := (extChartAt IM (chart i)).symm w.1.1
           let fr := completeObservationMap names (Nrm x₀) (frames x₀)
           _root_.Dist.dist (row,jet)
             (fr.comp ((regShape i) w),((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp
               ((regJet i) w)) < δ₁) :
    ∃ l:bank.Label i side,∃ live:active l,∃ member:live∈(bank.family i side l.1).window l.2,
      (bank.matched l live member).mark=w ∧
      (bank.matched l live member).readsFrame book frames ∧
      w∈l.1.val.core ∧ r≤l.1.val.margin ∧
      l.1.val.sampled tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r ∧
      l.1.val.serves tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r w row jet ∧
      OriginalMeasuredSignedNode tensor met eb row jet v (polarity side) r ∧
      l.1.val.servesNear tensor met eb (regShape i) (regJet i) Prod.snd
        (fun _=>polarity side) (laws i) (bodies i) r w row jet v := by
  obtain ⟨l,live,member,marked,read⟩ := bank.select i side w shell frames
  exact ⟨l,live,member,marked,read,
    registered_anchored_signed_reading_of_live bank compact mass i side w frames row jet v hv close
      l live member marked read⟩

variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev registeredHaarRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => registeredHaarRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "historyColumnsₚ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "historyValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "historyRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "historyStageₚ" => realize (n := n) innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "historyCarryₚ" => realize_carries innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp historyValidₚ doors bCount
local notation "historyPriorₚ" => historyStageₚ bCount
local notation "pulseSpeedₚ" => incomingPulseMark innerData historyColumnsₚ initialGraphₚ historyPriorₚ historyValidₚ historyCarryₚ pulseWidth
variable (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation:max "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation:max "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x
local notation:max "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation:max "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (smoothedRawDecode (n:=n) q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,pulseSpeedₚ x)


/-- Recover one unit stress before choosing a sign. The two measured
nodes use its original chart, pulse and stress coordinates. -/
theorem registered_true_kernel_nodes
    (bank:book.Anchors δ₁ δpos δsmall)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (i:«ι») (x:M) (hx:x∈(extChartAt IM (chart i)).source)
    (frames:(x:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x)
    (row:Fibre→L[ℝ]ObsOut) (jet:Model→L[ℝ]Fibre→L[ℝ]ObsOut)
    (close:let point := terminalMark (chart i) terminalWidth x
           let fr := completeObservationMap names (Nrm x) (frames x)
           _root_.Dist.dist (row,jet)
             (fr.comp (nominalShape basis₀ (chart i) point),
              ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp
                (nominalJet basis₀ (chart i) point)) < δ₁)
    (recovered:∀ v∈row.ker,let tested := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x tested tested=1 →
      ∃ Q:Old x,stressMetricForm g x Q Q=1 ∧ Q∈actualAngularKernel terminalWidth x ∧
        let w:ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx Q)
        ‖v-w.2‖<δ₁ ∧ w∈regShell i) :
    OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) tensor basis₀ met eb chart laws bodies r i x hx row jet := by
  intro v null tested unit
  obtain ⟨Q,oldUnit,kernel,stress,shell⟩ := recovered v null unit
  let point := terminalMark (chart i) terminalWidth x
  let w : ObsHost := (point,originalChartTensorEquiv tensor hx Q)
  refine ⟨Q,oldUnit,kernel,stress.trans_le δsmall,?_⟩
  intro sg sign
  obtain ⟨side,eq⟩ : ∃ side:Bool,sg=polarity side := by
    rcases sign with eq|eq
    · exact ⟨true,eq⟩
    · exact ⟨false,eq⟩
  subst sg
  have same : (extChartAt IM (chart i)).symm w.1.1=x :=
    (extChartAt IM (chart i)).left_inv hx
  have paid : let x₀ := (extChartAt IM (chart i)).symm w.1.1
              let fr := completeObservationMap names (Nrm x₀) (frames x₀)
              _root_.Dist.dist (row,jet)
                (fr.comp ((regShape i) w),((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp
                  ((regJet i) w)) < δ₁ := by
    rw [same]
    exact close
  obtain ⟨l,_,_,_,_,hit,margin,sample,serves,node,stable⟩ :=
    registered_anchored_signed_reading bank compact mass i side w shell frames row jet v stress paid
  exact ⟨l.1.val,hit,margin,sample,serves,node,stable⟩

end FrozenChoice

#print axioms OriginalTerminalTemplates.registeredHalf
#print axioms registered_haar_half_all_scales
#print axioms registered_haar_half_price
#print axioms registered_irrational_sample_on_anchor
#print axioms registered_anchored_signed_reading_of_live
#print axioms registered_anchored_signed_reading
#print axioms registered_true_kernel_nodes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

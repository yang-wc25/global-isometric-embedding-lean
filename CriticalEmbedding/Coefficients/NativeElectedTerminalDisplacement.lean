import CriticalEmbedding.Coefficients.NativeHistoryTerminalDisplacement
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeElectedPositionJets

/-! The fixed seed phases give displacement bounds uniform in the pulse and splitting. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily


local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

open CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Ax" => Fin («D».beforePulse+1)
local notation "Radius" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "zeroTime" => (fun _ : M => (⟨0,by simp⟩ : Pulse))

variable (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "Table" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B spray q t
local notation "TableEnergy" t:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord₄ Radius B energySpray q t
local notation "Debit" o:arg p:arg t:arg s:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  (fun _ _ => 1) o p t s
local notation "anchor" => Table zeroTime
local notation "anchorEnergy" => TableEnergy zeroTime
local notation "reference" => Debit (fun _ => 1) 1 1 1

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
private abbrev displacementChartInverse (a : «ι») : Model → M := (atlas.chart a).symm
local notation "invAt" a:arg => displacementChartInverse atlas a
local notation "atTable" a:arg t:arg => terminalFourierChartData (Table t) (invAt a)
local notation "atTableEnergy" a:arg t:arg => terminalFourierChartData (TableEnergy t) (invAt a)
local notation "atDebit" a:arg o:arg p:arg t:arg s:arg => terminalDebitChartData (Debit o p t s) (invAt a)
local notation "base" a:arg => terminalDebitChartData reference (invAt a)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "WindowAt" a:arg => Window (Register n) (Installation.TerminalMetricBudget.InstalledPacket.Label (base a))
  (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "EventAt" a:arg => MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label (base a)) (criticalDim n)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed σ weight weak fields B spray q atlas}
variable {energySpray}

/-- Every actual pulse time reads the original slow Fourier rows. The
two amplitudes and the weak and strong splittings can all vary in this
statement. They do not enter either registered phase. -/
theorem elected_packet_fixed_phases (a : «ι») (t : M → Pulse)
    (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) :
    let T := atTable a t
    let H := atDebit a o up rt held
    let p := packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i)
    p.phase=materialPhase (atTable a zeroTime) (base a) ∧
      p.eventPhase=materialEventPhase (atTable a zeroTime) (base a) := by
  intro T H p
  let A := Debit o up rt held
  have phases := terminal_packet_chart_phases_eq_seed anchor reference (invAt a)
    (Table t).cosAccel (Table t).sinAccel A.ordinaryWeight A.pulseAmplitude A.pulseEnergy
    o up rt (fun x => fundedTerminalWeakReader (L x)) (fun i x => fundedTerminalNamedAxis (L x) i)
  exact ⟨phases.1,phases.2⟩

/-- The same local charge applies to an arbitrary late material chart
window. Its right hand sides use the original physical width and
amplitude of that window. -/
def ElectedTerminalDisplacementAt (a : «ι») (U : Set Model)
    (initial : EventAt a → ℝ) (hist : HistoryPrices) (price : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (t : M → Pulse) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
    (w : WindowAt a) (J : ℕ) (move : M → Target),
    let T := atTable a t
    let H := atDebit a o up rt held
    w.main=packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i) →
    w.Valid J (tsupport (atlas.cutoff a)) U initial → hist.Covers w →
    (∀ y∈w.domain,move ((invAt a) (w.point y))=(w.scale:ℝ) • w.Z y) →
    ∀ y∈w.observations,‖move ((invAt a) (w.point y))‖ ≤ (w.scale:ℝ)*(w.μ*price) ∧
      ‖fderiv ℝ (move ∘ invAt a) (w.point y)‖ ≤ w.μ*price

theorem elected_packet_fixed_phasesOfEnergy (a : «ι») (t : M → Pulse)
    (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) :
    let T := atTableEnergy a t
    let H := atDebit a o up rt held
    let p := packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i)
    p.phase=materialPhase (atTableEnergy a zeroTime) (base a) ∧
      p.eventPhase=materialEventPhase (atTableEnergy a zeroTime) (base a) := by
  intro T H p
  let A := Debit o up rt held
  have phases := terminal_packet_chart_phases_eq_seed anchorEnergy reference (invAt a)
    (TableEnergy t).cosAccel (TableEnergy t).sinAccel A.ordinaryWeight A.pulseAmplitude A.pulseEnergy
    o up rt (fun x => fundedTerminalWeakReader (L x)) (fun i x => fundedTerminalNamedAxis (L x) i)
  exact ⟨phases.1,phases.2⟩

/-- The same local charge applies to an arbitrary late material chart
window. Its right hand sides use the original physical width and
amplitude of that window. -/
def ElectedTerminalDisplacementAtOfEnergy (a : «ι») (U : Set Model)
    (initial : EventAt a → ℝ) (hist : HistoryPrices) (price : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (t : M → Pulse) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
    (w : WindowAt a) (J : ℕ) (move : M → Target),
    let T := atTableEnergy a t
    let H := atDebit a o up rt held
    w.main=packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i) →
    w.Valid J (tsupport (atlas.cutoff a)) U initial → hist.Covers w →
    (∀ y∈w.domain,move ((invAt a) (w.point y))=(w.scale:ℝ) • w.Z y) →
    ∀ y∈w.observations,‖move ((invAt a) (w.point y))‖ ≤ (w.scale:ℝ)*(w.μ*price) ∧
      ‖fderiv ℝ (move ∘ invAt a) (w.point y)‖ ≤ w.μ*price

local notation "PositionPrice" a:arg U:arg init:arg hist:arg bill:arg =>
  ElectedTerminalDisplacementAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (atlas:=atlas) a U init hist bill
local notation "PositionPriceEnergy" a:arg U:arg init:arg hist:arg bill:arg =>
  ElectedTerminalDisplacementAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=q)
    (atlas:=atlas) a U init hist bill

theorem elected_chart_displacement_price (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : «ι») (U : Set Model) (hU : IsOpen U) (inside : tsupport (atlas.cutoff a)⊆U)
    (target : U⊆(atlas.chart a).target) (initial : EventAt a → ℝ) (hist : HistoryPrices) :
    ∃ price≥(0:ℝ), PositionPrice a U initial hist price := by
  have phase (j) : ContDiffOn ℝ ∞ (materialPhase (atTable a zeroTime) (base a) j) U :=
    chart_reading_smooth («D» := «D») (seed := seed) (spray := spray) (q := q) (atlas := atlas) hf a (baseRow (atTable a zeroTime) (base a) j) U target
  have event (j) : ContDiffOn ℝ ∞ (materialEventPhase (atTable a zeroTime) (base a) j) U := by
    unfold materialEventPhase
    exact chart_reading_smooth («D» := «D») (seed := seed) (spray := spray) (q := q) (atlas := atlas) hf a _ U target
  obtain ⟨price,nn,buy⟩ := history_terminal_displacement (d := criticalDim n) (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) (N:=criticalDim n)
    (materialPhase (atTable a zeroTime) (base a)) (materialEventPhase (atTable a zeroTime) (base a))
    initial (tsupport (atlas.cutoff a)) U (atlas.compactCutoff a) hU inside phase event hist (atlas.chart a)
  refine ⟨price,nn,?_⟩
  intro o up rt held t L w J move T H main valid covered read
  have h := elected_packet_fixed_phases («D»:=«D») (seed:=seed) (spray:=spray) (q:=q)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) a t o up rt held L
  exact buy w J move ((congrArg MainPacket.phase main).trans h.1) ((congrArg MainPacket.eventPhase main).trans h.2) valid covered read

/-- One price for every center of every chart, before the absolute
radius, the relative widths, the graph, and its polar history are
chosen. -/
theorem elected_atlas_displacement_price (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) (initial : ∀ a,EventAt a → ℝ)
    (hist : «ι» → HistoryPrices) :
    ∃ price≥(0:ℝ),∀ a,PositionPrice a (U a) (initial a) (hist a) price := by
  classical
  choose P nn buy using fun a => elected_chart_displacement_price («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=q) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields)
    (atlas := atlas) hf a (U a) (opened a) (inside a) (target a) (initial a) (hist a)
  refine ⟨∑ a,P a,Finset.sum_nonneg (fun a _ => nn a),?_⟩
  intro a o up rt held t L w J move T H main valid covered read y hy
  have localBound := buy a o up rt held t L w J move main valid covered read y hy
  have cap : P a≤∑ j,P j := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ a)
  have slope := mul_le_mul_of_nonneg_left cap valid.μ_pos.le
  exact ⟨localBound.1.trans (mul_le_mul_of_nonneg_left slope w.scale.property.le),localBound.2.trans slope⟩

theorem elected_chart_displacement_priceOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : «ι») (U : Set Model) (hU : IsOpen U) (inside : tsupport (atlas.cutoff a)⊆U)
    (target : U⊆(atlas.chart a).target) (initial : EventAt a → ℝ) (hist : HistoryPrices) :
    ∃ price≥(0:ℝ), PositionPriceEnergy a U initial hist price := by
  have phase (j) : ContDiffOn ℝ ∞ (materialPhase (atTableEnergy a zeroTime) (base a) j) U :=
    chart_reading_smoothOfEnergy («D» := «D») (seed := seed) (energySpray := energySpray) (q := q) (atlas := atlas) hf a (baseRow (atTableEnergy a zeroTime) (base a) j) U target
  have event (j) : ContDiffOn ℝ ∞ (materialEventPhase (atTableEnergy a zeroTime) (base a) j) U := by
    unfold materialEventPhase
    exact chart_reading_smoothOfEnergy («D» := «D») (seed := seed) (energySpray := energySpray) (q := q) (atlas := atlas) hf a _ U target
  obtain ⟨price,nn,buy⟩ := history_terminal_displacement (d := criticalDim n) (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) (N:=criticalDim n)
    (materialPhase (atTableEnergy a zeroTime) (base a)) (materialEventPhase (atTableEnergy a zeroTime) (base a))
    initial (tsupport (atlas.cutoff a)) U (atlas.compactCutoff a) hU inside phase event hist (atlas.chart a)
  refine ⟨price,nn,?_⟩
  intro o up rt held t L w J move T H main valid covered read
  have h := elected_packet_fixed_phasesOfEnergy («D»:=«D») (seed:=seed) (energySpray:=energySpray) (q:=q)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) a t o up rt held L
  exact buy w J move ((congrArg MainPacket.phase main).trans h.1) ((congrArg MainPacket.eventPhase main).trans h.2) valid covered read

/-- One price for every center of every chart, before the absolute
radius, the relative widths, the graph, and its polar history are
chosen. -/
theorem elected_atlas_displacement_priceOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) (initial : ∀ a,EventAt a → ℝ)
    (hist : «ι» → HistoryPrices) :
    ∃ price≥(0:ℝ),∀ a,PositionPriceEnergy a (U a) (initial a) (hist a) price := by
  classical
  choose P nn buy using fun a => elected_chart_displacement_priceOfEnergy («D»:=«D») (seed:=seed)
    (energySpray:=energySpray) (q:=q) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields)
    (atlas := atlas) hf a (U a) (opened a) (inside a) (target a) (initial a) (hist a)
  refine ⟨∑ a,P a,Finset.sum_nonneg (fun a _ => nn a),?_⟩
  intro a o up rt held t L w J move T H main valid covered read y hy
  have localBound := buy a o up rt held t L w J move main valid covered read y hy
  have cap : P a≤∑ j,P j := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ a)
  have slope := mul_le_mul_of_nonneg_left cap valid.μ_pos.le
  exact ⟨localBound.1.trans (mul_le_mul_of_nonneg_left slope w.scale.property.le),localBound.2.trans slope⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

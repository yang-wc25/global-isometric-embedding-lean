import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! Native position jets of the whole funded terminal update, priced
before choosing the terminal-to-pulse ratio or the horizontal graph. -/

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
private abbrev positionChartInverse (a : «ι») : Model → M := (atlas.chart a).symm
local notation "invAt" a:arg => positionChartInverse atlas a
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

/-- This price applies to the full physical increment, including its
named donor and tangential terms, at every observed point of the
actual window. -/
def ElectedPositionJetsAt (a : «ι») (J : ℕ) (U : Set Model)
    (initial : EventAt a → ℝ) (hist : HistoryPrices) (price : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (t : M → Pulse) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (w : WindowAt a),
    let T := atTable a t
    let H := atDebit a o up rt held
    w.main=packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i) →
    w.Valid J (tsupport (atlas.cutoff a)) U initial → hist.Covers w →
    JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) price

def ElectedPositionJetsAtOfEnergy (a : «ι») (J : ℕ) (U : Set Model)
    (initial : EventAt a → ℝ) (hist : HistoryPrices) (price : ℝ) : Prop :=
  ∀ (o : Fin «D».beforePulse → ℝ) (up rt held : ℝ) (t : M → Pulse) (L : ∀ x : M, WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target) (w : WindowAt a),
    let T := atTableEnergy a t
    let H := atDebit a o up rt held
    w.main=packet T H (fun y => fundedTerminalWeakReader (L ((invAt a) y)))
      (fun i y => fundedTerminalNamedAxis (L ((invAt a) y)) i) →
    w.Valid J (tsupport (atlas.cutoff a)) U initial → hist.Covers w →
    JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) price

local notation "JetPrice" a:arg J:arg U:arg init:arg hist:arg bill:arg =>
  ElectedPositionJetsAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (atlas:=atlas) a J U init hist bill
local notation "JetPriceEnergy" a:arg J:arg U:arg init:arg hist:arg bill:arg =>
  ElectedPositionJetsAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=σ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=q)
    (atlas:=atlas) a J U init hist bill

theorem elected_chart_position_jets (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (J : ℕ)
    (a : «ι») (U : Set Model) (hU : IsOpen U) (inside : tsupport (atlas.cutoff a)⊆U)
    (target : U⊆(atlas.chart a).target) (initial : EventAt a → ℝ) (nn : ∀ j,0 ≤ initial j)
    (hist : HistoryPrices) : ∃ price>(0:ℝ), JetPrice a J U initial hist price := by
  have phase (j) : ContDiffOn ℝ ∞ (materialPhase (atTable a zeroTime) (base a) j) U :=
    chart_reading_smooth («D» := «D») (seed := seed) (spray := spray) (q := q) (atlas := atlas) hf a (baseRow (atTable a zeroTime) (base a) j) U target
  have event (j) : ContDiffOn ℝ ∞ (materialEventPhase (atTable a zeroTime) (base a) j) U := by
    unfold materialEventPhase
    exact chart_reading_smooth («D» := «D») (seed := seed) (spray := spray) (q := q) (atlas := atlas) hf a _ U target
  obtain ⟨price,hp,buy⟩ := exists_terminal_divided_position_price (n := n) (d := criticalDim n) (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J
    (materialPhase (atTable a zeroTime) (base a)) (materialEventPhase (atTable a zeroTime) (base a))
    initial (tsupport (atlas.cutoff a)) U (atlas.compactCutoff a) hU inside phase event nn hist
  refine ⟨price,hp,?_⟩
  intro o up rt held t L w T H main valid covered
  let A := Debit o up rt held
  have phases := terminal_packet_chart_phases_eq_seed anchor reference (invAt a)
    (Table t).cosAccel (Table t).sinAccel A.ordinaryWeight A.pulseAmplitude A.pulseEnergy
    o up rt (fun x => fundedTerminalWeakReader (L x)) (fun i x => fundedTerminalNamedAxis (L x) i)
  exact buy w ((congrArg MainPacket.phase main).trans phases.1)
    ((congrArg MainPacket.eventPhase main).trans phases.2)
    (TerminalPositionInputs.of_valid valid) covered

/-- The single bound depends on the elected material phases and the
already paid history of each chart. It applies for all later choices
of the chart center, rotation time and terminal width. -/
theorem elected_atlas_position_jets (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (J : ℕ)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) (initial : ∀ a,EventAt a → ℝ)
    (nn : ∀ a j,0 ≤ initial a j) (hist : «ι» → HistoryPrices) :
    ∃ price≥(0:ℝ),∀ a,JetPrice a J (U a) (initial a) (hist a) price := by
  classical
  choose bound positive buy using fun a => elected_chart_position_jets («D»:=«D») (seed:=seed) (atlas:=atlas)
    (spray:=spray) (q:=q) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields)
    hf J a (U a) (opened a) (inside a) (target a) (initial a) (nn a) (hist a)
  refine ⟨∑ a,bound a,Finset.sum_nonneg (fun a _ => (positive a).le),?_⟩
  intro a o up rt held t L w T H main valid covered
  have b := buy a o up rt held t L w main valid covered
  have cap : bound a ≤ ∑ j,bound j := Finset.single_le_sum (fun j _ => (positive j).le) (Finset.mem_univ a)
  exact JetBudget.le b cap

theorem elected_chart_position_jetsOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (J : ℕ)
    (a : «ι») (U : Set Model) (hU : IsOpen U) (inside : tsupport (atlas.cutoff a)⊆U)
    (target : U⊆(atlas.chart a).target) (initial : EventAt a → ℝ) (nn : ∀ j,0 ≤ initial j)
    (hist : HistoryPrices) : ∃ price>(0:ℝ), JetPriceEnergy a J U initial hist price := by
  have phase (j) : ContDiffOn ℝ ∞ (materialPhase (atTableEnergy a zeroTime) (base a) j) U :=
    chart_reading_smoothOfEnergy («D» := «D») (seed := seed) (energySpray := energySpray) (q := q) (atlas := atlas) hf a (baseRow (atTableEnergy a zeroTime) (base a) j) U target
  have event (j) : ContDiffOn ℝ ∞ (materialEventPhase (atTableEnergy a zeroTime) (base a) j) U := by
    unfold materialEventPhase
    exact chart_reading_smoothOfEnergy («D» := «D») (seed := seed) (energySpray := energySpray) (q := q) (atlas := atlas) hf a _ U target
  obtain ⟨price,hp,buy⟩ := exists_terminal_divided_position_price (n := n) (d := criticalDim n) (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J
    (materialPhase (atTableEnergy a zeroTime) (base a)) (materialEventPhase (atTableEnergy a zeroTime) (base a))
    initial (tsupport (atlas.cutoff a)) U (atlas.compactCutoff a) hU inside phase event nn hist
  refine ⟨price,hp,?_⟩
  intro o up rt held t L w T H main valid covered
  let A := Debit o up rt held
  have phases := terminal_packet_chart_phases_eq_seed anchorEnergy reference (invAt a)
    (TableEnergy t).cosAccel (TableEnergy t).sinAccel A.ordinaryWeight A.pulseAmplitude A.pulseEnergy
    o up rt (fun x => fundedTerminalWeakReader (L x)) (fun i x => fundedTerminalNamedAxis (L x) i)
  exact buy w ((congrArg MainPacket.phase main).trans phases.1)
    ((congrArg MainPacket.eventPhase main).trans phases.2)
    (TerminalPositionInputs.of_valid valid) covered

/-- The single bound depends on the elected material phases and the
already paid history of each chart. It applies for all later choices
of the chart center, rotation time and terminal width. -/
theorem elected_atlas_position_jetsOfEnergy (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (J : ℕ)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (inside : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target) (initial : ∀ a,EventAt a → ℝ)
    (nn : ∀ a j,0 ≤ initial a j) (hist : «ι» → HistoryPrices) :
    ∃ price≥(0:ℝ),∀ a,JetPriceEnergy a J (U a) (initial a) (hist a) price := by
  classical
  choose bound positive buy using fun a => elected_chart_position_jetsOfEnergy («D»:=«D») (seed:=seed) (atlas:=atlas)
    (energySpray:=energySpray) (q:=q) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields)
    hf J a (U a) (opened a) (inside a) (target a) (initial a) (nn a) (hist a)
  refine ⟨∑ a,bound a,Finset.sum_nonneg (fun a _ => (positive a).le),?_⟩
  intro a o up rt held t L w T H main valid covered
  have b := buy a o up rt held t L w main valid covered
  have cap : bound a ≤ ∑ j,bound j := Finset.single_le_sum (fun j _ => (positive j).le) (Finset.mem_univ a)
  exact JetBudget.le b cap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

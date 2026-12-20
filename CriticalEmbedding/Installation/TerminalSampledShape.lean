import CriticalEmbedding.Installation.TerminalSampledShapeSpectral

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)
private local instance oldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open SliceCoordinates (electedSliceColumn electedFourierTable)
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray (materialRawDecode q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H₁.family (n := n) A) A price η u
local notation "physicalGraph" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialRef" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validCols" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "alphaRatios" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "realSt" => realize (n := n) innerData columns initialRef width alphaRatios pulseWidth αp
variable (doors : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
  let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s place.immersive place.door weak
    (fun i x _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "slope" => historySlope alphaRatios αp
local notation "carry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp validCols doors bCount
local notation "prior" => realSt bCount
local notation "speed" => incomingPulseMark innerData columns initialRef prior validCols carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "table" => Th time
local notation "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((table).residualGram H₁ A x v w) +
  ∑ i∈(H₁).axes,formalTrigMean ((table).masterGram H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (realSt j).F)

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width alphaRatios pulseWidth αp doors x))
variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidCols" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paidCols physicalGraph width alphaRatios pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => _root_.CriticalEmbedding.Endpoint.physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "pull" i:arg => ((atlas.chart i).symm : CriticalEmbedding.E n → M)
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))
local notation "Pheight" => criticalHeightReadout n h₇
local notation "path" => nativeInstalledHistory innerData paidCols physicalGraph width alphaRatios pulseWidth αp Fout

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

open SignedPencils.P04 Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width alphaRatios pulseWidth αp doors a (pull i) (w).point

section ActualFullPolarModel

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

local notation "originalCarry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp validCols doors (bCount+1)
local notation "originalSplit" => realizedTerminalSplit innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width alphaRatios pulseWidth αp doors
local notation "originalPulse" => fun x : M =>
  pulseK innerData columns prior (x,(pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x)

section FundedGroupedPoint

open CriticalEmbedding.SignedPencils.P03

variable (Tg : NativeCompactMarkAtlas «D».atlas n (materialPulseLower 4) (materialPulseUpper 4))
  {ag : BufferedScalarAtlas Tg.ids n M} (ug : PrefixChartCollars ag «D».beforePulse)
  (rg : FundedPolarChartCover ag ug (referencePolarPatch f))
  (sg : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rg names)

local notation "groupedWF" a:arg center:arg start:arg =>
  native_funded_window_frame («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) a center start

local notation "roomLiftBase" i:arg w:arg =>
  (fun t : Model => let foot := (ag.chart i).symm ((w).point t)
    ((w).point t,(fun h : Fin (n/20) => masterSlowMap (fundedTorusAxis n) raw foot h / (terminalWidth:ℝ)),(speed foot).val))

local notation "roomNamedAction" oo:arg ff:arg a:arg i:arg w:arg gidx:arg =>
  (fun t : Model => let foot := (ag.chart i).symm ((w).point t)
    (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change names (oo gidx)
      (Nrm foot) (sg.basis a foot) (ff gidx foot)).toContinuousLinearEquiv.toContinuousLinearMap)

section FrozenFundedCells
open scoped Matrix.Norms.Elementwise
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "coreCols" Bg:arg =>
  (fun (l : OldLine n) (s₀ : M × ℝ) => energyColumnOperator (Bg s₀ l))
local notation "CoreMark" => HeldChartMark Model (n/20)

variable {GReg GLab GDon GCopy GS GF : Type*} [Fintype GLab] [Fintype GDon] [Fintype GCopy]
  [NormedAddCommGroup GS] [InnerProductSpace ℝ GS] [FiniteDimensional ℝ GS]
  [NormedAddCommGroup GF] [InnerProductSpace ℝ GF] [FiniteDimensional ℝ GF]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}
local notation "GBChart" => Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ
local notation "GBaccepted" T:arg i:arg pr:arg G₀:arg a:arg =>
  nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i pr G₀ a
local notation "GBunits" B₁:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B₁
local notation "earlyRead" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) jg mk nm fr hx



include b rawSmooth hh in
/-- Elect the grouped cells and realize their funded history with the physical cutoff
estimate on its installed terminal map. -/
theorem native_grouped_cell_book_and_funded_history_with_entrance
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (debits : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) (saveNormal : Bool := false) :
    let gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre := by
      letI : CompleteSpace Fibre := FiniteDimensional.complete ℝ Fibre
      exact (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
    let coords : Module.Basis (Fin n) ℝ Model := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let μ : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d) :=
      fun _ _ _ d => volume
    let L : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d) :=
      fun _ _ _ d => Metric.closedBall (0 : NativeMarkSource 96 d) 1
    (∀ v:Fibre,v≠0 → 0<gm v v) ∧
      Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model ∧
      qFrame<Module.finrank ℝ Fibre ∧
      (∀ i s z d,0<(μ i s z d) (L i s z d)) ∧
    ∃ Lbook aBook rBase : ℝ, 0<Lbook ∧
    ∃ (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
      (lowBook : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase),
    (∀ i j:Tg.ids, i.val.1=j.val.1 → (Tg.center i:M)=(Tg.center j:M)) ∧
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball 0 r ∧
          let groupRead := fun (i : Tg.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (Tg.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈Tg.K i → GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈Tg.K i ∧ Tg.decode i a=mk ∧
            GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          ∃ nom : Tg.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : Tg.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (Tg.center i:M)).symm) key.1
            (fderiv ℝ (nom i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          ∃ (regOpen : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
            (ontoNom : ∀ i a,a∈Tg.K i → Surjective (nom i a)),
          (∀ i a (ha : a∈Tg.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nom i a = earlyRead B₁ sp p (Tg.decode i a) (ord i)
              (frame i (Tg.decode i a).1) ((extChartAt IM (Tg.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (Tg.smoothDomain i)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ refImm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ refImm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ refImm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (refImm:=refImm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              refImm q₀ p sign order r₁ κ cap ∧
            ∀ (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nom i key σ=0 →
              let mk := Tg.decode i key
              let t := (originalChartTensorEquiv jg (Tg.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign) ∧
          ∃ (I : ∀ i,Finset (↥(Tg.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆Tg.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (Tg.center i:M)).symm) ∧
            (∀ i k,k∈Tg.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : Tg.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let tensorAt := (originalChartTensorEquiv jg (Tg.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (Tg.decode p.1 z.1.val).1 tensorAt tensorAt
            ∃ bought : NativeSignedUnitCellBook jg gm coords K (fun p => nom p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d),
            let radii := (Classical.choice bought)
            let ρCell := radii.ρ
            let deltaTicket := radii
            let δCell := deltaTicket.δ
            let hρ := radii.hρ
            let hδ := deltaTicket.hδ
            let regNom := fun i => (regOpen i).mono (Tg.K_subset_smoothDomain i)
            let j := max 1 requestedJ
            let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
            let Kname := nomTicket.choose
            let ζ := min ρCell δCell
            let ηRow := ζ/16
            let limitE := ζ/(8*(Kname+1))
            let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
            let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
              (M:=M) (ι:=Tg.ids) (q:=qFrame) jg Tg.K Tg.compactK nom
              (fun i => (regNom i).continuousOn) ontoNom
            let αCore := purchased.choose
            let kp := purchased.choose_spec.2
            let κ := kp.choose
            let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne lowBook (by norm_num) hηRow
            let r := atLow.choose
            let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) jg‖))
            ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
            ∀ guard : ℝ,∀ hg : 0<guard,guard≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
            ∃ blocks : PhysicalTransferBlocks ag,
              (ObservedQuarticBlockPrices blocks comparison velocity ∧ ∀ r,
                CorrectionSourceObservation ag (blocks.block r)
                  (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
            ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g ag mc ∧
            ∀ request : ℕ→ℝ,∀ req : ∀ k,0<request k,
            let analytic := weightInitialAllowance request mc
            let hα := weightInitialAllowance_pos req mcPos
            let gradeHigh := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            ∃ UG : PrefixChartCollars ag bCount,
            ∃ RG : FundedPolarChartCover ag UG (referencePolarPatch f),
            ∃ charge : ℝ,∃ posCharge : 0<charge,
            let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
            let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Tread B₁ sp p zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
              (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B₁) (spray:=sp) (q:=p)
              (atlas:=ag) (U:=UG) (rooms:=RG) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
            let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
              (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
              j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
            ∃ minimum : ℝ,1≤minimum ∧ ∀ held : ℝ,minimum≤held →
            let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
              padM compactPad inChartPad seenPad (innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight).pulsePhase
              ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1 (fun k x => (fields.2.1 k x).2)
            let qRad := radialTicket.choose
            let rRad := radialTicket.choose_spec.2.choose
            let limitTau := limitE/(qRad+1)
            ∃ ax : ℝ,0<ax ∧ ∃ initialPrice : ℝ,2 ≤ initialPrice ∧ ∃ B₀ low : ℝ,∃ hl : 0<low,
            ∃ stages : ℝ,0<stages ∧ ∃ col : ℝ,0<col ∧ ∃ fund : ℝ,0<fund ∧
            ∃ hist : Tg.ids→HistoryPrices,∃ fees : Tg.ids→FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
            ∃ τ : ℝ,τ∈Ioc (0:ℝ) 1 ∧ τ≤limitTau ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
            ∃ maxA : ℝ,0<maxA ∧ ∃ price : ℝ,0<price ∧
            NativeFundedRoomJetPurchase (I:=↥RG.centers) saveNormal fun fullPrice =>
            ∀ A : ℝ,A∈Ioo 0 maxA → ∃ η : ℝ,η∈Ioc 0 (1/4) ∧ ∃ u : M→Amb,
            let rat := fun k : Fin bCount => prefixRatio t k.castSucc
            let rp₀ := prefixRatio t (Fin.last bCount)
            let rt₀ := totalRatio τ t
            let H := Hdebit ε rat rp₀ rt₀ held
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n:=n) A) A price η u,
            ∃ sg₀ : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
              pl.smooth hh pl.immersive pl.door RG names,
            let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG)
              (sg:=sg₀) (names:=names) chartDesc ord frame frameOn refSmooth refImm
            ∀ ceiling : ℝ,0<ceiling → ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤ceiling ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤rRad ∧
            ∃ (widths : Fin bCount→Installation.FiniteInstallationFamily.Scale) (pulse e : Installation.FiniteInstallationFamily.Scale),
            (pulse:ℝ)≤base ∧ (e:ℝ)≤capU.choose ∧ (e:ℝ)≤limitE ∧
            let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
            let cols₀ := actualGraphColumns data₀ f u physicalHeight s pl.immersive pl.door weak member₄
            let bank₀ := criticalHistoryColumns «D» h₇ cols₀
            let initial₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
            let entryD := installedQuarticAmplitude ag blocks analytic guard hg
            let run₀ := realize (n:=n) data₀ cols₀ (referenceGraph u physicalHeight s) widths
              (fun k => A*rat k) pulse (A*rp₀)
            NativePrefixPayment UG data₀ bank₀ initial₀ (blocks.block 0).grade t τ (entryD/4) A base widths pulse e ∧
            ∃ dsGap : ∀ k≤bCount,ProjectionDoor (n:=n) (run₀ k).F (run₀ (k+1)).F,
            ∃ oldCap : ℝ,oldCap≤τ^2*(entryD/4)/((bCount:ℝ)+2) ∧
            ∃ starts : Tg.ids→Model→Window (Register n) (_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels H)
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entryD)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
            native_funded_room_history_spent
              (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (jg:=jg)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
              (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
              (subK:=sub) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
              (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
              (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad)
              (high:=fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) bought fullPrice) ∧
            NativeInstalledEndpointData (atlas:=ag) (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg
              gradeHigh L₀ α₀ := by
  classical
  intro gm coords μ L
  have gmPos (v : Fibre) (hv : v≠0) : 0<gm v v := by
    change 0 < inner ℝ v v
    exact real_inner_self_pos.mpr hv
  have fiberCount : Module.finrank ℝ Fibre=qFrame+n :=
    (jg.trans (NativeStress.coordinateEquiv coords).toLinearEquiv).finrank_eq.trans
      (native_euclidean_packet_stress_dim («D»:=«D») names).2
  have dim : Module.finrank ℝ Fibre=
      Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model := by
    simpa only [finrank_euclideanSpace_fin] using fiberCount
  have strictDim : qFrame<Module.finrank ℝ Fibre := by
    rw [fiberCount]
    omega
  have haar : ∀ i s z d,(μ i s z d).IsAddHaarMeasure := fun _ _ _ _ => inferInstance
  have hL : ∀ i s z d,IsCompact (L i s z d) := fun _ _ _ _ => isCompact_closedBall _ _
  have mass : ∀ i s z d,0<(μ i s z d) (L i s z d) := by
    intro i sg z d
    change 0 < (volume : Measure (NativeMarkSource 96 d))
      (Metric.closedBall (0 : NativeMarkSource 96 d) 1)
    exact Metric.measure_closedBall_pos (volume : Measure (NativeMarkSource 96 d))
      (0 : NativeMarkSource 96 d) zero_lt_one
  refine ⟨gmPos,dim,strictDim,mass,?_⟩
  obtain ⟨Lbook,aBook,rBase,hLbook,haBook,hrBase,hrOne,lowBook⟩ :=
    CriticalEmbedding.Convergence.exists_prepaid_physicalComparison_low_jets g ag (1/2)
  have sharedCenter (i j : Tg.ids) (h : i.val.1=j.val.1) : (Tg.center i:M)=(Tg.center j:M) :=
    congrArg (fun c:«D».atlas.centers => (c:M)) (((anchors i).2.1).trans
      ((congrArg centG h).trans ((anchors j).2.1).symm))
  refine ⟨Lbook,aBook,rBase,hLbook,haBook,hrBase,hrOne,lowBook,sharedCenter,?_⟩
  have inAnchor (i : Tg.ids) (k : Rnormal) :
      ContMDiffOn IM 𝓘(ℝ,Amb) ∞
        (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
        (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)) := by
    rw [(anchors i).2.2]
    exact frameOn i k
  obtain ⟨ep₀,V₀,B₁,openV,slab,regB,normB,isIso₀,sp,Bg,O,openO,band,sameB,regBg,
      unitBg,normalBg,hΩ,equiv₀,dec,r₀,posR,pick⟩ :=
    native_grouped_nominal_with_frozen_success (GReg:=GReg) (GLab:=GLab) (GDon:=GDon)
      (GCopy:=GCopy) (GS:=GS) (GF:=GF) (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁)
      (d₁:=d₁) (p₁:=p₁) (jg:=jg) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      Tg H₀ primal terms ord frame inAnchor refSmooth refImm hsf hds solved program
  refine ⟨ep₀,V₀,B₁,openV,slab,regB,normB,isIso₀,sp,Bg,O,openO,band,sameB,regBg,
    unitBg,normalBg,hΩ,equiv₀,dec,r₀,posR,?_⟩
  intro extra ae Wp openWp origin
  obtain ⟨q₀,hq₀,p,hp,eligible,pSmall,accepted,covered,nom,regOpen,ontoNom,readOpen,
      fastCont,rotated,fourRot,energy₀,reads₀,pairReg,shelter,signed,orderAt⟩ :=
    pick extra ae Wp openWp origin
  refine ⟨q₀,hq₀,p,hp,eligible,pSmall,accepted,covered,nom,?_⟩
  intro fast
  refine ⟨regOpen,ontoNom,readOpen,fastCont,rotated,fourRot,energy₀,reads₀,
    pairReg,shelter,signed,?_⟩
  intro order
  obtain ⟨r₁,κ₁,cap₁,hr₁,hκ₁,hcap₁,bySign,menu⟩ := orderAt order
  refine ⟨r₁,κ₁,cap₁,hr₁,hκ₁,hcap₁,bySign,?_⟩
  obtain ⟨ids,patch,baseAt,subsetAt,geometry,cover,bought⟩ :=
    menu gm gmPos coords dim μ haar L hL
  refine ⟨ids,patch,baseAt,subsetAt,geometry,cover,?_⟩
  intro P K signAt energyAt
  refine ⟨bought,?_⟩
  intro radii ρCell deltaTicket δCell hρ hδ regNom
  have readK (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i) :=
    readOpen i key (Tg.K_subset_smoothDomain i hk) (Tg.K_pulse i key hk)
  have hStrictE : Module.finrank ℝ (CriticalEmbedding.E qFrame)<Module.finrank ℝ Fibre := by
    simpa only [finrank_euclideanSpace_fin] using strictDim
  simp only [native_funded_room_history_spent_iff (Tg:=Tg) (jg:=jg) (nom:=nom)
    (I:=ids) (W:=patch) (subK:=subsetAt) (bought:=bought) (shared:=sharedCenter)
    (covered:=cover) (gmPos:=gmPos) (one:=le_max_left 1 requestedJ) (strict:=hStrictE)]
  exact native_funded_rooms_from_tight_history (Tg:=Tg) (ag:=ag) (material:=jg)
    (b:=b) (seed:=seed) (names:=names) (B:=B₁) (spray:=sp) (q:=p)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    chartDesc sectors ord frame frameOn refSmooth refImm nom regNom ontoNom readK regOpen readOpen
    padM compactPad inChartPad seenPad Lbook aBook rBase haBook hrBase hrOne lowBook
    ρCell δCell hρ hδ requestedJ gain gainTol hGain unitCut regular ranged hsf hds hd outer layer
    firsts hn hz solved debits saveNormal

#print axioms native_grouped_cell_book_and_funded_history_with_entrance

include b rawSmooth hh in
/-- Purchase the first correction order before the transfer blocks and their installation
are selected. The resulting endpoint data use the grade of `first_quartic_at_preordered`. -/
abbrev native_grouped_cell_book_and_funded_history_for_quartic
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (debits : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) (saveNormal : Bool := false) :=
  native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm)
    (Tg:=Tg) (ag:=ag) (jg:=jg) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=primal) (terms:=terms) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=chartDesc) (sectors:=sectors) (ord:=ord) (frame:=frame) (frameOn:=frameOn)
    (padM:=padM) (compactPad:=compactPad) (inChartPad:=inChartPad) (seenPad:=seenPad)
    (requestedJ:=max requestedJ (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1))
    (gain:=gain) (gainTol:=gainTol) (hGain:=hGain) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd)
    (outer:=outer) (layer:=layer) (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved)
    (debits:=debits) (program:=program) (saveNormal:=saveNormal)

#print axioms native_grouped_cell_book_and_funded_history_for_quartic


/-- Transport a pointwise projection through the original order of purchases. -/
theorem native_project_funded_forall {α : Sort*} {P Q : α→Prop}
    (project : ∀ a, P a→Q a) : (∀ a, P a)→∀ a, Q a := fun old a => project a (old a)

include b rawSmooth hh in
/-- Retain the original grouped history and stage data of the same elected installation. -/
theorem native_grouped_cell_book_and_funded_history
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f Tg)
    (primal : Tg.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈Tg.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε Tg i a ha (primal i))
    (baseRows : Finset M) (centG : M → «D».atlas.centers)
    (anchors : ∀ i:Tg.ids, i.val.1∈baseRows ∧ Tg.center i=centG i.val.1 ∧ H₀.anchor i=i.val.1)
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameOn : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (requestedJ : ℕ)
    (gain gainTol : ℝ) (hGain : 0<gainTol) (unitCut : ∀ i y,|ag.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (debits : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code
      g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm) :
    let gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre := by
      letI : CompleteSpace Fibre := FiniteDimensional.complete ℝ Fibre
      exact (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
    let coords : Module.Basis (Fin n) ℝ Model := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let μ : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d) :=
      fun _ _ _ d => volume
    let L : Tg.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d) :=
      fun _ _ _ d => Metric.closedBall (0 : NativeMarkSource 96 d) 1
    (∀ v:Fibre,v≠0 → 0<gm v v) ∧
      Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model ∧
      qFrame<Module.finrank ℝ Fibre ∧
      (∀ i s z d,0<(μ i s z d) (L i s z d)) ∧
    ∃ Lbook aBook rBase : ℝ, 0<Lbook ∧
    ∃ (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
      (lowBook : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase),
    (∀ i j:Tg.ids, i.val.1=j.val.1 → (Tg.center i:M)=(Tg.center j:M)) ∧
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball 0 r ∧
          let groupRead := fun (i : Tg.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (Tg.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈Tg.K i → GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈Tg.K i ∧ Tg.decode i a=mk ∧
            GBaccepted Tg i (primal i) (groupRead i a) a) ∧
          ∃ nom : Tg.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : Tg.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (Tg.center i:M)).symm) key.1
            (fderiv ℝ (nom i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          ∃ (regOpen : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
            (ontoNom : ∀ i a,a∈Tg.K i → Surjective (nom i a)),
          (∀ i a (ha : a∈Tg.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nom i a = earlyRead B₁ sp p (Tg.decode i a) (ord i)
              (frame i (Tg.decode i a).1) ((extChartAt IM (Tg.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (Tg.smoothDomain i)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ refImm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ refImm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ refImm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (refImm:=refImm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              refImm q₀ p sign order r₁ κ cap ∧
            ∀ (i : Tg.ids) (key : CoreMark) (hk : key∈Tg.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nom i key σ=0 →
              let mk := Tg.decode i key
              let t := (originalChartTensorEquiv jg (Tg.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign) ∧
          ∃ (I : ∀ i,Finset (↥(Tg.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆Tg.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (Tg.center i:M)).symm) ∧
            (∀ i k,k∈Tg.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : Tg.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let tensorAt := (originalChartTensorEquiv jg (Tg.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (Tg.decode p.1 z.1.val).1 tensorAt tensorAt
            ∃ bought : NativeSignedUnitCellBook jg gm coords K (fun p => nom p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d),
            let radii := (Classical.choice bought)
            let ρCell := radii.ρ
            let deltaTicket := radii
            let δCell := deltaTicket.δ
            let hρ := radii.hρ
            let hδ := deltaTicket.hδ
            let regNom := fun i => (regOpen i).mono (Tg.K_subset_smoothDomain i)
            let j := max 1 requestedJ
            let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
            let Kname := nomTicket.choose
            let ζ := min ρCell δCell
            let ηRow := ζ/16
            let limitE := ζ/(8*(Kname+1))
            let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
            let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
              (M:=M) (ι:=Tg.ids) (q:=qFrame) jg Tg.K Tg.compactK nom
              (fun i => (regNom i).continuousOn) ontoNom
            let αCore := purchased.choose
            let kp := purchased.choose_spec.2
            let κ := kp.choose
            let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne lowBook (by norm_num) hηRow
            let r := atLow.choose
            let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) jg‖))
            ∃ L₀ α₀ radius : ℝ,0<L₀ ∧ 0<α₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
            ∀ guard : ℝ,∀ hg : 0<guard,guard≤radius → ∀ comparison velocity : ℕ→ℝ≥0,
            ∃ blocks : PhysicalTransferBlocks ag,QuarticBlockPrices blocks comparison velocity ∧
            ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g ag mc ∧
            ∀ request : ℕ→ℝ,∀ req : ∀ k,0<request k,
            let analytic := weightInitialAllowance request mc
            let hα := weightInitialAllowance_pos req mcPos
            let gradeHigh := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            ∃ UG : PrefixChartCollars ag bCount,
            ∃ RG : FundedPolarChartCover ag UG (referencePolarPatch f),
            ∃ charge : ℝ,∃ posCharge : 0<charge,
            let zeroTime := fun _ : M => (⟨0,by simp⟩ : Time)
            let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Tread B₁ sp p zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
            let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
              (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B₁) (spray:=sp) (q:=p)
              (atlas:=ag) (U:=UG) (rooms:=RG) (rawSmooth:=rawSmooth) (charge:=charge) l.val hn hz posCharge
            let shapePay := CriticalEmbedding.Installation.TerminalSampledShape.funded_dependent_room_shape_readings
              (Donor:=Fin bCount) (Copy:=Fin 2) roomTable roomDebit (fun l=>(roomMaterialAt l).choose)
              j qFrame tol gain gainTol (lt_min (half_pos kp.choose_spec.1) (div_pos hηRow (by positivity))) hGain
            ∃ minimum : ℝ,1≤minimum ∧ ∀ held : ℝ,minimum≤held →
            let radialTicket := native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) (max 1 j)
              padM compactPad inChartPad seenPad (innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight).pulsePhase
              ((contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)) weight fields.1 (fun k x => (fields.2.1 k x).2)
            let qRad := radialTicket.choose
            let rRad := radialTicket.choose_spec.2.choose
            let limitTau := limitE/(qRad+1)
            ∃ ax : ℝ,0<ax ∧ ∃ initialPrice : ℝ,2 ≤ initialPrice ∧ ∃ B₀ low : ℝ,∃ hl : 0<low,
            ∃ stages : ℝ,0<stages ∧ ∃ col : ℝ,0<col ∧ ∃ fund : ℝ,0<fund ∧
            ∃ hist : Tg.ids→HistoryPrices,∃ fees : Tg.ids→FundedShapeCaps,∃ bill : ℝ,0≤bill ∧
            ∃ τ : ℝ,τ∈Ioc (0:ℝ) 1 ∧ τ≤limitTau ∧ ∃ t : Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
            ∃ maxA : ℝ,0<maxA ∧ ∃ price : ℝ,0<price ∧
            ∀ A : ℝ,A∈Ioo 0 maxA → ∃ η : ℝ,η∈Ioc 0 (1/4) ∧ ∃ u : M→Amb,
            let rat := fun k : Fin bCount => prefixRatio t k.castSucc
            let rp₀ := prefixRatio t (Fin.last bCount)
            let rt₀ := totalRatio τ t
            let H := Hdebit ε rat rp₀ rt₀ held
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family (n:=n) A) A price η u,
            ∃ sg₀ : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
              pl.smooth hh pl.immersive pl.door RG names,
            let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG)
              (sg:=sg₀) (names:=names) chartDesc ord frame frameOn refSmooth refImm
            ∀ ceiling : ℝ,0<ceiling → ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤ceiling ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤rRad ∧
            ∃ (widths : Fin bCount→Installation.FiniteInstallationFamily.Scale) (pulse e : Installation.FiniteInstallationFamily.Scale),
            (pulse:ℝ)≤base ∧ (e:ℝ)≤capU.choose ∧ (e:ℝ)≤limitE ∧
            let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
            let cols₀ := actualGraphColumns data₀ f u physicalHeight s pl.immersive pl.door weak member₄
            let bank₀ := criticalHistoryColumns «D» h₇ cols₀
            let initial₀ := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
            let entryD := installedQuarticAmplitude ag blocks analytic guard hg
            let run₀ := realize (n:=n) data₀ cols₀ (referenceGraph u physicalHeight s) widths
              (fun k => A*rat k) pulse (A*rp₀)
            NativePrefixPayment UG data₀ bank₀ initial₀ (blocks.block 0).grade t τ (entryD/4) A base widths pulse e ∧
            ∃ dsGap : ∀ k≤bCount,ProjectionDoor (n:=n) (run₀ k).F (run₀ (k+1)).F,
            ∃ oldCap : ℝ,oldCap≤τ^2*(entryD/4)/((bCount:ℝ)+2) ∧
            ∃ starts : Tg.ids→Model→Window (Register n) (_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels H)
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entryD)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p)
              (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
              (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
            native_funded_room_history_spent
              (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (jg:=jg)
              (hh:=hh) (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
              (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
              (subK:=sub) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
              (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
              (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad)
              (high:=fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) bought := by
  have installed := native_grouped_cell_book_and_funded_history_with_entrance
    (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm)
    (Tg:=Tg) (ag:=ag) (jg:=jg) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=primal) (terms:=terms) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=chartDesc) (sectors:=sectors) (ord:=ord) (frame:=frame) (frameOn:=frameOn)
    (padM:=padM) (compactPad:=compactPad) (inChartPad:=inChartPad) (seenPad:=seenPad)
    (requestedJ:=requestedJ) (gain:=gain) (gainTol:=gainTol) (hGain:=hGain) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd)
    (outer:=outer) (layer:=layer) (firsts:=firsts) (hn:=hn) (hz:=hz) (solved:=solved)
    (debits:=debits) (program:=program)
  revert installed
  repeat' first
    | exact id
    | exact And.left
    | exact fun ticket => ticket.1.prices
    | apply And.imp
    | apply Exists.imp; intro a
    | apply native_project_funded_forall; intro a

#print axioms native_grouped_cell_book_and_funded_history
end FrozenFundedCells


end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

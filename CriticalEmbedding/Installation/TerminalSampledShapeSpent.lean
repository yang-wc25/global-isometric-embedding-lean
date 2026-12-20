import CriticalEmbedding.Installation.TerminalAngularEnergy
import CriticalEmbedding.Installation.TerminalFundedMeanRooms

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

section SpentRoomHistory
variable {I : ∀ i:Tg.ids,Finset (↥(Tg.K i))} {W : ∀ i,↥(I i)→Set (HeldChartMark (CriticalEmbedding.E n) (n/20))}
  (subK : ∀ i l,W i l⊆Tg.K i)
  (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (μ : Tg.ids→ℝ→HeldChartMark (CriticalEmbedding.E n) (n/20)×Fibre→∀ d,Measure (NativeMarkSource 96 d))
  (L : Tg.ids→ℝ→HeldChartMark (CriticalEmbedding.E n) (n/20)×Fibre→∀ d,Set (NativeMarkSource 96 d))
  (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (frame : Tg.ids → ∀ x:M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (nom : Tg.ids→HeldChartMark (CriticalEmbedding.E n) (n/20)→Fibre→L[ℝ]CriticalEmbedding.E qFrame)
  (starts : Tg.ids→CriticalEmbedding.E n→Window (Register n) (_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels (electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength)) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)) (j:ℕ) (ηRow r tol Kname qRad:ℝ) (high:ℕ→ℕ→ℝ)
local notation "HistIndex" => Σ i:Tg.ids, ↥(I i)×Bool
local notation "HistK" => (fun a:HistIndex => W a.1 a.2.1)
local notation "HistSign" => (fun a:HistIndex => if a.2.2 then (-1:ℝ) else 1)
local notation "HistFast" => (fun (i:Tg.ids) (k:CoreMark) =>
  let β:=fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM (Tg.center i:M)).symm) k.1
  (fderiv ℝ (nom i) k).comp ((0:Model→L[ℝ]Model).prod (β.prod 0)))
local notation "HistEnergy" => (fun (a:HistIndex) (z₀:(↥(HistK a))×Fibre) =>
  let hk:=subK a.1 a.2.1 z₀.1.property
  let Q:=(originalChartTensorEquiv jg (Tg.K_point a.1 z₀.1.val hk).1).symm z₀.2
  stressMetricForm g (Tg.decode a.1 z₀.1.val).1 Q Q)
local notation "HistMu" => (fun (a:HistIndex) z d => μ a.1 (HistSign a) z d)
local notation "HistSupport" => (fun (a:HistIndex) z d => L a.1 (HistSign a) z d)
local notation "RoomBook" => NativeSignedUnitCellBook jg gm coords HistK (fun a:HistIndex => nom a.1)
  (fun a:HistIndex => HistFast a.1) HistEnergy HistSign HistMu HistSupport
local notation "RoomResultAt" price:arg => native_funded_room_history_result
  (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (material:=jg)
  (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
  (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
  (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
  ord frame nom starts j ηRow r tol Kname qRad high price
variable {roomJetPrice : Option (↥rg.centers → ℝ)}
local notation "RoomResult" => RoomResultAt roomJetPrice

/-- Price the canonical root of the saved partition before choosing the native origins and scales. -/
theorem native_funded_history_root_observer_price (history : RoomResult) (J : ℕ) :
    ∃ P : ℝ, 0≤P ∧ ∀ (c : Tg.ids→Model) (s₀ : Installation.FiniteInstallationFamily.Scale), (s₀:ℝ)≤1 →
      ∀ (bw : Installation.FiniteInstallationFamily.Scale), (bw:ℝ)≤1 → ∀ (l : ↥rg.centers) (o : Tg.ids),
      WeightedJetBound J bw (ag.observationSet c s₀ o)
        ((fun x : M => Real.sqrt (history.choose l x)) ∘
          ((ag.nativeCharts c s₀ o).symm : Model→M)) P := by
  classical
  let body := fun p : ↥rg.centers × Tg.ids => tsupport (ag.cutoff p.2)
  let φ := fun (p : ↥rg.centers × Tg.ids) (z : Model) =>
    Real.sqrt (history.choose p.1 ((ag.chart p.2).symm z))
  have comp (p : ↥rg.centers × Tg.ids) : IsCompact (body p) := ag.compactCutoff p.2
  have reg (p : ↥rg.centers × Tg.ids) (z : Model) (hz : z∈body p) :
      ContDiffAt ℝ ∞ (φ p) z :=
    (((history.choose_spec.1.2 p.1).contMDiffAt).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (ag.smoothChart p.2) (ag.supportCutoff p.2 hz))).contDiffAt
  obtain ⟨P,hP,pay⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
    body comp φ reg 0 J
  refine ⟨P,hP,?_⟩
  intro c s₀ hs bw hw l o
  refine ⟨hP,?_⟩
  intro k hk y hy
  have phys : c o+(s₀:ℝ) • y∈body (l,o) := by
    change y∈tsupport (nativeOuterCutoff (ag.cutoff o) (c o) s₀) at hy
    rw [nativeOuterCutoff_tsupport] at hy
    exact hy
  have bound : ‖iteratedFDeriv ℝ k (φ (l,o)) (c o+(s₀:ℝ) • y)‖≤P := by
    simpa only [Nat.add_zero,Nat.zero_add] using pay (l,o) k hk _ phys
  have dil := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (φ (l,o)) (c o) (inv_ne_zero s₀.property.ne') k y
  simp only [inv_inv] at dil
  change (bw:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => φ (l,o) (c o+(s₀:ℝ) • z)) y‖≤P
  rw [dil,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s₀.property.le _)]
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg s₀.property.le _) (norm_nonneg _))
    (pow_le_one₀ bw.property.le hw)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s₀.property.le hs)).trans bound)

#print axioms native_funded_history_root_observer_price

/-- Physical amplitudes from the saved funded partition and a specified
local partition on each of its original compact chart supports. -/
theorem native_funded_history_room_amplitudes
    (history : RoomResult) (centers : Tg.ids → Model) :
    let part := history.choose
    let owner := fun l : ↥rg.centers => ag.nativeCharts centers terminalWidth (rg.chart l.val)
    let K := fun l : ↥rg.centers => owner l '' tsupport (part l)
    ∀ {tags : ↥rg.centers → Type*} [∀ l, Fintype (tags l)]
      (θ : ∀ l, SmoothPartitionOfUnity (tags l) 𝓘(ℝ,Model) Model (K l)),
    let den := fun (l : ↥rg.centers) (z : Model) =>
      (1-∑ a : tags l, θ l a z)^2 + ∑ a : tags l,(θ l a z)^2
    let mask := fun (l : ↥rg.centers) (a : tags l) (z : Model) => θ l a z / Real.sqrt (den l z)
    let amp := fun (l : ↥rg.centers) (a : tags l) (p : M) => Real.sqrt (part l p)*mask l a (owner l p)
    (∀ l a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (amp l a) ∧
      tsupport (amp l a) ⊆ tsupport (part l) ∩ (owner l) ⁻¹' tsupport (θ l a)) ∧
    (∀ l a z, (amp l a ((owner l).symm z))^2 =
      part l ((owner l).symm z)*(mask l a (owner l ((owner l).symm z)))^2) ∧
    (∀ l a p, (amp l a p)^2 = part l p *
      (mask l a (owner l ((owner l).symm (owner l p))))^2) ∧
    (∀ l p, ∑ a : tags l,(amp l a p)^2 = part l p) ∧
    ∀ p : M, ∑ l, ∑ a : tags l,(amp l a p)^2 = 1 := by
  classical
  intro part owner K tags instTags θ den mask amp
  have denPos (l : ↥rg.centers) (z : Model) : 0 < den l z := by
    by_cases ex : ∃ a : tags l, θ l a z ≠ 0
    · obtain ⟨a,ha⟩ := ex
      have pos := sq_pos_of_pos (lt_of_le_of_ne ((θ l).nonneg a z) ha.symm)
      have term := Finset.single_le_sum (s:=Finset.univ) (f:=fun b : tags l => (θ l b z)^2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pos.trans_le term)
    · push_neg at ex
      simp only [den,ex,Finset.sum_const_zero,sub_zero,one_pow,
        zero_pow (by decide : 2≠0),add_zero,zero_lt_one]
  have maskReg (l : ↥rg.centers) (a : tags l) : ContDiff ℝ ∞ (mask l a) := by
    have smooth (b : tags l) : ContDiff ℝ ∞ (fun z : Model => θ l b z) :=
      (θ l b).contMDiff.contDiff
    have dr : ContDiff ℝ ∞ (den l) :=
      ((contDiff_const.sub (ContDiff.sum (s:=Finset.univ) (fun b _ => smooth b))).pow 2).add
        (ContDiff.sum (s:=Finset.univ) (fun b _ => (smooth b).pow 2))
    exact (smooth a).div (dr.sqrt (fun z => (denPos l z).ne'))
      (fun z => (Real.sqrt_pos.mpr (denPos l z)).ne')
  have maskSum (l : ↥rg.centers) (z : Model) (hz : z ∈ K l) :
      ∑ a : tags l,(mask l a z)^2 = 1 := by
    have one : (∑ a : tags l,θ l a z) = 1 := by
      simpa only [finsum_fintype] using (θ l).sum_eq_one hz
    have de : den l z = ∑ a : tags l,(θ l a z)^2 := by
      simp only [den,one,sub_self,zero_pow (by decide : 2≠0),zero_add]
    calc
      (∑ a : tags l,(mask l a z)^2) = (∑ a : tags l,(θ l a z)^2)/den l z := by
        simp only [mask,div_pow,Real.sq_sqrt (denPos l z).le,←Finset.sum_div]
      _ = den l z/den l z := congrArg (fun s:ℝ=>s/den l z) de.symm
      _ = 1 := div_self (denPos l z).ne'
  have sqAt (l : ↥rg.centers) (a : tags l) (p : M) :
      (amp l a p)^2 = part l p*(mask l a (owner l p))^2 := by
    change (Real.sqrt (part l p)*mask l a (owner l p))^2 = _
    rw [mul_pow,Real.sq_sqrt (part.nonneg l p)]
  have regular (l : ↥rg.centers) (a : tags l) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (amp l a) := by
    intro p
    by_cases hp : p ∈ tsupport (part l)
    · have hchart := nativeChart_mem_maximalAtlas (ag.smoothChart (rg.chart l.val))
          (centers (rg.chart l.val)) terminalWidth
      have he := contMDiffAt_of_mem_maximalAtlas hchart
        (show p ∈ (owner l).source from (history.choose_spec.1.1 l hp).1)
      exact ((history.choose_spec.1.2 l) p).mul
        ((maskReg l a).contDiffAt.contMDiffAt.comp p he)
    · have off := notMem_tsupport_iff_eventuallyEq.mp hp
      have zreg : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) p := contMDiffAt_const
      apply zreg.congr_of_eventuallyEq
      filter_upwards [off] with p' hp'
      change part l p' = 0 at hp'
      change Real.sqrt (part l p') * mask l a (owner l p') = 0
      rw [hp',Real.sqrt_zero,zero_mul]
  have supp (l : ↥rg.centers) (a : tags l) : tsupport (amp l a) ⊆ tsupport (part l) := by
    apply closure_mono
    intro p hp nz
    apply hp
    change Real.sqrt (part l p)*mask l a (owner l p)=0
    rw [show part l p=0 from nz,Real.sqrt_zero,zero_mul]
  have innerSupp (l : ↥rg.centers) (a : tags l) (p : M) (hp : p∈tsupport (amp l a)) :
      owner l p∈tsupport (θ l a) := by
    have src : p ∈ (owner l).source := (history.choose_spec.1.1 l (supp l a hp)).1
    have he := (owner l).continuousOn.continuousAt ((owner l).open_source.mem_nhds src)
    by_contra hn
    have off := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto he
    have vanish : amp l a =ᶠ[𝓝 p] (0 : M→ℝ) := by
      filter_upwards [off] with p' hzero
      change θ l a (owner l p') = 0 at hzero
      change Real.sqrt (part l p')*(θ l a (owner l p')/Real.sqrt (den l (owner l p'))) = 0
      rw [hzero,zero_div,mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hp
  have sqReread (l : ↥rg.centers) (a : tags l) (p : M) :
      (amp l a p)^2 = part l p*(mask l a (owner l ((owner l).symm (owner l p))))^2 := by
    rw [sqAt]
    by_cases hp : part l p=0
    · simp only [hp,zero_mul]
    · have src : p∈(owner l).source := (history.choose_spec.1.1 l (subset_tsupport _ hp)).1
      rw [(owner l).left_inv src]
  have total (l : ↥rg.centers) (p : M) : ∑ a : tags l,(amp l a p)^2 = part l p := by
    simp_rw [sqAt]
    rw [← Finset.mul_sum]
    by_cases hp : part l p=0
    · rw [hp,zero_mul]
    · have active : owner l p ∈ K l := ⟨p,subset_tsupport _ hp,rfl⟩
      rw [maskSum l _ active,mul_one]
  refine ⟨fun l a => ⟨regular l a,fun p hp => ⟨supp l a hp,innerSupp l a p hp⟩⟩,
    fun l a z => sqAt l a ((owner l).symm z),sqReread,total,?_⟩
  intro p
  calc
    (∑ l, ∑ a : tags l,(amp l a p)^2) = ∑ l,part l p :=
      Finset.sum_congr rfl (fun l _ => total l p)
    _ = 1 := history.choose_spec.2.1 p

#print axioms native_funded_history_room_amplitudes

abbrev native_funded_room_history_spent (bought : RoomBook)
    (fullPrice : Option (↥rg.centers → ℝ) := none) : Prop :=
  let prices := (Classical.choice bought)
  ∃ joint : 4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤(min prices.ρ prices.δ)/2,
  ∃ history : RoomResultAt fullPrice,
  ∀ (mOrd NOrd:ℕ) (centers:Tg.ids→Model) (l:↥rg.centers),
    let i := rg.chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let sectorAt := picked.choose
    let keyAt := picked.choose_spec.choose
    let liftAt := picked.choose_spec.choose_spec.choose
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x:Model) (hx:x∈V),let gi:=sectorAt x hx; let key:=keyAt x hx; let liftY:=liftAt x hx
    ∃ tile:↥(I gi),key∈W gi tile ∧
    ∀ (state:PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)),
      let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
      let named := fun t:Model =>
        let foot := (ag.chart i).symm (w.point t)
        CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
          names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
      let test := fun t:Model => (named t).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row t)
      ∃ each : (∀ (bit:Bool) (σ:Fibre),σ∈(upd.row x).ker → upd.metric x σ σ=1 →
        native_signed_physical_cell_receipt jg gm coords HistK (fun a:HistIndex=>nom a.1)
          (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport bought
          (⟨gi,tile,bit⟩:HistIndex) V x liftY key test upd.row upd.metric σ),
      let At := {v:Fibre // v∈(upd.row x).ker ∧ upd.metric x v v=1}
      let sheet := fun (u:At) (b:Bool) => each b u.val u.property.1 u.property.2
      let anchor := fun (u:At) (b:Bool) => (sheet u b).choose.val.2
      let label := fun (u:At) (b:Bool) => (sheet u b).choose_spec.choose
      let window := fun (u:At) (b:Bool) => (sheet u b).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
      let roomOf := fun (u:At) (b:Bool) => (window u b).choose
      let both := fun u:At => roomOf u false ∩ roomOf u true
      let facts := prices
      let rad := fun b:Bool => facts.r (⟨gi,tile,b⟩:HistIndex)
      ∃ (J₀ : Finset {u:At // x∈both u}) (Onew:Set Model),
        J₀.Nonempty ∧ IsOpen Onew ∧ x∈Onew ∧ Onew⊆V ∧
        (∀ t:↥J₀,∀ b:Bool,Onew⊆roomOf t.val.val b) ∧
        ∀ y∈Onew,∀ v:Fibre,v∈(upd.row y).ker → upd.metric y v v=1 →
          ∃ t:↥J₀,∀ b:Bool,
            let u := t.val.val
            let idx : HistIndex := ⟨gi,tile,b⟩
            let labelAt := label u b
            let c := (Classical.choice bought).cell idx labelAt
            let center := (Classical.choice bought).centers idx labelAt.val
            let rawY := fun w':Model => ((liftY w',u.val),(test w',fderiv ℝ test w'))
            ‖v-anchor u b‖<rad b ∧
              ∀ a:ℝ,0≤a → a≤rad b → ∀ θ∈HistSupport idx labelAt.val.val c.d,
                rad b<c.sampledStress jg center.chart (rawY y) v (HistSign idx) a θ

local notation "SpentRoomAt" => native_funded_room_history_spent
  (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
  (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
  (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
  (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
  (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
  (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
  (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
local notation "SpentRoom" receipt:arg => SpentRoomAt receipt roomJetPrice

theorem native_funded_room_history_spent_iff
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (covered : ∀ i k,k∈Tg.K i → ∃ a,k∈W i a)
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (strict : Module.finrank ℝ (CriticalEmbedding.E qFrame)<Module.finrank ℝ Fibre) (bought : RoomBook)
    {fullPrice : Option (↥rg.centers → ℝ)} :
    let prices:=(Classical.choice bought)
    SpentRoomAt bought fullPrice ↔ (4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤(min prices.ρ prices.δ)/2
      ∧ RoomResultAt fullPrice) := by
  classical
  intro prices
  constructor
  · rintro ⟨joint,history,_⟩
    exact ⟨joint,history⟩
  · rintro ⟨joint,history⟩
    refine ⟨joint,history,?_⟩
    intro mOrd NOrd centers l i w V room rawForce hr oldData picked sectorAt keyAt liftAt atUpdate
      x hx gi key liftY
    have pickedAt := picked.choose_spec.choose_spec.choose_spec.1.1 x hx
    obtain ⟨tile,inTile⟩ := covered gi key pickedAt.2.2.1
    refine ⟨tile,inTile,?_⟩
    intro state low b₀ hb h1 hs D₀ upd named test
    obtain ⟨vUpd,_,_,sUpd,_,updCore,_,_,_,atX⟩ :=
      (atUpdate state low b₀ hb h1 hs D₀).choose_spec
    obtain ⟨si,ki,li,paidAt⟩ := ((atX x hx).2.2 one).2
    obtain ⟨es,ek,el,baseEq,_,hKey,hMark,hLift,_,_,_,_,fit,rawOn,whole⟩ := paidAt
    subst si
    subst ki
    subst li
    have openV : IsOpen V := by
      have domEq : V=(room.choose_spec.2.2 rawForce hr).choose.domain :=
        Set.Subset.antisymm oldData.2.2.1 oldData.2.2.2.1
      rw [domEq]
      exact (room.choose_spec.2.2 rawForce hr).choose.openDomain
    have foot : (Tg.decode gi key).1=(ag.nativeCharts centers terminalWidth i).symm x := by
      change (Tg.decode gi key).1=(ag.chart i).symm (w.point x)
      exact congrArg (fun p₀:PaidMark n M lowerₚ upperₚ => p₀.1) hMark
    have each (bit:Bool) (σ:Fibre) (hKernel:σ∈(upd.row x).ker) (hUnit:upd.metric x σ σ=1) :
        native_signed_physical_cell_receipt jg gm coords HistK (fun a:HistIndex=>nom a.1)
          (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport bought
          (⟨gi,tile,bit⟩:HistIndex) V x liftY key test upd.row upd.metric σ := by
      have energyRead := updCore x hx gi key hKey (shared gi i baseEq) foot σ σ
      have oldStress := oldData.2.2.2.2.2.1
      rw [sUpd,oldStress] at energyRead
      let idx : HistIndex := ⟨gi,tile,bit⟩
      have unit : HistEnergy idx (⟨key,inTile⟩,σ)=1 := energyRead.symm.trans hUnit
      have ker : σ∈(test x).ker := by
        change test x σ=0
        apply (named x).symm.injective
        exact (((whole x hx).2.1 σ).symm.trans (show upd.row x σ=0 from hKernel)).trans
          (map_zero (named x).symm).symm
      have small := fit prices.ρ prices.δ (joint.trans (half_le_self (le_min prices.hρ.le prices.hδ.le)))
      exact native_signed_unit_cell_physical_sampling jg gm gmPos coords HistK
        (fun a:HistIndex=>nom a.1) (fun a:HistIndex=>HistFast a.1) HistEnergy HistSign HistMu HistSupport
        bought idx V openV x hx liftY key inTile hLift test upd.row named rawOn
        upd.metric (fun y hy=>upd.positive y (vUpd hy)) whole σ ker unit small.1 small.2
    refine ⟨each,?_⟩
    intro At sheet anchor label window roomOf both facts rad
    have opened (u:At) (b:Bool) : IsOpen (roomOf u b) := (window u b).choose_spec.1
    have contains (u:At) (b:Bool) : x∈roomOf u b := (window u b).choose_spec.2.1
    have insideStress (u:At) (b:Bool) : ‖(u:Fibre)-anchor u b‖<rad b :=
      (sheet u b).choose_spec.choose_spec.2.2.2.1
    obtain ⟨J₀,Onew,hJ,op,hxO,sub,sheetInside,allStress⟩ :=
      native_finite_paired_owner_windows upd V openV vUpd x hx strict roomOf anchor
        (fun _ b => rad b) opened contains insideStress
    refine ⟨J₀,Onew,hJ,op,hxO,sub,sheetInside,?_⟩
    intro y hy v hKer hUnit
    obtain ⟨t,close⟩ := allStress y hy v hKer hUnit
    refine ⟨t,?_⟩
    intro b u idx labelAt c center rawY
    have onSheet : y∈roomOf u b := sheetInside t b hy
    exact ⟨close b,(window u b).choose_spec.2.2.2.2.2.2 y onSheet v (close b)⟩

#print axioms native_funded_room_history_spent_iff

/-- Read the same pre-amplitude room price on the performed map at any chart origins. -/
theorem native_funded_room_full_normal_jets (price : ↥rg.centers → ℝ)
    (bought : RoomBook) (spent : SpentRoomAt bought (some price)) :
    ∀ (centers : Tg.ids → Model) (l : ↥rg.centers),
      let i := rg.chart l.val
      let w := (groupedWF l.val (centers i) (starts i (centers i))).1
      Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet j w.observations αt
        (nativeReferenceMap ag centers terminalWidth Fout i) (price l) := by
  intro centers l i w
  let history := spent.choose_spec.choose
  let room := history.choose_spec.2.2 0 0 centers l
  let backed := (room.choose_spec.2.2 (fun _ : Model => (0 : StrongDual ℝ Fibre))
    contDiffOn_const).choose_spec.choose_spec
  exact backed.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

#print axioms native_funded_room_full_normal_jets

theorem native_spent_room_raw_parameters
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let prices:=(Classical.choice bought)
    let ζ:=min prices.ρ prices.δ
    let history:=spent.choose_spec.choose
    ∀ (mOrd NOrd:ℕ) (centers:Tg.ids→Model) (l:↥rg.centers),
    let i:=rg.chart l.val
    let w:=(groupedWF l.val (centers i) (starts i (centers i))).1
    let V:=w.observations
    let room:=history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V),
    let oldData:=(room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked:=oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let sectorAt:=picked.choose
    let keyAt:=picked.choose_spec.choose
    let liftAt:=picked.choose_spec.choose_spec.choose
    let atUpdate:=picked.choose_spec.choose_spec.choose_spec.2
    ∀ (Jraw:ℕ),Jraw+1+1≤NOrd→∀ (Kbuf:Set Model),IsCompact Kbuf→Kbuf⊆V→
    ∃ Kraw:ℝ,1≤Kraw ∧
    ∀ (x:Model) (hx:x∈V),
    let gi:=sectorAt x hx
    let key:=keyAt x hx
    let liftY:=liftAt x hx
    let ticket:=spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    let tile:=ticket.choose
    let idx:HistIndex:=⟨gi,tile,false⟩
    ∀ (state:PhysicalIterationState (n:=n) (M:=M)) (low:‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)),
    let upd:=(atUpdate state low b₀ hb h1 hs D₀).choose
    let named:=fun t:Model=>let foot:=(ag.chart i).symm (w.point t)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test:=fun t:Model=>(named t).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row t)
    let par:=fun t:Model=>(liftY t,(test t,fderiv ℝ test t))
    let R:=Fibre→L[ℝ] CriticalEmbedding.E qFrame
    let Par:=CoreMark × (R × (Model→L[ℝ] R))
    let graph:Set (Par×Fibre):={z | ∃ hk:z.1.1∈HistK idx,
      HistEnergy idx (⟨z.1.1,hk⟩,z.2)=1 ∧ z.1.2.1 z.2=0 ∧
      ‖z.1.2.1-nom gi z.1.1‖≤ζ/2 ∧ ‖z.1.2.2-HistFast gi z.1.1‖≤ζ/2}
    ContDiffOn ℝ ∞ par V ∧ par x∈Prod.fst '' graph ∧
      ∀k,1≤k→k≤Jraw+1→∀y∈Kbuf,b₀^k*‖iteratedFDeriv ℝ k par y‖≤Kraw := by
  classical
  intro prices ζ history mOrd NOrd centers l i w V room rawForce hr oldData picked sectorAt keyAt
    liftAt atUpdate Jraw hOrd Kbuf hKbuf inside
  obtain ⟨Kraw,oneK,rawPrice⟩ :=
    picked.choose_spec.choose_spec.choose_spec.1.2 Jraw hOrd Kbuf hKbuf inside
  refine ⟨Kraw,oneK,?_⟩
  intro x hx gi key liftY ticket tile idx state low b₀ hb h1 hs D₀ upd named test par R Par graph
  have inTile : key∈HistK idx := ticket.choose_spec.1
  let cellTicket:=ticket.choose_spec.2 state low b₀ hb h1 hs D₀
  obtain ⟨u,_⟩:=cellTicket.choose_spec.choose_spec.choose_spec.1
  let σ:Fibre:=u.val.val
  have hker:σ∈(upd.row x).ker:=u.val.property.1
  have hunit:upd.metric x σ σ=1:=u.val.property.2
  obtain ⟨_,_,_,sUpd,_,updCore,_,_,rowAt,atX⟩:=(atUpdate state low b₀ hb h1 hs D₀).choose_spec
  obtain ⟨si,ki,li,eqs⟩:=((atX x hx).2.2 one).2
  obtain ⟨es,ek,el,baseEq,_,hKey,hMark,hLift,_,_,_,_,fit,reg,whole⟩:=eqs
  subst si
  subst ki
  subst li
  have foot : (Tg.decode gi key).1=(ag.nativeCharts centers terminalWidth i).symm x := by
    change _=(ag.chart i).symm (w.point x)
    exact congrArg (fun p:PaidMark n M lowerₚ upperₚ=>p.1) hMark
  have readUnit:=updCore x hx gi key hKey (shared gi i baseEq) foot σ σ
  rw [sUpd,oldData.2.2.2.2.2.1] at readUnit
  have unit : HistEnergy idx (⟨key,inTile⟩,σ)=1:=readUnit.symm.trans hunit
  have ker : test x σ=0 := by
    apply (named x).symm.injective
    exact (((whole x hx).2.1 σ).symm.trans (show upd.row x σ=0 from hker)).trans
      (map_zero (named x).symm).symm
  have close:=fit (ζ/2) (ζ/2) (by simpa only[min_self] using spent.choose)
  refine ⟨reg,⟨(par x,σ),?_,rfl⟩,?_⟩
  · change ∃ h:liftY x∈HistK idx,HistEnergy idx (⟨liftY x,h⟩,σ)=1 ∧ test x σ=0 ∧
      ‖test x-nom gi (liftY x)‖≤ζ/2 ∧ ‖fderiv ℝ test x-HistFast gi (liftY x)‖≤ζ/2
    rw [hLift]
    exact ⟨inTile,unit,ker,by simpa only[min_self] using close.1.le,close.2.le⟩
  · intro k hk hJ y hy
    simpa only[par,test,rowAt] using rawPrice state low b₀ hb h1 hs D₀ x hx k hk hJ y hy

#print axioms native_spent_room_raw_parameters


attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open scoped ENNReal in
/-- The elected owner supplies the angular field on its original guard, with the
two physical covectors and Gaussian Hessian used in its primary column. -/
theorem native_funded_room_angular_field
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let history := spent.choose_spec.choose
    ∀ (mOrd NOrd : ℕ) (centers : Tg.ids→Model) (l : ↥rg.centers),
    let i := rg.chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce : Model→StrongDual ℝ Fibre) (hr : ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x : Model) (hx : x∈V),
    let gi := picked.choose x hx
    let liftY := picked.choose_spec.choose_spec.choose x hx
    let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    ∀ (state : PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀ : ℝ) (hb : 0<b₀) (h1 : b₀≤1) (hs : 2*b₀≤ag.radius) (D₀ : SymmetricTensorSection (I:=IM) (M:=M)),
    let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
    let named := fun y : Model => let foot := (ag.chart i).symm (w.point y)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test := fun y : Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
    let cells := ticket.choose_spec.2 state low b₀ hb h1 hs D₀
    ∀ (bit : Bool) (u : Fibre) (ker : u∈(upd.row x).ker) (unit : upd.metric x u u=1),
    let sheet := cells.choose bit u ker unit
    let idx : HistIndex := ⟨gi,ticket.choose,bit⟩
    let label := sheet.choose_spec.choose
    let c := (Classical.choice bought).cell idx label
    let center := (Classical.choice bought).centers idx label.val
    let Z := NativeMarkSource 96 c.d
    let rawY := fun y : Model => ((liftY y,u),(test y,fderiv ℝ test y))
    let inc := fun p : Model×Z => (rawY p.1,p.2)
    let guard := (Prod.fst ⁻¹' V) ∩ (inc ⁻¹' c.guard)
    let ξ := fun p => center.chart (1,c.angle (inc p))
    let offset := fun y => c.sectionPoint (rawY y)
    let window := sheet.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
    let prices := (Classical.choice bought)
    let rad := prices.r idx
    let body := HistSupport idx label.val.val c.d
    let law := HistMu idx label.val.val c.d
    ∃ G : NativeAngularField upd coords (fderiv ℝ upd.row) ξ (x,offset x),
      G.guard=guard ∧ G.right=(fun p => c.right (inc p)) ∧
      G.left=(fun p => c.left (inc p)) ∧ G.hessian=(fun p => c.hessian (inc p)) ∧
      ∀ y∈window.choose, ∃ hyD : y∈upd.domain, ∀ a : ℝ, 0<a → a≤rad →
        MapsTo (fun θ : Z => (y,offset y+a • θ)) body G.guard ∧
        ∀ [law.IsAddHaarMeasure], IsCompact body →
        ∀ (weight : body→ℝ≥0), Continuous weight → ∀ (scalar : body→ℝ), Continuous scalar →
        ∀ {dim : ℕ} (frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim) (J : ℝ),
        ∃ P : PhysicalMeanMenu upd y hyD body, ∃ z : Fin P.count,
          P.dim=dim ∧ HEq P.coordinates frame ∧
          P.law z=(compactMaterialHaar body law).withDensity (fun θ => (weight θ : ℝ≥0∞)) ∧
          (∀ θ : body, let p := (y,offset y+a • θ.val)
            P.mark z θ=upd.complexColumnMark y (ξ p) (c.right (inc p) 0) (c.right (inc p) 1)
              (J*nativeGaussianMass (markHessianForm (c.hessian (inc p))
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)*scalar θ)) ∧
          ∀ v w : Model, P.column z (upd.stress.symm (symmetricSquareProduct Model v w)) =
            ∫ θ : body, let p := (y,offset y+a • θ.val)
              (J*nativeGaussianMass (markHessianForm (c.hessian (inc p))
                (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)*scalar θ)*
                (1/2:ℝ)*upd.groundEnergy y (ξ p) (c.right (inc p) 0) (c.right (inc p) 1)*(ξ p v*ξ p w)
              ∂((compactMaterialHaar body law).withDensity (fun θ => (weight θ : ℝ≥0∞))) := by
  classical
  intro history mOrd NOrd centers l i w V room rawForce hr oldData picked atUpdate x hx
    gi liftY ticket state low b₀ hb h1 hs D₀ upd named test cells bit u ker unit sheet idx label c center
    Z rawY inc guard ξ offset window prices rad body law
  obtain ⟨onD,_,_,stress,_,_,_,_,_,atX⟩ := (atUpdate state low b₀ hb h1 hs D₀).choose_spec
  have sameStress : upd.stress=jg := stress.trans oldData.2.2.2.2.2.1
  obtain ⟨si,ki,li,paid⟩ := ((atX x hx).2.2 one).2
  obtain ⟨es,ek,el,_,_,_,_,_,_,_,_,_,_,rawOn,_⟩ := paid
  subst si
  subst ki
  subst li
  have smoothRaw : ContDiffOn ℝ ∞ rawY V := (rawOn.fst.prodMk contDiffOn_const).prodMk rawOn.snd
  have track : ContDiffOn ℝ ∞ inc guard :=
    (smoothRaw.comp contDiffOn_fst (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have inCell : MapsTo inc guard c.guard := fun _ hp => hp.2
  have smooth := (prices.guards idx label).2.1
  obtain ⟨_,_,_,_,_,_,_,_,opened,anchor,samples,_,_⟩ := sheet.choose_spec.choose_spec
  let G : NativeAngularField upd coords (fderiv ℝ upd.row) ξ (x,offset x) :=
    { guard := guard
      isOpen_guard := opened
      anchor := anchor
      inDomain := fun _ hp => onD hp.1
      right := fun p => c.right (inc p)
      left := fun p => c.left (inc p)
      hessian := fun p => c.hessian (inc p)
      face := (center.chart.toContinuousLinearMap.contDiff).comp_contDiffOn
        ((contDiffOn_const (c := (1 : ℝ))).prodMk (smooth.2.2.2.comp track inCell))
      smoothRight := fun k => (smooth.1 k).comp track inCell
      smoothLeft := fun k => (smooth.2.1 k).comp track inCell
      smoothHessian := smooth.2.2.1.comp track inCell
      physical := fun p hp => by
        rw [sameStress]
        exact (samples p hp).2 }
  refine ⟨G,rfl,rfl,rfl,rfl,?_⟩
  intro y hy
  have hyD := onD (window.choose_spec.2.2.1 hy)
  refine ⟨hyD,?_⟩
  intro a ha har
  have maps : MapsTo (fun θ : Z => (y,offset y+a • θ)) body G.guard :=
    window.choose_spec.2.2.2.2.2.1 y hy a ha har
  refine ⟨maps,?_⟩
  intro haar compact weight cw scalar cs dim frame J
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  let P := G.fiberMenu (μ:=law) body compact y hyD (offset y) a maps weight cw scalar cs coord frame J
  let z : Fin P.count := ⟨0,one_pos⟩
  have column := G.fiberMenu_column (μ:=law) body compact y hyD (offset y) a maps weight cw scalar cs coord frame J
  exact ⟨P,z,rfl,HEq.rfl,column.1,column.2.1,column.2.2⟩

#print axioms native_funded_room_angular_field

open scoped ENNReal in
/-- Integrate the sign purchased for this stress on the same Gaussian owner.
The physical column and its kernel projection retain that sign under the original Haar law. -/
theorem native_funded_room_signed_primary_column
    (one : 1≤j) (bought : RoomBook) (spent : SpentRoom bought) :
    let history := spent.choose_spec.choose
    ∀ (mOrd NOrd : ℕ) (centers : Tg.ids→Model) (l : ↥rg.centers),
    let i := rg.chart l.val
    let w := (groupedWF l.val (centers i) (starts i (centers i))).1
    let V := w.observations
    let room := history.choose_spec.2.2 mOrd NOrd centers l
    ∀ (rawForce : Model→StrongDual ℝ Fibre) (hr : ContDiffOn ℝ ∞ rawForce V),
    let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
    let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
    ∀ (x : Model) (hx : x∈V),
    let gi := picked.choose x hx
    let liftY := picked.choose_spec.choose_spec.choose x hx
    let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
    ∀ (state : PhysicalIterationState (n:=n) (M:=M)) (low : ‖state.low ag centers terminalWidth‖≤r)
      (b₀ : ℝ) (hb : 0<b₀) (h1 : b₀≤1) (hs : 2*b₀≤ag.radius) (D₀ : SymmetricTensorSection (I:=IM) (M:=M)),
    let upd := (atUpdate state low b₀ hb h1 hs D₀).choose
    let named := fun y : Model => let foot := (ag.chart i).symm (w.point y)
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
    let test := fun y : Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
    let cells := ticket.choose_spec.2 state low b₀ hb h1 hs D₀
    ∀ (bit : Bool) (u : Fibre) (ker : u∈(upd.row x).ker) (unit : upd.metric x u u=1),
    let sheet := cells.choose bit u ker unit
    let idx : HistIndex := ⟨gi,ticket.choose,bit⟩
    let label := sheet.choose_spec.choose
    let c := (Classical.choice bought).cell idx label
    let center := (Classical.choice bought).centers idx label.val
    let Z := NativeMarkSource 96 c.d
    let rawY := fun y : Model => ((liftY y,u),(test y,fderiv ℝ test y))
    let inc := fun p : Model×Z => (rawY p.1,p.2)
    let guard := (Prod.fst ⁻¹' V) ∩ (inc ⁻¹' c.guard)
    let ξ := fun p => center.chart (1,c.angle (inc p))
    let offset := fun y => c.sectionPoint (rawY y)
    let window := sheet.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2
    let prices := (Classical.choice bought)
    let rad := prices.r idx
    let body := HistSupport idx label.val.val c.d
    let law := HistMu idx label.val.val c.d
    ∀ y∈window.choose, ∀ a : ℝ, 0<a → a≤rad →
    ∀ [law.IsAddHaarMeasure], IsCompact body → 0<law body →
    ∀ {dim : ℕ} (coordinates : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim),
    ∃ hyD : y∈upd.domain, ∃ P : PhysicalMeanMenu upd y hyD body, ∃ z : Fin P.count,
      P.dim=dim ∧ HEq P.coordinates coordinates ∧ P.law z=compactMaterialHaar body law ∧
      (∀ θ : body, let q := (y,offset y+a • θ.val)
        P.mark z θ=upd.complexColumnMark y (ξ q) (c.right (inc q) 0) (c.right (inc q) 1)
          (nativeGaussianMass (markHessianForm (c.hessian (inc q))
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      ∀ (v : Fibre), v∈(upd.row y).ker → ‖v-sheet.choose.val.2‖<rad →
        0<HistSign idx*P.column z v ∧ 0<HistSign idx*upd.metric y (upd.projectMean y hyD (P.column z)) v := by
  classical
  intro history mOrd NOrd centers l i w V room rawForce hr oldData picked atUpdate x hx
    gi liftY ticket state low b₀ hb h1 hs D₀ upd named test cells bit u ker unit sheet idx label c center
    Z rawY inc guard ξ offset window prices rad body law y hy a ha har haar compact positive dim coordinates
  have chosen := native_funded_room_angular_field
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    (one:=one) (bought:=bought) (spent:=spent)
    (mOrd:=mOrd) (NOrd:=NOrd) (centers:=centers) (l:=l) (rawForce:=rawForce) (hr:=hr)
    (x:=x) (hx:=hx) (state:=state) (low:=low) (b₀:=b₀) (hb:=hb) (h1:=h1) (hs:=hs)
    (D₀:=D₀) (bit:=bit) (u:=u) (ker:=ker) (unit:=unit)
  obtain ⟨G,gGuard,right,_,hessian,atOwner⟩ := chosen
  obtain ⟨hyD,atWidth⟩ := atOwner y hy
  obtain ⟨maps,menu⟩ := atWidth a ha har
  obtain ⟨P,z,hdim,hcoords,lawEq,markEq,_⟩ := menu compact (fun _ => (1:ℝ≥0)) continuous_const
    (fun _ => (1:ℝ)) continuous_const coordinates 1
  have sameLaw : P.law z=compactMaterialHaar body law := by simpa using lawEq
  simp only [one_mul,mul_one] at markEq
  refine ⟨hyD,P,z,hdim,hcoords,sameLaw,markEq,?_⟩
  intro v hv close
  let H := P.column z
  let sign := HistSign idx
  let f := fun θ : body => sign*upd.primaryIntegrand y (P.mark z θ) v
  have sameStress : upd.stress=jg :=
    (atUpdate state low b₀ hb h1 hs D₀).choose_spec.2.2.2.1.trans oldData.2.2.2.2.2.1
  have radiusPos : 0<rad := (prices.radii idx).1
  have strict (θ : body) : 0<f θ := by
    let q := (y,offset y+a • θ.val)
    have onGuard : q∈G.guard := maps θ.property
    have energy := native_angular_ground_energy_pos upd G q onGuard
    rw [right] at energy
    have gaussian := nativeGaussianMass_pos _ (G.damping_definite (EuclideanSpace.equiv (Fin n) ℝ) onGuard)
    rw [hessian] at gaussian
    have observed : 0<sign*mixedStressCovector upd.stress (ξ q) (ξ q) v := by
      rw [sameStress]
      exact radiusPos.trans (window.choose_spec.2.2.2.2.2.2 y hy v close a ha.le har θ.val θ.property)
    dsimp only [f]
    rw [markEq θ,upd.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact (mul_pos (mul_pos (mul_pos gaussian (by norm_num : 0<(1/2:ℝ))) energy) observed).trans_eq (by ring)
  have mass : 0<P.law z univ := by
    rw [sameLaw]
    have m := congrArg (fun ν : Measure Z => ν univ) (compactMaterialHaar_spec body law compact).2
    have e : (compactMaterialHaar body law) univ=law body := by
      simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using m
    rw [e]
    exact positive
  have full : Function.support f=univ := by
    ext θ
    simp [Function.mem_support,(strict θ).ne']
  have fi : Integrable f (P.law z) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (P.integrable z)).const_mul sign
  have integrated := (integral_pos_iff_support_of_nonneg (fun θ => (strict θ).le) fi).mpr
    (by rw [full]; exact mass)
  have actual : 0<sign*H v := by
    change 0<sign*((∫ θ, upd.primaryIntegrand y (P.mark z θ) ∂P.law z) v)
    rw [ContinuousLinearMap.integral_apply (P.integrable z),←integral_const_mul]
    exact integrated
  have orthogonal := metricKernelProjection_orthogonal (upd.metric y) (upd.row y) ((upd.metric y).symm H) v hv
  change upd.metric y ((upd.metric y).symm H-(upd.projectMean y hyD H : Fibre)) v=0 at orthogonal
  rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orthogonal
  exact ⟨actual,(sub_eq_zero.mp orthogonal) ▸ actual⟩

#print axioms native_funded_room_signed_primary_column

end SpentRoomHistory

end FrozenFundedCells

end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

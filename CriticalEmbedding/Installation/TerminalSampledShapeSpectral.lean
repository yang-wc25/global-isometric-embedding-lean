import CriticalEmbedding.Installation.TerminalPrepaidTemplateColumns
import CriticalEmbedding.Installation.TerminalSampledShapeSpent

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



/-- Positive intensities for the same elected angular nodes recover the prescribed
kernel mean and price their genuine finite integer velocity table. -/
abbrev native_funded_room_exact_spectral_weights
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let Tile := fun i:Tg.ids => ↥(I i)
  let E₀ := fun (i:Tg.ids) (l:Tile i) => HistEnergy (⟨i,l,false⟩:HistIndex)
  let cn := fun i (l:Tile i) => (regNom i).continuousOn.mono ((subK i l).trans (Tg.K_subset_smoothDomain i))
  let cd := fun i (l:Tile i) => (regFast i).mono ((subK i l).trans (Tg.K_subset_smoothDomain i))
  let actualE (i:Tg.ids) (l:Tile i) :=
    let c := (Tg.center i:M)
    let foot := fun k:↥(W i l) => (extChartAt IM c).symm k.val.1
    let target (k:↥(W i l)) := Tg.K_target i k.val (subK i l k.property)
    let source (k:↥(W i l)) := (extChartAt IM c).map_target (target k)
    let cont : Continuous foot := continuous_iff_continuousAt.mpr fun k =>
      ((continuousOn_extChartAt_symm (I:=IM) c).continuousAt
        ((isOpen_extChartAt_target (I:=IM) c).mem_nhds (target k))).comp
        (continuous_fst.comp continuous_subtype_val).continuousAt
    native_original_chart_energy_on (b:=coords) (g:=g) (material:=jg) c foot cont source
  let templates := fun i (l:Tile i) => nativePairedMenu Tile jg gm coords W nom HistFast E₀ μ L
    i l (cW i l) (cn i l) (cd i l) (actualE i l).1 (actualE i l).2.1 (actualE i l).2.2 bought
  let count := fun i (l:Tile i) =>
    let menu := templates i l
    ∑ s : ↥menu.sites,(menu.tags s).card
  let total := ∑ i:Tg.ids,∑ l:Tile i,count i l
  let raw := native_spent_room_raw_parameters
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared one bought spent
  let history := spent.choose_spec.choose
  fun (mOrd requestedN:ℕ) =>
  let NOrd := max 2 (max requestedN total)
  fun (centers:Tg.ids→Model) (l:↥rg.centers) =>
  let i := rg.chart l.val
  let w := (groupedWF l.val (centers i) (starts i (centers i))).1
  let V := w.observations
  let room := history.choose_spec.2.2 mOrd NOrd centers l
  fun (rawForce:Model→StrongDual ℝ Fibre) (hr:ContDiffOn ℝ ∞ rawForce V) =>
  let oldData := (room.choose_spec.2.2 rawForce hr).choose_spec.choose_spec
  let picked := oldData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let atUpdate := picked.choose_spec.choose_spec.choose_spec.2
  let reg := raw mOrd NOrd centers l rawForce hr 0 (le_max_left 2 _) ∅ isCompact_empty (empty_subset V)
  fun (x:Model) (hx:x∈V) =>
  let gi := picked.choose x hx
  let liftY := picked.choose_spec.choose_spec.choose x hx
  let ticket := spent.choose_spec.choose_spec mOrd NOrd centers l rawForce hr x hx
  let tile := ticket.choose
  let within : count gi tile ≤ NOrd := by
    have localBound := Finset.single_le_sum (s:=Finset.univ) (f:=count gi)
      (fun l _ => Nat.zero_le _) (Finset.mem_univ tile)
    have globalBound := Finset.single_le_sum (s:=Finset.univ) (f:=fun i:Tg.ids => ∑ l:Tile i,count i l)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ gi)
    exact ((localBound.trans globalBound).trans (le_max_right requestedN total)).trans (le_max_right 2 _)
  fun (state:PhysicalIterationState (n:=n) (M:=M)) (low:‖state.low ag centers terminalWidth‖≤r)
      (b₀:ℝ) (hb:0<b₀) (h1:b₀≤1) (hs:2*b₀≤ag.radius) (D₀:SymmetricTensorSection (I:=IM) (M:=M)) =>
  let atState := atUpdate state low b₀ hb h1 hs D₀
  let upd := atState.choose
  let named := fun y:Model => let foot := (ag.chart i).symm (w.point y)
    CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
      names (ord gi) (Nrm foot) (sg.basis l.val foot) (frame gi foot)
  let test := fun y:Model => (named y).toContinuousLinearEquiv.toContinuousLinearMap.comp (upd.row y)
  let recorded := reg.choose_spec.2 x hx state low b₀ hb h1 hs D₀
  let atPoint := ((atState.choose_spec.2.2.2.2.2.2.2.2.2 x hx).2.2 one).2
  let jet : ∀ y∈V,Surjective (test y) ∧
      (∀ v,upd.row y v=(named y).symm (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=(named y).symm (fderiv ℝ test y h v) := by
    obtain ⟨si,ki,li,es,ek,el,_,_,_,_,_,_,_,_,_,_,_,whole⟩ := atPoint
    subst si
    subst ki
    subst li
    exact whole
  let openV : IsOpen V := by
    have domEq : V=(room.choose_spec.2.2 rawForce hr).choose.domain :=
      Set.Subset.antisymm oldData.2.2.1 oldData.2.2.2.1
    rw [domEq]
    exact (room.choose_spec.2.2 rawForce hr).choose.openDomain
  let sameStress := atState.choose_spec.2.2.2.1.trans oldData.2.2.2.2.2.1
  let paid := native_prepaid_template_columns Tile jg gm gmPos coords W nom HistFast E₀ μ L
    gi tile (cW gi tile) (cn gi tile) (cd gi tile) (actualE gi tile).1 (actualE gi tile).2.1 (actualE gi tile).2.2
    bought upd V openV atState.choose_spec.1 liftY test recorded.1 (fun y hy=>(jet y hy).1)
    (fun y hy=>⟨(named y).symm.toContinuousLinearEquiv,(jet y hy).2.1,(jet y hy).2.2⟩)
    sameStress haar compactBody mass x hx recorded.2.1
  fun a ha har {dim} (coordinates:(upd.row x).ker≃L[ℝ]CriticalEmbedding.E dim) =>
    let fixed := paid a ha har coordinates
    let ground := fixed.1
    let data := ground.1
    let augmented := data.1
    let pickedColumns := augmented.1
    let supported := And.intro (pickedColumns.1.trans within) (And.intro pickedColumns.2.1
      (And.intro (pickedColumns.2.2.1.trans within) pickedColumns.2.2.2))
    let normal := fun (entry : ℝ)
        (stage : native_installed_stage_data (Tg:=Tg) (ag:=ag) (entry:=entry)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)) =>
      let smoothNow := physicalComparison_contMDiff ag terminalWidth αt mOrd b₀ Fout state.position
        stage.2.2.2.1 state.smooth D₀
      let chart := nativeChart_mem_maximalAtlas (ag.smoothChart i) (centers i) terminalWidth
      augmented.2 (fun z hz => ((smoothNow.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas chart
        (upd.inside (atState.choose_spec.1 hz)))).contDiffAt).of_le (by simp))
    let chart := nativeChart_mem_maximalAtlas (ag.smoothChart i) (centers i) terminalWidth
    let paidDraw := fixed.2 chart
    let received := paidDraw.1
    let ticket := received.1
    let purchased := ticket.1
    let actual := purchased.1
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro supported normal) data.2) ground.2) actual.1) actual.2) purchased.2) ticket.2) received.2) paidDraw.2

#print axioms native_funded_room_exact_spectral_weights

/-- The original separated nodes give a quantitative finite mean error on the
whole purchased angular tube, with the corresponding bound on the physical kernel. -/
abbrev native_funded_room_spectral_diagonal_error
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_exact_spectral_weights
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_spectral_diagonal_error

/-- The original spectrally chosen positions and the paid intensities form the two
integer velocity operators on the same early finite register. -/
abbrev native_funded_room_ground_velocity_table
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spectral_diagonal_error
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_ground_velocity_table

/-- Each funded label admits a spectrally separated point of the original
angular law. Its fixed position and sampled profiles use that same point. -/
abbrev native_funded_room_spectral_ground_material
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_ground_velocity_table
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_spectral_ground_material

/-- Each actual placed quadrature site carries its normalized sampled Gaussian
profiles at every finite order, with one price across the paid finite labels. -/
abbrev native_funded_room_sampled_ground_material
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spectral_ground_material
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_sampled_ground_material

/-- The real and imaginary fields of the selected ground material are global
smooth positions on the original manifold, with their source and observer jets. -/
abbrev native_funded_room_fixed_ground_positions
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_sampled_ground_material
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_fixed_ground_positions

/-- On one buffered ball, the growing real and imaginary ground menus integrate
to the original supported columns on their complete selected angular bodies. -/
abbrev native_funded_room_ground_primary
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_fixed_ground_positions
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_ground_primary

/-- Over the supported sites on the common spatial neighborhood, use the actual
pushed-forward laws and original columns in a physical mean cover. -/
abbrev native_funded_room_physical_mean_cover
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_ground_primary
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_physical_mean_cover

/-- The supported angular forcing and its normal-frame position share the original
update, the same neighborhood and the same complete covector decomposition. -/
abbrev native_funded_room_supported_normal_position
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_physical_mean_cover
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_supported_normal_position

/-- One baseline and one neighborhood realize every supported named intensity by
a smooth positive square root and recover the full forcing on the moving kernel. -/
abbrev native_funded_room_positive_supported_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_supported_normal_position
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    data.1

#print axioms native_funded_room_positive_supported_forcing

/-- Sum all original supported sites on one common neighborhood. -/
abbrev native_funded_room_supported_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_positive_supported_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 (And.intro data.2.2.1 data.2.2.2.1))

#print axioms native_funded_room_supported_forcing

/-- The normalized mask of the elected site reads the forcing on the moving kernel. -/
abbrev native_funded_room_spatial_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_supported_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 data.2.1

#print axioms native_funded_room_spatial_forcing

/-- After fixing the update, a common baseline gives all original labelled intensities
on the spatial forcing window a uniform positive lower bound. -/
abbrev native_funded_room_positive_spatial_forcing
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    let spatial := data.2.2.1
    let forcing := data.2.2.2.2
    let positive := native_positive_spatial_intensity_near spatial.choose_spec.1 spatial.choose_spec.2.1
      (fun t C => (forcing.1 t).2.2 C)
      (fun t z => by
        change 0 < (1 : ℝ)^2 * Real.exp _
        simp only [one_pow, one_mul, Real.exp_pos])
      forcing.2
    And.intro data positive

#print axioms native_funded_room_positive_spatial_forcing

/-- On an open neighborhood of the observation the same tags and measures give
smooth columns and a common positive radius in their moving kernel coordinates. -/
abbrev native_funded_room_spatial_physical_menu
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_forcing
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 data.2.2.1)

#print axioms native_funded_room_spatial_physical_menu

/-- Read the common-source menu and its perturbation bound at the selected observation. -/
abbrev native_funded_room_prepaid_physical_menu
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_spatial_physical_menu
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 data.2.1

#print axioms native_funded_room_prepaid_physical_menu

/-- The perturbation margin and the original Haar columns of the same finite menu. -/
abbrev native_funded_room_prepaid_positive_span
    (shared : ∀ i k:Tg.ids,i.val.1=k.val.1 → (Tg.center i:M)=(Tg.center k:M))
    (cW : ∀ i l,IsCompact (W i l))
    (regNom : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (regFast : ∀ i,ContinuousOn (HistFast i) (Tg.smoothDomain i))
    (gmPos : ∀ v:Fibre,v≠0 → 0<gm v v) (one : 1≤j)
    (haar : ∀ i s w d,(μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d,IsCompact (L i s w d)) (mass : ∀ i s w d,0<μ i s w d (L i s w d))
    (bought : RoomBook) (spent : SpentRoom bought) :=
  let funded := native_funded_room_prepaid_physical_menu
    (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg) (jg:=jg)
    (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (names:=names) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (subK:=subK) (gm:=gm) (coords:=coords) (μ:=μ) (L:=L)
    (ord:=ord) (frame:=frame) (nom:=nom) (starts:=starts) (j:=j)
    (ηRow:=ηRow) (r:=r) (tol:=tol) (Kname:=Kname) (qRad:=qRad) (high:=high)
    shared cW regNom regFast gmPos one haar compactBody mass bought spent
  fun mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har {dim} coordinates =>
    let data := funded mOrd requestedN centers l rawForce hr x hx state low b₀ hb h1 hs D₀ a ha har
      (dim:=dim) coordinates
    And.intro data.1 (And.intro data.2.1 (And.intro data.2.2.1 data.2.2.2.1))

#print axioms native_funded_room_prepaid_positive_span

end SpentRoomHistory

end FrozenFundedCells

end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

import CriticalEmbedding.Installation.TerminalFundedMeanRoomsCore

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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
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

local notation "fullMarkRead" mk:arg ord:arg bas:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (spray:=spray) (q:=q) material mk ord bas hx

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

/-- Retain one room-price function before choosing the installation amplitude. -/
abbrev NativeFundedRoomJetPurchase {I : Type*} (save : Bool) (P : Option (I → ℝ) → Prop) : Prop :=
  match save with
  | true => ∃ price : I → ℝ, P (some price)
  | false => P none

theorem native_buy_full_normal_room_price {I : Type*} (save : Bool) (price : I → ℝ)
    {P : Option (I → ℝ) → Prop} (paid : P (if save then some price else none)) :
    NativeFundedRoomJetPurchase save P := by
  cases save with
  | false => exact paid
  | true => exact ⟨price,paid⟩

include b rawSmooth hh in
/-- Spend the original tight history once after all room and cell prices are fixed. -/
theorem native_funded_rooms_from_tight_history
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
    (nom : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regNom : ∀ i, ContDiffOn ℝ ∞ (nom i) (Tg.K i))
    (ontoNom : ∀ i x, x∈Tg.K i → Surjective (nom i x))
    (fullNom : ∀ i key (hk : key∈Tg.K i), nom i key =
      fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1) (Tg.K_point i key hk).1)
    (regOpen : ∀ i,ContDiffOn ℝ ∞ (nom i) (Tg.smoothDomain i))
    (readOpen : ∀ i key (hk:key∈Tg.smoothDomain i) (_hpulse:key.2.2∈Icc lowerₚ upperₚ),
      nom i key=fullMarkRead (Tg.decode i key) (ord i) (frame i (Tg.decode i key).1)
        ((extChartAt IM (Tg.center i:M)).map_target hk.2))
    (padM : M→Set Model) (compactPad : ∀ i:Tg.ids,IsCompact (padM i.val.1))
    (inChartPad : ∀ i:Tg.ids,padM i.val.1⊆(ag.chart i).target)
    (seenPad : ∀ i:Tg.ids,tsupport (ag.cutoff i)⊆padM i.val.1)
    (Lbook aBook rBase : ℝ) (haBook : 0<aBook) (hrBase : 0<rBase) (hrOne : rBase≤1)
    (book : UniformPhysicalComparisonLowJets g ag (1/2) Lbook aBook rBase)
    (ρCell δCell : ℝ) (hρ : 0<ρCell) (hδ : 0<δCell) (requestedJ : ℕ)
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
      g g₀ h₇ height s dist cb db lim χ weight weak fields) (saveNormal : Bool := false) :
    let j := max 1 requestedJ
    let nomTicket := native_grouped_nominal_derivative_price (Tg:=Tg) nom regOpen
    let Kname := nomTicket.choose
    let ζ := min ρCell δCell
    let ηRow := ζ/16
    let limitE := ζ/(8*(Kname+1))
    let hηRow : 0<ηRow := div_pos (lt_min hρ hδ) (by norm_num)
    let purchased := CriticalEmbedding.Installation.TerminalSampledShape.native_performed_normal_mean_charts_of_full_nominal
      (M:=M) (ι:=Tg.ids) (q:=qFrame) material Tg.K Tg.compactK nom
      (fun i => (regNom i).continuousOn) ontoNom
    let αCore := purchased.choose
    let kp := purchased.choose_spec.2
    let κ := kp.choose
    let atLow := kp.choose_spec.2 g ag Lbook aBook rBase 2 ηRow haBook hrBase hrOne book (by norm_num) hηRow
    let r := atLow.choose
    let tol := min (κ/2) (ηRow/(1+‖terminalTensorStressRead (q:=qFrame) material‖))
    ∃ L₀ alphaRatios₀ radius : ℝ,0<L₀ ∧ 0<alphaRatios₀ ∧ 0<radius ∧ radius≤1 ∧ radius≤r ∧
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
    let roomTable := fun l : ↥RG.centers => terminalFourierChartData (Th zeroTime) ((ag.chart (RG.chart l.val)).symm : Model→M)
    let roomDebit := fun l : ↥RG.centers => terminalDebitChartData (Hdebit ε (fun _ => 1) 1 1 1) ((ag.chart (RG.chart l.val)).symm : Model→M)
    let roomMaterialAt := fun l : ↥RG.centers => funded_original_room_material
      (seed:=seed) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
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
      (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
    4*ηRow+Kname*((e:ℝ)+τ*qRad)≤(min ρCell δCell)/2 ∧
    native_funded_room_history_result
      (Tg:=Tg) (ag:=ag) (ug:=UG) (rg:=RG) (sg:=sg₀) (material:=material)
      (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q) (ratios:=rat) (rp:=rp₀) (rt:=rt₀)
      (strength:=held) (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=oldCap) (τ:=τ)
      ord frame nom starts j ηRow r tol Kname qRad
      (fun m₀ N₀ => (atLow.choose_spec.2.2 m₀ N₀).choose) fullPrice) ∧
    NativeInstalledEndpointData (atlas:=ag) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg
      gradeHigh L₀ alphaRatios₀ := by
  classical
  intro j nomTicket Kname ζ ηRow limitE hηRow purchased αCore kp κ atLow r tol
  have oneGrade : 1≤j := le_max_left 1 requestedJ
  have limitEPos : 0<limitE :=
    div_pos (lt_min hρ hδ) (by nlinarith only [nomTicket.choose_spec.1])
  obtain ⟨L₀,alphaRatios₀,rD,hL₀,hα₀,hrD,oneD,atGuard⟩ := elect_first_feedback_polar_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=ag) (names:=names) j unitCut refSmooth refImm regular ranged hsf hds hd outer layer
    firsts hn hz solved debits
  refine ⟨L₀,alphaRatios₀,min rD r,hL₀,hα₀,lt_min hrD atLow.choose_spec.1,
    (min_le_left _ _).trans oneD,min_le_right _ _,?_⟩
  intro guard hg inside comparison velocity
  obtain ⟨blocks,blockReceipts,highObservation,mc,mcPos,metricAt,atRequest⟩ :=
    atGuard guard hg (inside.trans (min_le_left _ _)) comparison velocity
  refine ⟨blocks,⟨blockReceipts,highObservation⟩,mc,mcPos,metricAt,?_⟩
  intro request req analytic hα gradeHigh
  obtain ⟨ug,rg,charge,posCharge,hldFloor,floorOne,atStrength⟩ := atRequest request req
  refine ⟨ug,rg,charge,posCharge,?_⟩
  intro zeroTime roomTable roomDebit roomMaterialAt shapePay
  refine ⟨max hldFloor shapePay.choose,floorOne.trans (le_max_left _ _),?_⟩
  intro held big radialTicket qRad rRad limitTau
  have large : shapePay.choose≤held := (le_max_right _ _).trans big
  have limitTauPos : 0<limitTau :=
    div_pos limitEPos (by linarith only [radialTicket.choose_spec.1])
  obtain ⟨ax,hx,initialPrice,hinit,B₀,low,hl,stages,hs,col,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    atStrength held ((le_max_left _ _).trans big)
  refine ⟨ax,hx,initialPrice,hinit,B₀,low,hl,stages,hs,col,hc,fund,hf,hist,fees,bill,hb,?_⟩
  let Idx := ↥rg.centers
  let prices := fun l : Idx =>
    fundedShapePrices (fees (rg.chart l.val)) (hist (rg.chart l.val))
      j bCount qFrame B₀ low hl ⟨col,hc.le⟩ ⟨bill,hb⟩ ⟨ax,hx.le⟩ 2
  let lowBuy := fun l : Idx => exists_funded_low_shape_columns
    (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame) (Reg:=Register n)
    (Lab:=_root_.CriticalEmbedding.Endpoint.physicalTerminalLabels (Hdebit ε (fun _=>1) 1 1 1))
    (Donor:=Fin bCount) (Copy:=Fin 2) (prices l)
  let late := shapePay.choose_spec.2 held large prices
  let amp (l : Idx) := min (lowBuy l).choose ((lowBuy l).choose_spec.2.choose)⁻¹
  have ampPos (l : Idx) : 0<amp l :=
    lt_min (lowBuy l).choose_spec.1 (inv_pos.mpr (lowBuy l).choose_spec.2.choose_spec.1)
  obtain ⟨tCol,ptCol,aCol,paCol,_,_,payCol⟩ :=
    finite_polar_terminal_caps (Finset.univ : Finset Idx) amp (fun _ => (1:ℝ))
      (fun l _ => ampPos l) (fun _ _ => zero_lt_one)
  obtain ⟨polarMax,ppolar,payPolar⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_common_polar_slope_cap prices
  let axis := 2*(1+(2:ℝ))*ax
  have axisNN : 0≤axis := mul_nonneg (by norm_num) hx.le
  have da : 0<1+axis := by linarith
  let tCeil := min tCol (min late.choose (min limitTau ((1+axis)⁻¹)))
  let aCeil := min aCol (min late.choose polarMax)
  have pt : 0<tCeil :=
    lt_min ptCol (lt_min late.choose_spec.1 (lt_min limitTauPos (inv_pos.mpr da)))
  have pa : 0<aCeil := lt_min paCol (lt_min late.choose_spec.1 ppolar)
  obtain ⟨τ,hτ,τcap,t,ht,maxA,posA,Aunder,price,hprice,graph⟩ := pick tCeil pt aCeil pa
  have τCol := τcap.trans (min_le_left _ _)
  have τrest := τcap.trans (min_le_right _ _)
  have τLate := τrest.trans (min_le_left _ _)
  have τCaps := τrest.trans (min_le_right _ _)
  have τSmall := τCaps.trans (min_le_left _ _)
  have axisRoom : τ*axis≤1 :=
    (mul_le_mul_of_nonneg_left (show axis≤1+axis by linarith) hτ.1.le).trans
      ((le_div_iff₀ da).mp (by simpa only [one_div] using τCaps.trans (min_le_right _ _)))
  refine ⟨τ,hτ,τSmall,t,ht,maxA,posA,price,hprice,?_⟩
  let physicalRecipe := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
  let beforeAmplitude := fun l : Idx =>
    let i := rg.chart l.val
    let S₀ := (roomMaterialAt l).choose
    Installation.TerminalSampledShape.nativeFundedFullNormalJetPrice (Register n) j S₀.compact S₀.openSet
      (materialPhase (roomTable l) (roomDebit l))
      (recipeRowPhase names physicalRecipe ((ag.chart i).symm : Model → M)) (prices l)
      held (late.choose_spec.2.2.choose l) tol qRad
  apply native_buy_full_normal_room_price saveNormal beforeAmplitude
  intro A hA
  have Aroom := hA.2.le.trans Aunder
  have acol := Aroom.trans (min_le_left _ _)
  have Arest := Aroom.trans (min_le_right _ _)
  have prodPos : 0<∏ k,t k := Finset.prod_pos (fun k _ => (ht k).1)
  have prodOne : ∏ k,t k≤1 :=
    Finset.prod_le_one₀ (fun k _ => (ht k).1.le) (fun k _ => (ht k).2)
  have μPos : 0<A*totalRatio τ t := mul_pos hA.1 (mul_pos hτ.1 prodPos)
  have μA : A*totalRatio τ t≤A :=
    mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le prodOne).trans hτ.2)
  have μLate := μA.trans (Arest.trans (min_le_left _ _))
  have polar l := payPolar l _ μPos (μA.trans (Arest.trans (min_le_right _ _)))
  obtain ⟨η,hη,u,pl,strong⟩ := graph A hA
  obtain ⟨sg₀,atWidth⟩ := strong
  refine ⟨η,hη,u,?_⟩
  intro rat rp₀ rt₀ H
  refine ⟨pl,sg₀,?_⟩
  intro capU ceiling hCeil
  let joint := min ceiling (min capU.choose (min rRad limitE))
  have hJoint : 0<joint :=
    lt_min hCeil (lt_min capU.choose_spec.1
      (lt_min radialTicket.choose_spec.2.choose_spec.1 limitEPos))
  obtain ⟨base,hbase,baseOne,horiz,widths,pulse,e,payment,dsGap,entrance,heightOk,
    first,feedbackAt,axisAt,err₀,init₀,fixed,oldCap,oldBound,reads,starts,components⟩ :=
    atWidth joint hJoint
  have requestedBase := hbase.trans (min_le_left _ _)
  have restB := hbase.trans (min_le_right _ _)
  have baseU := restB.trans (min_le_left _ _)
  have br := restB.trans (min_le_right _ _)
  have baseRad := br.trans (min_le_left _ _)
  have eNamed := payment.terminal_below_base.trans baseU
  have eLimit := payment.terminal_below_base.trans (br.trans (min_le_right _ _))
  have past (k : ℕ) (hk : k≤bCount) : (previousWidth base widths k:ℝ)≤base := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let i : Fin bCount := ⟨k,by omega⟩
      rw [show k+1=i.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting i).trans (ih (by omega))
  have pulseBelow := payment.pulse_nesting.trans (past bCount le_rfl)
  have pulseOne := pulseBelow.trans baseOne
  obtain ⟨eOne,_,_,elliptic,_,_⟩ := entrance (fun _ => 0)
  refine ⟨base,requestedBase,baseOne,baseRad,widths,pulse,e,pulseBelow,eNamed,eLimit,?_⟩
  intro data₀ cols₀ bank₀ initial₀ entryD run₀
  refine ⟨payment,dsGap,oldCap,oldBound,starts,⟨?_,?_,?_⟩,
    ⟨entrance,heightOk,first,feedbackAt⟩⟩
  · exact ⟨eOne,μPos,μLate.trans late.choose_spec.2.1,heightOk.1,
      OriginalInstalledCorrectionAt.chartHistoryTensor_le entrance⟩
  · have dq : 0<qRad+1 := by linarith only [radialTicket.choose_spec.1]
    have dk : 0<8*(Kname+1) := by linarith only [nomTicket.choose_spec.1]
    have radialUnder : τ*qRad≤limitE :=
      (mul_le_mul_of_nonneg_left (show qRad≤qRad+1 by linarith) hτ.1.le).trans
        ((le_div_iff₀ dq).mp τSmall)
    have scale : (e:ℝ)+τ*qRad≤2*limitE := by linarith only [eLimit,radialUnder]
    have exactE : limitE*(8*(Kname+1))=min ρCell δCell := div_mul_cancel₀ _ dk.ne'
    change 4*(min ρCell δCell/16)+Kname*((e:ℝ)+τ*qRad)≤(min ρCell δCell)/2
    nlinarith only [exactE,limitEPos.le,(lt_min hρ hδ).le,
      mul_le_mul_of_nonneg_left scale nomTicket.choose_spec.1]
  · have rates := paid_chart_rate_identities ug data₀ bank₀ initial₀
      (blocks.block 0).grade t τ (entryD/4) A base widths pulse e payment
    have hpre := (payment.smooth_immersed (bCount+1)).1
    have entryOne : entryD≤1 := (installedQuarticAmplitude_spec ag blocks analytic hα guard hg).2.1.le
    have den : 1≤(bCount:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) bCount]
    have τsq : τ^2≤τ := by
      nlinarith only [mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2)]
    have oldTau : oldCap≤τ :=
      oldBound.trans ((div_le_iff₀ (zero_lt_one.trans_le den)).mpr
        (((mul_le_of_le_one_right (sq_nonneg τ)
          (show entryD/4≤1 by linarith only [entryOne])).trans τsq).trans
            (le_mul_of_one_le_right hτ.1.le den)))
    have smallRoom (l : Idx) :=
      (payCol τ A entryD oldCap t ⟨hτ.1,τCol⟩ ⟨hA.1,acol⟩ ht
        entryOne oldBound l (Finset.mem_univ l)).1
    have lowAmp (l : Idx) : A*totalRatio τ t≤(lowBuy l).choose :=
      (smallRoom l).trans (min_le_left _ _)
    have lowDC (l : Idx) : (A*totalRatio τ t)*(lowBuy l).choose_spec.2.choose≤1 := by
      apply (le_div_iff₀ (lowBuy l).choose_spec.2.choose_spec.1).mp
      simpa only [one_div] using (smallRoom l).trans (min_le_right _ _)
    exact native_funded_grouped_mean_rooms
      (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg₀) (material:=material)
      (b:=b) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
      (ratios:=fun k : Fin bCount => prefixRatio t k.castSucc)
      (rp:=prefixRatio t (Fin.last bCount)) (rt:=totalRatio τ t) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (names:=names) (doors:=dsGap)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (J:=gradeHigh)
      (charge:=charge) (fund:=fund) (cap:=oldCap) (τ:=τ)
      chartDesc sectors ord frame frameOn refSmooth refImm nom regNom ontoNom fullNom regOpen readOpen
      padM compactPad inChartPad seenPad base pulseBelow
      Lbook aBook rBase ηRow haBook hrBase hrOne book hηRow
      j oneGrade (le_max_left _ _) (A/(base:ℝ)) B₀ low (div_pos hA.1 base.property) hl
      ⟨col,hc.le⟩ ⟨bill,hb⟩ ⟨ax,hx.le⟩ hist fees regular ranged outer layer solved hn hz
      hpre heightOk.1 elliptic.relative (fun centers => (first centers).1)
      rates.1 rates.2.1 rates.2.2.1 rates.2.2.2 pulseOne eOne posCharge gain gainTol hGain
      starts components reads (fun l => axisAt l.val l.property)
      large (oldTau.trans τLate) τLate μLate polar axisRoom lowAmp lowDC baseRad eNamed saveNormal

#print axioms native_funded_room_history_result
#print axioms native_funded_rooms_from_tight_history



end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

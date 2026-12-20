import CriticalEmbedding.Installation.TerminalGroupedPointFitCore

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

open scoped Topology

include b rawSmooth in
/-- An observed model has a smooth original angular lift in one fixed sector. -/
theorem native_funded_grouped_point_germ
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key = fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) :
    let i := rg.chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    ∀ y∈w.observations,
      let x := (ag.chart i).symm (w.point y)
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
        j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧
        let gathered := fun t : Model => nominal j (liftY t)
        gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
          fderiv ℝ liftY y = ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).prod
            ((fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
              ((extChartAt IM (Tg.center j:M)).symm z)) key.1).prod
             (fderiv ℝ (fun t : Model => (speed ((ag.chart i).symm (w.point t))).val) y)) ∧
          (ContDiffOn ℝ ∞ liftY w.observations ∧ ∃ offset : HeldChartMark Model (n/20), liftY=(fun _ : Model => offset)+(roomLiftBase i w)) ∧
          ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
            Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
              (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
            ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
              (∀ σ : Str, gathered t σ=Uout (terminalModelShape material w fr t σ)) ∧
              Uout=CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
                names (ord j) (Nrm ((ag.chart i).symm (w.point t)))
                (sg.basis a ((ag.chart i).symm (w.point t)))
                (frame j ((ag.chart i).symm (w.point t))) := by
  classical
  intro i pair w fr y hy x
  let z₀ := w.point y
  let markAt := fun b₀ : M => registeredPhysicalPaidMark «D» raw b₀ (terminalWidth:ℝ) (speed b₀)
  have small : z₀∈Metric.ball (ag.chart i a) (rg.radius a/8) := hy
  have inRoom : z₀∈Metric.closedBall (ag.chart i a) (rg.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show rg.radius a/8≤rg.radius a by linarith [rg.positive a]) small)
  have hc := rg.supported a z₀ inRoom
  have observed : x∈ag.observationBody i := ⟨z₀,subset_tsupport _ (hc.2.1.trans_ne one_ne_zero),rfl⟩
  obtain ⟨seedMark,rep⟩ := nativeClosedAngleMark_onto (markAt x)
  have foot : seedMark.1=x := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  obtain ⟨j,sameBase,hchart,sector⟩ := sectors i x observed seedMark.2
  have inCore : seedMark∈Tg.core j := by
    change (seedMark.1,seedMark.2)∈Tg.core j
    rw [foot]
    exact interior_subset sector
  let c := (Tg.center j:M)
  let key := nativeLiftCoordinates (I:=IM) c seedMark
  have inK : key∈Tg.K j := ⟨seedMark,inCore,rfl⟩
  have hPaidMark : Tg.decode j key=markAt x :=
    (nativeLiftDecode_coordinates (I:=IM) c j.val.2.2 seedMark (Tg.source j seedMark inCore)).trans rep
  have invEq : ((ag.chart i).symm : Model→M) = ((extChartAt IM c).symm : Model→M) := by
    rw [←hchart,chartDesc j] <;> rfl
  have fw : (ag.chart i : M→Model) = (extChartAt IM c : M→Model) := by
    rw [←hchart,chartDesc j] <;> rfl
  have zRead : extChartAt IM c x=z₀ := by
    rw [←fw]
    exact (ag.chart i).right_inv (ug.patch_target i hc.1)
  have coordKey : key.1=z₀ := ((Tg.K_point j key inK).2.1.symm).trans
    ((congrArg (fun v : PaidMark n M lowerₚ upperₚ => extChartAt IM c v.1) hPaidMark).trans zRead)
  let footY := fun t : Model => (ag.chart i).symm (w.point t)
  let realPhase := fun (t : Model) (k : Fin (n/20)) =>
    masterSlowMap (fundedTorusAxis n) raw (footY t) k / (terminalWidth:ℝ)
  let radial := fun t : Model => (speed (footY t)).val
  have affine : ContDiff ℝ ∞ w.point := by
    change ContDiff ℝ ∞ (fun t : Model => center+(terminalWidth:ℝ) • t)
    exact contDiff_const.add (contDiff_id.const_smul _)
  have chartAtY := (ag.chart i).open_target.mem_nhds (ug.patch_target i hc.1)
  have slowReg := contMDiff_pi_module_iff.mp (masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth)
  have targetOfObs (t:Model) (ht:t∈w.observations) : w.point t∈(ag.chart i).target := by
    have smallT : w.point t∈Metric.ball (ag.chart i a) (rg.radius a/8) := ht
    have closedT : w.point t∈Metric.closedBall (ag.chart i a) (rg.radius a) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (show rg.radius a/8≤rg.radius a by linarith [rg.positive a]) smallT)
    exact ug.patch_target i (rg.supported a (w.point t) closedT).1
  have phaseAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ realPhase t := by
    apply contDiffAt_pi.mpr
    intro k
    exact ((((slowReg k).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (ag.smoothChart i))).contDiffOn.contDiffAt ((ag.chart i).open_target.mem_nhds ht)).comp t affine.contDiffAt).div_const _
  have phaseReg := phaseAt y (targetOfObs y hy)
  have phaseSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (innerData).pulsePhase :=
    (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have speedSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => (speed x).val) :=
    CriticalEmbedding.Coefficients.NativeStress.incomingPulseMark_smooth
      innerData columns initialRef prior validCols carry fields.1 phaseSmooth pulseWidth
  have radAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ radial t :=
    ((speedSmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i))).contDiffOn.contDiffAt
      ((ag.chart i).open_target.mem_nhds ht)).comp t affine.contDiffAt
  have radReg := radAt y (targetOfObs y hy)
  let θseed := fun k : Fin (n/20) => (seedMark.2.1 k : ℝ)
  let liftY := fun t : Model => (w.point t,θseed+(realPhase t-realPhase y),radial t)
  have hθ (k : Fin (n/20)) : (θseed k : Real.Angle)=(realPhase y k : Real.Angle) :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.1 k) rep
  have pulseAnchor : radial y=key.2.2 :=
    (congrArg (fun p : PaidMark n M lowerₚ upperₚ => (p.2.2:ℝ)) rep).symm
  have atCenter : liftY y=key := by
    apply Prod.ext coordKey.symm
    apply Prod.ext
    · change θseed+(realPhase y-realPhase y)=θseed
      rw [sub_self,add_zero]
    · exact pulseAnchor
  have liftAt (t:Model) (ht:w.point t∈(ag.chart i).target) : ContDiffAt ℝ ∞ liftY t :=
    affine.contDiffAt.prodMk
      ((contDiffAt_const.add ((phaseAt t ht).sub contDiffAt_const)).prodMk (radAt t ht))
  have hLift := liftAt y (targetOfObs y hy)
  have liftOnV : ContDiffOn ℝ ∞ liftY w.observations :=
    fun t ht => (liftAt t (targetOfObs t ht)).contDiffWithinAt
  let slowXY := fun z : Model => masterSlowMap (fundedTorusAxis n) raw ((ag.chart i).symm z)
  let dsXY := fderiv ℝ slowXY z₀
  let dx := (terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model
  have hp : HasFDerivAt w.point dx y := by
    change HasFDerivAt (fun t : Model => center+(terminalWidth:ℝ) • t) _ y
    apply (hasFDerivAt_const_add_iff center).2
    exact ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).hasFDerivAt
  have dsmooth : ContDiffAt ℝ ∞ slowXY z₀ :=
    (((masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i))).contDiffOn.contDiffAt chartAtY)
  have angleFun : realPhase=fun t => (terminalWidth:ℝ)⁻¹ • slowXY (w.point t) := by
    funext t k
    change _ / (terminalWidth:ℝ) = (terminalWidth:ℝ)⁻¹ * _
    exact div_eq_inv_mul _ _
  have cancel : (terminalWidth:ℝ)⁻¹ • (dsXY.comp dx)=dsXY := by
    apply ContinuousLinearMap.ext
    intro v
    change (terminalWidth:ℝ)⁻¹ • dsXY ((terminalWidth:ℝ) • v) = dsXY v
    rw [map_smul,smul_smul,inv_mul_cancel₀ terminalWidth.property.ne',one_smul]
  have dp : HasFDerivAt realPhase dsXY y := by
    rw [angleFun,←cancel]
    exact (((dsmooth.differentiableAt (by simp)).hasFDerivAt.comp y hp).const_smul (terminalWidth:ℝ)⁻¹)
  have da : HasFDerivAt (fun t => θseed+(realPhase t-realPhase y)) dsXY y :=
    (hasFDerivAt_const_add_iff θseed).2 ((hasFDerivAt_sub_const_iff (realPhase y)).2 dp)
  have dY : fderiv ℝ liftY y = dx.prod (dsXY.prod (fderiv ℝ radial y)) :=
    (hp.prodMk (da.prodMk ((radReg.differentiableAt (by simp)).hasFDerivAt))).fderiv
  have dsRead : dsXY = fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
      ((extChartAt IM (Tg.center j:M)).symm z)) key.1 := by
    change fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw ((ag.chart i).symm z)) z₀ = _
    rw [invEq,coordKey]
  have onChart : liftY y∈Tg.smoothDomain j := by
    rw [atCenter]
    exact Tg.K_subset_smoothDomain j inK
  have guard : ∀ᶠ t in 𝓝 y,liftY t∈Tg.smoothDomain j :=
    hLift.continuousAt ((Tg.smoothDomain_open j).mem_nhds onChart)
  have gatheredSmooth : ContDiffAt ℝ ∞ (fun t : Model=>nominal j (liftY t)) y :=
    ((regOpen j).contDiffAt ((Tg.smoothDomain_open j).mem_nhds onChart)).comp y hLift
  have decodedY (t : Model) : Tg.decode j (liftY t)=markAt (footY t) := by
    apply Prod.ext (congrFun invEq (w.point t)).symm
    apply Prod.ext
    · funext k
      change ((θseed k+(realPhase t k-realPhase y k) : ℝ) : Real.Angle)=(realPhase t k : Real.Angle)
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,hθ k]
      abel
    · change projIcc lowerₚ upperₚ _ (speed (footY t)).val=speed (footY t)
      rw [projIcc_val]
  have transport {v₀ v₁ : PaidMark n M lowerₚ upperₚ} (eq : v₀=v₁)
      (h₀ : v₀.1∈(extChartAt IM c).source) (h₁ : v₁.1∈(extChartAt IM c).source) :
      fullMarkRead v₀ (ord j) (frame j v₀.1) h₀ = fullMarkRead v₁ (ord j) (frame j v₁.1) h₁ := by
    subst v₁
    rfl
  have readModel := native_funded_model_on_material_mark
    («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (names:=names) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    material a c center start invEq solved strong ranged marked
  refine ⟨j,key,liftY,sameBase,hchart,inK,hPaidMark,atCenter,hLift,?_⟩
  intro gathered
  have translated : ∃ offset : HeldChartMark Model (n/20),
      liftY=(fun _ : Model => offset)+(roomLiftBase i w) := by
    refine ⟨(0,θseed-realPhase y,0),?_⟩
    funext t
    change (w.point t,θseed+(realPhase t-realPhase y),radial t)=
      (0+w.point t,(θseed-realPhase y)+realPhase t,0+radial t)
    exact Prod.ext (zero_add _).symm (Prod.ext (by abel) (zero_add _).symm)
  refine ⟨congrArg (nominal j) atCenter,gatheredSmooth,by simpa only [dsRead] using dY,⟨liftOnV,translated⟩,?_⟩
  filter_upwards [guard] with t ht
  have inTarget : w.point t∈(extChartAt IM c).target := ht.2
  let otherFoot := (extChartAt IM c).symm (w.point t)
  have sameMark : Tg.decode j (liftY t)=markAt otherFoot :=
    (decodedY t).trans (congrArg markAt (congrFun invEq (w.point t)))
  have pulseIn : (liftY t).2.2∈Icc lowerₚ upperₚ := (speed (footY t)).property
  have v := readOpen j (liftY t) ht pulseIn
  have same := transport sameMark ((extChartAt IM c).map_target ht.2)
    ((extChartAt IM c).map_target inTarget)
  obtain ⟨Uout,hU,hName⟩ := (readModel t inTarget).2 (ord j) (frame j otherFoot)
  have eq := (v.trans same).trans hU.symm
  refine ⟨ht,pulseIn,decodedY t,Uout,fun σ => DFunLike.congr_fun eq σ,?_⟩
  exact hName.trans (congrArg (fun v : M =>
    CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
      names (ord j) (Nrm v) (sg.basis a v) (frame j v))
    (congrFun invEq (w.point t))).symm

#print axioms native_funded_grouped_point_germ

include b rawSmooth in
/-- The actual observed model and its smooth same-sector reading have the
same derivative on the true row kernel, through the same output isometry. -/
theorem native_funded_grouped_kernel_jet
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (ontoNom : ∀ j key, key∈Tg.K j → Surjective (nominal j key))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key = fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) (metric : Model → Str ≃L[ℝ] StrongDual ℝ Str) :
    let i := rg.chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    let model := terminalModelShape material w fr
    (∀ y∈w.observations, ∀ v:Str, v≠0 → 0<metric y v v) →
    (∀ y∈w.observations, DifferentiableAt ℝ model y) →
    ∀ y∈w.observations,
      let x := (ag.chart i).symm (w.point y)
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
        j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧
        let gathered := fun t : Model => nominal j (liftY t)
        gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
          (∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
            Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
              (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
            ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
              ∀ σ : Str, gathered t σ=Uout (model t σ)) ∧
          Surjective (model y) ∧
          ∃ Lout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
            gathered y=Lout.toContinuousLinearEquiv.toContinuousLinearMap.comp (model y) ∧
              ∀ t σ, σ∈(model y).ker → fderiv ℝ gathered y t σ=Lout (fderiv ℝ model y t σ) := by
  classical
  intro i pair w fr model positive modelDiff y hy x
  obtain ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,reading⟩ :=
    native_funded_grouped_point_germ (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg)
      (material:=material) (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      (names:=names) (doors:=doors) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      chartDesc sectors ord frame nominal regOpen readOpen solved strong ranged marked a center start y hy
  let gathered := fun t : Model => nominal j (liftY t)
  obtain ⟨atKey,smoothGathered,_,_,nearNamed⟩ := reading
  have «near» : ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
      Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
        (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
      ∃ Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame,
        ∀ σ : Str, gathered t σ=Uout (model t σ) := by
    filter_upwards [nearNamed] with t ht
    obtain ⟨U,eq,_⟩ := ht.2.2.2
    exact ⟨ht.1,ht.2.1,ht.2.2.1,U,eq⟩
  obtain ⟨Lout,readAt⟩ := «near».self_of_nhds.2.2.2
  have ontoGathered : Surjective (gathered y) := by
    rw [show gathered y=nominal j key from atKey]
    exact ontoNom j key hk
  have ontoModel : Surjective (model y) := by
    intro v
    obtain ⟨σ,hσ⟩ := ontoGathered (Lout v)
    exact ⟨σ,Lout.injective ((readAt σ).symm.trans hσ)⟩
  have maps : ∀ᶠ t in 𝓝 y, ∃ U : CriticalEmbedding.E qFrame ≃L[ℝ] CriticalEmbedding.E qFrame,
      ∀ σ : Str, gathered t σ=U (model t σ) := by
    filter_upwards [«near»] with t ht
    obtain ⟨U,hU⟩ := ht.2.2.2
    exact ⟨U.toContinuousLinearEquiv,hU⟩
  obtain ⟨L,readL,readKernel⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_kernel_jet_of_local_output_maps
      (metric y) (positive y hy) model gathered y (modelDiff y hy)
      (smoothGathered.differentiableAt (by simp)) ontoModel maps
  have agree (v : CriticalEmbedding.E qFrame) : L v=Lout v := by
    obtain ⟨σ,rfl⟩ := ontoModel v
    exact (readL σ).symm.trans (readAt σ)
  refine ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,atKey,smoothGathered,
    «near»,ontoModel,Lout,?_,?_⟩
  · exact ContinuousLinearMap.ext (fun σ => readAt σ)
  · exact fun t σ hσ => (readKernel t σ hσ).trans (agree _)

#print axioms native_funded_grouped_kernel_jet

include b rawSmooth in
theorem native_funded_grouped_paid_jet
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x:M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (frameReg : ∀ j k, ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j))
    (readOpen : ∀ j key (hk : key∈Tg.smoothDomain j) (_hpulse : key.2.2∈Icc lowerₚ upperₚ),
      nominal j key=fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1)
        ((extChartAt IM (Tg.center j:M)).map_target hk.2))
    (Kname qRad : ℝ) (nomPrice : ∀ j key,key∈Tg.K j → ‖fderiv ℝ (nominal j) key‖≤Kname)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h, tsupport (d h)⊆interior {x | χ h x=1})
    (a : M) (ha : a∈rg.centers) (center : Model) (start : Local)
    (ratio : τ=(terminalWidth:ℝ)/(pulseWidth:ℝ)) :
    let capU := native_named_room_output_radius (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg)
      (sg:=sg) (names:=names) chartDesc ord frame frameReg refSmooth refImm
    let i := rg.chart a
    let pair := groupedWF a center start
    let w := pair.1
    let model := terminalModelShape material w pair.2
    let preRad := fun z : Model => (speed ((ag.chart i).symm z)).val
    let radial := fun t : Model => preRad (w.point t)
    let fee := Kname*((terminalWidth:ℝ)+τ*qRad)
    (terminalWidth:ℝ)≤capU.choose →
    JetBudget 1 pulseWidth (ag.chart i).target (Metric.closedBall (ag.chart i a) (rg.radius a/8)) preRad qRad →
    (∀ y∈w.observations,DifferentiableAt ℝ model y) →
    ∀ y∈w.observations, let x := (ag.chart i).symm (w.point y)
    ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20)) (liftY : Model→HeldChartMark Model (n/20)),
    let named := fun z : Model => let foot := (ag.chart i).symm z
      CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord j) (Nrm foot) (sg.basis a foot) (frame j foot)
    let chartRead := fun z : Model => (named z).toContinuousLinearEquiv.toContinuousLinearMap
    let action := fun t : Model => chartRead (w.point t)
    let gathered := fun t : Model => nominal j (liftY t)
    let dAngles := fderiv ℝ (fun z : Model => masterSlowMap (fundedTorusAxis n) raw
      ((extChartAt IM (Tg.center j:M)).symm z)) key.1
    let frozen := (0 : Model→L[ℝ]Model).prod (dAngles.prod (0 : Model→L[ℝ]ℝ))
    let Dfast := (fderiv ℝ (nominal j) key).comp frozen
    j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ key∈Tg.K j ∧
    Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
    liftY y=key ∧ ContDiffAt ℝ ∞ liftY y ∧ (ContDiffOn ℝ ∞ liftY w.observations ∧ ∃ offset : HeldChartMark Model (n/20), liftY=(fun _ : Model => offset)+(roomLiftBase i w)) ∧
    gathered y=nominal j key ∧ ContDiffAt ℝ ∞ gathered y ∧
    ContDiffAt ℝ ∞ action y ∧ ContDiffOn ℝ ∞ action w.observations ∧ ‖fderiv ℝ action y‖≤1 ∧
    (∃ O : Set Model, IsOpen O ∧ y∈O ∧ EqOn gathered (fun t => (action t).comp (model t)) O ∧
      ∀ t∈O,liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
        Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
          (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t)))) ∧
    fderiv ℝ liftY y=((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).prod
        (dAngles.prod (fderiv ℝ radial y)) ∧
    ‖fderiv ℝ radial y‖≤τ*qRad ∧ ‖fderiv ℝ gathered y-Dfast‖≤fee ∧
    (∀ t σ,σ∈(model y).ker → fderiv ℝ gathered y t σ=action y (fderiv ℝ model y t σ)) ∧
    ∀ (current : Model→Shape) (ηRow : ℝ), DifferentiableAt ℝ current y →
      Dist.dist (physicalShapeJetAt current y) (physicalShapeJetAt model y)<2*ηRow →
      let test := fun t : Model => (action t).comp (current t)
      DifferentiableAt ℝ test y ∧
        Dist.dist (physicalShapeJetAt test y) (nominal j key,Dfast)<4*ηRow+fee ∧
        ∀ t σ,σ∈(current y).ker → fderiv ℝ test y t σ=action y (fderiv ℝ current y t σ) := by
  classical
  intro capU i pair w model preRad radial fee widthSmall radialBill modelDiff y hy x
  obtain ⟨j,key,liftY,baseAt,chartAt',hk,markAt,liftAt,smoothLift,reading⟩ :=
    native_funded_grouped_point_germ (Tg:=Tg) (ag:=ag) (ug:=ug) (rg:=rg) (sg:=sg)
      (material:=material) (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth)
      (names:=names) (doors:=doors) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      chartDesc sectors ord frame nominal regOpen readOpen solved strong ranged marked a center start y hy
  refine ⟨j,key,liftY,?_⟩
  intro named chartRead action gathered dAngles frozen Dfast
  obtain ⟨atKey,smoothGathered,dLift,liftCert,nearNamed⟩ := reading
  let dx := (terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model
  let dRad := fderiv ℝ radial y
  let dNom := fderiv ℝ (nominal j) key
  have dfLift : fderiv ℝ liftY y=dx.prod (dAngles.prod dRad) := dLift
  have inside : w.point y∈Metric.closedBall (ag.chart i a) (rg.radius a/8) :=
    Metric.ball_subset_closedBall (show w.point y∈Metric.ball (ag.chart i a) (rg.radius a/8) from hy)
  have chartZone : w.point y∈(ag.chart i).target := ug.patch_target i
    (rg.supported a (w.point y) (Metric.closedBall_subset_closedBall
      (show rg.radius a/8≤rg.radius a by linarith [rg.positive a]) inside)).1
  have pointJet : HasFDerivAt w.point dx y := by
    change HasFDerivAt (fun t : Model => center+(terminalWidth:ℝ) • t) _ y
    apply (hasFDerivAt_const_add_iff center).2
    exact ((terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model).hasFDerivAt
  have pointSmooth : ContDiff ℝ ∞ w.point := by
    change ContDiff ℝ ∞ (fun t : Model => center+(terminalWidth:ℝ) • t)
    exact contDiff_const.add (contDiff_id.const_smul _)
  have affineRead {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : Model→Y) (hd : DifferentiableAt ℝ F (w.point y)) :
      fderiv ℝ (fun t => F (w.point t)) y=(terminalWidth:ℝ) • fderiv ℝ F (w.point y) := by
    refine (hd.hasFDerivAt.comp y pointJet).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ F (w.point y) ((terminalWidth:ℝ) • v)=(terminalWidth:ℝ) • fderiv ℝ F (w.point y) v
    exact map_smul _ _ _
  obtain ⟨chartReg,chartFee⟩ := capU.choose_spec.2 a ha j baseAt terminalWidth widthSmall (w.point y) inside
  have actionSmooth : ContDiffAt ℝ ∞ action y := chartReg.comp y pointSmooth.contDiffAt
  have actionOn : ContDiffOn ℝ ∞ action w.observations := by
    intro t ht
    have inPad : w.point t∈Metric.closedBall (ag.chart i a) (rg.radius a/8) :=
      Metric.ball_subset_closedBall (show w.point t∈Metric.ball (ag.chart i a) (rg.radius a/8) from ht)
    have here := (capU.choose_spec.2 a ha j baseAt terminalWidth widthSmall (w.point t) inPad).1
    exact (here.comp t pointSmooth.contDiffAt).contDiffWithinAt
  have actionPrice : ‖fderiv ℝ action y‖≤1 := by
    change ‖fderiv ℝ (fun t => chartRead (w.point t)) y‖≤1
    rw [affineRead chartRead (chartReg.differentiableAt (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property]
    exact chartFee
  have preRadReg : DifferentiableAt ℝ preRad (w.point y) :=
    (radialBill.1.contDiffAt ((ag.chart i).open_target.mem_nhds chartZone)).differentiableAt_one
  have pfee : (pulseWidth:ℝ)*‖fderiv ℝ preRad (w.point y)‖≤qRad := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using radialBill.2.2 1 le_rfl (w.point y) inside
  have radPrice : ‖dRad‖≤τ*qRad := by
    change ‖fderiv ℝ (fun t => preRad (w.point t)) y‖≤τ*qRad
    rw [affineRead preRad preRadReg,norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property,ratio]
    calc
      _ = ((terminalWidth:ℝ)/(pulseWidth:ℝ))*((pulseWidth:ℝ)*‖fderiv ℝ preRad (w.point y)‖) := by
        field_simp [pulseWidth.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pfee (div_nonneg terminalWidth.property.le pulseWidth.property.le)
  have nearRead : ∀ᶠ t in 𝓝 y, liftY t∈Tg.smoothDomain j ∧ (liftY t).2.2∈Icc lowerₚ upperₚ ∧
      Tg.decode j (liftY t)=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point t))
        (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point t))) ∧
      gathered t=(action t).comp (model t) := by
    filter_upwards [nearNamed] with t ht
    obtain ⟨Ut,readUt,nameUt⟩ := ht.2.2.2
    subst Ut
    exact ⟨ht.1,ht.2.1,ht.2.2.1,ContinuousLinearMap.ext (fun σ => readUt σ)⟩
  have whole : gathered =ᶠ[𝓝 y] fun t => (action t).comp (model t) := nearRead.mono (fun _ ht => ht.2.2.2)
  obtain ⟨O,subO,openO,atO⟩ := eventually_nhds_iff.mp nearRead
  have sameOn : EqOn gathered (fun t => (action t).comp (model t)) O := fun t h => (subO t h).2.2.2
  have unit : ‖action y‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul] using ((named (w.point y)).norm_map v).le
  let remainder := dx.prod ((0 : Model→L[ℝ](Fin (n/20)→ℝ)).prod dRad)
  have hg : DifferentiableAt ℝ (nominal j) (liftY y) := by
    rw [liftAt]
    exact ((regOpen j).contDiffAt ((Tg.smoothDomain_open j).mem_nhds
      (Tg.K_subset_smoothDomain j hk))).differentiableAt (by simp)
  have deriv : fderiv ℝ gathered y=dNom.comp (fderiv ℝ liftY y) := by
    simpa only [dNom,liftAt] using (hg.hasFDerivAt.comp y
      (smoothLift.differentiableAt (by simp)).hasFDerivAt).fderiv
  have split : fderiv ℝ gathered y-Dfast=dNom.comp remainder := by
    rw [deriv,dfLift]
    apply ContinuousLinearMap.ext
    intro v
    change dNom ((terminalWidth:ℝ) • v,(dAngles v,dRad v))-dNom (0,(dAngles v,0)) =
      dNom ((terminalWidth:ℝ) • v,(0,dRad v))
    rw [←map_sub]
    exact congrArg dNom (Prod.ext (sub_zero _) (Prod.ext (sub_self _) (sub_zero _)))
  have radNN : 0≤τ*qRad := (norm_nonneg dRad).trans radPrice
  have xprice : ‖dx‖≤(terminalWidth:ℝ) := by
    change ‖(terminalWidth:ℝ) • ContinuousLinearMap.id ℝ Model‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos terminalWidth.property]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le terminalWidth.property.le).trans_eq (mul_one _)
  have movePrice : ‖remainder‖≤(terminalWidth:ℝ)+τ*qRad := by
    simpa only [remainder,ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg dRad)] using
        (max_le (xprice.trans (le_add_of_nonneg_right radNN))
        (radPrice.trans (le_add_of_nonneg_left terminalWidth.property.le)))
  have kprice : ‖dNom‖≤Kname := nomPrice j key hk
  have fastError : ‖fderiv ℝ gathered y-Dfast‖≤fee := by
    rw [split]
    exact (dNom.opNorm_comp_le remainder).trans
      (mul_le_mul kprice movePrice (norm_nonneg remainder) ((norm_nonneg dNom).trans kprice))
  have kerModel := CriticalEmbedding.Installation.TerminalSampledShape.native_kernel_jet_of_output_germ
    model gathered action y (modelDiff y hy) (actionSmooth.differentiableAt (by simp)) whole
  refine ⟨baseAt,chartAt',hk,markAt,liftAt,smoothLift,liftCert,atKey,smoothGathered,actionSmooth,actionOn,actionPrice,
    ?_,dfLift,radPrice,fastError,kerModel,?_⟩
  · refine ⟨O,openO,atO,sameOn,?_⟩
    intro t ht
    exact ⟨(subO t ht).1,(subO t ht).2.1,(subO t ht).2.2.1⟩
  · intro current ηRow dCurrent gap test
    obtain ⟨dtest,priced,ker⟩ := CriticalEmbedding.Installation.TerminalSampledShape.native_changed_row_test_jet
      model gathered current action y Dfast ηRow fee (modelDiff y hy) dCurrent
      (actionSmooth.differentiableAt (by simp)) unit actionPrice whole gap fastError
    refine ⟨dtest,?_,ker⟩
    change Dist.dist (test y,fderiv ℝ test y) (nominal j key,Dfast)<4*ηRow+fee
    rw [←show gathered y=nominal j key from atKey]
    exact priced

#print axioms native_funded_grouped_paid_jet

/-- The final width, slope, smooth map and physical metric estimate of the same installation. -/
abbrev native_installed_stage_data (entry : ℝ) : Prop :=
  (terminalWidth:ℝ)≤1 ∧ 0<αt ∧ αt≤1 ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
    ∀ i, ∀ z ∈ tsupport (ag.cutoff i), ‖chartHistoryTensor g αt Fout (ag.chart i) z‖ ≤ entry

#print axioms native_installed_stage_data

/-- The actual funded-room conclusion, including one fixed selector before all updates. -/
abbrev native_funded_room_history_result
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (starts : Tg.ids → Model → Local) (j : ℕ) (ηRow r tol Kname qRad : ℝ)
    (high : ℕ → ℕ → ℝ) (fullPrice : Option (↥rg.centers → ℝ) := none) : Prop :=
    ∃ part : SmoothPartitionOfUnity (↥rg.centers) IM M (univ : Set M),
      (part.IsSubordinate (fun l => (ag.chart (rg.chart l.val)).source ∩
        (ag.chart (rg.chart l.val)) ⁻¹' Metric.ball (ag.chart (rg.chart l.val) l.val) (rg.radius l.val/8)) ∧
        ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x : M => Real.sqrt (part l x))) ∧
      (∀ x : M, ∑ l,part l x=1) ∧
      ∀ mOrd NOrd : ℕ,
      let Hu := high mOrd NOrd
      ∀ (centers : Tg.ids → Model) (l : ↥rg.centers),
      let i := rg.chart l.val
      let ctr := centers i
      let ep := ag.nativeCharts centers terminalWidth i
      let w := (groupedWF l.val ctr (starts i ctr)).1
      let fr := (groupedWF l.val ctr (starts i ctr)).2
      let V := w.observations
      let K := ep '' tsupport (part l)
      let f₀ := nativeReferenceMap ag centers terminalWidth Fout i
      let ef := terminalCarrierFrame w fr
      let gainF := terminalHeldStrength fr w.C
      let readCore := fun (met : Model → Str ≃L[ℝ] StrongDual ℝ Str)
          (Jg : Str ≃ₗ[ℝ] SymmetricSquare Model) =>
        ∀ (y : Model) (_ : y∈V) (j' : Tg.ids) (key : HeldChartMark Model (n/20))
          (hk : key∈Tg.K j') (_ : (Tg.center j':M)=(Tg.center i:M))
          (_ : (Tg.decode j' key).1=ep.symm y) (u v : Str),
          met y u v = stressMetricForm g (Tg.decode j' key).1
            ((originalChartTensorEquiv Jg (Tg.K_point j' key hk).1).symm u)
            ((originalChartTensorEquiv Jg (Tg.K_point j' key hk).1).symm v)
      ∃ metric : Model → Str ≃L[ℝ] StrongDual ℝ Str,
        ContDiffOn ℝ ∞ (fun y => (metric y).toContinuousLinearMap) V ∧
        (∀ y∈V,∀ v : Str,v≠0 → 0<metric y v v) ∧
        ∀ rawForce : Model → StrongDual ℝ Str,ContDiffOn ℝ ∞ rawForce V →
        let force := fun y => part l (ep.symm y) • rawForce y
        ∃ (old : NormalMeanChart Str qFrame Fout ep ((terminalWidth:ℝ)*αt)) (pad : ℝ),
          0<pad ∧ thickening pad K⊆old.domain ∧ V⊆old.domain ∧ old.domain⊆V ∧
          old.support=K ∧ old.stress=material ∧ old.metric=metric ∧ readCore old.metric old.stress ∧ old.forcing=force ∧
          old.frame=(fun y => (ef y).comp (gainF y)) ∧ old.row=physicalMaterialShapeRow material αt f₀ ef gainF ∧
          EqOn old.row (terminalPhysicalShape material w fr) V ∧
          EqOn (fun y => old.row y-terminalModelShape material w fr y)
            (fun y => terminalTensorStressRead material (shapeResidual w fr y)) V ∧
          (let lowJet := ∀ (_ : 1≤j) x∈V,
            DifferentiableAt ℝ (terminalModelShape material w fr) x ∧
            Dist.dist (physicalShapeJetAt old.row x) (physicalShapeJetAt (terminalModelShape material w fr) x) ≤
              ‖terminalTensorStressRead (q:=qFrame) material‖*tol
           match fullPrice with
           | none => lowJet
           | some price => lowJet ∧ Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet
               j V αt f₀ (price l)) ∧
        ∃ (sectorAt : (y:Model) → y∈V → Tg.ids)
          (keyAt : (y:Model) → y∈V → HeldChartMark Model (n/20))
          (liftAtChart : (y:Model) → y∈V → Model → HeldChartMark Model (n/20)),
        ((∀ (y:Model) (hy:y∈V),
          (sectorAt y hy).val.1=i.val.1 ∧ ag.chart (sectorAt y hy)=ag.chart i ∧
          keyAt y hy∈Tg.K (sectorAt y hy) ∧
          Tg.decode (sectorAt y hy) (keyAt y hy)=registeredPhysicalPaidMark «D» raw
            ((ag.chart i).symm (w.point y)) (terminalWidth:ℝ)
            (speed ((ag.chart i).symm (w.point y))) ∧
          liftAtChart y hy y=keyAt y hy ∧ (ContDiffOn ℝ ∞ (liftAtChart y hy) V ∧ ∃ offset : HeldChartMark Model (n/20), liftAtChart y hy=(fun _ : Model=>offset)+(roomLiftBase i w))) ∧
          (∀ (Jraw : ℕ), (Jraw+1)+1≤NOrd → ∀ (Kbuf : Set Model), IsCompact Kbuf → Kbuf⊆V →
          ∃ Kraw : ℝ, 1≤Kraw ∧
          ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag centers terminalWidth‖≤r →
          ∀ (β : ℝ),0<β → β≤1 → 2*β≤ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM)(M:=M),
          let pair := smoothedCorrectionPair mOrd ((terminalWidth:ℝ)*β) ag.part ag.chart ag.cutoff state.position D₀
          let Fbar := installedPosition Fout pair.1 ((terminalWidth:ℝ)*αt)
          let fbar := nativeReferenceMap ag centers terminalWidth Fbar i
          let moved := carrierTransportedFrame f₀ fbar ef
          let cur := physicalMaterialShapeRow material αt fbar moved gainF
          ∀ (x:Model) (hx:x∈V),
          let test := fun t : Model => ((roomNamedAction ord frame l.val i w (sectorAt x hx)) t).comp (cur t)
          ∀ k,1≤k → k≤Jraw+1 → ∀ y∈Kbuf, β^k*‖iteratedFDeriv ℝ k
              (fun t : Model => (liftAtChart x hx t,(test t,fderiv ℝ test t))) y‖≤Kraw)) ∧
        ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag centers terminalWidth‖≤r →
        ∀ (b₀ : ℝ),0<b₀ → b₀≤1 → 2*b₀≤ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM) (M:=M),
        let pair := smoothedCorrectionPair mOrd ((terminalWidth:ℝ)*b₀) ag.part ag.chart ag.cutoff state.position D₀
        let Fbar := installedPosition Fout pair.1 ((terminalWidth:ℝ)*αt)
        let fbar := nativeReferenceMap ag centers terminalWidth Fbar i
        let moved := carrierTransportedFrame f₀ fbar ef
        ∃ upd : NormalMeanChart Str qFrame Fbar ep ((terminalWidth:ℝ)*αt),
          V⊆upd.domain ∧ upd.domain⊆old.domain ∧ upd.support=old.support ∧
          upd.stress=old.stress ∧ upd.metric=old.metric ∧ readCore upd.metric upd.stress ∧ upd.forcing=old.forcing ∧
          upd.frame=(fun y => (moved y).comp (gainF y)) ∧ upd.row=physicalMaterialShapeRow material αt fbar moved gainF ∧
          ∀ (x:Model) (hx:x∈V), (‖upd.row x-old.row x‖<ηRow ∧ ‖fderiv ℝ upd.row x-fderiv ℝ old.row x‖<ηRow) ∧
            (∀ d≤NOrd,b₀^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (αt⁻¹ • (fbar-f₀))) x‖≤Hu) ∧
            (∀ _ : 1≤j, Dist.dist (physicalShapeJetAt upd.row x)
              (physicalShapeJetAt (terminalModelShape material w fr) x)<2*ηRow ∧
              ∃ (gidx:Tg.ids) (key:HeldChartMark Model (n/20)) (liftY:Model→HeldChartMark Model (n/20)),
              let named := fun t : Model => let foot := (ag.chart i).symm (w.point t)
                CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
                  names (ord gidx) (Nrm foot) (sg.basis l.val foot) (frame gidx foot)
              let action := fun t : Model => (named t).toContinuousLinearEquiv.toContinuousLinearMap
              let test := fun t : Model => (action t).comp (upd.row t)
              let β := fderiv ℝ (fun z₀ : Model => masterSlowMap (fundedTorusAxis n) raw
                ((extChartAt IM (Tg.center gidx:M)).symm z₀)) key.1
              let fast := (fderiv ℝ (nom gidx) key).comp
                ((0 : Model→L[ℝ]Model).prod (β.prod (0 : Model→L[ℝ]ℝ)))
              gidx=sectorAt x hx ∧ key=keyAt x hx ∧ liftY=liftAtChart x hx ∧
              gidx.val.1=i.val.1 ∧ ag.chart gidx=ag.chart i ∧ key∈Tg.K gidx ∧
              Tg.decode gidx key=registeredPhysicalPaidMark «D» raw ((ag.chart i).symm (w.point x))
                (terminalWidth:ℝ) (speed ((ag.chart i).symm (w.point x))) ∧
              liftY x=key ∧ ContDiffOn ℝ ∞ liftY V ∧ ContDiffOn ℝ ∞ test V ∧
              DifferentiableAt ℝ test x ∧
              (∀ d₀ σ,σ∈(upd.row x).ker →
                fderiv ℝ test x d₀ σ=action x (fderiv ℝ upd.row x d₀ σ)) ∧
              (∀ ρCell δCell:ℝ,4*ηRow+Kname*((terminalWidth:ℝ)+τ*qRad)≤min ρCell δCell →
                ‖test x-nom gidx key‖<min ρCell δCell ∧ ‖fderiv ℝ test x-fast‖<ρCell) ∧
              ContDiffOn ℝ ∞ (fun t : Model => (liftY t,(test t,fderiv ℝ test t))) V ∧
              ∀ y∈V,Surjective (test y) ∧
                (∀ v : Str,upd.row y v=(named y).symm (test y v)) ∧
                ∀ (h : Model) (v : Str),v∈(test y).ker →
                  fderiv ℝ upd.row y h v=(named y).symm (fderiv ℝ test y h v))


end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

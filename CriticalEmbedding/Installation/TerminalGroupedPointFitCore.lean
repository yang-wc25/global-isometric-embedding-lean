import CriticalEmbedding.Installation.TerminalGroupedNominal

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

/-- Name the existing funded window and its actual measured frame. -/
abbrev native_funded_window_frame (a : M) (center : Model) (start : Local) :=
  let i := rooms.chart a
  let w₀ := funded i center start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  (w, actualFrame a i w)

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

theorem native_grouped_nominal_derivative_price
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (regOpen : ∀ j, ContDiffOn ℝ ∞ (nominal j) (Tg.smoothDomain j)) :
    ∃ Kname : ℝ, 0≤Kname ∧ ∀ j key, key∈Tg.K j → ‖fderiv ℝ (nominal j) key‖≤Kname := by
  classical
  choose per bound using fun j => (Tg.compactK j).exists_bound_of_continuousOn
    (((regOpen j).fderiv_of_isOpen (Tg.smoothDomain_open j) (m:=0) (by simp)).continuousOn.mono
      (Tg.K_subset_smoothDomain j))
  let Kname : ℝ := ∑ j:Tg.ids,max 0 (per j)
  refine ⟨Kname,Finset.sum_nonneg (fun j _ => le_max_left 0 (per j)),?_⟩
  intro j key hk
  exact (bound j key hk).trans ((le_max_right 0 (per j)).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (per k)) (Finset.mem_univ j)))

/-- The price and cap cover all requested derivative orders for the same incoming physical mark. -/
theorem native_grouped_incoming_radial_price_through (Jrad : ℕ)
    (pad : M → Set Model)
    (compact : ∀ i:Tg.ids, IsCompact (pad i.val.1))
    (inChart : ∀ i:Tg.ids, pad i.val.1 ⊆ (ag.chart i).target)
    (seen : ∀ i:Tg.ids, tsupport (ag.cutoff i) ⊆ pad i.val.1)
    (φ : M → ℝ) (phaseReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (weight : Fin 4 → M → ℝ) (weightReg : ∀ k, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight k))
    (weightBound : ∀ k x, |weight k x|≤1) :
    ∃ qRad : ℝ, 0<qRad ∧ ∃ rRad : ℝ, 0<rRad ∧ rRad≤1 ∧
      ∀ (base pulse : Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤rRad → (pulse:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' 4), data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
        (validAt : cols.Valid (n:=n) data F) (carried : Carries (n:=n) F st)
        (i : Tg.ids) (S : Set Model), S⊆tsupport (ag.cutoff i) →
        let mark := incomingPulseMark data cols F st validAt carried pulse
        ∀ h≤Jrad, JetBudget h pulse (ag.chart i).target S (fun y => (mark ((ag.chart i).symm y)).val) qRad := by
  classical
  obtain ⟨qRad,hq,useWeight⟩ := incoming_radial_jet_prices 4 Jrad ag.chart ag.smoothChart
    (fun i => pad i.val.1) (fun i => (ag.chart i).target) compact (fun i => (ag.chart i).open_target)
    inChart (fun _ => Subset.rfl) φ phaseReg
  obtain ⟨rRad,hr,one,read⟩ := useWeight weight weightReg weightBound
  refine ⟨qRad,hq,rRad,hr,one,?_⟩
  intro base pulse small below N m' data hw hp cols F st validAt carried i S hS
  have obs : S ⊆ (ag.chart i).target ∩ pad i.val.1 := by
    intro y hy
    have hpad := seen i (hS hy)
    exact ⟨inChart i hpad,hpad⟩
  have full := read base pulse small below data hw hp cols F st validAt carried i
    (ag.chart i).target S (ag.chart i).open_target Subset.rfl obs
  intro h hh
  exact ⟨full.1.of_le (by exact_mod_cast hh),full.2.1,
    fun k hk y hy => full.2.2 k (hk.trans hh) y hy⟩

theorem native_grouped_incoming_radial_price
    (pad : M → Set Model)
    (compact : ∀ i:Tg.ids, IsCompact (pad i.val.1))
    (inChart : ∀ i:Tg.ids, pad i.val.1 ⊆ (ag.chart i).target)
    (seen : ∀ i:Tg.ids, tsupport (ag.cutoff i) ⊆ pad i.val.1)
    (φ : M → ℝ) (phaseReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (weight : Fin 4 → M → ℝ) (weightReg : ∀ k, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight k))
    (weightBound : ∀ k x, |weight k x|≤1) :
    ∃ qRad : ℝ, 0<qRad ∧ ∃ rRad : ℝ, 0<rRad ∧ rRad≤1 ∧
      ∀ (base pulse : Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤rRad → (pulse:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' 4), data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' 4) (F : M → CriticalEmbedding.E N) (st : State M N)
        (validAt : cols.Valid (n:=n) data F) (carried : Carries (n:=n) F st)
        (i : Tg.ids) (S : Set Model), S⊆tsupport (ag.cutoff i) →
        let mark := incomingPulseMark data cols F st validAt carried pulse
        JetBudget 1 pulse (ag.chart i).target S (fun y => (mark ((ag.chart i).symm y)).val) qRad := by
  obtain ⟨qRad,hq,rRad,hr,one,read⟩ :=
    native_grouped_incoming_radial_price_through (Tg:=Tg) (ag:=ag) 1
      pad compact inChart seen φ phaseReg weight weightReg weightBound
  refine ⟨qRad,hq,rRad,hr,one,?_⟩
  intro base pulse small below N m' data hw hp cols F st validAt carried i S hS
  exact read base pulse small below data hw hp cols F st validAt carried i S hS 1 le_rfl

#print axioms native_grouped_nominal_derivative_price
#print axioms native_grouped_incoming_radial_price_through
#print axioms native_grouped_incoming_radial_price

include b rawSmooth in
/-- Every observation of the actual funded room has an equal full packet core,
with the output isometry supplied by that same performed model. -/
theorem native_funded_grouped_point_fit
    (chartDesc : ∀ j : Tg.ids, ag.chart j = (chartAt Model (Tg.center j:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (sectors : ∀ (i : Tg.ids) x, x∈ag.observationBody i →
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
        ∃ j : Tg.ids, j.val.1=i.val.1 ∧ ag.chart j=ag.chart i ∧ (x,v)∈interior (Tg.core j))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nominal : Tg.ids → HeldChartMark Model (n/20) → Shape)
    (full : ∀ j key (hk : key∈Tg.K j), nominal j key =
      fullMarkRead (Tg.decode j key) (ord j) (frame j (Tg.decode j key).1) (Tg.K_point j key hk).1)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε) (strong : 1≤strength)
    (ranged : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x=1})
    (a : M) (center : Model) (start : Local) (bound : ℝ) (hbound : 0≤bound) :
    let i := rg.chart a
    let pair := groupedWF a center start
    let w := pair.1
    let fr := pair.2
    ∀ y ∈ w.observations,
      let x := (ag.chart i).symm (w.point y)
      let actual := terminalModelShape material w fr y
      ∃ (j : Tg.ids) (key : HeldChartMark Model (n/20))
        (Uout : CriticalEmbedding.E qFrame ≃ₗᵢ[ℝ] CriticalEmbedding.E qFrame),
        j.val.1=i.val.1 ∧ key∈Tg.K j ∧
        Tg.decode j key=registeredPhysicalPaidMark «D» raw x (terminalWidth:ℝ) (speed x) ∧
        Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual=nominal j key ∧
        ‖Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual-nominal j key‖≤bound := by
  classical
  intro i pair w fr y hy x actual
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
  have hyC : z₀∈(extChartAt IM c).target := coordKey ▸ Tg.K_target j key inK
  let x' := (extChartAt IM c).symm z₀
  have paid' : Tg.decode j key=markAt x' := hPaidMark.trans (congrArg markAt (congrFun invEq z₀))
  have transport {v₀ v₁ : PaidMark n M lowerₚ upperₚ} (eq : v₀=v₁)
      (h₀ : v₀.1∈(extChartAt IM c).source) (h₁ : v₁.1∈(extChartAt IM c).source) :
      fullMarkRead v₀ (ord j) (frame j v₀.1) h₀ = fullMarkRead v₁ (ord j) (frame j v₁.1) h₁ := by
    subst v₁
    rfl
  obtain ⟨_,allOutputs⟩ := native_funded_model_on_material_mark
    («ι»:=Tg.ids) (atlas:=ag) (U:=ug) (rooms:=rg) (seeds:=sg)
    (b:=b) (hh:=hh) (rawSmooth:=rawSmooth) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (names:=names) (doors:=doors) (core:=core)
    (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    material a c center start invEq solved strong ranged marked y hyC
  obtain ⟨Uout,actualRead,_⟩ := allOutputs (ord j) (frame j x')
  have same := transport paid' (Tg.K_point j key inK).1 ((extChartAt IM c).map_target hyC)
  have hit : Uout.toContinuousLinearEquiv.toContinuousLinearMap.comp actual=nominal j key :=
    actualRead.trans (same.symm.trans (full j key inK).symm)
  refine ⟨j,key,Uout,sameBase,inK,hPaidMark,hit,?_⟩
  rw [hit,sub_self,norm_zero]
  exact hbound

#print axioms native_funded_window_frame
#print axioms native_funded_grouped_point_fit
open GlobalEmbedding.NormalPolar CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P04

/-- The two retained normal bases have smooth mutual coefficients on
their common physical room, read through the same registered graph. -/
theorem native_room_weak_change_entry_smooth
    (a : M) (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (k l : Rnormal) :
    ContMDiffOn IM 𝓘(ℝ,ℝ) ∞ (fun x => inner ℝ (next x (EuclideanSpace.basisFun Rnormal ℝ k))
      (sg.basis a x (EuclideanSpace.basisFun Rnormal ℝ l))) (W ∩ referencePolarPatch f (rg.frame a)) := by
  let Ω := W ∩ referencePolarPatch f (rg.frame a)
  let ek := EuclideanSpace.basisFun Rnormal ℝ k
  let el := EuclideanSpace.basisFun Rnormal ℝ l
  let idx := names.symm (.inr (.inr l))
  let vq := EuclideanSpace.basisFun (Fin qFrame) ℝ idx
  let J₀ := inventoryGraphCoordinates «D» h₇
  let inc := (graphLeft (2*n-1) (bCount+1)).toContinuousLinearMap
  let newN := fun x => normalSpace (I:=IM) u x
  let pol := fun x => actualPolarOperator (newN x).starProjection (Nrm x).starProjection
  let rr := graphRegisteredResidual innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  let placed := fun x : M => J₀ (inc (pol x (next x ek).val))
  have polReg : ContMDiffOn IM 𝓘(ℝ,Amb →L[ℝ] Amb) ∞ pol Ω :=
    contMDiffOn_actualPolarOperator IM _ _ Ω
      (smooth_immersion_normal_projection (I:=IM) u place.smooth place.immersive).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f refSmooth refImm).contMDiffOn (fun x _ => place.door x)
  have nextPlaced : ContMDiffOn IM 𝓘(ℝ,Target) ∞ placed Ω :=
    J₀.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (inc.contMDiff.comp_contMDiffOn (polReg.clm_apply ((nextReg k).mono Set.inter_subset_left)))
  have oldReg : ContMDiffOn IM 𝓘(ℝ,Target) ∞ (fun x => (sg.critical a x vq).val) Ω :=
    (sg.regular a idx).mono Set.inter_subset_right
  have placedAt (x : M) : placed x=J₀ (rr x (next x ek)).val := by
    dsimp only [placed,rr]
    rw [graphRegisteredResidual_apply]
    change J₀ (inc (actualPolarOperator (newN x).starProjection (Nrm x).starProjection (next x ek).val)) =
      J₀ (inc (actualNormalPolarEquiv (newN x) (Nrm x) (place.door x) (next x ek)).val)
    rw [← actualNormalPolarEquiv_operator (newN x) (Nrm x) (place.door x)]
  have oldAt (x : M) : (sg.critical a x vq).val=J₀ (rr x (sg.basis a x el)).val :=
    (sg.critical_read a x vq).trans (congrArg (fun v => J₀ v) (sg.horizontal_read a x l))
  have pairing := (contDiff_inner (𝕜:=ℝ) (E:=Target) (n:=∞)).contMDiff.comp_contMDiffOn
    (nextPlaced.prodMk_space oldReg)
  apply pairing.congr
  intro x _
  change inner ℝ (next x ek) (sg.basis a x el)=inner ℝ (placed x) (sg.critical a x vq).val
  rw [placedAt,oldAt,J₀.inner_map_map]
  exact ((rr x).inner_map_map _ _).symm

theorem native_room_weak_change_smooth
    (a : M) (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let E₁ := CriticalEmbedding.E ((2*n-1)-n)
    ContMDiffOn IM 𝓘(ℝ,E₁ →L[ℝ] E₁) ∞
      (fun x => ((sg.basis a x).trans (next x).symm).toContinuousLinearEquiv.toContinuousLinearMap)
      (W ∩ referencePolarPatch f (rg.frame a)) := by
  classical
  intro E₁
  let eh := EuclideanSpace.basisFun Rnormal ℝ
  let Ω := W ∩ referencePolarPatch f (rg.frame a)
  let ak := fun x => ((sg.basis a x).trans (next x).symm).toContinuousLinearEquiv.toContinuousLinearMap
  have entry (x : M) (k l : Rnormal) : (ak x (eh l)) k=inner ℝ (next x (eh k)) (sg.basis a x (eh l)) := by
    rw [← EuclideanSpace.basisFun_inner (ak x (eh l)) k]
    change inner ℝ (eh k) ((next x).symm (sg.basis a x (eh l)))=_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      ((next x).inner_map_map (eh k) ((next x).symm (sg.basis a x (eh l)))).symm
  have colReg (l : Rnormal) : ContMDiffOn IM 𝓘(ℝ,E₁) ∞ (fun x => ak x (eh l)) Ω := by
    have entries (k : Rnormal) : ContMDiffOn IM 𝓘(ℝ,ℝ) ∞ (fun x => (ak x (eh l)) k) Ω :=
      (native_room_weak_change_entry_smooth (sg:=sg) a W next nextReg refSmooth refImm k l).congr
        (fun x _ => entry x k l)
    have piReg : ContMDiffOn IM 𝓘(ℝ,Rnormal → ℝ) ∞
        (fun x => (EuclideanSpace.equiv Rnormal ℝ) (ak x (eh l))) Ω :=
      fun x hx => contMDiffWithinAt_pi_module_iff.mpr (fun k => entries k x hx)
    exact ((EuclideanSpace.equiv Rnormal ℝ).symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn piReg).congr
      (fun x _ => ((EuclideanSpace.equiv Rnormal ℝ).symm_apply_apply _).symm)
  let synth (l : Rnormal) := ContinuousLinearMap.smulRightL ℝ E₁ E₁ (EuclideanSpace.proj l)
  have reg : ContMDiffOn IM 𝓘(ℝ,E₁ →L[ℝ] E₁) ∞ (fun x => ∑ l, synth l (ak x (eh l))) Ω :=
    contMDiffOn_finsetSum fun l _ => (synth l).contMDiff.comp_contMDiffOn (colReg l)
  apply reg.congr
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.sum_apply]
  change ak x v = ∑ l, v l • ak x (eh l)
  have eq := congrArg (fun w => ak x w) (eh.sum_repr v)
  simpa only [eh,EuclideanSpace.basisFun_repr,map_sum,map_smul] using eq.symm

theorem native_room_named_output_smooth
    (a : M) (ord' : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (W : Set M) (next : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nextReg : ∀ k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (next x (EuclideanSpace.basisFun Rnormal ℝ k)).val) W)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let Out := CriticalEmbedding.E qFrame
    ContMDiffOn IM 𝓘(ℝ,Out →L[ℝ] Out) ∞ (fun x =>
      (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names ord' (Nrm x) (sg.basis a x) (next x)).toContinuousLinearEquiv.toContinuousLinearMap)
      (W ∩ referencePolarPatch f (rg.frame a)) := by
  intro Out
  let E₀ := EuclideanSpace ℝ (Fin bCount ⊕ Unit)
  let E₁ := CriticalEmbedding.E ((2*n-1)-n)
  let v := WithLp.prodContinuousLinearEquiv 2 ℝ E₀ E₁
  let before := v.toContinuousLinearMap.comp
    (CriticalEmbedding.Installation.TerminalSampledShape.native_packet_order_split names).toContinuousLinearEquiv.toContinuousLinearMap
  let after := (CriticalEmbedding.Installation.TerminalSampledShape.native_packet_order_split ord').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp v.symm.toContinuousLinearMap
  have weakReg := native_room_weak_change_smooth (sg:=sg) a W next nextReg refSmooth refImm
  have middle := (ContinuousLinearMap.prodMapL ℝ E₀ E₀ E₁ E₁).contMDiff.comp_contMDiffOn
    ((contMDiffOn_const (c:=ContinuousLinearMap.id ℝ E₀)).prodMk_space weakReg)
  have whole := (contMDiffOn_const (c:=after)).clm_comp (middle.clm_comp (contMDiffOn_const (c:=before)))
  exact whole.congr (fun x _ => by apply ContinuousLinearMap.ext; intro z₀; rfl)

/-- One bound for the same finite room and frame family is chosen after
the actual seed, before the terminal scale is chosen. -/
theorem native_named_room_output_radius
    (chartDesc : ∀ i : Tg.ids, ag.chart i = (chartAt Model (Tg.center i:M)).restr
      (nativePhysicalFrameWindow (I:=IM) f i.val.1))
    (ord : Tg.ids → Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : Tg.ids → ∀ x:M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
    (frameReg : ∀ j k,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame j x (EuclideanSpace.basisFun Rnormal ℝ k)).val)
      (nativePhysicalFrameWindow (I:=IM) f j.val.1))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let change := fun (a:M) (j:Tg.ids) (z:Model) =>
      let x := (ag.chart (rg.chart a)).symm z
      (CriticalEmbedding.Installation.TerminalSampledShape.native_named_packet_change
        names (ord j) (Nrm x) (sg.basis a x) (frame j x)).toContinuousLinearEquiv.toContinuousLinearMap
    ∃ limit>0,∀ a∈rg.centers,∀ j:Tg.ids,j.val.1=(rg.chart a).val.1 →
      ∀ (e:Installation.FiniteInstallationFamily.Scale),(e:ℝ)≤limit → ∀ z∈Metric.closedBall (ag.chart (rg.chart a) a) (rg.radius a/8),
        ContDiffAt ℝ ∞ (change a j) z ∧ (e:ℝ)*‖fderiv ℝ (change a j) z‖≤1 := by
  classical
  intro change
  let I₀ := {p : (↥rg.centers) × Tg.ids // p.2.val.1=(rg.chart p.1.val).val.1}
  have each (p : I₀) : ∃ C : ℝ, ∀ z∈Metric.closedBall
      (ag.chart (rg.chart p.val.1.val) p.val.1.val) (rg.radius p.val.1.val/8),
      ContDiffAt ℝ ∞ (change p.val.1.val p.val.2) z ∧
        ‖fderiv ℝ (change p.val.1.val p.val.2) z‖≤C := by
    let a := p.val.1.val
    let i := rg.chart a
    let j := p.val.2
    let ch := ag.chart i
    let W := fun j:Tg.ids => nativePhysicalFrameWindow (I:=IM) f j.val.1
    let Ω := Metric.ball (ch a) (rg.radius a/4)
    let K := Metric.closedBall (ch a) (rg.radius a/8)
    have inΩ : K ⊆ Ω := Metric.closedBall_subset_ball (by dsimp [K,Ω]; linarith [rg.positive a])
    have inPad : Ω ⊆ Metric.closedBall (ch a) (rg.radius a) :=
      (Metric.ball_subset_ball (by linarith [rg.positive a])).trans Metric.ball_subset_closedBall
    have target : Ω ⊆ ch.target := fun z hz => ug.patch_target i (rg.supported a z (inPad hz)).1
    have wopen : IsOpen (W i) := isOpen_lt
      (((smooth_immersion_normal_projection (I:=IM) f refSmooth refImm).continuous.sub continuous_const).norm)
      continuous_const
    have source : ch.source ⊆ W i := by
      change (ag.chart i).source ⊆ W i
      rw [chartDesc i,(chartAt Model (Tg.center i:M)).restr_source' _ wopen]
      exact Set.inter_subset_right
    have lies : MapsTo (ch.symm : Model→M) Ω (W j ∩ referencePolarPatch f (rg.frame a)) := by
      intro z hz
      have hw : ch.symm z∈W i := source (ch.map_target (target hz))
      have same : j.val.1=i.val.1 := p.property
      exact ⟨by simpa only [W,same] using hw,(rg.supported a z (inPad hz)).2.2⟩
    have reg : ContDiffOn ℝ ∞ (change a j) Ω :=
      ((native_room_named_output_smooth (sg:=sg) a (ord j) (W j) (frame j) (frameReg j) refSmooth refImm).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (ag.smoothChart i)).mono target) lies).contDiffOn
    obtain ⟨C,hC⟩ := (isCompact_closedBall (ch a) (rg.radius a/8)).exists_bound_of_continuousOn
      (((reg.fderiv_of_isOpen Metric.isOpen_ball (m:=0) (by simp)).continuousOn).mono inΩ)
    exact ⟨C,fun z hz => ⟨reg.contDiffAt (Metric.isOpen_ball.mem_nhds (inΩ hz)),hC z hz⟩⟩
  choose C bound using each
  let P₀ : ℝ := 1+∑ k:I₀,|C k|
  have hP : 0<P₀ := by dsimp [P₀]; positivity
  refine ⟨1/P₀,one_div_pos.mpr hP,?_⟩
  intro a ha j same e he z hz
  let p : I₀ := ⟨(⟨a,ha⟩,j),same⟩
  have term := Finset.single_le_sum (f:=fun k:I₀ => |C k|) (fun k _ => abs_nonneg (C k)) (Finset.mem_univ p)
  have Cp : C p≤P₀ := by dsimp only [P₀]; linarith [le_abs_self (C p)]
  refine ⟨(bound p z hz).1,?_⟩
  calc
    (e:ℝ)*‖fderiv ℝ (change a j) z‖ ≤ (e:ℝ)*P₀ :=
      mul_le_mul_of_nonneg_left (((bound p z hz).2).trans Cp) e.property.le
    _ ≤ (1/P₀)*P₀ := mul_le_mul_of_nonneg_right he hP.le
    _ = 1 := div_mul_cancel₀ _ hP.ne'

#print axioms native_room_weak_change_entry_smooth
#print axioms native_room_weak_change_smooth
#print axioms native_room_named_output_smooth
#print axioms native_named_room_output_radius


end FundedGroupedPoint

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

import CriticalEmbedding.Installation.TerminalGroupedPulseModel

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

section GroupedPacketCoreFamily

open CriticalEmbedding.SignedPencils.P03

local notation "coreCols" Bg:arg =>
  (fun (l : OldLine n) (s₀ : M × ℝ) => energyColumnOperator (Bg s₀ l))
local notation "CoreMark" => HeldChartMark Model (n/20)

variable {GReg GLab GDon GCopy GS GF : Type*} [Fintype GLab] [Fintype GDon] [Fintype GCopy]
  [NormedAddCommGroup GS] [InnerProductSpace ℝ GS] [FiniteDimensional ℝ GS]
  [NormedAddCommGroup GF] [InnerProductSpace ℝ GF] [FiniteDimensional ℝ GF]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

include rawSmooth in
/-- The same smooth open chart field represents the entire selected material operator. -/
theorem native_room_nominal_packet_family
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (Bg : M × ℝ → Arr) (sameB : EqOn Bg B ((univ : Set M) ×ˢ Icc lowerₚ upperₚ))
    (hΩ : ∀ a y l v, referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
      (coreCols Bg) a y l v ∈ Nrm y.1)
    (hA : ∀ l, ContMDiff IS 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ ((coreCols Bg) l))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hd : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (qG : Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ)
    (decode : ∀ l, originalSprayRawDecode (OldLine n) (2*n-1) qG l =
      materialRawDecode (n:=n) q ((sprayLabel n).symm l))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i v, ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ v)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (selected : ∀ i a, a∈T.K i → nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab)
      (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i (primal i)
      (nativeFrameFourierRead z f radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i)
        0 (0,qG,a)) a) :
    ∃ nominal : T.ids → CoreMark → Shape,
      (∀ i, ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
      (∀ i a, a∈T.K i → Surjective (nominal i a)) ∧
      ∀ i a (ha : a∈T.smoothDomain i) (_hp : a.2.2∈Icc lowerₚ upperₚ), nominal i a =
        fullMarkRead (T.decode i a) (ord i) (frame i (T.decode i a).1)
          ((extChartAt IM (T.center i:M)).map_target ha.2) := by
  classical
  choose Ji coord using fun i : T.ids =>
    native_room_fixed_stress_coordinates (b:=b) material (T.center i:M)
  have pieces (i : T.ids) :=
    CriticalEmbedding.Installation.GroupedTerminalMarkAtlas.grouped_full_packet_core_open
      (z:=z) (m:=m) (δ:=δ) (C:=C) (lo:=lowerₚ) (hi:=upperₚ) (ε:=ε)
      (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      «D» raw b ρ sf θ d ds code (Ji i) f T H₀ i radius₁ radius₁ (coreCols Bg) hΩ
      (frame i) (hframe i) hf hi (fun _ _ => zero_lt_one) (fun _ => contMDiff_const)
      (fun _ => contMDiff_const) hA rawSmooth hd hsf hds solved.2.1 qG (ord i)
      (primal i) (terms i) (selected i)
  choose nominal regular onto valAt using pieces
  refine ⟨nominal,regular,onto,?_⟩
  intro i a ha hpulse
  let p := T.decode i a
  let x := p.1
  let hx : x∈(extChartAt IM (T.center i:M)).source := (extChartAt IM (T.center i:M)).map_target ha.2
  let pt : M × ℝ := (x,(p.2.2:ℝ))
  let t₀ := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 p.2.2
  let actual := fun l : OldLine n => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B spray (materialRawDecode q) t₀ l x
  let g := originalSprayRawDecode (OldLine n) (2*n-1) qG
  let col := fun l : OldLine n => ((referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst
    radius₁ radius₁ (coreCols Bg) g pt l).codRestrict _ (hΩ _ _ _)).toLinearMap
  have rawAt : g = fun l => materialRawDecode (n:=n) q ((sprayLabel n).symm l) := funext decode
  have colAt : col = fun l => (actual l).toLinearMap := by
    funext l
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have paidCols := native_room_reindexed_spray_column («D»:=«D») (raw:=raw) (z:=z)
      (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C)
      (code:=code) (B:=B) (spray:=spray) (q:=q) Bg sameB p l
    have same : (Nrm x).subtypeL.comp (actual l) =
        referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁ (coreCols Bg) g pt l := by
      rw [rawAt]
      exact paidCols
    exact (congrArg (fun K : FourEnergy →L[ℝ] Amb => K v) same).symm
  apply ContinuousLinearMap.ext
  intro σ
  apply (EuclideanSpace.equiv (Fin qFrame) ℝ).injective
  funext k
  have slot := valAt i a ha hpulse σ k
  change nominal i a σ k = completePacketOperator (ord i) (frame i x)
    (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p)
    (originalFourierResidual «D» raw z sf ds x col p.2.1)
    (originalStressFrame b (T.center i:M) x hx (Ji i σ)) k at slot
  rw [colAt,coord i x hx σ] at slot
  exact slot

#print axioms native_room_nominal_packet_family

section CommonBufferedParameter

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P04
local notation "GBChart" => Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ
local notation "GBaccepted" T:arg i:arg pr:arg G₀:arg a:arg =>
  nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i pr G₀ a
local notation "GBread" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) material mk nm fr hx
local notation "GBunits" B₁:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B₁

include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on the open mark charts of the selected sectors. -/
theorem BufferedGaussianProgram.exists_grouped_nominal_open
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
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
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
              nominal i a = GBread B₁ sp p (T.decode i a) (ord i)
                (frame i (T.decode i a).1) ((extChartAt IM (T.center i:M)).map_target ha.2)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  classical
  obtain ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,pick⟩ := program
  obtain ⟨Bg,O,hO,band,agree,reg,unitB,hnA,hA,energy,hΩ,rank,seedAt⟩ :=
    exists_global_physical_pulse_model (spray:=sp) op slab sm normB
  have sameSlab : EqOn Bg B₁ ((univ:Set M) ×ˢ Icc lowerₚ upperₚ) :=
    fun y hy => agree ⟨hy.1,band hy.2⟩
  have hd : 6400*(2048+1)≤n := (le_max_left _ _).trans hlarge
  have hcore := native_finite_exact_registered_rotation
    (N:=2*n-1) (L:=(2*n-1)-n)
    (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf rawSmooth f radius₁ radius₁
    (coreCols Bg) hnA hΩ 27206 (by norm_num) ((le_max_right _ _).trans hlarge)
    (funded_direction_fee_bound pos) (by omega) (by omega) sw choices K₀ O₀ dw sites T H₀ primal terms
    hf imm (fun _ _ => zero_lt_one) (fun _ => contMDiff_const) (fun _ => contMDiff_const) hA energy frame hframe
    (fun _ _ _ _ => rfl)
    (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => seedAt (T.decode i a))
  obtain ⟨r,hr,selectedAE⟩ := hcore
  obtain ⟨e,decode,pullAE,shrink⟩ := native_grouped_raw_mark_test (n:=n)
  refine ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,Bg,O,hO,band,agree,reg,unitB,hnA,hΩ,e,decode,r,hr,?_⟩
  intro extra extraAE U hU origin
  obtain ⟨W,hW,zW,inside⟩ := shrink r hr U hU origin
  have both := extraAE.and (pullAE _ r selectedAE)
  obtain ⟨q₀,hq₀,p,hp,passes,dFields⟩ := pick _ both W hW zW
  have selected := passes.2 (Metric.ball_subset_closedBall ((inside p hp).2))
  obtain ⟨nom,regularNom,ontoNom,actualNom⟩ :=
    native_room_nominal_packet_family (B:=B₁) (spray:=sp) (q:=p) (material:=material)
      (rawSmooth:=rawSmooth) T H₀ Bg sameSlab hΩ hA hf imm sites.layout.donor_smooth hsf hds
      solved (e p) (decode p) ord frame hframe primal terms selected.1
  exact ⟨q₀,(inside q₀ hq₀).1,p,(inside p hp).1,passes.1,(inside p hp).2,
    selected.1,selected.2,⟨nom,regularNom,ontoNom,actualNom⟩,dFields⟩

include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on each selected compact sector. -/
theorem BufferedGaussianProgram.exists_grouped_nominal
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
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
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.K i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.K i),nominal i a =
              GBread B₁ sp p (T.decode i a) (ord i) (frame i (T.decode i a).1) (T.K_point i a ha).1) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  obtain ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,pick⟩ :=
    BufferedGaussianProgram.exists_grouped_nominal_open
      (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      (material:=material) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      T H₀ primal terms ord frame hframe hf imm hsf hds solved program
  refine ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,?_⟩
  intro extra extraAE W hW origin
  obtain ⟨q₀,hq₀,p,hp,passes,inside,allK,covered,elected,dFields⟩ := pick extra extraAE W hW origin
  obtain ⟨nom,reg,onto,atPulse⟩ := elected
  exact ⟨q₀,hq₀,p,hp,passes,inside,allK,covered,
    ⟨nom,fun i => (reg i).mono (T.K_subset_smoothDomain i),onto,
      fun i a ha => atPulse i a (T.K_subset_smoothDomain i ha) (T.K_pulse i a ha)⟩,dFields⟩

#print axioms BufferedGaussianProgram.exists_grouped_nominal
#print axioms BufferedGaussianProgram.exists_grouped_nominal_open

include rawSmooth in
theorem native_grouped_frozen_covector
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Shape) (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=fullMarkRead (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) (e : Fin qFrame→ℝ) (Q₀ : Str) (v₀ : Model) :
    let c := (T.center i : M)
    let mark₀ := T.decode i key
    let x := mark₀.1
    let hx := (T.K_point i key hk).1
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let ins : Model →L[ℝ] CoreMark := (0 : Model →L[ℝ] Model).prod (β.prod 0)
    let fast := (fderiv ℝ nom key).comp ins
    let col := fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁
      B spray (materialRawDecode q) (fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mark₀.2.2) l x
    chartOutputCovector e (fast v₀ Q₀) =
      physicalFastCovector «D» raw z sf d ds δ C code x ((originalChartTensorEquiv material hx).symm Q₀)
        mark₀.2.1 col nm (bs x) e ((chart_tangent_equiv hx).choose.symm v₀) := by
  intro c mark₀ x hx β ins fast col
  let ω := β v₀
  let curve (t : ℝ) : CoreMark := (key.1,key.2.1 + t • ω,key.2.2)
  have zero : curve 0=key := by simp [curve]
  have angleD : HasDerivAt (fun t : ℝ => key.2.1+t • ω) ω 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ω).const_add key.2.1
  have step : HasDerivAt curve (ins v₀) 0 := by
    simpa only [curve,ins,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply] using
      (hasDerivAt_const (0:ℝ) key.1).prodMk (angleD.prodMk (hasDerivAt_const (0:ℝ) key.2.2))
  have openAt := (T.smoothDomain_open i).mem_nhds (T.K_subset_smoothDomain i hk)
  have dn : HasFDerivAt nom (fderiv ℝ nom key) (curve 0) := by
    rw [zero]
    exact ((sm.contDiffAt openAt).differentiableAt (by simp)).hasFDerivAt
  let scalar := (chartOutputCovector e).comp (ContinuousLinearMap.apply ℝ (CriticalEmbedding.E qFrame) Q₀)
  have observed := scalar.hasFDerivAt.comp_hasDerivAt 0 (dn.comp_hasDerivAt 0 step)
  have rates : ω=mvfderiv IM (masterSlowMap (fundedTorusAxis n) raw) x ((chart_tangent_equiv hx).choose.symm v₀) := by
    change fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1 v₀=_
    rw [←(T.K_point i key hk).2.1]
    exact masterSpeed_in_chart «D» raw rawSmooth c x hx v₀
  have phys := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code rawSmooth
    orderₚ x mark₀.2.2 ((chart_tangent_equiv hx).choose.symm v₀) mark₀.2.1
    ((originalChartTensorEquiv material hx).symm Q₀) col nm (bs x) e
  apply observed.unique
  apply phys.congr_of_eventuallyEq
  have «near» : ∀ᶠ t in 𝓝 (0:ℝ), curve t∈T.smoothDomain i :=
    step.continuousAt (by rw [zero]; exact openAt)
  filter_upwards [«near»] with t ht
  have ang : (T.decode i (curve t)).2.1 = torusLine mark₀.2.1 ω t :=
    funext fun l => Real.Angle.coe_add _ _
  change chartOutputCovector e (nom (curve t) Q₀)=_
  rw [read (curve t) ht (T.K_pulse i key hk),chartOutputCovector_apply]
  change (∑ h, e h * completePacketOperator nm (bs x)
    (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
      (x,(T.decode i (curve t)).2.1,mark₀.2.2))
    (originalFourierResidual «D» raw z sf ds x (fun l => (col l).toLinearMap) (T.decode i (curve t)).2.1)
    ((originalChartTensorEquiv material hx).symm Q₀) h)=_
  rw [ang,rates] <;> rfl


#print axioms native_grouped_frozen_covector

end CommonBufferedParameter

end GroupedPacketCoreFamily

end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

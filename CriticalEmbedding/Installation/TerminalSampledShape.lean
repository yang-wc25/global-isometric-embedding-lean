import CriticalEmbedding.Installation.TerminalPrepaidTemplateColumns
import CriticalEmbedding.Installation.TerminalFundedMeanRooms

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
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

open SliceCoordinates _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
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
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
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
local notation "carry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp valid doors bCount
local notation "prior" => realSt bCount
local notation "speed" => incomingPulseMark innerData columns initialRef prior valid carry pulseWidth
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
local notation "Cells" => physicalTerminalLabels H₁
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

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i J U₀ init history lead tail

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg =>
  workAt i (U.patch i) fund (terminalWidth:ℝ) |>.withAnchor y start
local notation "funded" i:arg y:arg start:arg =>
  (prepared i y start).within (U.chartWindow i) (U.chartWindow_open i)

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
local notation "roomAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "coreAt" a:arg => Metric.closedBall (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "roomBase" a:arg => (atlas.chart (rooms.chart a)).symm '' roomAt a
local notation "fraction" => fun j : Fin bCount => donorFraction χ upperSiteLabel j.castSucc
local notation "actualFrame" a:arg i:arg w:arg => realizedRecipeFrame names (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  fraction strength physicalGraph (seeds.critical a) (paidCols).weak width alphaRatios pulseWidth αp (pull i) (w).point
  (by change (recipeInitialColumns names physicalGraph (seeds.critical a) (paidCols).weak).Valid (n:=n) innerData physicalGraph
      rw [seeds.critical_columns a]; exact (critical_history_valid «D» h₇ innerData columns u height s).mpr valid)
  (by change ∀ k≤bCount,ProjectionDoor (n:=n) (realize (n:=n) innerData
        (recipeInitialColumns names physicalGraph (seeds.critical a) (paidCols).weak) physicalGraph width alphaRatios pulseWidth αp k).F
        (realize (n:=n) innerData (recipeInitialColumns names physicalGraph (seeds.critical a) (paidCols).weak)
          physicalGraph width alphaRatios pulseWidth αp (k+1)).F
      rw [seeds.critical_columns a]; exact (critical_history_doors «D» h₇ innerData columns u height s width alphaRatios pulseWidth αp).mpr doors)

section ActualFullPolarModel

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

local notation "originalCarry" => realize_carries innerData columns initialRef width alphaRatios pulseWidth αp valid doors (bCount+1)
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
  (starts : Tg.ids→CriticalEmbedding.E n→Window (Register n) (physicalTerminalLabels (electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength)) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)) (j:ℕ) (ηRow r tol Kname qRad:ℝ) (high:ℕ→ℕ→ℝ)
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
      face := center.chart.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk (smooth.2.2.2.comp track inCell))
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
            ∃ starts : Tg.ids→Model→Window (Register n) (physicalTerminalLabels H)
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
            ∃ starts : Tg.ids→Model→Window (Register n) (physicalTerminalLabels H)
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

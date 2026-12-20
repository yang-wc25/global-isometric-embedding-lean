import CriticalEmbedding.Installation.TerminalGroupedPulseModel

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

section EarlyStructuredTarget
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.SignedPencils SignedPencilScratch Module GlobalEmbedding.Upgrade
open scoped Matrix.Norms.Elementwise
local notation "LocalChart" => Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))
local notation "Cov" => Model →L[ℝ] ℝ
variable {μg : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B μg}
  {q₀ : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ} {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (q₀,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "siteG" p:arg a:arg => (a,(P.rawRead (p,a)).2)
local notation "cmpG" p:arg a:arg ha:arg => P.cubicCompression b p (siteG p a)
  (P.within_support (materialRawDecode p,a) ha) imm
local notation "cmp₀" => cmpG q₀ a₀ ha₀
local notation "regG" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "formsG" s:arg => materialCubicHeld (P.cubicOperator b s)
private local instance earlyFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable {onto : Surjective (P.cubicCompression b q₀ (a₀,(P.rawRead (q₀,a₀)).2) (P.within_support (materialRawDecode q₀,a₀) ha₀) imm)} {τg : (P.cubicCompression b q₀ (a₀,(P.rawRead (q₀,a₀)).2) (P.within_support (materialRawDecode q₀,a₀) ha₀) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
  {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a₀,(P.rawRead (q₀,a₀)).2))) (P.cubicCompression b q₀ (a₀,(P.rawRead (q₀,a₀)).2) (P.within_support (materialRawDecode q₀,a₀) ha₀) imm) onto τg sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a₀,(P.rawRead (q₀,a₀)).2)))) (originalMaterialPivot pivot) (P.cubicBeta (a₀,(P.rawRead (q₀,a₀)).2))
    (P.cubicMask (a₀,(P.rawRead (q₀,a₀)).2)) n}
local notation "Z" => ((Parameter×LocalChart)×CubicKernelCoordinates (cmp₀).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark orderₚ (μg (w).1.2)
local notation "At" w:arg => siteG (w).1.1 (w).1.2
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" => (fun x => originalGaussianBasis (f:=f) imm (μg x).1.1)
local notation "TC" => (fun x => originalGaussianTangent b (μg x).1.1)
local notation "earlyTarget" L:arg =>
  P.continuedGaussianTarget b q₀ a₀ ha₀ imm Names NB TC (L).u (L).right (L).left
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

theorem native_structured_by_contractions {I : Type*} [Fintype I]
    (X Fv : Fin 2 → Matrix I (Fin 96) ℝ) :
    physicalCubicTarget (columnsOfRealImag (X 0) (X 1)) (columnsOfRealImag (Fv 0) (Fv 1)) =
      cubicStructuredReading (fun ν σ => (X ν).transpose * Fv σ) := by
  symm
  apply cubicStructuredReading_physical
  rw [← contractionReadings_physical (X 0) (X 1) (Fv 0) (Fv 1)]
  apply congrArg contractionReadings
  funext ν σ
  fin_cases ν <;> fin_cases σ <;> rfl

theorem native_gaussian_target_of_frozen_reads
    (L : P.RawSignedProgram b q₀ a₀ ha₀ imm F)
    (width : lowerₚ<upperₚ) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) orderₚ radius₁ B) (smoothRaw : ∀ k,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw k))
    (w : Z) (hr : w∈L.region) (hw : w.1∈P.rawSource) (group : Groups)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (fr : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μg w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ t:Fibre,t≠0 → 0<gm t t)
    (coords : Module.Basis (Fin n) ℝ Model) {c : M}
    (chart : (μg w.1.2).1.1∈(extChartAt IM c).source)
    (fast : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (eval : ∀ (coeff : Fin h → ℝ) (t : Old (μg w.1.2).1.1) (v : Model),
      chartOutputCovector coeff (fast v (originalChartTensorEquiv j chart t))=
        physicalFastCovector «D» raw z sf d ds δ C code (μg w.1.2).1.1 t (μg w.1.2).2
          (materialMarkColumn (f:=f) orderₚ radius₁ B (μg w.1.2) w.1.1) names fr coeff
          ((chart_tangent_equiv chart).choose.symm v)) :
    L.terminalGroupTarget w hw group names fr j gm coords chart fast = earlyTarget L w group := by
  classical
  let mark₀ := μg w.1.2
  let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hw
  let cot := P.cotangentReindex (At w) hs
  let left₀ (k : Fin 96) := P.gaussianLeftTensor b q₀ a₀ ha₀ imm w.1.1 w.1.2 hw (L.left group w k)
  let tang (ν : Fin 2) (i : Fin 96) := originalStressTangent mark₀.1.1 (left₀ i) (cot (L.right group w ν))
  let tangentChart := (chart_tangent_equiv chart).choose
  let v (ν : Fin 2) (i : Fin 96) := tangentChart (tang ν i)
  let Y (k : Fin 96) := originalChartTensorEquiv j chart (left₀ k)
  let e (σ : Fin 2) := P.gaussianNormalRead w.1.1 w.1.2 hw names fr (L.u group w) (L.right group w σ)
  let e₀ (σ : Fin 2) := P.gaussianNormalRead w.1.1 w.1.2 hw Names
    (NB w.1.2) (L.u group w) (L.right group w σ)
  let col := materialMarkColumn (f:=f) orderₚ radius₁ B mark₀ w.1.1
  let f₀ (σ : Fin 2) (k : Fin 96) := physicalFastCovector «D» raw z sf d ds δ C code
    mark₀.1.1 (left₀ k) mark₀.2 col Names (NB w.1.2) (e₀ σ)
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B mark₀ names fr w.1.1
  let shape := chartNamedShape j chart packet.toLinearMap
  let change := cot.trans (originalChartCotangentEquiv chart)
  let tab := fun σ => fullShapeJetTableFor j gm coords (shape,fast)
    (change (L.u group w)) (change (L.right group w σ)) Y
  obtain ⟨_,_,_,_,_,onto₁,right_in,_⟩ := L.physical w hr
  have tabRead (σ : Fin 2) := P.gaussian_full_shape_tables b width spray w.1.1 w.1.2 hw imm onto₁ gonto
    names fr j gm positive chart (L.u group w) (L.right group w σ) (right_in group σ) left₀ coords fast
  let lin (σ : Fin 2) (k : Fin 96) := ((chartOutputCovector (e σ)).comp
    ((ContinuousLinearMap.apply ℝ (CriticalEmbedding.E h) (Y k)).comp fast)).toLinearMap
  have posEq (σ : Fin 2) : (tab σ).1=positionColumns coords (v σ) := by
    funext a k; exact (tabRead σ).2.2.1 a k
  have covEq (σ : Fin 2) : (tab σ).2=covectorColumns coords (lin σ) := by
    funext a k
    change (tab σ).2 a k=chartOutputCovector (e σ) (fast (coords a) (Y k))
    rw [chartOutputCovector_apply]
    exact (tabRead σ).2.2.2 a k
  have sameReader (ν σ : Fin 2) (i k : Fin 96) :
      physicalFastCovector «D» raw z sf d ds δ C code mark₀.1.1 (left₀ k) mark₀.2 col names fr (e σ)
        (tang ν i) = f₀ σ k (tang ν i) := by
    let A₁ (l : Fin 96) := P.gaussianLeftPrimitive b q₀ a₀ ha₀ imm w.1 (L.left group w l)
    let co := originalStressCoordinates b (P.material_source w.1.2 hs)
    have real (l : Fin 96) : co.symm (A₁ l)=left₀ l := by
      rw [show A₁ l=co (left₀ l) from P.gaussianLeftPrimitive_original b q₀ a₀ ha₀ imm w.1 hw _,
        co.symm_apply_apply]
    let η := L.right group w ν
    let sp := P.gaussianSpeedPacket b w.1 (A₁ i) (A₁ k) η
    obtain ⟨Qlift,hQ⟩ := (P.gaussianJointPacket_image b width spray w.1 hw imm onto₁ gonto sp).mpr
      (P.gaussianSpeedPacket_normal b w.1 (A₁ i) (A₁ k) η)
    have h₁ := P.gaussianSpeedPacket_lift_reads b width spray smoothRaw w.1 hw imm onto₁ gonto
      names fr (L.u group w) (L.right group w σ) η (right_in group σ) (A₁ i) (A₁ k) Qlift hQ
    have h₂ := P.gaussianSpeedPacket_lift_reads b width spray smoothRaw w.1 hw imm onto₁ gonto
      Names (NB w.1.2) (L.u group w) (L.right group w σ) η (right_in group σ) (A₁ i) (A₁ k) Qlift hQ
    simpa only [real i,real k] using h₁.trans h₂.symm
  rw [MaterialKernelPatch.continuedGaussianTarget,dif_pos hw]
  let tc := TC w.1.2
  change physicalCubicTarget (columnsOfRealImag (tab 0).1 (tab 1).1) (columnsOfRealImag (tab 0).2 (tab 1).2)
    =physicalCubicTarget (columnsOfRealImag (positionColumns tc (tang 0)) (positionColumns tc (tang 1)))
      (columnsOfRealImag (covectorColumns tc (f₀ 0)) (covectorColumns tc (f₀ 1)))
  rw [native_structured_by_contractions (fun σ => (tab σ).1) (fun σ => (tab σ).2),
    native_structured_by_contractions (fun σ => positionColumns tc (tang σ)) (fun σ => covectorColumns tc (f₀ σ))]
  apply congrArg cubicStructuredReading
  funext ν σ i k
  rw [posEq ν,covEq σ,position_covector_matrix,position_covector_matrix]
  change chartOutputCovector (e σ) (fast (v ν i) (Y k))=f₀ σ k (tang ν i)
  calc
    _ = physicalFastCovector «D» raw z sf d ds δ C code mark₀.1.1 (left₀ k) mark₀.2 col names fr (e σ) (tang ν i) := by
      simpa only [v,Y,tangentChart.symm_apply_apply] using eval (e σ) (left₀ k) (v ν i)
    _ = _ := sameReader ν σ i k
end EarlyStructuredTarget

theorem native_grouped_signed_unit_guards
    {S₀ : Type*} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (jg : S₀ ≃ₗ[ℝ] SymmetricSquare Model) (gm : S₀ ≃L[ℝ] StrongDual ℝ S₀)
    (gmPos : ∀ v:S₀,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (dim : Module.finrank ℝ S₀=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (nom : T.ids→CoreMark→S₀→L[ℝ] CriticalEmbedding.E qFrame)
    (fast : T.ids→CoreMark→Model→L[ℝ] S₀→L[ℝ] CriticalEmbedding.E qFrame)
    (cn : ∀ i,ContinuousOn (nom i) (T.smoothDomain i))
    (cd : ∀ i,ContinuousOn (fast i) (T.smoothDomain i))
    (onto : ∀ i k,k∈T.K i → Surjective (nom i k))
    (installed : ∀ s:ℝ,s=1 ∨ s= -1 → ∀ i k (hk : k∈T.K i) (v:S₀),nom i k v=0 →
      let mk := T.decode i k
      let Q := (originalChartTensorEquiv jg (T.K_point i k hk).1).symm v
      stressMetricForm g mk.1 Q Q=1 → InstalledCubicSuccess jg gm e (nom i k) (fast i k) v s)
    (μ : T.ids→ℝ→CoreMark×S₀→∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i s z d,(μ i s z d).IsAddHaarMeasure)
    (L : T.ids→ℝ→CoreMark×S₀→∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ i s z d,IsCompact (L i s z d)) :
    ∃ (I : ∀ i,Finset (↥(T.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
      (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆T.K i),
      (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
        ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (T.center i:M)).symm) ∧
      (∀ i k,k∈T.K i → ∃ l,k∈W i l) ∧
      let P := Σ i : T.ids, (↥(I i)×Bool)
      let K := fun p : P => W p.1 p.2.1
      let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
      let energy := fun (p:P) (z:(↥(K p))×S₀) =>
        let h := sub p.1 p.2.1 z.1.property
        let Q := (originalChartTensorEquiv jg (T.K_point p.1 z.1.val h).1).symm z.2
        stressMetricForm g (T.decode p.1 z.1.val).1 Q Q
      NativeSignedUnitCellBook jg gm e K (fun p => nom p.1) (fun p => fast p.1) energy sg
        (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d) := by
  classical
  choose I W base part covers using fun i : T.ids =>
    native_compact_chart_pieces (T.K i) (T.compactK i) Prod.fst continuous_fst
      (T.center i:M) (fun k hk => T.K_target i k hk)
  let sub (i : T.ids) (l : ↥(I i)) : W i l⊆T.K i := (part i l).2.1
  refine ⟨I,W,base,sub,fun i l => ⟨(part i l).1,(part i l).2.2⟩,covers,?_⟩
  intro P K sg energy
  let c := fun p : P => (T.center p.1:M)
  have target (p:P) (k:K p) : k.val.1∈(extChartAt IM (c p)).target :=
    T.K_target p.1 k.val (sub p.1 p.2.1 k.property)
  let foot := fun (p:P) (k:K p) => (extChartAt IM (c p)).symm k.val.1
  have source (p:P) (k:K p) : foot p k∈(extChartAt IM (c p)).source :=
    (extChartAt IM (c p)).map_target (target p k)
  have cf (p:P) : Continuous (foot p) := continuous_iff_continuousAt.mpr fun k =>
    ((continuousOn_extChartAt_symm (I:=IM) (c p)).continuousAt
      ((isOpen_extChartAt_target (I:=IM) (c p)).mem_nhds (target p k))).comp
      (continuous_fst.comp continuous_subtype_val).continuousAt
  have realE (p:P) := native_original_chart_energy_on (b:=e) (g:=g) (material:=jg)
    (c p) (foot p) (cf p) (source p)
  let physical := fun (p:P) (z:CoreMark×S₀) => base p.1 p.2.1 z.1.1
  have regular (p:P) : ContMDiff 𝓘(ℝ,CoreMark×S₀) IM ∞ (physical p) :=
    (part p.1 p.2.1).2.2.1.comp (contMDiff_fst.comp contMDiff_fst)
  have hs (p:P) : sg p=1 ∨ sg p= -1 := by cases h:p.2.2 <;> simp [sg,h]
  refine native_funded_signed_current_cells (g:=g) jg gm gmPos e dim K
    (fun p => (part p.1 p.2.1).1) (fun p => nom p.1) (fun p => fast p.1)
    (fun p => (cn p.1).mono ((sub p.1 p.2.1).trans (T.K_subset_smoothDomain p.1)))
    (fun p => (cd p.1).mono ((sub p.1 p.2.1).trans (T.K_subset_smoothDomain p.1)))
    (fun p k hk => onto p.1 k (sub p.1 p.2.1 hk)) energy (fun p => (realE p).1)
    (fun p => (realE p).2.1) (fun p => (realE p).2.2) sg ?_ physical regular
    (fun p z d => μ p.1 (sg p) z d) (fun p z d => haar p.1 (sg p) z d)
    (fun p z d => L p.1 (sg p) z d) (fun p z d => hL p.1 (sg p) z d)
  intro p k hk v unit
  exact installed (sg p) (hs p) p.1 k (sub p.1 p.2.1 hk) v.val v.property unit

#print axioms native_grouped_signed_unit_guards

section GaussianCoreAtKey
open GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre] (jg : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "readG" mk:arg nm:arg bs:arg hx:arg => native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z)
  (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
  (B:=B) (spray:=spray) (q:=q) jg mk nm bs hx

include rawSmooth in
theorem native_grouped_gaussian_key_read
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame)
    (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=readG (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) :
    let mk := T.decode i key
    let z₀ : UnitMark := ((mk.1,physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2),mk.2.1)
    let c := (T.center i : M)
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let fast := (fderiv ℝ nom key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
    ∀ z' : UnitMark, z'=z₀ → ∀ hx : z'.1.1∈(extChartAt IM c).source,
      let pkt := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
        (ord:=orderₚ) radius₁ B z' nm (bs z'.1.1) q
      nom key=chartNamedShape jg hx pkt.toLinearMap ∧
      ∀ (e : Fin qFrame→ℝ) (t : Old z'.1.1) (v : Model),
        chartOutputCovector e (fast v (originalChartTensorEquiv jg hx t))=
          physicalFastCovector «D» raw z sf d ds δ C code z'.1.1 t z'.2
            (materialMarkColumn (f:=f) orderₚ radius₁ B z' q) nm (bs z'.1.1) e
            ((chart_tangent_equiv hx).choose.symm v) := by
  intro mk z₀ c β fast z' same hx pkt
  subst z'
  let constTime := fun _ : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2
  let col := fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
    (materialRawDecode q) constTime l mk.1
  have cols : materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q=col := by
    funext l
    simpa only [z₀,col,constTime,sprayPulse_physicalPulseCoordinate] using
      materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
        (materialPulseInterval 4).2.1 radius₁ B spray z₀ q l
  constructor
  · rw [read key (T.K_subset_smoothDomain i hk) (T.K_pulse i key hk)]
    change chartNamedShape jg hx (completePacketOperator nm (bs mk.1)
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mk)
      (originalFourierResidual «D» raw z sf ds mk.1 (fun l => (col l).toLinearMap) mk.2.1))=_
    change _=chartNamedShape jg hx (completePacketOperator nm (bs mk.1)
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
        (mk.1,mk.2.1,sprayPulse lowerₚ upperₚ orderₚ z₀.1.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mk.1
        (fun l => (materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q l).toLinearMap) mk.2.1))
    rw [show sprayPulse lowerₚ upperₚ orderₚ z₀.1.2=mk.2.2 from
      sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 mk.2.2,cols] <;> rfl
  · intro e t v
    rw [cols]
    simpa only [LinearEquiv.symm_apply_apply] using
      (native_grouped_frozen_covector (rawSmooth:=rawSmooth) (spray:=spray) (q:=q) jg T i nm bs nom sm read key hk
        e (originalChartTensorEquiv jg hx t) v)

include rawSmooth in
theorem native_frozen_success_at_grouped_key
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    (nm : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (bs : ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (nom : CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame)
    (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i))
    (read : ∀ a (ha : a∈T.smoothDomain i) (_ : a.2.2∈Icc lowerₚ upperₚ),
      nom a=readG (T.decode i a) nm (bs (T.decode i a).1)
        ((extChartAt IM (T.center i:M)).map_target ha.2))
    (key : CoreMark) (hk : key∈T.K i) (primal : Module.Basis (Fin n) ℝ Model)
    (term : nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i key hk primal)
    (q₀ : Parameter) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (order : ℕ) (rad κ cap sign : ℝ) (hrad : 0≤rad) (hκ : 0≤κ)
    (paidRooms : FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B
      imm q₀ q sign order rad κ cap)
    (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ t:Fibre,t≠0 → 0<gm t t)
    (coords : Module.Basis (Fin n) ℝ Model) :
    let mk := T.decode i key
    let c := (T.center i : M)
    let hx := (T.K_point i key hk).1
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm) key.1
    let fast := (fderiv ℝ nom key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
    ∀ σ : Fibre, nom key σ=0 →
      let t := (originalChartTensorEquiv jg hx).symm σ
      stressMetricForm g mk.1 t t=1 →
      InstalledCubicSuccess jg gm coords (nom key) fast σ sign := by
  classical
  intro mk c hx β fast σ hker t ht
  let wid := (materialPulseInterval 4).2.1
  let z₀ : UnitMark := ((mk.1,physicalPulseCoordinate wid mk.2.2),mk.2.1)
  have frozen := native_grouped_gaussian_key_read (rawSmooth:=rawSmooth) (spray:=spray)
    (q:=q) jg T i nm bs nom sm read key hk
  let pkt := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
    (ord:=orderₚ) radius₁ B z₀ nm (bs mk.1) q
  have atVal : nom key=chartNamedShape jg hx pkt.toLinearMap := (frozen z₀ rfl hx).1
  let col := materialMarkColumn (f:=f) orderₚ radius₁ B z₀ q
  have payKer : pkt.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius₁ B (materialRawDecode q) mk := by
    change (completePacketOperator nm (bs mk.1)
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
        (mk.1,mk.2.1,sprayPulse lowerₚ upperₚ orderₚ z₀.1.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mk.1 (fun l => (col l).toLinearMap) mk.2.1)).ker=_
    rw [completePacketOperator_ker,show sprayPulse lowerₚ upperₚ orderₚ z₀.1.2=mk.2.2 from
      sprayPulse_physicalPulseCoordinate wid mk.2.2]
    simpa only [col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code wid radius₁ B spray,
      z₀,sprayPulse_physicalPulseCoordinate] using
      (electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code radius₁ B wid spray
        (materialRawDecode q) (fun _ => mk.2.2) mk.1 mk.2.1)
  have atKer : σ∈(chartNamedShape jg hx pkt.toLinearMap).ker := by
    change chartNamedShape jg hx pkt.toLinearMap σ=0
    rw [←atVal]
    exact hker
  have srcKer : t∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius₁ B (materialRawDecode q) mk := by
    rw [←payKer]
    exact ((chartNamedKernelEquiv jg hx pkt.toLinearMap).symm ⟨σ,atKer⟩).property
  let Moving := MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
    (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B
  let y : Moving := ⟨(q,(TotalSpace.mk' (SymmetricSquare Model) (E:=fun x : M => Old x) mk.1 t,mk.2)),srcKer⟩
  obtain ⟨count,opens,room,cover⟩ := paidRooms
  obtain ⟨index,hy⟩ := cover y ht (by change Dist.dist q q≤rad; simpa only [dist_self] using hrad)
  obtain ⟨_,low,high,low_ge,_,μg,Pg,a₀,ha₀,onto₀,τ₀,plane,pivot,rank,F,L,group,v,K,hK,sub,core,jets,lift⟩ := room index
  obtain ⟨w,win,hit⟩ := lift y hy
  let zG := μg w.1.val.2
  have hp : w.1.val.1=q := congrArg (fun z : Moving => z.val.1) hit
  have same : sprayMark orderₚ zG=mk :=
    congrArg (fun z : Moving => ((z.val.2.1.proj,z.val.2.2) : PaidMark n M lowerₚ upperₚ)) hit
  have bx : zG.1.1=mk.1 := congrArg Prod.fst same
  have θeq : zG.2=mk.2.1 := congrArg (fun k : PaidMark n M lowerₚ upperₚ => k.2.1) same
  have pe : sprayPulse lowerₚ upperₚ orderₚ zG.1.2=mk.2.2 :=
    congrArg (fun k : PaidMark n M lowerₚ upperₚ => k.2.2) same
  have rt : zG.1.2=physicalPulseCoordinate wid mk.2.2 := by
    apply Subtype.ext
    change (zG.1.2:ℝ) = ((mk.2.2:ℝ)-lowerₚ)/(upperₚ-lowerₚ)
    apply (eq_div_iff (sub_pos.mpr wid).ne').2
    have h := congrArg Subtype.val pe
    change lowerₚ+(upperₚ-lowerₚ)*(zG.1.2:ℝ)=(mk.2.2:ℝ) at h
    linarith [mul_comm (zG.1.2:ℝ) (upperₚ-lowerₚ)]
  have zhit : zG=z₀ := Prod.ext (Prod.ext bx rt) θeq
  have ch : zG.1.1∈(extChartAt IM c).source := by rw [bx]; exact hx
  have packetRead := frozen zG zhit ch
  have hgo : Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (sprayMark orderₚ zG)) := by
    rw [same]
    obtain ⟨_,_,_,hNat,_,_,_,_,_,_⟩ := term
    exact hNat.1.2.1
  let ww := (w.1.val,w.2)
  have valueEq : nom key=chartNamedShape jg ch
      (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
        (ord:=orderₚ) radius₁ B zG nm (bs zG.1.1) w.1.val.1).toLinearMap := by
    rw [hp]
    exact packetRead.1
  have efast := packetRead.2
  have exactTarget := native_gaussian_target_of_frozen_reads L wid spray rawSmooth ww (sub win) w.1.property
    group hgo nm (bs zG.1.1) jg gm positive coords ch fast (by
      change ∀ (coeff : Fin qFrame→ℝ) (t : Old zG.1.1) (v : Model),
        chartOutputCovector coeff (fast v (originalChartTensorEquiv jg ch t))=
          physicalFastCovector «D» raw z sf d ds δ C code zG.1.1 t zG.2
            (materialMarkColumn (f:=f) orderₚ radius₁ B zG w.1.val.1) nm (bs zG.1.1)
            coeff ((chart_tangent_equiv ch).choose.symm v)
      rw [hp]
      exact efast)
  have success := L.installed_at_core_of_jet_distance wid spray group v K low core sub ww win w.1.property hgo
    nm (bs zG.1.1) jg gm coords ch fast (by rw [exactTarget,dist_self]; exact hκ.trans low_ge)
  let readStress (v : Moving) : Fibre :=
    if hv : v.val.2.1.proj∈(extChartAt IM c).source then originalChartTensorEquiv jg hv v.val.2.1.snd else 0
  let t₁ := Pg.varyingStressEquiv b q₀ a₀ ha₀ w.1.val.1 w.1.val.2 w.1.property imm
    ((cubicKernelCoordinatesEquiv _).symm w.2)
  let t₂ := Pg.nativeStressAtMark b w.1.val.1 w.1.val.2 w.1.property imm t₁
  have stress : originalChartTensorEquiv jg ch t₂.val=σ := by
    have fixed := congrArg readStress hit
    change (if hv : zG.1.1∈(extChartAt IM c).source then originalChartTensorEquiv jg hv t₂.val else 0)
      =(if hv : mk.1∈(extChartAt IM c).source then originalChartTensorEquiv jg hv t else 0) at fixed
    simpa only [dif_pos ch,dif_pos hx,t,(originalChartTensorEquiv jg hx).apply_symm_apply] using fixed
  change InstalledCubicSuccess jg gm coords _ fast (originalChartTensorEquiv jg ch t₂.val) sign at success
  rwa [←valueEq,stress] at success

include rawSmooth in
theorem native_grouped_frozen_continuous
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (i : T.ids)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (nom : CoreMark → E') (sm : ContDiffOn ℝ ∞ nom (T.smoothDomain i)) :
    let c := (T.center i : M)
    let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘ (extChartAt IM c).symm)
    ContinuousOn (fun key : CoreMark => (fderiv ℝ nom key).comp
      ((0 : Model →L[ℝ] Model).prod ((β key.1).prod 0))) (T.smoothDomain i) := by
  intro c β
  let e := extChartAt IM c
  let Φ := masterSlowMap (fundedTorusAxis n) raw
  have mreg : ContDiffOn ℝ ∞ (Φ ∘ e.symm) e.target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm c)).contDiffOn
  have cp : ContinuousOn (fun key : CoreMark => β key.1) (T.smoothDomain i) :=
    (mreg.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target (I:=IM) c) (by simp)).comp
      continuous_fst.continuousOn (fun _ hy => hy.2)
  let addFast : (Fin (n/20) → ℝ) →L[ℝ] CoreMark :=
    (0 : _ →L[ℝ] Model).prod ((ContinuousLinearMap.id ℝ (Fin (n/20) → ℝ)).prod 0)
  have cd := sm.continuousOn_fderiv_of_isOpen (T.smoothDomain_open i) (by simp)
  exact cd.clm_comp ((continuousOn_const (c:=addFast)).clm_comp cp)

local notation "earlyRead" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) jg mk nm fr hx

include rawSmooth in
theorem native_grouped_nominal_with_frozen_success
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
          ∃ nominal : T.ids → CoreMark → Fibre →L[ℝ] CriticalEmbedding.E qFrame,
          let fast := fun (i : T.ids) (key : CoreMark) =>
            let β := fderiv ℝ (masterSlowMap (fundedTorusAxis n) raw ∘
              (extChartAt IM (T.center i:M)).symm) key.1
            (fderiv ℝ (nominal i) key).comp ((0 : Model →L[ℝ] Model).prod (β.prod 0))
          (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
          (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
          (∀ i a (ha : a∈T.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
            nominal i a = earlyRead B₁ sp p (T.decode i a) (ord i)
              (frame i (T.decode i a).1) ((extChartAt IM (T.center i:M)).map_target ha.2)) ∧
          (∀ i,ContinuousOn (fast i) (T.smoothDomain i)) ∧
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
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ (∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap ∧
            ∀ (i : T.ids) (key : CoreMark) (hk : key∈T.K i)
              (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
              (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre),nominal i key σ=0 →
              let mk := T.decode i key
              let t := (originalChartTensorEquiv jg (T.K_point i key hk).1).symm σ
              stressMetricForm g mk.1 t t=1 →
              InstalledCubicSuccess jg gm coords (nominal i key) (fast i key) σ sign) ∧
          ∀ (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
            (coords : Module.Basis (Fin n) ℝ Model)
            (_ : Module.finrank ℝ Fibre=Module.finrank ℝ (CriticalEmbedding.E qFrame)+Module.finrank ℝ Model)
            (μ : T.ids→ℝ→CoreMark×Fibre→∀ d,Measure (NativeMarkSource 96 d))
            (_ : ∀ i s z d,(μ i s z d).IsAddHaarMeasure)
            (L : T.ids→ℝ→CoreMark×Fibre→∀ d,Set (NativeMarkSource 96 d))
            (_ : ∀ i s z d,IsCompact (L i s z d)),
          ∃ (I : ∀ i,Finset (↥(T.K i))) (W : ∀ i,↥(I i)→Set CoreMark)
            (base : ∀ i,↥(I i)→Model→M) (sub : ∀ i l,W i l⊆T.K i),
            (∀ i l,IsCompact (W i l) ∧ ContMDiff IM IM ∞ (base i l) ∧
              ∀ k∈W i l,base i l =ᶠ[𝓝 k.1] (extChartAt IM (T.center i:M)).symm) ∧
            (∀ i k,k∈T.K i → ∃ l,k∈W i l) ∧
            let P := Σ i : T.ids, (↥(I i)×Bool)
            let K := fun p : P => W p.1 p.2.1
            let sg := fun p : P => if p.2.2 then (-1:ℝ) else 1
            let energy := fun (p:P) (z:(↥(K p))×Fibre) =>
              let h := sub p.1 p.2.1 z.1.property
              let Q := (originalChartTensorEquiv jg (T.K_point p.1 z.1.val h).1).symm z.2
              stressMetricForm g (T.decode p.1 z.1.val).1 Q Q
            NativeSignedUnitCellBook jg gm coords K (fun p => nominal p.1) (fun p => fast p.1) energy sg
              (fun p z d => μ p.1 (sg p) z d) (fun p z d => L p.1 (sg p) z d) := by
  classical
  obtain ⟨E,V,B₁,hV,slab,smB,normB,cmp,sp,Bg,O,hO,band,sameB,regB,unitB,inN,hΩ,e,dec,r,hr,pick⟩ :=
    BufferedGaussianProgram.exists_grouped_nominal_open
      (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      (material:=jg) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      T H₀ primal terms ord frame hframe hf imm hsf hds solved program
  refine ⟨E,V,B₁,hV,slab,smB,normB,cmp,sp,Bg,O,hO,band,sameB,regB,unitB,inN,hΩ,e,dec,r,hr,?_⟩
  intro extra ae W opened origin
  obtain ⟨q₀,hq₀,p,hp,ok,small,accepted,covered,nomPaid,rotate,four,unit,reads,mixed,
    stable,signed,roomAtOrder⟩ := pick extra ae W opened origin
  obtain ⟨nom,smoothNom,ontoNom,readNom⟩ := nomPaid
  refine ⟨q₀,hq₀,p,hp,ok,small,accepted,covered,nom,?_⟩
  intro fast
  have fastCont (i : T.ids) : ContinuousOn (fast i) (T.smoothDomain i) :=
    native_grouped_frozen_continuous (rawSmooth:=rawSmooth) T i (nom i) (smoothNom i)
  refine ⟨smoothNom,ontoNom,readNom,fastCont,rotate,four,unit,reads,mixed,stable,signed,?_⟩
  intro order
  obtain ⟨rad,κ,cap,hrad,hκ,hcap,bySign⟩ := roomAtOrder order
  have both (sign : ℝ) (hs : sign=1 ∨ sign= -1) :
      FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
        imm q₀ p sign order rad κ cap ∧
      ∀ (i : T.ids) (key : CoreMark) (hk : key∈T.K i)
        (gm : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (_ : ∀ v:Fibre,v≠0 → 0<gm v v)
        (coords : Module.Basis (Fin n) ℝ Model) (σ : Fibre), nom i key σ=0 →
        let mk := T.decode i key
        let t := (originalChartTensorEquiv jg (T.K_point i key hk).1).symm σ
        stressMetricForm g mk.1 t t=1 →
        InstalledCubicSuccess jg gm coords (nom i key) (fast i key) σ sign := by
    let paidRoom := bySign sign hs
    refine ⟨paidRoom,?_⟩
    intro i key hk gm pos coords σ kernel
    exact native_frozen_success_at_grouped_key (rawSmooth:=rawSmooth) (spray:=sp) (q:=p)
      jg T i (ord i) (frame i) (nom i) (smoothNom i) (readNom i) key hk (primal i)
      (terms i key hk) q₀ imm order rad κ cap sign hrad.le hκ.le paidRoom gm pos coords σ kernel
  refine ⟨rad,κ,cap,hrad,hκ,hcap,both,?_⟩
  intro gm gmPos coords dim μ haar L hL
  exact native_grouped_signed_unit_guards (g:=g) jg gm gmPos coords dim T nom fast
    (fun i => (smoothNom i).continuousOn) fastCont ontoNom
    (fun sign hs i key hk v ker unit => (both sign hs).2 i key hk gm gmPos coords v ker unit)
    μ haar L hL

#print axioms native_grouped_frozen_continuous
#print axioms native_grouped_nominal_with_frozen_success
#print axioms native_grouped_frozen_covector
#print axioms native_structured_by_contractions
#print axioms native_gaussian_target_of_frozen_reads
#print axioms native_grouped_gaussian_key_read
#print axioms native_frozen_success_at_grouped_key
end GaussianCoreAtKey



end CommonBufferedParameter

end GroupedPacketCoreFamily


end ActualFullPolarModel

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

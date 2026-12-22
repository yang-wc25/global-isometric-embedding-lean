import CriticalEmbedding.Coefficients.NativePurchasedShapeHistoryCore

/-! All funded starts of one fixed elected trajectory carry the normal
columns and the terminal jet comparison at their original polar charts. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Coefficients.RewrittenPrefix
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

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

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

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialRef" => referenceGraph u physicalHeight s
local notation "graphCols" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "graphColsValid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "alphaRatios" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "realSt" => realize (n := n) innerData graphCols initialRef width alphaRatios pulseWidth αp
variable (doors : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
  let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s place.immersive place.door weak
    (fun i x _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "carry" => realize_carries innerData graphCols initialRef width alphaRatios pulseWidth αp graphColsValid doors bCount
local notation "prior" => realSt bCount
local notation "speed" => incomingPulseMark innerData graphCols initialRef prior graphColsValid carry pulseWidth
local notation "pulseTime" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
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

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidCols" => criticalHistoryColumns «D» h₇ graphCols
local notation "preHist" => historyMap (n := n) innerData paidCols (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width alphaRatios pulseWidth αp (bCount+1)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "pull" i:arg => ((atlas.chart i).symm : CriticalEmbedding.E n → M)

variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "grade" => (blocks.block 0).grade
local notation "Prefix" a:arg => nativePrefixGramError innerData paidCols (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width alphaRatios pulseWidth αp (atlas.chart a)
local notation "receipt" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := materialRawDecode q)
    (atlas := atlas) i grade U (fun _ => charge) hist c₀ c₁ held

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ordRatio" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ordRatio t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "shapeRoom" rm:arg a:arg order:arg charge:arg radius:arg held:arg histVal:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (seed:=seed) (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight)
  (weak:=weak) (fields:=fields) (h:=qFrame) material (atlas.chart ((rm).chart a)) rawSmooth order
  (Metric.closedBall (atlas.chart ((rm).chart a) a) ((rm).radius a/8))
  (Metric.ball (atlas.chart ((rm).chart a) a) ((rm).radius a/4)) charge radius held histVal η late

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)
local notation "columnRoom" h:arg η:arg cost:arg => TwoColumnRoom (n:=n) (d:=criticalDim n) (p:=criticalDim n)
  (q:=qFrame) (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2) h η cost

section PurchasedTerminalWidths

/-- Correction, height, rows and all funded chart windows at the specified
widths, for the original seed and the same projection doors. -/
def MeasuredTerminalRunFor {keepNormals : Bool} (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
    let paid := criticalHistoryColumns «D» h₇ (col held u pl)
    let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
      (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
    NativePrefixPayment U (recipe held) paid (criticalF u) grade t τ (entry/4) A base width p e ∧
    ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (blocks.block 1).grade (blocks.block 0).ε entry ∧
      OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
      OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
        G held τ t A fee η u pl seeds base width p axisPrice ∧
      ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
        FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (entry/4) A
          base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) ∧
        (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
          (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
        ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
          (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
          FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
            i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
        ∀ a∈rooms.centers,∀ center : Model,
          let i := rooms.chart a
          let win := starts i center
          purchasedPolarColumns keepNormals
            (OriginalPolarInitialNormalsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win)
            (OriginalPolarColumnsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win) ∧
          OriginalPolarShapeJetAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) material i a center win radius

def MeasuredTerminalRun (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

/-- Forget just the initial frame identities. The projection doors, cap,
and all initial windows are the witnesses in the supplied strong run. -/
theorem MeasuredTerminalRunFor.forget_initial_normals (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) :
    MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
    MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e := by
  rintro ⟨payment,runDoors,entrance,heightOk,first,analyticAt,axisAt,err,init,fixed,
    savedCap,savedBound,reads,starts,windows,atPolar⟩
  refine ⟨payment,runDoors,entrance,heightOk,first,analyticAt,axisAt,err,init,fixed,
    savedCap,savedBound,reads,starts,windows,?_⟩
  intro a ha center
  exact ⟨(atPolar a ha center).1.2,(atPolar a ha center).2⟩

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The last absolute width is fixed by the chosen polar seeds before
the user supplies a base-width ceiling. The error is measured on the
actual funded chart of every polar center. -/
def PricedMeasuredTerminalHistoryFor {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredTerminalRunFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

def PricedMeasuredTerminalHistory
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  PricedMeasuredTerminalHistoryFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl

/-- One request to the original base selector pays the geometric error
at every center. Pulse and terminal widths remain the ones in the
prefix payment and the same run retains all of its projection doors. -/
theorem OriginalMeasuredShapeHistoryFor.select_terminal_widths {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (unitRatio : τ≤1)
    (history : OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    PricedMeasuredTerminalHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  intro valid outputPrice early ratioSmall
  obtain ⟨seeds,chooseBase⟩ := history
  obtain ⟨_,last,lastPos,allCenters⟩ := OriginalPolarSeeds.original_terminal_width
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
    (C:=C) (code:=code) (σ:=χ) (strength:=held) (weight:=weight) (u:=u) (h₀:=s)
    (hu:=pl.smooth) (hi:=pl.immersive) (door:=pl.door) (weak:=weak) (fields:=fields) (names:=names)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (materialHeight:=height) (heightSmooth:=hh) (h₇:=h₇) (rooms:=rooms) (seeds:=seeds)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,run⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have payment := run.1
  have priorWidth (k : ℕ) (hk : k ≤ bCount) : (previousWidth base width k : ℝ) ≤ base := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let l : Fin bCount := ⟨k, by omega⟩
      rw [show k + 1 = l.val + 1 from rfl, previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l : ℝ) ≤ base :=
    (payment.ordinary_nesting l).trans (priorWidth l.val l.isLt.le)
  have pulse : (p : ℝ) ≤ base := payment.pulse_nesting.trans (priorWidth bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (col held u pl))
      (criticalF u) grade t τ (entry/4) A base width p e payment).2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le unitRatio)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  exact ⟨base,small.trans (min_le_left _ _),unit,lastHalf,tables,width,p,e,allWidth,
    pulse,terminal,ratio,smaller,allCenters e p (ratio.trans_lt ratioSmall) smaller,run⟩

theorem OriginalMeasuredShapeHistory.select_terminal_widths
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (unitRatio : τ≤1)
    (history : OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  exact OriginalMeasuredShapeHistoryFor.select_terminal_widths (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl unitRatio history

/-- The purchased program chooses its ratio against the original cutoff
atlas before it chooses the amplitudes, material graph or polar seeds.
Each later width request uses the terminal run selected by that program. -/
theorem MeasuredShapePurchaseFor.purchase_terminal_widths_observed {keepNormals : Bool}
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchaseFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro valid outputPrice early
  have ratioPos : 0<early.choose := early.choose_spec.1
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ := purchase
  refine ⟨ratioPos,cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room roomPos cap compare velocity
  obtain ⟨chosen,quartic,mc,mcPos,metric,atRequest⟩ := elect room roomPos cap compare velocity
  refine ⟨chosen,quartic,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,pick⟩ :=
    atHeld held large
  refine ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick (min ratioCap (early.choose/2)) (lt_min hRatio (half_pos ratioPos)) amplitudeCap hAmplitude
  have strict : τ<early.choose :=
    lt_of_le_of_lt (below.trans (min_le_right _ _)) (half_lt_self ratioPos)
  refine ⟨τ,hτ,below.trans (min_le_left _ _),strict,t,ht,maxA,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,place,history⟩ := atA A hA
  refine ⟨η,hη,u,place,?_⟩
  exact OriginalMeasuredShapeHistoryFor.select_terminal_widths (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance L α ax initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u place hτ.2 history strict

/-- The shape, initial normals and analytic quartic source share the same physical terminal widths. -/
def MeasuredQuarticTerminalRun (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
  ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F,
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀

/-- Transfer the receipt to the door proof carried by any projection of this very run. -/
theorem MeasuredQuarticTerminalRun.feedback_for_doors (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u pl) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale)
    (paid : MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e)
    (doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F) :
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ordRatio t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀ := by
  obtain ⟨earlier,rows⟩:=paid.2
  have same : earlier=doors := Subsingleton.elim _ _
  exact same ▸ rows

def PricedQuarticTerminalHistory
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u pl,∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) entry grade base ∧
        ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e

theorem OriginalTightFeedbackHistory.spend_terminal
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤shapeOrder) (order : shapeOrder+1≤G) (hx : 0≤axisPrice) (hl : 0<lower) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (unitRatio : τ≤1) (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ)
    (history : OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    τ<early.choose →
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
    (∀ a:↥rooms.centers,ElectedShapeChartRoom
      («D»:=«D») (seed:=seed) (spray:=spray) (q:=materialRawDecode q) (σ:=χ) (weight:=weight)
      (weak:=weak) (fields:=fields) (h:=qFrame) tensor (atlas.chart (rooms.chart a.1)) rawSmooth shapeOrder
      (Metric.closedBall (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/8))
      (Metric.ball (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/4)) charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*axisPrice)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(entry/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  intro valid outputPrice early ratioSmall costs chartRoom columnFit ratioSize actualFees
  obtain ⟨seeds,chooseBase⟩ := history
  obtain ⟨_,last,lastPos,allCenters⟩ := OriginalPolarSeeds.original_terminal_width
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
    (C:=C) (code:=code) (σ:=χ) (strength:=held) (weight:=weight) (u:=u) (h₀:=s)
    (hu:=pl.smooth) (hi:=pl.immersive) (door:=pl.door) (weak:=weak) (fields:=fields) (names:=names)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (materialHeight:=height) (heightSmooth:=hh) (h₇:=h₇) (rooms:=rooms) (seeds:=seeds)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,payment,doors,entrance,heightOk,first,feedback,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have priorWidth (k : ℕ) (hk : k ≤ bCount) : (previousWidth base width k : ℝ) ≤ base := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let l : Fin bCount := ⟨k, by omega⟩
      rw [show k + 1 = l.val + 1 from rfl, previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l : ℝ) ≤ base :=
    (payment.ordinary_nesting l).trans (priorWidth l.val l.isLt.le)
  have pulse : (p : ℝ) ≤ base := payment.pulse_nesting.trans (priorWidth bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (col held u pl))
      (criticalF u) grade t τ (entry/4) A base width p e payment).2.2.2.symm
  have terminal : (e:ℝ)≤p := by
    simpa only [one_mul] using (div_le_iff₀ p.property).mp (ratio.trans_le unitRatio)
  have lastHalf := small.trans (min_le_right _ _)
  have smaller := lt_of_le_of_lt (terminal.trans (pulse.trans lastHalf)) (half_lt_self lastPos)
  refine ⟨base,small.trans (min_le_left _ _),unit,lastHalf,tables,width,p,e,allWidth,
    pulse,terminal,ratio,smaller,allCenters e p (ratio.trans_lt ratioSmall) smaller,?_,⟨doors,feedback⟩⟩
  refine ⟨payment,doors,entrance,heightOk,first,?_,axisAt,error₀,init,fixed,cap,oldBound,reads,starts,components,?_⟩
  · intro c
    obtain ⟨s₁,hi⟩:=feedback.2 c
    exact ⟨s₁,hi.ordinary⟩
  intro a ha center
  let k : ↥rooms.centers := ⟨a,ha⟩
  let i := rooms.chart a
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (entry/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) href imm regular ranged heldPos solve
    (bCount+1) le_rfl
  have past := priorWidth bCount le_rfl
  have amounts := actualFees cap oldBound k
  obtain ⟨post,cuts⟩ := axisAt a ha
  have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor a center (starts i center) shapeOrder one order L upper lower (div_pos posA base.property) hl
    ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ (hist i) (fees i) radius tiny late (threshold k) (reader k)
    regular ranged outer layer solve heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
    ((payment.pulse_nesting.trans past).trans unit) ratioSize amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
    (chartRoom k) (columnFit k) (components i center) (reads i) post cuts
  exact ⟨⟨acquired.1,acquired.2.1⟩,acquired.2.2⟩

/-- The original quartic installation purchase, including the common block
prices, all orders of the reached source, and the selected width history. -/
def OriginalQuarticShapePurchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    : Prop :=
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl

theorem elect_full_quartic_measured_terminal
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (hTolerance:0<tolerance) (hShape:1≤shapeOrder) (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  intro fullOrder valid outputPrice early
  have ratioPos : 0<early.choose := early.choose_spec.1
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ := elect_full_quartic_prepaid_shape_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) tensor tolerance hTolerance shapeOrder hShape unitCutoff href imm regular ranged
    hflag hsite hd outer layer firsts hn hz solve prices
  refine ⟨ratioPos,cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room roomPos cap compare velocity
  obtain ⟨chosen,quartic,high,orders,mc,mcPos,metric,atRequest⟩ := elect room roomPos cap compare velocity
  refine ⟨chosen,quartic,high,orders,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,
    tiny,htiny,late,hlate,reader,threshold,_,_,shape,columnFit,pick⟩ :=
    atHeld held large
  refine ⟨ax,hx,initialPrice,hR,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain ⟨τ,hτ,below,t,ht,maxA,hmax,within,fee,hfee,atA⟩ :=
    pick (min ratioCap (early.choose/2)) (lt_min hRatio (half_pos ratioPos)) amplitudeCap hAmplitude
  have strict : τ<early.choose :=
    lt_of_le_of_lt (below.trans (min_le_right _ _)) (half_lt_self ratioPos)
  refine ⟨τ,hτ,below.trans (min_le_left _ _),strict,t,ht,maxA,hmax,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,place,rate,feesAt,history⟩ := atA A hA
  refine ⟨η,hη,u,place,?_⟩
  exact OriginalTightFeedbackHistory.spend_terminal (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance L α ax initialPrice fullOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u place (hShape.trans (le_max_left _ _)) (le_max_left _ _)
    hx.le hl hc.le hb (zero_lt_one.trans_le (hmin.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history strict shape columnFit rate feesAt

theorem MeasuredShapePurchase.purchase_terminal_widths_observed
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact MeasuredShapePurchaseFor.purchase_terminal_widths_observed (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
    tolerance shapeOrder purchase

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem MeasuredShapePurchase.purchase_terminal_widths
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
      tensor tolerance shapeOrder) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun i x => (fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tolerance cap₂ ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
              tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro valid outputPrice early
  obtain ⟨ratio,cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,elect⟩ :=
    MeasuredShapePurchase.purchase_terminal_widths_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
      tolerance shapeOrder purchase
  refine ⟨ratio,cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩



section FixedFlightReturnBudget

/-- Reserve the actual 514 reader derivatives while retaining a Taylor
order whose gain is strictly larger than the prescribed mean-error rate. -/
theorem fixed_flight_return_budget {e:ℝ} (positive:0<e) (small:e≤1/4) (L:ℕ)
    (returns:4<((L:ℝ)+1)*(32*e/10000)) :
    let p:=L-520
    520≤L ∧ p+517≤L ∧ (7/4:ℝ)<((p:ℝ)+1)*(e/640) ∧
      (9/8:ℝ)+1/64<((p:ℝ)+1)*(e/640) := by
  intro p
  have depth:520≤L:=by
    by_contra insufficient
    have limited:(L:ℝ)≤519:=by exact_mod_cast (show L≤519 by omega)
    have capped:=mul_le_mul_of_nonneg_left small
      (show 0≤(L:ℝ)+1 by positivity)
    nlinarith only [returns,limited,capped]
  have kept:p+520=L:=by dsimp only [p]; exact Nat.sub_add_cancel depth
  have castKept:(p:ℝ)+520=(L:ℝ):=by exact_mod_cast kept
  have total:(1250:ℝ)<((L:ℝ)+1)*e:=by nlinarith only [returns]
  have product:((p:ℝ)+1)*e=((L:ℝ)+1)*e-520*e:=by rw [←castKept]; ring
  have long:(1120:ℝ)<((p:ℝ)+1)*e:=by rw [product]; nlinarith only [total,small]
  have gain:(7/4:ℝ)<((p:ℝ)+1)*(e/640):=by nlinarith only [long]
  exact ⟨depth,by omega,gain,by linarith only [gain]⟩

/-- The quote is purchased three orders above the Taylor offset as well.
Its complete 514-derivative reader allowance is still part of the
original quartic source order. -/
theorem quarticFeedback_augmented_reader_order (m L p:ℕ) (paid:p+517≤L) :
    let J:=quarticFeedbackBase (m+p+3) L (0:Fin 2).castSucc+3
    J+514≤quarticFeedbackOrder m L := by
  intro J
  change m+p+3+2*(L+1)+3+514≤m+5+3*L
  omega

/-- The enlarged physical flight remains in the original interpolation
band. Its gain depends only on the block exponent. -/
theorem fixed_flight_exponent_band {e:ℝ} (positive:0<e) :
    let z:=e-2*(e/640)
    0<z ∧ e-e/256≤z ∧ z≤e := by
  intro z
  dsimp only [z]
  constructor
  · linarith only [positive]
  constructor <;> linarith only [positive]

theorem fixed_flight_scale_gaps {e x β:ℝ} (fine:e≤x) :
    let z:=e-2*(e/640)
    e/640≤x/2-z/2 ∧ e/640-β≤x/2-β-z/2 := by
  intro z
  dsimp only [z]
  constructor <;> linarith only [fine]

/-- The physical wavelength and the enlarged flight have a positive
power ratio; the second estimate keeps the separate cutoff loss β. -/
theorem fixed_flight_scale_ratios {e x β h:ℝ} (positive:0<h) (small:h≤1) (fine:e≤x) :
    let z:=e-2*(e/640)
    h^(x/2)/h^(z/2)≤h^(e/640) ∧
      h^(x/2-β)/h^(z/2)≤h^(e/640-β) := by
  intro z
  have gaps:=fixed_flight_scale_gaps (β:=β) fine
  constructor
  · rw [←Real.rpow_sub positive]
    exact Real.rpow_le_rpow_of_exponent_ge positive small gaps.1
  · rw [←Real.rpow_sub positive]
    exact Real.rpow_le_rpow_of_exponent_ge positive small gaps.2

/-- Buy a Taylor remainder ceiling before the first amplitude. The same
ceiling works for every smaller amplitude and every already bounded
ratio between wavelength and flight radius. -/
theorem exists_fixed_flight_taylor_entry {e:ℝ} (positive:0<e) (small:e≤1/4) (L:ℕ)
    (returns:4<((L:ℝ)+1)*(32*e/10000))
    (K c ε₀:ℝ) (cost:0≤K) (scale:0≤c) (tolerance:0<ε₀) :
    let p:=L-520
    ∃ entry₀>0,entry₀≤1 ∧ ∀ h:ℝ,0<h→h≤entry₀→
      ∀ t:ℝ,0≤t→t≤c*h^(e/640)→K*t^(p+1)≤ε₀*h^(9/8:ℝ) := by
  intro p
  have paidOrder:=fixed_flight_return_budget positive small L returns
  let power:=((p:ℝ)+1)*(e/640)
  let gap:=power-(9/8:ℝ)
  have gapPos:0<gap:=by
    have reserve:=paidOrder.2.2.2
    dsimp only [gap,power,p] at *
    linarith only [reserve]
  let budget:=K*c^(p+1)
  have budgetNN:0≤budget:=mul_nonneg cost (pow_nonneg scale _)
  have bought:=fixedSourceThreshold_spec budgetNN gapPos tolerance
  refine ⟨min 1 (fixedSourceThreshold budget gap ε₀),lt_min zero_lt_one bought.1,
    min_le_left _ _,?_⟩
  intro h hp used t ht bound
  have spent:=bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    budget budgetNN le_rfl
  have absorbed:h^gap*budget≤ε₀:=by
    simpa only [one_mul,mul_one,pow_one] using spent
  have powers:(h^(e/640))^(p+1)=h^power:=by
    rw [←Real.rpow_mul_natCast hp.le]
    congr 1
    dsimp only [power]
    push_cast
    ring
  have split:h^power=h^gap*h^(9/8:ℝ):=by
    rw [←Real.rpow_add hp]
    congr 1
    dsimp only [gap]
    ring
  calc
    K*t^(p+1)≤K*(c*h^(e/640))^(p+1):=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht bound _) cost
    _=budget*h^power:=by rw [mul_pow,powers]; dsimp only [budget]; ring
    _=(h^gap*budget)*h^(9/8:ℝ):=by rw [split]; ring
    _≤ε₀*h^(9/8:ℝ):=
      mul_le_mul_of_nonneg_right absorbed (Real.rpow_nonneg hp.le _)

end FixedFlightReturnBudget

/-- In stage zero the high prefix grade used above already covers the
actual smoothing moments and their one-derivative shift. -/
theorem physical_first_curvature_grade {comparison velocity:ℕ→ℝ≥0}
    (prices:ObservedQuarticBlockPrices blocks comparison velocity) (shapeOrder:ℕ) :
    let m₁:=(blocks.block 1).grade
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let G:=max (fullOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    J+513+1≤G := by
  intro m₁ J fullOrder G
  have enough:J+514≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0):=by
    have paid:=(native_quartic_moment_orders n 0 m₁).2
    simpa only [J,m₁,(prices.prices 1).1,physicalQuarticFeedbackOrder] using paid
  have full:physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)≤fullOrder:=
    (Nat.le_succ _).trans (le_max_right _ _)
  exact (show J+513+1≤fullOrder+1 by omega).trans (le_max_left _ _)

end PurchasedTerminalWidths

open SignedPencils SignedPencils.P03 SignedPencils.P04


/-- Apply the grouped election to the buffered material on the prescribed
smooth reference. Its seed, inventory, integer search region, old and bank
cutoff libraries and raw coefficient parameter survive the election. -/
theorem BufferedGaussianMaterialData.elect_grouped_measured_material_for {keepNormals : Bool}
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          ∀ {dim : ℕ} (rowNames : Fin dim≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n))),
          FundedGroupedPencilFiberFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=rowNames) (material:=material) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region := by
  intro hd
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,menu⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  intro region vol dim rowNames
  exact NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for (keepNormals:=keepNormals)
    (hh:=hh) (seed:=seed) (b:=_) («D»:=«D») (g:=g) (C:=C) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (weight:=weight)
    (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=rowNames) (material:=material)
    large unitCutoff href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank library w region (menu region vol)

theorem BufferedGaussianMaterialData.elect_grouped_measured_material
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          ∀ {dim : ℕ} (rowNames : Fin dim≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n))),
          FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=rowNames) (material:=material) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region := by
  exact BufferedGaussianMaterialData.elect_grouped_measured_material_for (keepNormals:=false) (hh:=hh) (atlas:=atlas) (material:=material)
    large unitCutoff href imm neighborhoods Nmin source


section CanonicalMeasuredMaterial

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

/-- The inventory accounts for the ordinary rows, the spare pulse row
and the remaining reference-normal rows in the critical target. -/
theorem inventory_measured_output_count («D» : NativeInventory IM M n pos) :
    criticalDim n-n=«D».beforePulse+(1+((2*n-1)-n)) := by
  have step (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have first := step (n-1)
  rw [Nat.sub_add_cancel (show 1≤n from pos)] at first
  have second := step n
  have sourceCount : criticalDim n=(n+1).choose 2 := by
    simp [criticalDim,Nat.choose_two_right,Nat.mul_comm]
  have recorded := «D».heldCount
  omega

/-- Consecutive row names first enumerate the ordinary register, then the
single pulse row, then the remaining reference-normal coordinates. -/
def inventoryMeasuredRowNames («D» : NativeInventory IM M n pos) :
    Fin (criticalDim n-n) ≃ Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)) :=
  let pulse : Fin 1 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  (finCongr (inventory_measured_output_count «D»)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin «D».beforePulse))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr pulse (Equiv.refl (Fin ((2*n-1)-n)))))))

/-- Use the registered unordered stress entries in the model's standard
orthonormal basis. The preliminary dimension identification cancels in
the registered tensor evaluation. -/
def registeredMaterialTensor (n : ℕ) :
    StressCoordinateModel n≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n) :=
  let primal := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let j := (NativeStress.coordinateEquiv primal).symm.toLinearEquiv
  let entries := (EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun
  entries.trans ((registeredStressCoordinates primal j).symm.trans j)

theorem registeredMaterialTensor_mixed (n : ℕ) (v : StressCoordinateModel n)
    (ξ η : StrongDual ℝ (CriticalEmbedding.E n)) :
    ξ (contractionKernelCovectorEval (registeredMaterialTensor n v) η)=
      pencilStressReading (terminalCovectorBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        ((EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun v) ξ η := by
  let primal := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let j := (NativeStress.coordinateEquiv primal).symm.toLinearEquiv
  exact registeredStressCoordinates_mixed primal j
    ((EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis.equivFun v) ξ η

/-- All three dimension bounds precede the material manifold, its metric
and the chosen reference. -/
def originalMeasuredThreshold : ℕ :=
  max (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold

theorem originalMeasuredThreshold_spec (large : originalMeasuredThreshold≤n) :
    max originalFourThreshold physicalSchurThreshold≤n ∧
      max physicalSchurThreshold exactNativeGroupThreshold≤n := by
  have reference : max originalFourThreshold physicalSchurThreshold≤n :=
    (le_max_left (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold).trans large
  exact ⟨reference,max_le ((le_max_right _ _).trans reference)
    ((le_max_right (max originalFourThreshold physicalSchurThreshold) exactNativeGroupThreshold).trans large)⟩

/-- The complete measured material on the chosen atlas, with every output
label and every source tensor specified directly by the inventory. -/
def CanonicalGroupedMeasuredMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
            (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
            (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
            (names:=inventoryMeasuredRowNames «D») (material:=registeredMaterialTensor n) imm r Nmin f₀ (fun _ => contMDiff_const) t old bank w region

theorem BufferedGaussianMaterialData.canonical_grouped_material
    (large : originalMeasuredThreshold≤n) (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (source : BufferedGaussianMaterialData f imm g neighborhoods Nmin g₀ h₇ height s dist cb db lim) :
    CanonicalGroupedMeasuredMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas := by

  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,menu⟩ :=
    BufferedGaussianMaterialData.elect_grouped_measured_material
      (hh:=hh) (atlas:=atlas) (material:=registeredMaterialTensor n)
      (originalMeasuredThreshold_spec large).2 unitCutoff href imm neighborhoods Nmin source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact fun region positive => menu region positive (inventoryMeasuredRowNames «D»)


end CanonicalMeasuredMaterial

section CriticalReadingMatrices

open Module SignedPencils.P03 SignedPencils.P04

/-- One absolute threshold pays for the original four-frame and grouped
elections, the strictly subcritical complex radical fee, and the signed
Schur incidence inequalities. -/
def originalCriticalMeasurementThreshold : ℕ :=
  max originalMeasuredThreshold nativeComplexDirectionThreshold

theorem originalCriticalMeasurementThreshold_spec {n : ℕ}
    (large : originalCriticalMeasurementThreshold≤n) :
    originalMeasuredThreshold≤n ∧ nativeCoefficientThreshold 35≤n ∧
    FundedInertia.fundedInertiaThreshold 35≤n ∧ nativeBasicRankThreshold≤n ∧
    physicalSchurThreshold≤n ∧ exactNativeGroupThreshold≤n ∧ 17*96≤n ∧
    100*(13603*(Nat.sqrt n+1))<n := by
  have measured : originalMeasuredThreshold≤n := (le_max_left _ _).trans large
  have direction : nativeComplexDirectionThreshold≤n := (le_max_right _ _).trans large
  obtain ⟨first,second⟩ := originalMeasuredThreshold_spec measured
  have four : originalFourThreshold≤n := (le_max_left _ _).trans first
  have basic : nativeBasicRankThreshold≤n := (le_max_left _ _).trans four
  have hier : max (nativeCoefficientThreshold 35) (FundedInertia.fundedInertiaThreshold 35)≤n :=
    (le_max_right _ _).trans basic
  have schur : physicalSchurThreshold≤n := (le_max_left _ _).trans second
  have groupCount : 17*96≤n :=
    (show 17*96≤1000000000000 by decide).trans (physicalSchurThreshold_spec schur).1
  exact ⟨measured,(le_max_left _ _).trans hier,(le_max_right _ _).trans hier,basic,schur,
    (le_max_right _ _).trans second,groupCount,nativeComplexDirectionThreshold_fee direction⟩

/-- The registered real stress has the critical number of columns. The
paid register has the inventory's held cardinality, whereas the complete
register also includes all of the reference-normal components. -/
theorem inventory_registered_matrix_counts («D» : NativeInventory IM M n pos) :
    Fintype.card (Fin ((n+1).choose 2))=criticalDim n ∧
      Fintype.card (Fin («D».beforePulse+1))=(n-1).choose 2 ∧
      Fintype.card (Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))=criticalDim n-n ∧
      criticalDim n=n+(criticalDim n-n) := by
  have critical : criticalDim n=(n+1).choose 2 := by
    simp [criticalDim,Nat.choose_two_right,Nat.mul_comm]
  have step : (n+1).choose 2=n.choose 2+n := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have lower : n≤criticalDim n := by omega
  refine ⟨(Fintype.card_fin _).trans critical.symm,(Fintype.card_fin _).trans «D».heldCount,?_,by omega⟩
  exact (Fintype.card_congr (inventoryMeasuredRowNames «D»).symm).trans (Fintype.card_fin _)

section MatrixCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {columns rows : ℕ}

/-- Column `k` is the original register on the stress corresponding to the
`k`-th coordinate vector. This uses the prescribed fiber coordinates at
the observation point. -/
def originalReadingMatrix (co : V ≃ₗ[ℝ] (Fin columns → ℝ)) (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    Matrix (Fin rows) (Fin columns) ℝ :=
  LinearMap.toMatrix' (read.comp co.symm.toLinearMap)

theorem originalReadingMatrix_entry (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (i : Fin rows) (k : Fin columns) :
    originalReadingMatrix co read i k=read (co.symm (Pi.single k 1)) i :=
  LinearMap.toMatrix'_apply _ i k

theorem originalReadingMatrix_apply (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (v : V) :
    (originalReadingMatrix co read).mulVec (co v)=read v :=
  (LinearMap.toMatrix'_mulVec (read.comp co.symm.toLinearMap) (co v)).trans
    (congrArg read (co.symm_apply_apply v))

private theorem originalReadingMatrix_linear (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    (originalReadingMatrix co read).mulVecLin=read.comp co.symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  exact LinearMap.toMatrix'_mulVec _ v

/-- Transport elements of the actual null space through the same coordinate
map that evaluates all of its rows. -/
def originalReadingMatrix_kernelEquiv (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) :
    (originalReadingMatrix co read).mulVecLin.ker ≃ₗ[ℝ] read.ker := by
  rw [originalReadingMatrix_linear]
  exact NativeStress.kernelEquiv co.symm read

theorem originalReadingMatrix_rank (co : V ≃ₗ[ℝ] (Fin columns → ℝ))
    (read : V →ₗ[ℝ] (Fin rows → ℝ)) (onto : Surjective read) :
    (originalReadingMatrix co read).rank=rows := by
  have sur : Surjective (originalReadingMatrix co read).mulVecLin := by
    intro y
    obtain ⟨v,hv⟩ := onto y
    exact ⟨co v,(originalReadingMatrix_apply co read v).trans hv⟩
  rw [Matrix.rank,LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_fin_fun]

end MatrixCoordinates

/-- The held register on this material chart, before adding the remaining
reference-normal readings. -/
def OriginalRegisteredGammaAt
    (k : PaidMark n M lowerₚ upperₚ) {c : M} (chart : k.1∈(extChartAt IM c).source) : Prop :=
    let co := originalStressCoordinates b chart
    let read := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε k
    let H := originalReadingMatrix co read
    (∀ Q : Old k.1,H.mulVec (co Q)=read Q) ∧
      (∀ u v j,H.mulVec (co (stressProductProbe k.1 u v)) j=Γ j u v) ∧
      H.rank=(n-1).choose 2 ∧ finrank ℝ H.mulVecLin.ker=2*n-1 ∧
      ∃ lift : (Fin («D».beforePulse+1) → ℝ) →ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ),
        H.mulVecLin.comp lift=LinearMap.id

include rawSmooth in
/-- Every ordinary and pulse row of the canonical matrix is the original
positive-coupling tensor evaluated on the same ordered pair of tangent
vectors. The kernel dimension counts only those held rows. -/
theorem ElectedPulseGeometry.registered_gamma_rows
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (k : PaidMark n M lowerₚ upperₚ) {c : M} (chart : k.1∈(extChartAt IM c).source) :
    OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
      (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) k chart := by
  let co := originalStressCoordinates b chart
  let read := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
  let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε k
  let H := originalReadingMatrix co read
  have held : ExactHeldMap n read := ((geom.choose_spec.2.2.1 k).1).1
  have values := native_original_products «D» raw rawSmooth z m ρ θ d ds δ C code ε k
  have onto : Surjective H.mulVecLin := by
    intro v
    obtain ⟨Q,eq⟩ := held.1 v
    exact ⟨co Q,(originalReadingMatrix_apply co read Q).trans eq⟩
  refine ⟨originalReadingMatrix_apply co read,?_,(originalReadingMatrix_rank co read held.1).trans «D».heldCount,
    (originalReadingMatrix_kernelEquiv co read).finrank_eq.trans held.2.1,
    H.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)⟩
  intro u v j
  exact (congrFun (originalReadingMatrix_apply co read (stressProductProbe k.1 u v)) j).trans
    (values u v j)


section FullMatrixRows

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {columns h m₀ r : ℕ}

/-- The three families of rows and the common null space of the two
operators from which they were formed. The last columns of the stress
coordinate system participate in the same matrix multiplication. -/
structure OriginalCompleteMatrixRows (co : V≃ₗ[ℝ](Fin columns→ℝ))
    (names : Fin h≃Fin m₀⊕(Unit⊕Fin r)) (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W)
    (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W) : Prop where
  ordinary : ∀ i j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inl i)) j=originalReadingMatrix co G i.castSucc j
  pulse : ∀ j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inr (.inl ()))) j=originalReadingMatrix co G (Fin.last m₀) j
  referenceNormal : ∀ i j, originalReadingMatrix co (completePacketOperator names frame G R)
    (names.symm (.inr (.inr i))) j=
      inner ℝ (frame ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (R (co.symm (Pi.single j 1)))
  nullSpace : ∀ v, v∈(originalReadingMatrix co (completePacketOperator names frame G R)).mulVecLin.ker ↔
    co.symm v∈G.ker ∧ co.symm v∈R.ker
  rowRank : (originalReadingMatrix co (completePacketOperator names frame G R)).rank=h
  complexRowRank : ((originalReadingMatrix co (completePacketOperator names frame G R)).map Complex.ofReal).rank=h
  nullity : finrank ℝ (originalReadingMatrix co (completePacketOperator names frame G R)).mulVecLin.ker+r=
    finrank ℝ G.ker

theorem originalCompleteMatrixRows (co : V≃ₗ[ℝ](Fin columns→ℝ)) (names : Fin h≃Fin m₀⊕(Unit⊕Fin r))
    (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    OriginalCompleteMatrixRows co names frame G R := by
  let full := completePacketOperator names frame G R
  have rank := originalReadingMatrix_rank co full (completePacketOperator_onto names frame G R hG hR)
  refine ⟨?_,?_,?_,?_,rank,(SignedPencils.P03.real_matrix_complexification_rank _).trans rank,?_⟩
  · intro i j
    rw [originalReadingMatrix_entry,originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro j
    rw [originalReadingMatrix_entry,originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro i j
    rw [originalReadingMatrix_entry]
    simp [completePacketOperator]
  · intro v
    rw [originalReadingMatrix_linear]
    change co.symm v∈(completePacketOperator names frame G R).ker ↔ co.symm v∈G.ker⊓R.ker
    rw [completePacketOperator_ker]
  · rw [(originalReadingMatrix_kernelEquiv co full).finrank_eq]
    exact (completePacketOperator_rank names frame G R hG hR).2

/-- Changing the orthonormal output coordinates leaves the numerical
null space unchanged in the given material coordinates. -/
theorem originalCompleteMatrixRows_kernel_frame
    (co : V≃ₗ[ℝ](Fin columns→ℝ)) (names : Fin h≃Fin m₀⊕(Unit⊕Fin r))
    (first second : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) (G : V→ₗ[ℝ](Fin (m₀+1)→ℝ)) (R : V→ₗ[ℝ]W) :
    (originalReadingMatrix co (completePacketOperator names first G R)).mulVecLin.ker =
    (originalReadingMatrix co (completePacketOperator names second G R)).mulVecLin.ker := by
  ext v
  simp only [originalReadingMatrix_linear,LinearMap.mem_ker,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change co.symm v∈(completePacketOperator names first G R).ker ↔
    co.symm v∈(completePacketOperator names second G R).ker
  rw [completePacketOperator_ker,completePacketOperator_ker]

end FullMatrixRows

end CriticalReadingMatrices

#print axioms MeasuredShapePurchase.purchase_terminal_widths
#print axioms exists_fixed_flight_taylor_entry
#print axioms BufferedGaussianMaterialData.canonical_grouped_material
#print axioms ElectedPulseGeometry.registered_gamma_rows
#print axioms originalCompleteMatrixRows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

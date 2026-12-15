import CriticalEmbedding.Coefficients.NativeRegisteredExecutedRun
import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart

/-!
# Choose the signed material and run the transfer at its own prices

The copy-first election supplies the two signs and the held graph.
Its second parameter appears in both the Gaussian rooms and the actual
history. A loss function and the four prices may depend on the elected
rooms. They are fixed before an installation or any later failed test.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance runRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance runSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredRunChartFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

private abbrev electedRunRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Installation.PolarGap
private local instance registeredNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable [DecidableEq «ι»]
variable {atlas rawSmooth core copies}
open scoped NNReal
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t

local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => electedRunRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

/-- Use the fiber norm of the prescribed metric, just as in OriginalInstalledHeight. -/
private local instance (priority := 2100) registeredRunTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open SpatialGridPriceBook
local notation "Pos" => {t : ℝ // 0 < t}
universe uMenu

variable {RunRow RunColumn BasisIndex : Type*} {qFrame : ℕ}
    [NormedAddCommGroup RunRow] [InnerProductSpace ℝ RunRow] [FiniteDimensional ℝ RunRow]
    [NormedAddCommGroup RunColumn] [NormedSpace ℝ RunColumn]
    [Fintype BasisIndex] [DecidableEq BasisIndex]
    (identify : RunRow ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis BasisIndex ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (axis : Module.Basis BasisIndex ℝ RunColumn)
    (windows : MixedPriceGeometry atlas)

universe uTests

/-- The order choices, blocks, reserve, history and achieved metric or
obstruction available for a specified spray and Gaussian parameter. The
caller may choose the sampling loss after examining the finite rooms. -/
def RegisteredCurvatureOffer
    (support : MaterialPhaseCollar atlas windows.window)
    (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db) : Prop :=
    ∀ {Test : Type uTests} [Fintype Test] {radius : ℝ}, 0 < radius →
    ∀ (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos),
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let minimum := fun i ↦ max 1 (floor i)
    ∃ orders : ℕ → SamplingOrders, ∀ requested : ℕ,
    let order := nativeProtectedOrder n requested
    ∃ collar : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    ∃ chartPrice > (0:ℝ),
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g atlas cut h₇ hcb hdb radius ∧
    ∃ lowCost > (0:ℝ), ∃ slopeCost highCost : ℕ → ℕ → ℝ,
    (∀ r d, 1 ≤ slopeCost r d ∧ 0 < highCost r d) ∧
    ∃ (metric : ℝ) (mpos : 0 < metric), metric ≤ 1/2 ∧ WeightMetricAllowance g atlas metric ∧
    ∀ {Tag : Type uMenu} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
    let billed := HistoryModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, billed i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=qFrame) identify dual axis atlas windows plan r =
        earlySampling (q:=qFrame) identify dual axis atlas windows r (loss r)) ∧
      ∃ blocks : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      let G := max (order+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
      1 ≤ (registeredMenuError plan 0 1:ℝ) ∧ (4:ℝ)*1 ≤ ((blocks.block 0).comparisonPrice:ℝ) ∧
      max 1 (blocks.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
      let common := fun r ↦ registeredReceiverCap (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)
      let commonPos := fun r ↦ (registered_receiver_cap_spec (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)).1
      let submit := fun r ↦ min (request r : ℝ) (common r)
      let req := fun r ↦ lt_min (request r).property (commonPos r)
      let accepted := weightInitialAllowance submit limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget atlas blocks ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds atlas blocks ask common positive commonPos guard hg k).1
      let h := installedQuarticAmplitude atlas blocks paid guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks ask common positive commonPos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      let firstTolerance := nativeFirstMetricPrice atlas (blocks.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let fineAmp := installedQuarticAmplitude atlas blocks fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ fineAmp ≤ h ∧ fineAmp/h ≤ (firstTolerance:ℝ) ∧
      let fineRequest := weightInitialAllowance fine metric
      let hp := weightInitialAllowance_pos finePos mpos
      let entrance := installedQuarticAmplitude atlas blocks fineRequest guard hg
    ∃ threshold≥(1:ℝ),∀ held≥threshold,
    ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
    ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
    ∃ hessian > (0:ℝ), ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
    ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
    ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
      let μ := A*(termR τ t)
      ∃ (slopePos : 0 < μ) (unit : μ ≤ 1),
      ∀ bound > (0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u μ entrance (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
        let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
        let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
          (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
        NativePrefixPayment collar (recipe held) bank₀ (criticalF u) (blocks.block 0).grade t τ (entrance/4) A base width p e ∧
        ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
          let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
          ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=fineRequest) (hα:=hp)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ,
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*μ) last
              (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=paid) (hα:=paidPos)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ ∧
          (∀ centers : «ι» → Model, ∀ i y, y ∈ atlas.observationSet centers e i →
            ∀ k ≤ order, ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖ ≤
                chartPrice+1+(if k=0 then hessian else 1)) ∧
          (∀ centers : «ι» → Model, ∀ he : (e:ℝ) ≤ 1,
            (∀ i y, y ∈ atlas.observationSet centers e i → ∀ k ≤ (blocks.block 0).grade,
              ‖iteratedFDeriv ℝ k (chartTensorField (atlas.nativeCharts centers e i)
                (originalTransferDemand g last ((e:ℝ)*μ) h).val) y‖ ≤ (firstTolerance:ℝ)) ∧
            RegisteredMovingOutcome (q:=qFrame) identify dual axis atlas windows support g plan
              blocks loss menu index packet owner gap L α guard hg metric accepted paid common h start
              last installed.1 e μ slopePos unit centers he order chartPrice lowCost slopeCost highCost) ∧
          OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
            (analytic:=fineRequest) (hα:=hp) (guard:=guard) (hg:=hg) ∧
          OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
          ∃ err : ℝ,PrefixInitialData collar (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
            FixedPrefixChartPrices collar (recipe held) bank₀ (criticalF u) G t τ (entrance/4) A
              base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entrance/4)/((bCount:ℝ)+2) ∧
            (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (collar.patch i) G width p
              (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
            ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
              FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
                (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
                (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
                i center (starts i center) order (hist i) (fees i) bill

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory
open scoped MeasureTheory
local notation "Label" => Fin (4*n)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B

variable (support : MaterialPhaseCollar atlas windows.window)
  (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)

/-- The selected parameter belongs to the original open set, obeys the
extra full-measure condition and supplies the two signed menus. The
subsequent execution uses this same parameter even if the loss or the
required geometry orders are determined by these menus. -/
def RegisteredExecutedProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) («ord»:=orderₚ) y) ∧
            (∀ order : ℕ,∃ r κ cap : ℝ,0 < r ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B' imm q p sign order r κ cap) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            RegisteredCurvatureOffer (qFrame:=qFrame) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
              identify dual axis windows support cut hcb hdb

/-- Make one signed election and execute the first edge in that family. -/
theorem BufferedGaussianProgram.to_registered_executed_program (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm)
    (inside : ∀ i, tsupport (atlas.part i) ⊆ windows.window i)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    RegisteredExecutedProgram (qFrame:=qFrame) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      identify dual axis windows support cut hcb hdb imm := by
  obtain ⟨E,V,B',op,slab,sm,norm,comparison,live,pick⟩ := rotation
  refine ⟨E,V,B',op,slab,sm,norm,comparison,live,?_⟩
  intro extra ae W opened zero
  obtain ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms⟩ := pick extra ae W opened zero
  have hasGroup : 17*96≤n := (show 17*96≤1000000000000 by decide).trans
    (physicalSchurThreshold_spec large).1
  have charts := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) imm geom hasGroup groups
  refine ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms,charts,?_⟩
  intro Test finite radius hr loss floor rawRate conversion
  exact elect_registered_curvature_runs (qFrame:=qFrame) (hh:=hh) (seed:=seed) (spray:=live)
    (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) identify dual axis windows
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer
    (@firsts) hn hz solved prices support inside cut hcb hdb hr loss floor rawRate conversion hdist

/-- The actual affine field and incoming collars of the selected graph.
The switch derivative survives the election for use in the chart readers. -/
theorem NamedBufferedGaussianGraphFiber.elect_registered_executed_program_with_masks (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (inside : ∀ i, tsupport (atlas.part i) ⊆ windows.window i)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
        (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
        (∀ J : Finset (RetainedSite n («D».beforePulse+1)),(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
        ∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            RegisteredExecutedProgram (qFrame:=qFrame) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies)
              identify dual axis windows support cut hcb hdb imm := by
  classical
  intro raw' smoothRaw base'
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,prog.switch_smooth,copies,χ,inner,layer,nerve,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  refine ⟨z,m,member,candidate,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy upper positive
  refine ⟨ε,interval,solved,geom,(@firsts),prices,?_⟩
  exact BufferedGaussianProgram.to_registered_executed_program (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (qFrame:=qFrame)
    identify dual axis windows support cut hcb hdb
    href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer (@firsts) hn hz solved prices large geom buffer inside hdist

/-- Forget the additional mask readings while keeping the original election. -/
theorem NamedBufferedGaussianGraphFiber.elect_registered_executed_program (large : physicalSchurThreshold≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm)
    (inside : ∀ i, tsupport (atlas.part i) ⊆ windows.window i)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            RegisteredExecutedProgram (qFrame:=qFrame) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies)
              identify dual axis windows support cut hcb hdb imm := by
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,_,_,_,code,inCode,pick⟩ :=
    NamedBufferedGaussianGraphFiber.elect_registered_executed_program_with_masks
      (qFrame:=qFrame) (hh:=hh) (seed:=seed) (weight:=weight) (weak:=weak) (fields:=fields)
      («D»:=«D») (b:=b) (g:=g) (C:=C) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      identify dual axis windows support cut hcb hdb large href imm r Nmin f₀ hf₀ t
      old bank library w region fiber inside hdist
  exact ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,code,inCode,pick⟩

#print axioms RegisteredCurvatureOffer
#print axioms RegisteredExecutedProgram
#print axioms BufferedGaussianProgram.to_registered_executed_program
#print axioms NamedBufferedGaussianGraphFiber.elect_registered_executed_program_with_masks
#print axioms NamedBufferedGaussianGraphFiber.elect_registered_executed_program

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

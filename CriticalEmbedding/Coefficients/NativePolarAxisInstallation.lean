import CriticalEmbedding.Coefficients.NativeNamedAnalyticWindow
import CriticalEmbedding.Coefficients.NativePolarSeedElection

/-! Complete post-pulse axis and cutoff estimates for the original
material program. Its analytic first table, chart centers, prices and
normal seeds are read from one execution. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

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

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
private theorem polar_total_ratio {m : ℕ} {τ A : ℝ} {t : Fin m → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ j, t j ∈ Ioc (0:ℝ) 1) (hA : A ∈ Ioc (0:ℝ) 1) :
    0 < A * totalRatio τ t ∧ A * totalRatio τ t ≤ 1 := by
  have pos : 0 < ∏ j, t j := Finset.prod_pos fun j _ => (ht j).1
  have unit : (∏ j, t j) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  exact ⟨mul_pos hA.1 (mul_pos hτ.1 pos),
    (mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le unit).trans hτ.2)).trans hA.2⟩

private theorem polar_last_width {m : ℕ} (base : Installation.FiniteInstallationFamily.Scale)
    (width : Fin m → Installation.FiniteInstallationFamily.Scale)
    (nested : ∀ i, (width i : ℝ) ≤ previousWidth base width i.val) :
    (previousWidth base width m : ℝ) ≤ base := by
  have step (j : ℕ) (hj : j ≤ m) : (previousWidth base width j : ℝ) ≤ base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin m := ⟨j, hj⟩
      rw [show j+1 = l.val+1 from rfl, previousWidth_succ base width l]
      exact (nested l).trans (ih (Nat.le_of_succ_le hj))
  exact step m le_rfl

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) axisFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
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

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev axisRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (axisRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev axisWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => axisWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "graphValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "ordinaryRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "graphStageₚ" => realize (n := n) innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp graphValidₚ doors bCount
local notation "priorStateₚ" => graphStageₚ bCount
local notation "speed" => incomingPulseMark innerData columns initialGraphₚ priorStateₚ graphValidₚ carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "pulseTableₚ" => Th time
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width ordinaryRatesₚ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  pulseTableₚ lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paidColumnsₚ physical width ordinaryRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap pulseTableₚ H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
private abbrev axisChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => axisChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "firstEntryₚ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev axisFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "firstGradeₚ" => axisFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) firstEntryₚ (And.left entrySpec) (And.left (And.right entrySpec))
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => axisWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg smoothPl:arg immersivePl:arg doorPl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    smoothPl hh immersivePl doorPl rooms names
local notation "fraction" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)

/-- The local frame in these bounds is the original carried frame of
the already selected base, widths and horizontal map. -/
def OriginalPolarAxisRows (J : ℕ) (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ)
    (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p : Installation.FiniteInstallationFamily.Scale) (bill : ℝ) : Prop :=
  ∀ a∈rooms.centers,let e := atlas.chart (rooms.chart a)
    let cd := (recipe held).inChart e
    let cb := (criticalHistoryColumns «D» h₇ (col held u pl)).inChart e
    let init := (criticalF u) ∘ (e.symm : Model→M)
    let axis := fun (i : Fin qFrame) x =>
      (seeds.critical a (e.symm x) ((EuclideanSpace.basisFun (Fin qFrame) ℝ) i)).val
    let prior := ordinaryPrefix (n:=n) cd cb init width (fun i => A*prefixRatio t i.castSucc) bCount
    let post := pulseStep (n:=n) cd cb prior p (A*(pulseR t))
    (∀ i,ContDiffOn ℝ ∞ (post.read (axis i)) (ballAt a) ∧
      WeightedJetBound J p (ballAt a) (post.read (axis i)) bill) ∧
    ∀ j (S : Set Model),S⊆ballAt a →
      JetBudget J p (ballAt a) S (fraction j ∘ (e.symm : Model→M)) 2

def OriginalMeasuredPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- Preserve the numerical bound for the very old error carried into
the physical shape window and the analytic entrance. -/
def OriginalTightPolarHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

/-- The feedback source member carries the attained positive rows and a common
high-order tail for every choice of chart centers. -/
def OriginalMeasuredFeedbackAtObserver (G:ℕ) (observer:ℕ→ℕ) (L α:ℝ) : Prop :=
  OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) G ∧
  ∀ c:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,
    let h := installedQuarticAmplitude atlas blocks analytic guard hg
     ∃ tail:ℕ→ℝ,(∀ r,0<tail r ∧ tail r≤analytic r) ∧ tail 0=analytic 0 ∧
       installedQuarticAmplitude atlas blocks tail guard hg=h ∧
       EndpointReferenceTable atlas blocks c terminalWidth Fout tail guard hg ∧
       ∀ r (p:PhysicalIterationState (n:=n) (M:=M)),
         PhysicalIterationStandard atlas c terminalWidth small blocks.block g Fout
           ((terminalWidth:ℝ)*αt) r p →
         p.amplitude≤h → p.amplitude≤finiteExitCap atlas blocks tail guard hg r →
         ‖p.low atlas c terminalWidth‖≤guard →
         PhysicalCorrectionOrderAt atlas c terminalWidth blocks.block g Fout αt L α guard r
           (firstMeasuredFeedbackOrder blocks G r) p ∧
         PhysicalCorrectionOrderAt atlas c terminalWidth blocks.block g Fout αt L α guard r
           (max (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r)) p

def OriginalMeasuredFeedbackAt (G:ℕ) (L α:ℝ) : Prop :=
  OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) G ∧
  ∀ c:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,
    OriginalFeedbackRefinement atlas blocks g Fout c terminalWidth small αt L α guard hg analytic G

variable {place width pulseWidth terminalWidth doors rawSmooth core copies blocks analytic hα guard hg} in
/-- Use the ordinary part of the paired observer purchase without choosing
another tail, width or door. -/
theorem OriginalMeasuredFeedbackAtObserver.to_measured {G:ℕ} {observer:ℕ→ℕ} {L α:ℝ}
    (paid : OriginalMeasuredFeedbackAtObserver
      (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G observer L α) :
    OriginalMeasuredFeedbackAt
      (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L α := by
  refine ⟨paid.1,?_⟩
  intro c
  obtain ⟨small,tail,under,zero,amplitude,table,states⟩ := paid.2 c
  exact ⟨small,tail,under,zero,amplitude,table,fun r p st h cap low =>
    (states r p st h cap low).1⟩

variable {place width pulseWidth terminalWidth doors rawSmooth core copies blocks analytic hα guard hg} in
/-- The zeroth state of the actual installation can be used with the
budget of any later Gaussian refinement retaining the zeroth allowance.
The standard, ellipticity and low tensor are those of the purchased map. -/
theorem OriginalInstalledCorrectionAt.first_state_arguments
    (installed : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg))
    (centers:«ι»→Model) (small:(terminalWidth:ℝ)≤1) (budget:ℕ→ℝ) (same:budget 0=analytic 0) :
    PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
      ((terminalWidth:ℝ)*αt) 0 start₀ ∧
      (start₀).amplitude=firstEntryₚ ∧ (start₀).amplitude≤finiteExitCap atlas blocks budget guard hg 0 ∧
      ‖(start₀).low atlas centers terminalWidth‖≤guard ∧
      CurrentPhysicalEllipticity g Fout ∧ (start₀).low atlas centers terminalWidth=0 := by
  obtain ⟨_,_,entered,elliptic,zero,low⟩:=installed centers
  have exit: (start₀).amplitude≤finiteExitCap atlas blocks budget guard hg 0 := by
    rw [finiteExitCap_congr_at atlas blocks budget analytic guard hg 0 same]
    exact entered.2.2.2.1
  exact ⟨entered.1,rfl,exit,low.le,elliptic,zero⟩

variable {place width pulseWidth terminalWidth doors rawSmooth core copies blocks analytic hα guard hg} in
/-- At the original zeroth state, both the ordinary bounds and the
complete quartic-order correction table are available on the same
reference and projection doors, for every choice of chart centers. -/
theorem OriginalMeasuredFeedbackAt.installed_first_quartic
    {G₁:ℕ} {L₁ α₁:ℝ}
    (feedback : OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (guard:=guard) (hg:=hg) G₁ L₁ α₁)
    (installed : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg))
    (grade₀:firstMeasuredFeedbackOrder blocks G₁ 0=
      quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) :
    OriginalInstalledPositiveRows (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) G₁ ∧
    ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤analytic k) ∧ budget 0=analytic 0 ∧
      installedQuarticAmplitude atlas blocks budget guard hg=firstEntryₚ ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard hg ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 start₀ ∧
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L₁ α₁ guard 0
        (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) start₀ := by
  refine ⟨feedback.1,?_⟩
  intro centers
  obtain ⟨small,budget,under,zero,amplitude,table,states⟩:=feedback.2 centers
  obtain ⟨standard,height,exit,low,_,_⟩:=OriginalInstalledCorrectionAt.first_state_arguments installed centers small budget zero
  refine ⟨small,budget,under,zero,amplitude,table,standard,?_⟩
  simpa only [grade₀] using states 0 start₀ standard height.le exit low

/-- The rows and analytic refinement refer to the same seeds, widths, doors
and chart windows throughout the original installed history. -/
def OriginalTightFeedbackHistoryWithObserver (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (observer:ℕ→ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredFeedbackAtObserver (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) G observer L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

def OriginalTightFeedbackHistory (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀ ∧
        OriginalPolarAxisRows (hh:=hh) (fields:=fields) (U:=U) (rooms:=rooms) (names:=names)
          G held τ t A fee η u pl seeds base width p axisPrice ∧
        ∃ err : ℝ,PrefixInitialData U (recipe held) paid (criticalF u) G A base upper lower initialPrice err ∧
          FixedPrefixChartPrices U (recipe held) paid (criticalF u) G t τ (firstEntryₚ/4) A
            base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) ∧
          (∀ i,PrefixChartReadings (recipe held) paid (criticalF u) (atlas.chart i) (U.patch i) G width p
            (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
          ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill

open GlobalEmbedding.Offline

/-- The quartic prices and all local exit tests belong to the same elected
transfer blocks. Every observation uses the native chart and the grade of
the next block of that family. -/
structure ObservedQuarticBlockPrices {A : BufferedScalarAtlas «ι» n M} (B : PhysicalTransferBlocks A)
    (comparison velocity : ℕ → ℝ≥0) : Prop where
  prices : QuarticBlockPrices B comparison velocity
  observe : ∀ (centers : «ι» → Model) (s : {v : ℝ // 0<v}) (small : (s:ℝ)≤1) r i y,
    y∈A.observationSet centers s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A centers s small)
        (B.block r) (B.block (r+1)).grade (A.nativeCharts centers s i) y

/-- Select the original graph inside the preassigned frame ceiling.
The measured analytic and shape estimates, the weighted weak start
and the complete local bases belong to a single funded family. -/
theorem elect_first_feedback_polar_history_before_request (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ ceiling:ℝ,0<ceiling →
      ∃ mc : ℝ,∃ mcPos : 0<mc,mc≤ceiling ∧ WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        installedQuarticAmplitude atlas chosen initial room positive≤ceiling ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buyClass⟩ := prepaid_installed_feedback_refinement atlas unitCutoff g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  choose family grades exps comps vels paid using fun r:ℕ=>exists_correctionOrder_block atlas r
    (physicalQuarticFeedbackOrder r (nativeGridFeedbackDepth n r)) (comparison r) (velocity r)
  have source (r:ℕ):CorrectionSourceObservation atlas (family r)
      (quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r)):=by
    rw [grades (r+1)]
    exact paid r
  have observe (c:«ι»→Model) (e:Installation.FiniteInstallationFamily.Scale) (hs:(e:ℝ)≤1) (r:ℕ) (i:«ι») (y:Model)
      (hy:y∈atlas.observationSet c e i) := (source r c e hs i y hy).lower_grade
        (show (family (r+1)).grade≤quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r) by
          dsimp only [quarticFeedbackOrder]; omega)
  let chosen:=physicalTransferBlocksOfExitFamily atlas family grades observe
  have priced:QuarticBlockPrices chosen comparison velocity:=fun r=>⟨grades r,exps r,comps r,vels r⟩
  have monoGrade r:(chosen.block r).grade≤(chosen.block (r+1)).grade:=by
    rw [(priced r).1,(priced (r+1)).1]
    exact physicalOutputGrade_mono r
  let highGrade:=max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  have enough:(chosen.block 1).grade≤highGrade:=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨metricLimit,positiveLimit,originalMetric,refineAt⟩:=buyClass room positive within chosen monoGrade source highGrade enough
  obtain ⟨collar,charge,hcharge,reserved⟩:=
    elect_original_components_before_entry (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) shapeOrder
      refSmooth refImm regular ranged hsf hds hd outer layer (finiteInstallationPaymentFirsts «D» (@firsts)) hn hz solved prices
  obtain ⟨rooms⟩:=exists_reference_polar_chart_cover refSmooth refImm atlas collar
  refine ⟨chosen,⟨priced,observe⟩,source,collar,rooms,charge,hcharge,?_⟩
  intro ceiling paidCeiling
  let mc:=min metricLimit ceiling
  have mcPos:0<mc:=lt_min positiveLimit paidCeiling
  have metric:WeightMetricAllowance g atlas mc:=by
    intro c e hs family F μ hμ unit j state st bound
    exact originalMetric c e hs family F μ hμ unit j state st (bound.trans (min_le_left _ _))
  refine ⟨mc,mcPos,min_le_right _ _,metric,?_⟩
  intro request req initial hp G
  have requested:initial 0≤mc:=min_le_right _ _
  have ceilingAt:installedQuarticAmplitude atlas chosen initial room positive≤ceiling:=
    (installedQuarticAmplitude_spec atlas chosen initial hp room positive).2.2.trans
      ((finiteExitCap_le_uniform atlas chosen initial room positive 0).trans
        ((physicalUniformThreshold_spec atlas chosen.block initial room positive hp 0).2.2.1.trans
          (requested.trans (min_le_right _ _))))
  obtain ⟨minimum,hmin,buyHeld⟩:=reserved initial hp room positive mc metric requested
  refine ⟨ceilingAt,minimum,hmin,?_⟩
  intro held large
  obtain ⟨R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,atRates⟩ := buyHeld held large
  let d₁ := recipe held
  have phaseSmooth := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨axisPrice,haxis,axisMax,hAxisMax,buyAxes⟩ := rooms.axis_pulse_prices (k:=4) (q:=qFrame)
    G d₁.phase d₁.pulsePhase (fun j => phaseSmooth j.castSucc) (phaseSmooth (Fin.last bCount))
    B₀ a₀ R column ha₀ hR hcol.le
  have boundCut (j : Fin bCount) (x : M) : |fraction j x|≤1 := by
    have h := donorFraction_range χ ranged upperSiteLabel j.castSucc x
    simpa only [abs_of_nonneg h.1] using h.2
  obtain ⟨cutMax,hcutMax,_,cutPaid⟩ := rooms.cutoff_price G fraction
    (fun j => donorFraction_smooth χ regular upperSiteLabel j.castSucc) boundCut
  refine ⟨axisPrice,haxis,R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall,fee,hfee,graph⟩ :=
    atRates ratioCap ratioPos (min amplitudeCap (min 1 axisMax)) (lt_min ampPos (lt_min zero_lt_one hAxisMax))
  refine ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  have twoCaps := hA.2.le.trans (ampSmall.trans (min_le_right _ _))
  have unitA := twoCaps.trans (min_le_left _ _)
  have pulseA := twoCaps.trans (min_le_right _ _)
  obtain ⟨hμ, stop⟩ := polar_total_ratio (A:=A) hτ ht ⟨hA.1,unitA⟩
  obtain ⟨η,hη,u,pl,atWidth⟩ := graph A hA
  obtain ⟨seeds⟩ := exists_original_polar_seeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
  let F := criticalF u
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  have valid₀ := actualGraphColumns_valid d₁ f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
    pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  have valid := (critical_history_valid «D» h₇ d₁ (col held u pl) u height s).mpr valid₀
  obtain ⟨basisMax,hbasis,basisRows⟩ := rooms.axis_initial_width (d:=d₁) (b:=bank)
    seeds.critical pl.graph_smooth seeds.regular G
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound hb
  obtain ⟨base,boundBase,unitBase,tables,width,p,e,paid,doors,entrance,geometry,allRows,err,
    initialRows,fixed,cap,capBound,reads,starts,components⟩ :=
    atWidth (min bound (min cutMax basisMax)) (lt_min hb (lt_min hcutMax hbasis))
  have innerWidth := boundBase.trans (min_le_right _ _)
  have preCut := innerWidth.trans (min_le_left _ _)
  have preBasis := innerWidth.trans (min_le_right _ _)
  have physicalRates := paid_chart_rate_identities collar d₁ bank F _ t τ (installedQuarticAmplitude atlas chosen initial room positive/4)
    A base width p e paid
  let slope := A/(base:ℝ)
  have ordinaryRates : (fun i : Fin bCount => A*prefixRatio t i.castSucc)=(fun i => slope*(width i:ℝ)) :=
    physicalRates.1
  have pulseRate : A*(pulseR t)=slope*(p:ℝ) := physicalRates.2.1
  have readSlope i : PrefixChartReadings d₁ bank F (atlas.chart i) (collar.patch i) G width p
      (fun i => slope*(width i:ℝ)) (slope*(p:ℝ)) slope B₀ a₀ column cap := by
    rw [←ordinaryRates,←pulseRate]
    exact reads i
  have past := polar_last_width base width paid.ordinary_nesting
  have paidCut := cutPaid p ((paid.pulse_nesting.trans past).trans preCut)
  have post := buyAxes d₁ bank F rfl rfl valid seeds.critical base width p A err stages cap unitBase
    hA.1 pulseA paid.ordinary_nesting paid.pulse_nesting initialRows (fun i => fixed.1 i bCount le_rfl) readSlope
  let h:=installedQuarticAmplitude atlas chosen initial room positive
  have hs:=installedQuarticAmplitude_spec atlas chosen initial hp room positive
  have two:2≤G:=(le_max_left _ _).trans (le_max_right _ _)
  have firstTable:=positive_rows_to_first_table (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (chosen.block 1).grade
    G (chosen.block 0).ε h hs.1.le hs.2.1.le (chosen.block 0).ε_pos.le two enough geometry.1 allRows
  refine ⟨base,boundBase.trans (min_le_left _ _),unitBase,tables,width,p,e,paid,doors,entrance,
    geometry,firstTable,?_,?_,err,initialRows,fixed,cap,capBound,reads,starts,components⟩
  · refine ⟨allRows,?_⟩
    intro centers
    obtain ⟨small,_,entryAt,_,_,_⟩:=entrance centers
    refine ⟨small,refineAt initial hp (requested.trans (min_le_left _ _)) _ centers e small (A*(termR τ t)) hμ stop
      geometry.1 entryAt (firstTable centers).1 ?_⟩
    intro i j hj hJ y hy
    have jG:j≤G:=by
      exact hJ.trans (by
        change min highGrade (quarticFeedbackOrder (chosen.block 1).grade (nativeGridFeedbackDepth n 0))≤G
        exact min_le_left _ _)
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet atlas centers e _ geometry.1 i y hy (j+1) (by omega)]
    exact allRows centers i y hy j (by omega) jG
  · intro a mem proj cd cb init axis prior postRun
    have stage := rooms.stage_collars a
    have inside := stage.2.2.2.2.2.2.1 0
    have startsInChart := stage.2.2.2.2.2.2.2.2.1
    have support := stage.2.2.2.2.2.2.2.2.2
    have toInitial :
        Metric.ball (atlas.chart (rooms.chart a) a) (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
          ⊆ collar.domain (rooms.chart a) 0 := fun x hx =>
      collar.patch_subset_domain _ (Nat.zero_le bCount) ((support x (startsInChart (inside hx))).1)
    have input := ordinary_start_in_room (initialRows (rooms.chart a)).1 toInitial
    have seedRows := basisRows base preBasis a mem slope B₀ a₀ R err hR input
    have axisRowsPaid := post a mem seedRows
    constructor
    · simpa only [prior,postRun,ordinaryRates,pulseRate] using axisRowsPaid
    · exact paidCut a


theorem elect_observer_feedback_polar_history_before_request (shapeOrder : ℕ)
    (observer : ℕ→ℕ)
    (firstWithin : max (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)) (observer 0) ≤ shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (max (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r))) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ ceiling:ℝ,0<ceiling →
      ∃ mc : ℝ,∃ mcPos : 0<mc,mc≤ceiling ∧ WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        installedQuarticAmplitude atlas chosen initial room positive≤ceiling ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G observer charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buyClass⟩ := prepaid_installed_feedback_refinement_pair atlas unitCutoff g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  choose family grades exps comps vels paid using fun r:ℕ=>exists_correctionOrder_block atlas r
    (max (physicalQuarticFeedbackOrder r (nativeGridFeedbackDepth n r)) (observer r)) (comparison r) (velocity r)
  have lifted (r:ℕ): CorrectionSourceObservation atlas (family r)
      (max (quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r)) := by
    rw [grades (r+1)]
    exact paid r
  have source (r:ℕ):CorrectionSourceObservation atlas (family r)
      (quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r)):=by
    intro c e hs i z hz
    exact (lifted r c e hs i z hz).lower_grade (le_max_left _ _)
  have observe (c:«ι»→Model) (e:Installation.FiniteInstallationFamily.Scale) (hs:(e:ℝ)≤1) (r:ℕ) (i:«ι») (y:Model)
      (hy:y∈atlas.observationSet c e i) := (source r c e hs i y hy).lower_grade
        (show (family (r+1)).grade≤quarticFeedbackOrder (family (r+1)).grade (nativeGridFeedbackDepth n r) by
          dsimp only [quarticFeedbackOrder]; omega)
  let chosen:=physicalTransferBlocksOfExitFamily atlas family grades observe
  have priced:QuarticBlockPrices chosen comparison velocity:=fun r=>⟨grades r,exps r,comps r,vels r⟩
  have monoGrade r:(chosen.block r).grade≤(chosen.block (r+1)).grade:=by
    rw [(priced r).1,(priced (r+1)).1]
    exact physicalOutputGrade_mono r
  let highGrade:=max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  have enough:(chosen.block 1).grade≤highGrade:=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let lo (r:ℕ) := firstMeasuredFeedbackOrder chosen highGrade r
  let hi (r:ℕ) := max (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r)
  have lowEnough (r:ℕ) : (chosen.block (r+1)).grade≤lo r := by
    by_cases hr : r=0
    · subst r
      change (chosen.block 1).grade ≤ min highGrade (quarticFeedbackOrder (chosen.block 1).grade (nativeGridFeedbackDepth n 0))
      exact le_min enough (by unfold quarticFeedbackOrder; omega)
    · simp only [lo,firstMeasuredFeedbackOrder,ite_eq_right hr,quarticFeedbackOrder]; omega
  have expand (r:ℕ) : lo r≤hi r := by
    by_cases hr : r=0
    · subst r
      exact (min_le_right highGrade (quarticFeedbackOrder (chosen.block 1).grade (nativeGridFeedbackDepth n 0))).trans (le_max_left _ _)
    · simpa only [lo,firstMeasuredFeedbackOrder,ite_eq_right hr,hi] using
        (le_max_left (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r))
  have firstHigh : hi 0 ≤ highGrade := by
    dsimp only [hi]
    rw [(priced 1).1]
    exact (firstWithin.trans (Nat.le_succ shapeOrder)).trans (le_max_left _ _)
  obtain ⟨metricLimit,positiveLimit,originalMetric,refineAt⟩ :=
    buyClass room positive within chosen lo hi monoGrade lowEnough expand (fun r↦lifted r)
  obtain ⟨collar,charge,hcharge,reserved⟩:=
    elect_original_components_before_entry (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) shapeOrder
      refSmooth refImm regular ranged hsf hds hd outer layer (finiteInstallationPaymentFirsts «D» (@firsts)) hn hz solved prices
  obtain ⟨rooms⟩:=exists_reference_polar_chart_cover refSmooth refImm atlas collar
  refine ⟨chosen,⟨priced,observe⟩,(fun r↦lifted r),collar,rooms,charge,hcharge,?_⟩
  intro ceiling paidCeiling
  let mc:=min metricLimit ceiling
  have mcPos:0<mc:=lt_min positiveLimit paidCeiling
  have metric:WeightMetricAllowance g atlas mc:=by
    intro c e hs family F μ hμ unit j state st bound
    exact originalMetric c e hs family F μ hμ unit j state st (bound.trans (min_le_left _ _))
  refine ⟨mc,mcPos,min_le_right _ _,metric,?_⟩
  intro request req initial hp G
  have requested:initial 0≤mc:=min_le_right _ _
  have ceilingAt:installedQuarticAmplitude atlas chosen initial room positive≤ceiling:=
    (installedQuarticAmplitude_spec atlas chosen initial hp room positive).2.2.trans
      ((finiteExitCap_le_uniform atlas chosen initial room positive 0).trans
        ((physicalUniformThreshold_spec atlas chosen.block initial room positive hp 0).2.2.1.trans
          (requested.trans (min_le_right _ _))))
  obtain ⟨minimum,hmin,buyHeld⟩:=reserved initial hp room positive mc metric requested
  refine ⟨ceilingAt,minimum,hmin,?_⟩
  intro held large
  obtain ⟨R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,atRates⟩ := buyHeld held large
  let d₁ := recipe held
  have phaseSmooth := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨axisPrice,haxis,axisMax,hAxisMax,buyAxes⟩ := rooms.axis_pulse_prices (k:=4) (q:=qFrame)
    G d₁.phase d₁.pulsePhase (fun j => phaseSmooth j.castSucc) (phaseSmooth (Fin.last bCount))
    B₀ a₀ R column ha₀ hR hcol.le
  have boundCut (j : Fin bCount) (x : M) : |fraction j x|≤1 := by
    have h := donorFraction_range χ ranged upperSiteLabel j.castSucc x
    simpa only [abs_of_nonneg h.1] using h.2
  obtain ⟨cutMax,hcutMax,_,cutPaid⟩ := rooms.cutoff_price G fraction
    (fun j => donorFraction_smooth χ regular upperSiteLabel j.castSucc) boundCut
  refine ⟨axisPrice,haxis,R,hR,B₀,a₀,ha₀,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hbill,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall,fee,hfee,graph⟩ :=
    atRates ratioCap ratioPos (min amplitudeCap (min 1 axisMax)) (lt_min ampPos (lt_min zero_lt_one hAxisMax))
  refine ⟨τ,hτ,ratioSmall,t,ht,amax,hmax,ampSmall.trans (min_le_left _ _),fee,hfee,?_⟩
  intro A hA
  have twoCaps := hA.2.le.trans (ampSmall.trans (min_le_right _ _))
  have unitA := twoCaps.trans (min_le_left _ _)
  have pulseA := twoCaps.trans (min_le_right _ _)
  obtain ⟨hμ, stop⟩ := polar_total_ratio (A:=A) hτ ht ⟨hA.1,unitA⟩
  obtain ⟨η,hη,u,pl,atWidth⟩ := graph A hA
  obtain ⟨seeds⟩ := exists_original_polar_seeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
  let F := criticalF u
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  have valid₀ := actualGraphColumns_valid d₁ f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
    pl.immersive pl.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  have valid := (critical_history_valid «D» h₇ d₁ (col held u pl) u height s).mpr valid₀
  obtain ⟨basisMax,hbasis,basisRows⟩ := rooms.axis_initial_width (d:=d₁) (b:=bank)
    seeds.critical pl.graph_smooth seeds.regular G
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound hb
  obtain ⟨base,boundBase,unitBase,tables,width,p,e,paid,doors,entrance,geometry,allRows,err,
    initialRows,fixed,cap,capBound,reads,starts,components⟩ :=
    atWidth (min bound (min cutMax basisMax)) (lt_min hb (lt_min hcutMax hbasis))
  have innerWidth := boundBase.trans (min_le_right _ _)
  have preCut := innerWidth.trans (min_le_left _ _)
  have preBasis := innerWidth.trans (min_le_right _ _)
  have physicalRates := paid_chart_rate_identities collar d₁ bank F _ t τ (installedQuarticAmplitude atlas chosen initial room positive/4)
    A base width p e paid
  let slope := A/(base:ℝ)
  have ordinaryRates : (fun i : Fin bCount => A*prefixRatio t i.castSucc)=(fun i => slope*(width i:ℝ)) :=
    physicalRates.1
  have pulseRate : A*(pulseR t)=slope*(p:ℝ) := physicalRates.2.1
  have readSlope i : PrefixChartReadings d₁ bank F (atlas.chart i) (collar.patch i) G width p
      (fun i => slope*(width i:ℝ)) (slope*(p:ℝ)) slope B₀ a₀ column cap := by
    rw [←ordinaryRates,←pulseRate]
    exact reads i
  have past := polar_last_width base width paid.ordinary_nesting
  have paidCut := cutPaid p ((paid.pulse_nesting.trans past).trans preCut)
  have post := buyAxes d₁ bank F rfl rfl valid seeds.critical base width p A err stages cap unitBase
    hA.1 pulseA paid.ordinary_nesting paid.pulse_nesting initialRows (fun i => fixed.1 i bCount le_rfl) readSlope
  let h:=installedQuarticAmplitude atlas chosen initial room positive
  have hs:=installedQuarticAmplitude_spec atlas chosen initial hp room positive
  have two:2≤G:=(le_max_left _ _).trans (le_max_right _ _)
  have firstTable:=positive_rows_to_first_table (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (chosen.block 1).grade
    G (chosen.block 0).ε h hs.1.le hs.2.1.le (chosen.block 0).ε_pos.le two enough geometry.1 allRows
  refine ⟨base,boundBase.trans (min_le_left _ _),unitBase,tables,width,p,e,paid,doors,entrance,
    geometry,firstTable,?_,?_,err,initialRows,fixed,cap,capBound,reads,starts,components⟩
  · refine ⟨allRows,?_⟩
    intro centers
    obtain ⟨small,_,entryAt,_,_,_⟩:=entrance centers
    refine ⟨small,refineAt initial hp (requested.trans (min_le_left _ _)) _ centers e small (A*(termR τ t)) hμ stop
      geometry.1 entryAt (firstTable centers).1 ?_⟩
    intro i j hj hJ y hy
    have jG:j≤G:=hJ.trans firstHigh
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet atlas centers e _ geometry.1 i y hy (j+1) (by omega)]
    exact allRows centers i y hy j (by omega) jG
  · intro a mem proj cd cb init axis prior postRun
    have stage := rooms.stage_collars a
    have inside := stage.2.2.2.2.2.2.1 0
    have startsInChart := stage.2.2.2.2.2.2.2.2.1
    have support := stage.2.2.2.2.2.2.2.2.2
    have toInitial :
        Metric.ball (atlas.chart (rooms.chart a) a) (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
          ⊆ collar.domain (rooms.chart a) 0 := fun x hx =>
      collar.patch_subset_domain _ (Nat.zero_le bCount) ((support x (startsInChart (inside hx))).1)
    have input := ordinary_start_in_room (initialRows (rooms.chart a)).1 toInitial
    have seedRows := basisRows base preBasis a mem slope B₀ a₀ R err hR input
    have axisRowsPaid := post a mem seedRows
    constructor
    · simpa only [prior,postRun,ordinaryRates,pulseRate] using axisRowsPaid
    · exact paidCut a

#print axioms elect_observer_feedback_polar_history_before_request

/-- Specialize the collar-dependent first entrance to unit ceiling. The polar
cover, component price, and original physical history are retained. -/
theorem elect_first_feedback_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_first_feedback_polar_history_before_request
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm
    regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,priced,source,collar,rooms,charge,hcharge,atCeiling⟩:=
    buy room positive within comparison velocity
  obtain ⟨mc,mcPos,_,metric,atRequest⟩:=atCeiling 1 zero_lt_one
  refine ⟨chosen,priced,source,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  exact ⟨collar,rooms,charge,hcharge,(atRequest request req).2⟩


/-- Fix the first returned order before any block price or initial amplitude.
This election supplies the entire quartic order on the very first map as well
as every later block of that family. -/
theorem elect_full_quartic_polar_history_before_request (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ ceiling:ℝ,0<ceiling → ∃ mc:ℝ,∃ mcPos:0<mc,mc≤ceiling ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        installedQuarticAmplitude atlas chosen initial room positive≤ceiling ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_first_feedback_polar_history_before_request
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) fullOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive cap comparison velocity
  obtain ⟨chosen,ordinary,highObs,rest⟩:=buy room positive cap comparison velocity
  refine ⟨chosen,ordinary,highObs,?_,rest⟩
  intro G r
  apply firstMeasuredFeedbackOrder_full chosen
  have grade: (chosen.block 1).grade=Checks.outputGrade (blockExponent 1):=(ordinary.prices 1).1
  rw [grade]
  change physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)≤G
  have enough:physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)≤fullOrder :=
    (Nat.le_succ _).trans (le_max_right _ _)
  exact (enough.trans (Nat.le_succ _)).trans (le_max_left _ _)

/-- Supply the two stage-zero entries after the actual block, chart collars,
polar cover and charge have been selected, and before the metric allowance or
any analytic request. Both inequalities concern the initial amplitude of the
very same full-order history. They continue to hold for every later budget
that retains its zeroth analytic allowance. -/
theorem elect_full_quartic_polar_history_at_first_entries (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ geometricEntry pdeEntry : ℝ,0<geometricEntry → 0<pdeEntry →
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_full_quartic_polar_history_before_request
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    buy room positive within comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro geometricEntry pdeEntry geoPos pdePos
  let ceiling:=min geometricEntry pdeEntry
  obtain ⟨mc,mcPos,mcUnder,metric,respond⟩:=purchase ceiling (lt_min geoPos pdePos)
  refine ⟨mc,mcPos,mcUnder.trans (min_le_left _ _),mcUnder.trans (min_le_right _ _),metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨entry,history⟩:=respond request req
  have hgeo:h₀≤geometricEntry:=entry.trans (min_le_left _ _)
  have hpde:h₀≤pdeEntry:=entry.trans (min_le_right _ _)
  have seed₀:=installedQuarticAmplitude_spec atlas chosen initial hp room positive
  have initialBound:h₀≤ initial 0:=
    seed₀.2.2.trans ((finiteExitCap_le_uniform atlas chosen initial room positive 0).trans
      (physicalUniformThreshold_spec atlas chosen.block initial room positive hp 0).2.2.1)
  have requested:initial 0≤request 0:=min_le_left _ _
  refine ⟨⟨seed₀.1,initialBound.trans requested,hgeo,hpde,?_⟩,history⟩
  intro budget sameZero
  have fixed:installedQuarticAmplitude atlas chosen budget room positive=h₀:=
    installedQuarticAmplitude_initial_congr atlas chosen budget initial room positive sameZero
  refine ⟨fixed,?_⟩
  intro amplitude small
  rw [fixed] at small
  exact ⟨small.trans hgeo,small.trans hpde⟩

/-- Supply the two stage-zero entries after the actual block, chart collars,
polar cover and charge have been selected, and before the metric allowance or
any analytic request. Both inequalities concern the initial amplitude of the
very same full-order history. They continue to hold for every later budget
that retains its zeroth analytic allowance. -/
theorem elect_observer_polar_history_at_first_entries (shapeOrder : ℕ) (observer : ℕ→ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (max (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1) (observer 0))
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (max (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) (observer r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ geometricEntry pdeEntry : ℝ,0<geometricEntry → 0<pdeEntry →
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,amplitude≤ installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistoryWithObserver (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G observer charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  let low₀ := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  have firstWithin : max low₀ (observer 0) ≤ fullOrder := by
    apply max_le
    · exact (Nat.le_succ low₀).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_observer_feedback_polar_history_before_request
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) fullOrder observer firstWithin unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,collar,rooms,charge,chargePos,purchase⟩:=
    buy room positive within comparison velocity
  refine ⟨chosen,ordinary,source,?_,collar,rooms,charge,chargePos,?_⟩
  · intro G k
    apply firstMeasuredFeedbackOrder_full chosen
    rw [(ordinary.prices 1).1]
    change low₀≤G
    exact ((le_max_left low₀ _).trans firstWithin).trans
      ((Nat.le_succ fullOrder).trans (le_max_left _ _))
  intro geometricEntry pdeEntry geoPos pdePos
  let ceiling:=min geometricEntry pdeEntry
  obtain ⟨mc,mcPos,mcUnder,metric,respond⟩:=purchase ceiling (lt_min geoPos pdePos)
  refine ⟨mc,mcPos,mcUnder.trans (min_le_left _ _),mcUnder.trans (min_le_right _ _),metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨entry,history⟩:=respond request req
  have hgeo:h₀≤geometricEntry:=entry.trans (min_le_left _ _)
  have hpde:h₀≤pdeEntry:=entry.trans (min_le_right _ _)
  have seed₀:=installedQuarticAmplitude_spec atlas chosen initial hp room positive
  have initialBound:h₀≤ initial 0:=
    seed₀.2.2.trans ((finiteExitCap_le_uniform atlas chosen initial room positive 0).trans
      (physicalUniformThreshold_spec atlas chosen.block initial room positive hp 0).2.2.1)
  have requested:initial 0≤request 0:=min_le_left _ _
  refine ⟨⟨seed₀.1,initialBound.trans requested,hgeo,hpde,?_⟩,history⟩
  intro budget sameZero
  have fixed:installedQuarticAmplitude atlas chosen budget room positive=h₀:=
    installedQuarticAmplitude_initial_congr atlas chosen budget initial room positive sameZero
  refine ⟨fixed,?_⟩
  intro amplitude small
  rw [fixed] at small
  exact ⟨small.trans hgeo,small.trans hpde⟩

#print axioms elect_observer_polar_history_at_first_entries

/-- Forget the optional first-amplitude cap, preserving the purchased high order. -/
theorem elect_full_quartic_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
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
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_full_quartic_polar_history_before_request
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room posRoom within comparison velocity
  obtain ⟨chosen,ordinary,source,allGrade,collar,rooms,charge,hcharge,useRoom⟩:=
    buy room posRoom within comparison velocity
  obtain ⟨mc,mcPos,_,metric,respond⟩:=useRoom 1 zero_lt_one
  refine ⟨chosen,ordinary,source,allGrade,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  exact ⟨collar,rooms,charge,hcharge,(respond request req).2⟩


/-- Project the actual first feedback purchase to the original analytic receipt.
The map, first amplitude, and every terminal width are retained. -/
theorem elect_original_tight_polar_history_observed (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_first_feedback_polar_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive cap comparison velocity
  obtain ⟨chosen,ordinary,_,mc,mcPos,metric,respond⟩:=buy room positive cap comparison velocity
  refine ⟨chosen,ordinary,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,hc,minimum,hm,atStrength⟩:=respond request req
  refine ⟨U,rooms,charge,hc,minimum,hm,?_⟩
  intro held big
  obtain ⟨axis,ha,init,h₀,upper,lower,hl,stage,hh₁,columnPrice,cp,fund,fp,hist,fees,bill,bp,pick⟩:=atStrength held big
  refine ⟨axis,ha,init,h₀,upper,lower,hl,stage,hh₁,columnPrice,cp,fund,fp,hist,fees,bill,bp,?_⟩
  intro ratioCap pr ampCap pa
  obtain ⟨τ,ht,τunder,t,hts,maxA,pm,under,fee,pf,get⟩:=pick ratioCap pr ampCap pa
  refine ⟨τ,ht,τunder,t,hts,maxA,pm,under,fee,pf,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,seeds,run⟩:=get A hA
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound positiveBound
  obtain ⟨base,small,oneBase,table,width,p,e,payment,doors,entrance,height,first,high,remaining⟩:=
    run bound positiveBound
  refine ⟨base,small,oneBase,table,width,p,e,payment,doors,entrance,height,first,?_,remaining⟩
  intro centers
  obtain ⟨smallE,member⟩:=high.2 centers
  exact ⟨smallE,member.ordinary⟩

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem elect_original_tight_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,r,hL,hα,hr,one,elect⟩ := elect_original_tight_polar_history_observed
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,r,hL,hα,hr,one,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩

/-- Projection of the tight old-error result to the measured history. -/
theorem elect_original_measured_polar_history (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨L,α,r,hL,hα,hr,one,atRoom⟩ := elect_original_tight_polar_history
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,r,hL,hα,hr,one,?_⟩
  intro δ hδ small compare velocity
  obtain ⟨chosen,quartic,metricFee,mpos,metric,atRequest⟩ := atRoom δ hδ small compare velocity
  refine ⟨chosen,quartic,metricFee,mpos,metric,?_⟩
  intro requested positive initial hp G
  obtain ⟨U,rooms,charge,hhit,minimum,hmin,select⟩ := atRequest requested positive
  refine ⟨U,rooms,charge,hhit,minimum,hmin,?_⟩
  intro held large
  obtain ⟨axis,xa,R,hR,B,a,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,pick⟩ := select held large
  refine ⟨axis,xa,R,hR,B,a,ha,P,hP,columnPrice,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap hcap amplitudeCap htop
  obtain ⟨τ,hτ,tr,t,ht,maximum,hmax,atop,fee,hfee,graph⟩ := pick ratioCap hcap amplitudeCap htop
  refine ⟨τ,hτ,tr,t,ht,maximum,hmax,atop,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,seeds,atBound⟩ := graph A hA
  refine ⟨η,hη,u,pl,seeds,?_⟩
  intro bound hbound
  obtain ⟨base,small,one,table,width,p,e,pay,doors,entrance,height,first,analytic,axisRows,
    err,start,fixed,cap,_,rest⟩ := atBound bound hbound
  exact ⟨base,small,one,table,width,p,e,pay,doors,entrance,height,first,analytic,axisRows,
    err,start,fixed,cap,rest⟩

#print axioms elect_full_quartic_polar_history_before_request
#print axioms elect_full_quartic_polar_history
#print axioms elect_original_tight_polar_history_observed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
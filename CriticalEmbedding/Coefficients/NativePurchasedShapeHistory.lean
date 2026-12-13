import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.Coefficients.NativeMeasuredTerminalColumns
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeOriginalAnalyticStarts
import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralRoom
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! All funded starts of one fixed elected trajectory carry the normal
columns and the terminal jet comparison at their original polar charts. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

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

attribute [local instance 2000] _root_.finiteInstallationRiemannianTangentNorm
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
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) purchasedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

private theorem purchasedRawDistance {A X Y : Type*}
    [PseudoMetricSpace A] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (v w : A × X × Y) {r : ℝ} :
    _root_.Dist.dist v w ≤ r ↔ _root_.Dist.dist v.1 w.1 ≤ r ∧
      ‖v.2.1 - w.2.1‖ ≤ r ∧ ‖v.2.2 - w.2.2‖ ≤ r := by
  change max (_root_.Dist.dist v.1 w.1) (max (_root_.Dist.dist v.2.1 w.2.1) (_root_.Dist.dist v.2.2 w.2.2)) ≤ r ↔ _
  rw [max_le_iff, max_le_iff, dist_eq_norm v.2.1 w.2.1, dist_eq_norm v.2.2 w.2.2]

private theorem purchasedRowDistanceLt {X : Type*} [NormedAddCommGroup X]
    {x y : X} {r : ℝ} (h : _root_.Dist.dist x y < r) : ‖x-y‖ < r := by
  rwa [dist_eq_norm x y] at h

private theorem purchasedClosedBall {X : Type*} [NormedAddCommGroup X]
    (x y : X) {r : ℝ} : x ∈ Metric.closedBall y r ↔ ‖x-y‖ ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm x y]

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
private abbrev purchasedRawDecode :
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

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (purchasedRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "innerDebitₚ" => Hdebit ε ratios rp rt strength
local notation "referenceGraphMapₚ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev purchasedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => purchasedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "historyColumnsₚ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "historyValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "historyRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "historyStageₚ" => realize (n := n) innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp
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
local notation "historyCarryₚ" => realize_carries innerData historyColumnsₚ initialGraphₚ width historyRatesₚ pulseWidth αp historyValidₚ doors bCount
local notation "historyPriorₚ" => historyStageₚ bCount
local notation "pulseSpeedₚ" => incomingPulseMark innerData historyColumnsₚ initialGraphₚ historyPriorₚ historyValidₚ historyCarryₚ pulseWidth
local notation "pulseTimeₚ" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulseSpeedₚ x))
local notation "pulseTableₚ" => Th pulseTimeₚ
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ historyColumnsₚ
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width historyRatesₚ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "copyWeightsₚ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (pulseSpeedₚ x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» innerDebitₚ z m raw rawSmooth ε copyWeightsₚ
  pulseTableₚ lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "preterminalMapₚ" => historyMap (n := n) innerData paidColumnsₚ referenceGraphMapₚ width historyRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap pulseTableₚ innerDebitₚ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preterminalMapₚ terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels innerDebitₚ
private abbrev purchasedChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation:max "chartPullₚ" i:arg => purchasedChartPull atlas i
open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "firstEntryₚ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
private abbrev purchasedFirstOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ := (b₀.block 0).grade
local notation "firstGradeₚ" => purchasedFirstOrder atlas blocks
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) firstEntryₚ (entrySpec).1 (entrySpec).2.1
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "axisRatioₚ" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t

local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (axisRatioₚ t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => purchasedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "graphColumnsₚ" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)
local notation "solvedPhasesₚ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation:max "seedBank" held:arg u:arg smoothPl:arg immersivePl:arg doorPl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    smoothPl hh immersivePl doorPl rooms names
local notation "donorFractionₚ" => (fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j))
local notation:max "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory Correction.Phase1 GlobalEmbedding.Offline
open scoped MeasureTheory
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
local notation "Label" => Fin (4*n)
local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (purchasedRawDecode (n := n) q) y i

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation:max "shapeRoom" roomIndex:arg roomRadius:arg a:arg order:arg charge:arg radius:arg held:arg h:arg η:arg late:arg => ElectedShapeChartRoom
  («D»:=«D») (seed:=seed) (spray:=spray) (q:=purchasedRawDecode (n:=n) q) (σ:=χ) (weight:=weight)
  (weak:=weak) (fields:=fields) (h:=qFrame) material (atlas.chart roomIndex) rawSmooth order
  (Metric.closedBall (atlas.chart roomIndex a) (roomRadius/8))
  (Metric.ball (atlas.chart roomIndex a) (roomRadius/4)) charge radius held h η late

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)
local notation:max "columnRoom" h:arg η:arg cost:arg => TwoColumnRoom (n:=n) (d:=criticalDim n) (p:=criticalDim n)
  (q:=qFrame) (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2) h η cost

/-- The strengthened branch records the initial normal frame for these same column readings. -/
def purchasedPolarColumns (keepNormals : Bool) (normalData columnData : Prop) : Prop :=
  if keepNormals then normalData ∧ columnData else columnData

/-- The analytic data and every local shape jet are carried by the
same graph, positive terminal scale and family of funded starts. -/
def OriginalMeasuredShapeHistoryFor {keepNormals : Bool} (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∀ bound>(0:ℝ),∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
    RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
    ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl)
      let run := realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
        OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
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
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
          ∀ a∈rooms.centers,∀ center : Model,
            let i := rooms.chart a
            let win := starts i center
            purchasedPolarColumns keepNormals
              (OriginalPolarInitialNormalsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win)
              (OriginalPolarColumnsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win) ∧
            OriginalPolarShapeJetAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) material i a center win radius

def OriginalMeasuredShapeHistory (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u) : Prop :=
  OriginalMeasuredShapeHistoryFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl

/-- Reuse both the chosen polar seeds and the late base selector. Each
jet is read on the source chart returned with the same base. -/
theorem OriginalTightPolarHistory.spend_shape_for {keepNormals : Bool}
    (radius L₀ α₀ ax R : ℝ) (j G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤j) (order : j+1≤G) (hx : 0≤ax) (hl : 0<low) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ) :
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      j bCount qFrame B₀ low hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ 2
    (∀ a,shapeRoom (rooms.chart a.1) (rooms.radius a.1) a.1 j charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*ax)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl →
    OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl := by
  intro costs chartRoom columnFit ratioSize actual h
  obtain ⟨seeds,hbase⟩ := h
  refine ⟨seeds,?_⟩
  intro ceiling positive
  obtain ⟨base,narrow,unitBase,table,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ := hbase ceiling positive
  refine ⟨base,narrow,unitBase,table,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components,?_⟩
  intro a ha center
  let k : ↥rooms.centers := ⟨a,ha⟩
  let i := rooms.chart a
  let bank := criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (firstEntryₚ/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) refSmooth refImm regular ranged heldPos solved
    (bCount+1) le_rfl
  have past : (previousWidth base width bCount:ℝ)≤base := by
    have ind (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        let l : Fin bCount := ⟨j,by omega⟩
        rw [show j+1=l.val+1 from rfl,previousWidth_succ]
        exact (payment.ordinary_nesting l).trans (ih (by omega))
    exact ind bCount le_rfl
  have amounts := actual cap oldBound k
  obtain ⟨post,cuts⟩ := axisAt a ha
  have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (q:=q)
    (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    material a center (starts i center) j one order L B₀ low (div_pos posA base.property) hl
    ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ (hist i) (fees i) radius tiny late (threshold k) (reader k)
    regular ranged outer layer solved heightOk.1 preg.1 preg.2 rates.1 rates.2.1 rates.2.2.1 rates.2.2.2
    ((payment.pulse_nesting.trans past).trans unitBase) ratioSize amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
    (chartRoom k) (columnFit k) (components i center) (reads i) post cuts
  cases keepNormals with
  | false => exact acquired.2
  | true => exact ⟨⟨acquired.1,acquired.2.1⟩,acquired.2.2⟩

theorem OriginalTightPolarHistory.spend_shape
    (radius L₀ α₀ ax R : ℝ) (j G : ℕ) (charge fund B₀ low P column bill : ℝ)
    (hist : «ι»→HistoryPrices) (fees : «ι»→FundedShapeCaps)
    (held τ : ℝ) (t : Fin (bCount+1)→ℝ) (A fee η : ℝ) (u : M→Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (one : 1≤j) (order : j+1≤G) (hx : 0≤ax) (hl : 0<low) (hc : 0≤column) (hb : 0≤bill)
    (heldPos : 0<held) (posA : 0<A)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (tiny late : ℝ) (reader threshold : ↥rooms.centers→ℝ) :
    let costs := fun a : ↥rooms.centers => fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
      j bCount qFrame B₀ low hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨ax,hx⟩ 2
    (∀ a,shapeRoom (rooms.chart a.1) (rooms.radius a.1) a.1 j charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*ax)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
      A*totalRatio τ t≤tiny ∧ cap+τ+A*totalRatio τ t≤late ∧
      A*totalRatio τ t≤threshold a ∧ (A*totalRatio τ t)*reader a≤1) →
    OriginalTightPolarHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl →
    OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl := by
  exact OriginalTightPolarHistory.spend_shape_for (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
    material radius L₀ α₀ ax R j G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    one order hx hl hc hb heldPos posA refSmooth refImm regular ranged outer layer solved
    tiny late reader threshold

/-- Choose the corrected maps at an arbitrarily small final base width.
The early allowance also applies to the marked map after smoothing. -/
theorem elect_original_measured_shape_history_observed_for {keepNormals : Bool} (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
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
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,elect⟩ :=
    elect_original_prepaid_shape_history_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
      hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨cap₂,pos₂,one₂,smoothTwo,L,α,r,hL,hα,hr,unit,guarded,?_⟩
  intro room positive cap compare velocity
  obtain ⟨chosen,quartic,mc,mcPos,metric,atRequest⟩ := elect room positive cap compare velocity
  refine ⟨chosen,quartic,mc,mcPos,metric,?_⟩
  intro request req initial hp G
  obtain ⟨U,rooms,charge,hcharge,minimum,hmin,atHeld⟩ := atRequest request req
  refine ⟨U,rooms,charge,hcharge,minimum,hmin,?_⟩
  intro held large
  obtain ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,
    tiny,htiny,late,hlate,reader,threshold,_,_,roomPaid,roomTwo,pick⟩ := atHeld held large
  refine ⟨ax,hx,R,hR,B₀,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro tcap htcap acap hacap
  obtain ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,atA⟩ := pick tcap htcap acap hacap
  refine ⟨τ,hτ,below,t,ht,maxA,maxPos,within,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,rate,bounds,history⟩ := atA A hA
  have strong := OriginalTightPolarHistory.spend_shape_for (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (hα:=hp) (guard:=room) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
    material tolerance L α ax R shapeOrder G charge fund B₀ low P column bill hist fees held τ t A fee η u pl
    hShape (le_max_left _ _) hx.le hl hc.le hb (zero_lt_one.trans_le (hmin.trans large)) hA.1
    refSmooth refImm regular ranged outer layer solved tiny late reader threshold roomPaid roomTwo rate bounds history
  exact ⟨η,hη,u,pl,strong⟩

theorem elect_original_measured_shape_history_observed (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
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
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact elect_original_measured_shape_history_observed_for (keepNormals:=false)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) material tolerance hTolerance shapeOrder hShape
    unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

/-- Retain the numerical statement for callers using the original quartic prices. -/
theorem elect_original_measured_shape_history (tolerance : ℝ) (hTolerance : 0<tolerance)
    (shapeOrder : ℕ) (hShape : 1≤shapeOrder)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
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
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,elect⟩ := elect_original_measured_shape_history_observed
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names) material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
    hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩

/-- At these paid widths and projection doors the height certificate and
the block entrance apply to the literal terminal installed map. -/
theorem OriginalInstalledHeight.measured_embedded_start
    (correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=blocks) (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg))
    (fullHeight : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
      (guard:=guard) (hg:=hg) (fun x => s • height x) cb db Fout terminalWidth αt := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := fullHeight
  obtain ⟨margin,closed⟩ := heightAt hdist
  have projected : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨smooth,closed,margin,?_,correction⟩
  rw [← projected]
  refine ⟨installed,?_⟩
  rw [len]
  exact Nat.le_add_left 2 bCount

/-- Original four-part shape estimates, including the registered first
table and the height certificate in the same terminal history. -/
def MeasuredShapePurchaseFor {keepNormals : Bool} (tolerance : ℝ) (shapeOrder : ℕ) : Prop :=
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap₂ ∧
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
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalMeasuredShapeHistoryFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L α axisPrice initialPrice shapeOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl

def MeasuredShapePurchase (tolerance : ℝ) (shapeOrder : ℕ) : Prop :=
  MeasuredShapePurchaseFor (keepNormals:=false) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    material tolerance shapeOrder

/-- The signed Gaussian neighborhoods and the terminal history of their
material rotation. The two finite room menus precede the shape tolerance. -/
def BufferedMeasuredPencilProgramFor {keepNormals : Bool} (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            ∀ order : ℕ,∃ r κ cap : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 → FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g
                orderₚ radius₁ B' imm q p sign order r κ cap) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchaseFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=names)
                  (material:=material) tolerance shapeOrder

def BufferedMeasuredPencilProgram (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  BufferedMeasuredPencilProgramFor (keepNormals:=false) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (names:=names) (material:=material) imm

theorem BufferedGaussianProgram.to_measured_pencil_for {keepNormals : Bool} (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedMeasuredPencilProgramFor (keepNormals:=keepNormals) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (names:=names) (atlas:=atlas) (material:=material) imm := by
  obtain ⟨E,V,B',op,slab,sm,norm,comparison,live,pick⟩ := rotation
  refine ⟨E,V,B',op,slab,sm,norm,comparison,live,?_⟩
  intro extra ae W opened zero
  obtain ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,rooms⟩ := pick extra ae W opened zero
  have hasGroup : 17*96≤n := (show 17*96≤1000000000000 by decide).trans
    (physicalSchurThreshold_spec large).1
  have charts := ElectedPulseGeometry.complex_charts_at_installed_rotation
    (rawSmooth := rawSmooth) imm geom hasGroup groups
  refine ⟨q,hq,p,hp,test,groups,rot,unit,read,pair,both,nonzero,charts,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,signedRooms⟩ := rooms order
  refine ⟨r,κ,cap,hr,hκ,hcap,signedRooms,?_⟩
  intro tolerance positive shapeOrder one
  exact elect_original_measured_shape_history_observed_for (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
    material tolerance positive shapeOrder one unitCutoff href imm (fun i => (inner i).1) (fun i => (inner i).2)
    hsf hds hd outer layer (@firsts) hn hz solved prices

theorem BufferedGaussianProgram.to_measured_pencil (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (large : physicalSchurThreshold≤n) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotation : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (seed:=seed) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (cb:=cb) (db:=db)
      (g₀:=g₀) (dist:=dist) (lim:=lim) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (names:=names) (atlas:=atlas) (material:=material) imm := by
  exact BufferedGaussianProgram.to_measured_pencil_for (keepNormals:=false) (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner hsf hds hd outer layer (@firsts) hn hz solved prices large geom rotation

/-- Keep the integer table and the pulse parameter through the copy
election, the signed room estimates and the terminal shape estimates. -/
theorem NamedBufferedGaussianGraphFiber.elect_measured_pencil (large : physicalSchurThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            HistoryCoordinates.solvedWindow «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            HistoryCoordinates.GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm := by
  classical
  intro raw' smoothRaw base'
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,copies,χ,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  refine ⟨z,m,member,candidate,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy upper positive
  refine ⟨ε,interval,solved,geom,(@firsts),prices,?_⟩
  exact BufferedGaussianProgram.to_measured_pencil (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer (@firsts) hn hz solved prices large geom buffer

open SignedPencils.P03 SignedPencils.P04

/-- Finite grouped coordinates for the original table at a fixed positive
pulse parameter. The sectors cover the whole angle and pulse fibre over
each member of a finite material cover. -/
def MeasuredGroupedFrames (floor : ℝ) : Prop :=
  nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g (lo := lowerₚ) (hi := upperₚ) δ C code ε floor ∧
  ∃ (base : Finset M) (center : M → «D».atlas.centers) (groups : M → Set M)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H : NativeHeldNormalAtlas (V:=CriticalEmbedding.E (n-1)) «D» raw z b m ρ θ d ds δ C code
      lowerₚ upperₚ ε f T),
    (∀ x₀,IsOpen (groups x₀) ∧ x₀∈groups x₀) ∧
    (∀ x,∃ x₀∈base,x∈groups x₀) ∧
    (∀ i:T.ids,i.val.1∈base ∧ T.center i=center i.val.1 ∧ H.anchor i=i.val.1) ∧
    ∀ x₀∈base,∀ x∈groups x₀,
      ∀ v : (Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lowerₚ upperₚ,
      ∃ i:T.ids,i.val.1=x₀ ∧ (x,v)∈interior (T.core i)

include rawSmooth in
private theorem buy_grouped_measured_frames
    (large : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : Site → Set M) (width₀ : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K O d ds width₀)
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    ∃ cap floor : ℝ,0<cap ∧ 0<floor ∧ ∀ ε∈Ioc 0 cap,
      MeasuredGroupedFrames («D»:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
        (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor := by
  have basic := NativeMainlineWindow.basic «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main
  have ambient : 2*n-1=n+(n-1) := by omega
  obtain ⟨cap,floor,positive,good,grouped⟩ :=
    GroupedTerminalMarkAtlas.exists_grouped_registered_window
      (L:=n-1) (N:=2*n-1) (Reg:=Register n) (Lab:=Fin («D».beforePulse+1))
      (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) (S:=CriticalEmbedding.E ((n+1).choose 2))
      (F:=CriticalEmbedding.E (criticalDim n)) (q₁:=«D».beforePulse+1) (m₁:=count n)
      (s₁:=«D».beforePulse) (v₁:=n) (d₁:=n-1) (p₁:=n/20)
      («D»:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (θ:=θ) (d:=d) (ds:=ds)
      (δ:=δ) (C:=C) (code:=code) (lo:=lowerₚ) (hi:=upperₚ) (f:=f) (sf:=sf) (hr:=rawSmooth)
      large rfl ambient sw choices K O width₀ sites g basic href imm
  refine ⟨cap,floor,positive,good,?_⟩
  intro ε interval
  obtain ⟨cost,base,center,groups,T,H,opened,cover,anchor,sectors,_⟩ := grouped ε interval
  exact ⟨cost,base,center,groups,T,H,opened,cover,anchor,sectors⟩

local notation "MaterialChart" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

include rawSmooth in
/-- Lift a late observation in the purchased material chart. The closed
representative and the nearby points in the open chart have the original
pulse speed and the two public bank phases. The measured frame at the
representative spans the kernel of its entire table. -/
theorem measured_terminal_grouped_mark
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H : NativeHeldNormalAtlas (V:=CriticalEmbedding.E (n-1)) «D» raw z b m ρ θ d ds δ C code
      lowerₚ upperₚ ε f T)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (i : «ι») (center y : Model) (inside : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target) :
    let point := fun v : Model => (chartPullₚ i) (center+(terminalWidth:ℝ) • v)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (pulseSpeedₚ (point v))
    ∃ (j : T.ids) (a : HeldChartMark Model (n/20)) (t : Model → HeldChartMark Model (n/20)),
      a∈T.K j ∧ T.decode j a=mark y ∧
      ((H.frame j a).range=(nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε T j a).ker ∧
        Injective (H.frame j a) ∧ Surjective (nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code
          lowerₚ upperₚ ε T j a)) ∧
      ((∀ l,3≤Module.finrank ℝ
          (materialSpray (f:=f) radius₁ B (purchasedRawDecode (n:=n) q) ((T.decode j a).1,(T.decode j a).2.2) l).toLinearMap.range) ∧
        Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) radius₁ B (purchasedRawDecode (n:=n) q) (T.decode j a))) ∧
      (∃ (μ : MaterialChart → UnitMark) (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code
          (f:=f) orderₚ radius₁ B μ) (x : MaterialChart),∃ hx : (q,x)∈P.rawSource,
        sprayMark orderₚ (μ x)=T.decode j a ∧ P.regularSignedGroupFiber b imm q
          (x,(P.rawRead (q,x)).2) hx) ∧
      ContinuousAt t y ∧ t y=a ∧
      ∀ᶠ v in 𝓝 y, t v∈T.smoothDomain j ∧ t v∈T.U j ∧ T.decode j (t v)=mark v ∧
        point v∈nativePhysicalFrameWindow (I:=IM) f (H.anchor j) ∧
        (∀ k : Fin 2,∀ l : Fin (count n),∀ h : Fin 2,
          ((publicScalar (fundedTorusAxis n) z raw k l h (point v)/(terminalWidth:ℝ) : ℝ) : Real.Angle)=
            publicAngle (fundedTorusAxis n) z.elementary k l h (T.decode j (t v)).2.1) := by
  classical
  intro point mark
  have affine : Continuous (fun v : Model => center+(terminalWidth:ℝ) • v) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have pointAt : ContinuousAt point y := ((atlas.chart i).symm.continuousAt inside).comp' (x := y) affine.continuousAt
  have phasePaid := (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have pulseSmooth := incomingPulseMark_smooth innerData historyColumnsₚ initialGraphₚ historyPriorₚ historyValidₚ historyCarryₚ fields.1 phasePaid pulseWidth
  have speedContinuous : Continuous pulseSpeedₚ :=
    pulseSmooth.continuous.subtype_mk (fun x => (pulseSpeedₚ x).property)
  have pulseAt : ContinuousAt (fun v => pulseSpeedₚ (point v)) y :=
    speedContinuous.continuousAt.comp' (x := y) pointAt
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (masterSlowMap (fundedTorusAxis n) raw) :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have each k : ContinuousAt (fun v => masterSlowMap (fundedTorusAxis n) raw (point v) k /
      (terminalWidth:ℝ)) y :=
    (((continuous_apply k).comp slow.continuous).div_const _).continuousAt.comp' (x := y) pointAt
  obtain ⟨seed₀,rep⟩ := nativeClosedAngleMark_onto (mark y)
  obtain ⟨j,sector⟩ := T.covering seed₀
  have inCore : seed₀∈T.core j := interior_subset sector
  have foot : seed₀.1=point y := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  have chart : point y∈(extChartAt IM (T.center j:M)).source :=
    foot ▸ T.source j seed₀ inCore
  let a := nativeLiftCoordinates (I:=IM) (T.center j:M) seed₀
  have inK : a∈T.K j := ⟨seed₀,inCore,rfl⟩
  have actual : T.decode j a=mark y :=
    (nativeLiftDecode_coordinates (I:=IM) (T.center j:M) j.val.2.2 seed₀ (T.source j seed₀ inCore)).trans rep
  obtain ⟨t,cont,at₀,read⟩ := GroupedTerminalMarkAtlas.native_physical_mark_local_lift «D» raw
    (T.center j:M) terminalWidth y point (fun v => pulseSpeedₚ (point v)) seed₀ rep chart pointAt pulseAt each
  have decoded : ∀ᶠ v in 𝓝 y,T.decode j (t v)=mark v := read
  have localU : ∀ᶠ v in 𝓝 y,t v∈T.U j :=
    cont ((T.openU j).mem_nhds (by rw [at₀]; exact T.contained j seed₀ inCore))
  have localDomain : ∀ᶠ v in 𝓝 y,t v∈T.smoothDomain j :=
    cont ((T.smoothDomain_open j).mem_nhds (by rw [at₀]; exact T.K_subset_smoothDomain j inK))
  obtain ⟨centers,domains,μ,pieces,_,patch,_,covered,regular⟩ := groups
  obtain ⟨k,x,_,l,hmark,hx⟩ := covered (T.decode j a)
  refine ⟨j,a,t,inK,actual,H.full_kernel j a inK,rot.2.1 (T.decode j a),
    ⟨μ k,patch k l,x,hx,hmark,regular k l x hx⟩,cont,at₀,?_⟩
  filter_upwards [localU,localDomain,decoded] with v hU hdom eq
  have samePoint : (nativeOpenSlowPoint (I:=IM) (T.center j:M) (t v)).1=point v :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) eq
  refine ⟨hdom,hU,eq,samePoint ▸ H.foot_polar j (t v) hU,?_⟩
  intro k l h
  rw [eq]
  exact registered_physical_mark_angle «D» raw z (point v) terminalWidth (pulseSpeedₚ (point v)) k l h

/-- A positive polar observation always lies in the target of its previously
funded material chart, at every terminal center and scale of this history. -/
theorem measured_terminal_polar_target (a : M) (center y : Model)
    (observed : center+(terminalWidth:ℝ) • y∈Metric.ball
      (atlas.chart (rooms.chart a) a) (rooms.radius a/8)) :
    center+(terminalWidth:ℝ) • y∈(atlas.chart (rooms.chart a)).target := by
  have hr := rooms.positive a
  have inside := Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (show rooms.radius a/8≤rooms.radius a by linarith) observed)
  exact U.patch_target (rooms.chart a) ((rooms.supported a _ inside).1)

/-- All material, cutoff and prefix witnesses used with the elected integer
and epsilon. The grouped coordinates and the purchased trajectory share
the same raw table and the same protected copies. -/
def FundedGroupedPencilFiberFor {keepNormals : Bool}
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            HistoryCoordinates.solvedWindow «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            HistoryCoordinates.GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgramFor (keepNormals:=keepNormals) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm

def FundedGroupedPencilFiber
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
  FundedGroupedPencilFiberFor (keepNormals:=false) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    imm r Nmin f₀ hf₀ t old bank w region

/-- Select the grouped table and its positive score floor before the
H7 requests. The Gaussian election and the funded terminal history
use the same numerical amplitude and the same material rotation. -/
theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for {keepNormals : Bool}
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    FundedGroupedPencilFiberFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
      imm r Nmin f₀ hf₀ t old bank w region := by
  classical
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,inCode,detect,pick⟩ := fiber
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,inCode,detect,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial,stalls⟩ := pick δ posδ J opened «near»
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election «D» z m 35 f₀ hf₀ t b g ρ sf θ sw K O d ds base' η lowerₚ upperₚ δ
    sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨cap,floor,capPos,floorPos,frames⟩ := buy_grouped_measured_frames
    (rawSmooth:=smoothRaw) ((le_max_right _ _).trans large) sw base' K O η sites main href imm
  refine ⟨z,m,member,candidate,main,mixed,directions,⟨initial,stalls⟩,floor,floorPos,?_⟩
  intro upper positive
  obtain ⟨ε,interval,⟨solved,geom,buffer,prices⟩,firsts⟩ := buy (min upper cap) (lt_min positive capPos)
  refine ⟨ε,⟨interval.1,interval.2.trans_le (min_le_left _ _)⟩,
    frames ε ⟨interval.1,interval.2.le.trans (min_le_right _ _)⟩,solved,geom,(@firsts),prices,?_⟩
  exact BufferedGaussianProgram.to_measured_pencil_for (keepNormals:=keepNormals) (b:=b) (hh:=hh) (seed:=seed)
    (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material)
    unitCutoff href imm inner prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
    sites.layout.selector_plateau layer (@firsts) hn hz solved prices ((le_max_left _ _).trans large) geom buffer

theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
      imm r Nmin f₀ hf₀ t old bank w region := by
  exact NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for (keepNormals:=false) (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
    (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    large unitCutoff href imm r Nmin f₀ hf₀ t old bank library w region fiber

/-- Read the measured pulse from the full elected material and its original cutoff data. -/
theorem NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil
    (large : max physicalSchurThreshold exactNativeGroupThreshold≤n)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm) :
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),∃ code∈region,
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            HistoryCoordinates.solvedWindow «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            HistoryCoordinates.GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            BufferedMeasuredPencilProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) (material:=material) imm := by
  intro raw' smoothRaw base'
  have all := NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data
    (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=material)
    large unitCutoff href imm r Nmin f₀ hf₀ t old bank library w region fiber
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,_,_,_,K,O,d,ds,η,sites,copies,χ,
    _,_,_,code,inCode,_,pick⟩ := all
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,copies,χ,code,inCode,?_⟩
  intro δ posδ J opened «near»
  obtain ⟨z,m,member,candidate,_,_,_,_,floor,positive,buy⟩ := pick δ posδ J opened «near»
  exact ⟨z,m,member,candidate,floor,positive,buy⟩

section GroupedNominal

open SignedPencils SignedPencils.P03 SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

/-- Inverse of the spray's affine reparameterization on the actual pulse
band. The material point and every torus component are retained. -/
def groupedUnitMark (k : PaidMark n M lowerₚ upperₚ) : UnitMark :=
  ((k.1,physicalPulseCoordinate (materialPulseInterval 4).2.1 k.2.2),k.2.1)

private theorem groupedUnitMark_spray (v : UnitMark) :
    groupedUnitMark (sprayMark orderₚ v)=v := by
  rcases v with ⟨⟨x,t₀⟩,angle⟩
  have atTime : physicalPulseCoordinate (materialPulseInterval 4).2.1
      (sprayPulse lowerₚ upperₚ orderₚ t₀)=t₀ := by
    apply Subtype.ext
    change (lowerₚ+(upperₚ-lowerₚ)*(t₀:ℝ)-lowerₚ)/(upperₚ-lowerₚ)=t₀
    field_simp [(sub_pos.mpr (materialPulseInterval 4).2.1).ne'] <;> ring
  exact congrArg (fun t : Time => ((x,t),angle)) atTime

/-- The full nominal operator in the material chart actually used by
the terminal state. Its normal coordinates and their ordering are supplied
by that state's complete seed. The field uses the already chosen rotation. -/
def groupedNominalRow (k : PaidMark n M lowerₚ upperₚ) {h r : ℕ}
    (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm k.1)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) {c : M}
    (chart : k.1∈(extChartAt IM c).source) : Fibre→L[ℝ] CriticalEmbedding.E h :=
  chartNamedShape tensor chart
    (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B
      (groupedUnitMark k) order basis q).toLinearMap

include spray in
/-- The original signed chart supplies the compression preimages at
the fixed material parameter. Coordinate changes leave the entire nominal
row onto for every late orthonormal normal frame. -/
theorem groupedNominalRow_surjective (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (k : PaidMark n M lowerₚ upperₚ) {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm k.1) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : k.1∈(extChartAt IM c).source) :
    Surjective (groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      k order basis tensor chart) := by
  classical
  let ontoAt (v : UnitMark) := ∀ (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm v.1.1)
    (hc : v.1.1∈(extChartAt IM c).source),Surjective (chartNamedShape tensor hc
      (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=orderₚ) radius₁ B
        v order frame q).toLinearMap)
  obtain ⟨centers,domains,μ,pieces,_,patch,_,covered,regular⟩ := groups
  obtain ⟨i,x,_,l,same,source⟩ := covered k
  let P := patch i l
  obtain ⟨onto,_⟩ := regular i l x source
  have hΓ := (((geom.choose_spec.2.2.1 (sprayMark orderₚ (μ i x))).1).1).1
  have surj : ontoAt (μ i x) := by
    intro frame hc
    exact (P.gaussian_full_shape_pencil b (materialPulseInterval 4).2.1 spray q x source
      imm onto hΓ order frame tensor hc).1
  have unitEq : μ i x=groupedUnitMark k :=
    (groupedUnitMark_spray (μ i x)).symm.trans (congrArg groupedUnitMark same)
  exact (unitEq ▸ surj : ontoAt (groupedUnitMark k)) basis chart

/-- At a true pulse field the angle, held operator and every one of the
residual columns of the named Gaussian packet agree with the installed
table. This equality holds for the full stress space. -/
theorem groupedNominalRow_at_pulse (pulse : M → Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x) (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    {c : M} (chart : x∈(extChartAt IM c).source) :
    let mark : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let held := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B
      spray (purchasedRawDecode (n:=n) q) (fun v => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse v))
    let residual := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark order basis tensor chart =
      chartNamedShape tensor chart (completePacketOperator order basis held residual) := by
  intro mark held cols residual
  have column (l : OldLine n) :
      materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l=cols l x := by
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 radius₁ B spray]
    simp only [groupedUnitMark,mark,sprayPulse_physicalPulseCoordinate] <;> rfl
  have sameHeld :
      (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε (sprayMark orderₚ (groupedUnitMark mark))).toLinearMap=held := by
    exact congrArg (fun v : Icc lowerₚ upperₚ =>
      nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (x,angle,v))
      (sprayPulse_physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))
  have sameResidual :
      originalFourierResidual «D» raw z sf ds x (fun l =>
        (materialMarkColumn (f:=f) orderₚ radius₁ B (groupedUnitMark mark) q l).toLinearMap) angle=residual :=
    congrArg (fun columns => originalFourierResidual «D» raw z sf ds x columns angle)
      (funext fun l => congrArg (fun L : FourEnergy →L[ℝ] Nrm x => L.toLinearMap) (column l))
  exact congrArg (chartNamedShape tensor chart)
    (congrArg₂ (completePacketOperator order basis) sameHeld sameResidual)

variable (selectedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- Evaluate the purchased model on the exact Gaussian nominal row at a
positive-scale observation. Both coordinate bases come from its selected
polar seed. The incoming pulse uses the same widths and projection doors. -/
theorem purchased_polar_nominal_value
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (pulseSpeedₚ x)
    originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y =
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy) := by
  intro x mark
  have eq₀ := groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B) (q:=q) (spray:=spray) pulseSpeedₚ x (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      terminalWidth x) names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  rw [show groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark names
    (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)=_ from eq₀]
  have invEq : (chartPullₚ i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have rows := elected_packet_tensor_original
    («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength) (weight:=weight)
    (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth) (hh:=inventoryHeight_smooth «D» hh)
    (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields) (radii:=width) (slopes:=historyRatesₚ)
    (rp:=pulseWidth) (up:=αp) (gap:=doors) (names:=names) (S:=selectedSeeds.original a)
    (basis:=selectedSeeds.basis a) (same:=selectedSeeds.original_columns a)
    (horizontal:=selectedSeeds.horizontal_read a) (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray)
    (rotation:=purchasedRawDecode (n:=n) q) (ord:=ratios) (pulseRatio:=rp) (terminalRatio:=rt)
    tensor rawSmooth solved.2.1 hs ranged marked b c center terminalWidth y hy
  apply ContinuousLinearMap.ext
  intro Q₀
  ext h
  simpa only [originalPolarTerminalModel,invEq] using rows Q₀ h


include rawSmooth in
/-- Each model value of the funded history is realized on a compact grouped
core. The material tensor, chosen normal basis and full output are the ones
in the terminal chart of the history at this observation. -/
theorem purchased_polar_grouped_value
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q) :
    let x := (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)
    let mark := registeredPhysicalPaidMark «D» raw x terminalWidth (pulseSpeedₚ x)
    let model := originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=selectedSeeds) (terminalWidth:=terminalWidth) tensor i a center y
    let nominal := fun (k : PaidMark n M lowerₚ upperₚ) (atX : k.1=x) =>
      groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
        (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) k names
        (selectedSeeds.basis a k.1) tensor (atX.symm ▸ (extChartAt IM c).map_target hy)
    ∃ (j : T.ids) (v : HeldChartMark Model (n/20)) (atMark : T.decode j v=mark),
      v∈T.K j ∧ model=nominal (T.decode j v) (by
        have projected := congrArg Prod.fst atMark
        exact projected) ∧ Surjective model := by
  classical
  intro x mark model nominal
  obtain ⟨seed₀,rep⟩ := nativeClosedAngleMark_onto mark
  obtain ⟨j,sector⟩ := T.covering seed₀
  have hK := interior_subset sector
  let v := nativeLiftCoordinates (I:=IM) (T.center j:M) seed₀
  have member : v∈T.K j := ⟨seed₀,hK,rfl⟩
  have decoder : T.decode j v=mark :=
    (nativeLiftDecode_coordinates (I:=IM) (T.center j:M) j.val.2.2 seed₀ (T.source j seed₀ hK)).trans rep
  have modelEq : model=nominal mark rfl := purchased_polar_nominal_value
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed)
    (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (selectedSeeds:=selectedSeeds) (terminalWidth:=terminalWidth) i c a preferred tensor center y
    hy solved hs ranged marked
  have onto : Surjective (nominal mark rfl) := groupedNominalRow_surjective
    (spray:=spray) imm rad geom groups mark names (selectedSeeds.basis a x) tensor ((extChartAt IM c).map_target hy)
  have same (k : PaidMark n M lowerₚ upperₚ) (hk : k=mark) :
      model=nominal k (by
        have projected := congrArg Prod.fst hk
        exact projected) := by
    subst k
    exact modelEq
  exact ⟨j,v,decoder,member,same _ decoder,modelEq.symm ▸ onto⟩

end GroupedNominal

section SmoothGroupedLift

open SignedPencils.P03 SignedPencils.P04

include rawSmooth in
/-- A single real angle lift at a funded observation. Each lifted torus
coordinate differs from the true real phase by a constant. Its derivative
and the derivative of the physical pulse therefore use their original
normalizations. -/
theorem smooth_terminal_grouped_coordinates
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (i : «ι») (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target) :
    let point := fun v : Model => (chartPullₚ i) (center+(terminalWidth:ℝ) • v)
    let φ := fun (v : Model) (l : Fin (n/20)) =>
      masterSlowMap (fundedTorusAxis n) raw (point v) l/(terminalWidth:ℝ)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (pulseSpeedₚ (point v))
    ∃ (j : T.ids) (t : Model → HeldChartMark Model (n/20)),
      t y∈T.K j ∧ T.decode j (t y)=mark y ∧ ContDiffAt ℝ ∞ t y ∧
      (∀ v : Model,(t v).2.2=(pulseSpeedₚ (point v):ℝ)) ∧
      (∀ l,fderiv ℝ (fun v => (t v).2.1 l) y=fderiv ℝ (fun v => φ v l) y) ∧
      ∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v := by
  classical
  intro point φ mark
  obtain ⟨s₀,rep⟩ := nativeClosedAngleMark_onto (mark y)
  obtain ⟨j,sector⟩ := T.covering s₀
  have core := interior_subset sector
  let c := (T.center j:M)
  have foot : s₀.1=point y := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.1) rep
  have atPulse : s₀.2.2=pulseSpeedₚ (point y) := congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.2) rep
  have angleRep (l : Fin (n/20)) : ((s₀.2.1 l:ℝ):Real.Angle)=(φ y l:Real.Angle) :=
    congrArg (fun p : PaidMark n M lowerₚ upperₚ => p.2.1 l) rep
  have inChart : point y∈(extChartAt IM c).source := foot ▸ T.source j s₀ core
  have affine : ContDiff ℝ ∞ (fun v : Model => center+(terminalWidth:ℝ) • v) :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have pointReg : ContMDiffAt IM IM ∞ point y :=
    (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) hy).comp y affine.contDiffAt.contMDiffAt
  have econ : ContMDiffAt IM IM ∞ (extChartAt IM c) (point y) := by
    apply (contMDiffOn_extChartAt (I:=IM) (x:=c)).contMDiffAt
    apply (chartAt Model c).open_source.mem_nhds
    simpa only [extChartAt_source] using inChart
  have psi := (contMDiff_pi_module_iff.mp solved.2.1) (Fin.last bCount)
  have pulse := incomingPulseMark_smooth innerData historyColumnsₚ initialGraphₚ historyPriorₚ historyValidₚ historyCarryₚ fields.1 psi pulseWidth
  have smoothSlow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (masterSlowMap (fundedTorusAxis n) raw) :=
    masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  have smoothφ (l : Fin (n/20)) : ContDiffAt ℝ ∞ (fun v => φ v l) y :=
    (((contMDiff_pi_module_iff.mp smoothSlow l) (point y)).comp y pointReg).contDiffAt.div_const _
  let θ₀ := fun (l : Fin (n/20)) => (s₀.2.1 l:ℝ)
  let θv := fun (v : Model) (l : Fin (n/20)) => θ₀ l+(φ v l-φ y l)
  let t : Model → HeldChartMark Model (n/20) :=
    fun v => (extChartAt IM c (point v),θv v,(pulseSpeedₚ (point v):ℝ))
  have angleSmooth : ContDiffAt ℝ ∞ θv y :=
    contDiffAt_pi.mpr fun l => contDiffAt_const.add ((smoothφ l).sub contDiffAt_const)
  have smooth : ContDiffAt ℝ ∞ t y :=
    (econ.comp y pointReg).contDiffAt.prodMk
      (angleSmooth.prodMk (((pulse (point y)).comp y pointReg).contDiffAt))
  have anchor : t y=nativeLiftCoordinates (I:=IM) c s₀ := by
    have atAngle : θv y=θ₀ := by funext l; simp only [θv,sub_self,add_zero]
    change (extChartAt IM c (point y),θv y,(pulseSpeedₚ (point y):ℝ))=
      (extChartAt IM c s₀.1,θ₀,(s₀.2.2:ℝ))
    rw [atAngle,foot,atPulse]
  have inK : t y∈T.K j := ⟨s₀,core,anchor.symm⟩
  have inU : t y∈T.U j := anchor.symm ▸ T.contained j s₀ core
  have actual : T.decode j (t y)=mark y := by
    rw [anchor]
    exact (nativeLiftDecode_coordinates (I:=IM) c j.val.2.2 s₀ (T.source j s₀ core)).trans rep
  have inMother : ∀ᶠ v in 𝓝 y,point v∈(extChartAt IM c).source :=
    pointReg.continuousAt ((isOpen_extChartAt_source (I:=IM) c).mem_nhds inChart)
  have smoothDomain := smooth.continuousAt ((T.smoothDomain_open j).mem_nhds (T.K_subset_smoothDomain j inK))
  have usable := smooth.continuousAt ((T.openU j).mem_nhds inU)
  refine ⟨j,t,inK,actual,smooth,fun _ => rfl,?_,?_⟩
  · intro l
    simp only [t,θv,fderiv_const_add,fderiv_sub_const]
  · filter_upwards [inMother,usable,smoothDomain] with v hv hU hD
    refine ⟨hU,hD,?_⟩
    have ang (l : Fin (n/20)) : (θv v l:Real.Angle)=(φ v l:Real.Angle) := by
      simp only [θv,θ₀,Real.Angle.coe_add,Real.Angle.coe_sub,angleRep l]
      abel
    change ((extChartAt IM c).symm (extChartAt IM c (point v)),(fun l => (θv v l:Real.Angle)),
      projIcc lowerₚ upperₚ _ (pulseSpeedₚ (point v):ℝ)) =
      (point v,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth (point v),pulseSpeedₚ (point v))
    rw [(extChartAt IM c).left_inv hv,projIcc_val]
    exact congrArg (fun u₀ : Fin (n/20) → Real.Angle => (point v,u₀,pulseSpeedₚ (point v))) (funext ang)

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

/-- The grouped row is defined on its open chart domain. The value outside
the material source only makes it a total map for the ambient derivative. -/
def groupedSectorNominal (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ) (j : T.ids)
    {h r : ℕ} (order : Fin h≃Fin bCount⊕(Unit⊕Fin r))
    (basis : ∀ x : M,CriticalEmbedding.E r≃ₗᵢ[ℝ] Nrm x)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (v : HeldChartMark Model (n/20)) : Fibre→L[ℝ] CriticalEmbedding.E h :=
  let mark := T.decode j v
  if hc : mark.1∈(extChartAt IM c).source then
    groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      mark order (basis mark.1) tensor hc
  else 0

variable (fixedSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names)

include rawSmooth b in
/-- The full physical model agrees on a neighborhood with one fixed
grouped chart composed with the true smooth lifted mark. The derivative
is the full material derivative, including the changing pulse and basis. -/
theorem purchased_polar_grouped_germ
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (i : «ι») (c a : M) (preferred : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (center y : Model)
    (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (hs : 1≤strength)
    (ranged : ∀ h,Set.range (χ h)⊆Icc 0 1) (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1}) :
    let point := fun v : Model => (extChartAt IM c).symm (center+(terminalWidth:ℝ) • v)
    let mark := fun v => registeredPhysicalPaidMark «D» raw (point v) terminalWidth (pulseSpeedₚ (point v))
    let model := originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=fixedSeeds) (terminalWidth:=terminalWidth) tensor i a center
    ∃ (j : T.ids) (t : Model → HeldChartMark Model (n/20)),
      let nominal := groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
        (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
        T j names (fixedSeeds.basis a) tensor c
      t y∈T.K j ∧ T.decode j (t y)=mark y ∧ ContDiffAt ℝ ∞ t y ∧
        (∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v) ∧
        model=ᶠ[𝓝 y] nominal ∘ t ∧ fderiv ℝ model y=fderiv ℝ (nominal ∘ t) y := by
  classical
  intro point mark model
  have invEq : (chartPullₚ i)=((extChartAt IM c).symm : Model→M) :=
    congrArg (fun tab : PartialEquiv M Model => (tab.symm : Model→M)) preferred
  have inChart : center+(terminalWidth:ℝ) • y∈(atlas.chart i).target := by
    simpa only [←preferred] using hy
  obtain ⟨j,t,inK,dec,regular,_,_,«near»⟩ := smooth_terminal_grouped_coordinates
    (width:=width) (pulseWidth:=pulseWidth) (hh:=hh) (place:=place) (rawSmooth:=rawSmooth) (doors:=doors) (terminalWidth:=terminalWidth)
    (atlas:=atlas) T solved i center y inChart
  refine ⟨j,t,?_⟩
  intro nominal
  have actual : T.decode j (t y)=mark y := by simpa only [point,mark,invEq] using dec
  have nearby : ∀ᶠ v in 𝓝 y,t v∈T.U j ∧ t v∈T.smoothDomain j ∧ T.decode j (t v)=mark v := by
    simpa only [point,mark,invEq] using «near»
  have inTarget : ∀ᶠ v in 𝓝 y,center+(terminalWidth:ℝ) • v∈(extChartAt IM c).target :=
    (continuous_const.add (continuous_const.smul continuous_id)).continuousAt
      ((isOpen_extChartAt_target (I:=IM) c).mem_nhds hy)
  have same : model=ᶠ[𝓝 y] nominal ∘ t := by
    filter_upwards [nearby,inTarget] with v hv hTarget
    have read := purchased_polar_nominal_value
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed)
      (b:=b) (rawSmooth:=rawSmooth) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
      (q:=q) (selectedSeeds:=fixedSeeds) (terminalWidth:=terminalWidth)
      i c a preferred tensor center v hTarget solved hs ranged marked
    have hsource : (mark v).1∈(extChartAt IM c).source := (extChartAt IM c).map_target hTarget
    change model v=groupedSectorNominal («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q)
      T j names (fixedSeeds.basis a) tensor c (t v)
    unfold groupedSectorNominal
    rw [hv.2.2]
    simpa only [dif_pos hsource] using read
  exact ⟨inK,actual,regular,nearby,same,same.fderiv_eq⟩

end SmoothGroupedLift

section PurchasedTerminalWidths

/-- Correction, height, rows and all funded chart windows at the specified
widths, for the original seed and the same projection doors. -/
def MeasuredTerminalRunFor {keepNormals : Bool} (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
    let paid := criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl)
    let run := realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s) width
      (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
    NativePrefixPayment U (recipe held) paid (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e ∧
    ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
        (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (blocks.block 1).grade (blocks.block 0).ε firstEntryₚ ∧
      OriginalMeasuredAnalyticAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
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
          (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(∀ i center,
          FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
            i center (starts i center) shapeOrder (hist i) (fees i) bill) ∧
        ∀ a∈rooms.centers,∀ center : Model,
          let i := rooms.chart a
          let win := starts i center
          purchasedPolarColumns keepNormals
            (OriginalPolarInitialNormalsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win)
            (OriginalPolarColumnsAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) i a center win) ∧
          OriginalPolarShapeJetAt (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held) (seeds:=seeds)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) material i a center win radius

def MeasuredTerminalRun (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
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
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) :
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
  obtain ⟨last,lastPos,allCenters⟩ := early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href imm chart charts)
    (fun a _ => (seeds.framePrice_pos href imm chart charts a).le)
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,run⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have payment := run.1
  have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l:ℝ)≤base :=
    (payment.ordinary_nesting l).trans (prior l.val l.isLt.le)
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (prior bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl))
      (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e payment).2.2.2.symm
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchaseFor (keepNormals:=keepNormals) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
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
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale) : Prop :=
  MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
  ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F,
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
      (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=analytic) (guard:=guard) (hg:=hg) G L₀ α₀

/-- Transfer the receipt to the door proof carried by any projection of this very run. -/
theorem MeasuredQuarticTerminalRun.feedback_for_doors (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base : Installation.FiniteInstallationFamily.Scale) (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale)
    (paid : MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      material radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e)
    (doors : ∀ j≤bCount,ProjectionDoor (n:=n)
      ((realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) j).F
      ((realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
        width (fun i=>A*prefixRatio t i.castSucc) p (A*(pulseR t))) (j+1)).F) :
    OriginalMeasuredFeedbackAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
      (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
      («D»:=«D») (seed:=seed) (spray:=spray) (q:=purchasedRawDecode (n:=n) q) (σ:=χ) (weight:=weight)
      (weak:=weak) (fields:=fields) (h:=qFrame) tensor (atlas.chart (rooms.chart a.1)) rawSmooth shapeOrder
      (Metric.closedBall (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/8))
      (Metric.ball (atlas.chart (rooms.chart a.1) a.1) (rooms.radius a.1/4)) charge radius held (costs a) tiny late) →
    (∀ a,columnRoom (costs a) (threshold a) (reader a)) →
    τ*(2*(1+(2:ℝ))*axisPrice)≤1 →
    (∀ cap : ℝ,cap≤τ^2*(firstEntryₚ/4)/((bCount:ℝ)+2) → ∀ a : ↥rooms.centers,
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
  obtain ⟨last,lastPos,allCenters⟩ := early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href imm chart charts)
    (fun a _ => (seeds.framePrice_pos href imm chart charts a).le)
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,small,unit,tables,width,p,e,payment,doors,entrance,heightOk,first,feedback,axisAt,
    error₀,init,fixed,cap,oldBound,reads,starts,components⟩ :=
    chooseBase (min desiredBound (last/2)) (lt_min boundPos (half_pos lastPos))
  have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let l : Fin bCount := ⟨j,by omega⟩
      rw [show j+1=l.val+1 from rfl,previousWidth_succ]
      exact (payment.ordinary_nesting l).trans (ih (by omega))
  have allWidth (l : Fin bCount) : (width l:ℝ)≤base :=
    (payment.ordinary_nesting l).trans (prior l.val l.isLt.le)
  have pulse : (p:ℝ)≤base := payment.pulse_nesting.trans (prior bCount le_rfl)
  have ratio : (e:ℝ)/(p:ℝ)=τ :=
    (paid_chart_rate_identities U (recipe held) (criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl))
      (criticalF u) firstGradeₚ t τ (firstEntryₚ/4) A base width p e payment).2.2.2.symm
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
  let bank := criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl)
  let F := criticalF u
  let L := A/(base:ℝ)
  have rates := paid_chart_rate_identities U (recipe held) bank F _ t τ (firstEntryₚ/4) A base width p e payment
  have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
    (width:=width) (pulseWidth:=p) (doors:=doors) href imm regular ranged heldPos solve
    (bCount+1) le_rfl
  have past := prior bCount le_rfl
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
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
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code copyWeightsₚ ε solvedPhasesₚ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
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
    hflag hsite hd outer layer (@firsts) hn hz solve prices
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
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
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ) (positive : 0<packetRadius)
    (tolerance : ℝ) (shapeOrder : ℕ)
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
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
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius positive
      tolerance shapeOrder purchase
  refine ⟨ratio,cap,pCap,uCap,smooth,L,α,r,hL,hα,hr,one,guarded,?_⟩
  intro δ hδ small comparison velocity
  obtain ⟨chosen,ticket,after⟩ := elect δ hδ small comparison velocity
  exact ⟨chosen,ticket.prices,after⟩


/-- Complete divided jets of the installed physical map in its original
charts, including all the observations of each elected terminal center. -/
def InstalledReferenceCurvatureAt (order:ℕ) (early late:ℝ) : Prop :=
  ∀ i:«ι»,∀ center y:Model,y∈atlas.observationSet (fun _=>center) terminalWidth i →
    ∀ k≤order,‖αt⁻¹ • iteratedFDeriv ℝ (k+2)
      (nativePosition (Fout ∘ (chartPullₚ i)) center terminalWidth) y‖≤early+1+(if k=0 then late else 1)

/-- Use exactly the funded starts stored in the measured quartic run. The
terminal bill precedes all held strengths and requests. Later prefix tables
supply a ratio ceiling and a Hessian price, and the responding graph
supplies a base ceiling. Only the Hessian retains the later prefix price. -/
theorem original_measured_reference_curvature_purchase_before_request (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initPrice stages:ℝ),0<lower → 0≤ initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale)
        (p e:Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  classical
  obtain ⟨early,earlyPos,chartPrices⟩:=elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (J+1) U charge cost rawSmooth hflag hd hsite
  refine ⟨early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initPrice stages lo iniNN stNN hist
  have ph:=contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨H,hH,r₁,hr₁,prefixWindow⟩:=original_prefix_window_before_chart_grade U (recipe held)
    (fun i=>ph i.castSucc) (ph (Fin.last bCount)) J upper lower initPrice stages lo iniNN stNN
  obtain ⟨r₂,hr₂,s₂,hs₂,terminal⟩:=chartPrices hist
  refine ⟨H,hH,min r₁ r₂,lt_min hr₁ hr₂,s₂,hs₂,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl
  let bank:=criticalHistoryColumns «D» h₇ (graphColumnsₚ held u pl)
  let F:=criticalF u
  obtain ⟨bmax,hbmax,graph⟩:=prefixWindow A τ t aSmall ht (under.trans (min_le_left _ _))
    rates bank F pl.graph_smooth
  refine ⟨bmax,hbmax,?_⟩
  intro seeds base width p e bsmall unitBase radius L₀ α₀ axes shapeOrder G fund column oldBill fees
    gradeOK measured seq₀ doors₀
  obtain ⟨payment,runDoors,_,_,_,_,_,err,ini,stagesAt,cap,_,_,starts,windows,_⟩:=measured.1
  have same:runDoors=doors₀:=Subsingleton.elim _ _
  subst runDoors
  intro i center y seen k hk
  obtain ⟨good,covered,_,_,old,_,whole,_⟩:=windows i center
  have visible:center+(e:ℝ) • y∈tsupport (atlas.cutoff i):=by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) center e) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have jets:=terminal i (axisRatioₚ t) (pulseR t) (termR τ t) held _ _ _ rfl
    (original_window_lower_order good gradeOK) covered (under.trans (min_le_right _ _)) amp
  exact graph G gradeOK (installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁/4) err column base width p e bsmall unitBase ini stagesAt payment i center
    (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _ whole early jets
    y visible (U.observes i visible) k hk


/-- Specialize the uniform purchase to an already supplied sequence of
requests. The earlier curvature bound is the same witness used by the
version quantified before all blocks and requests. -/
theorem original_measured_reference_curvature_purchase (J:ℕ) (charge:ℝ) (cost:0≤charge)
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (solved:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∃ early>0,∀ (held upper lower initPrice stages:ℝ),0<lower → 0≤ initPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∃ bmax>0,∀ (seeds:seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale)
        (p e:Installation.FiniteInstallationFamily.Scale), (base:ℝ)≤bmax → (base:ℝ)≤1 →
        ∀ (radius L₀ α₀ axes:ℝ) (shapeOrder G:ℕ) (fund column oldBill:ℝ)
          (fees:«ι»→FundedShapeCaps),J+1≤G →
        MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
          (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
          material radius L₀ α₀ axes initPrice shapeOrder G charge fund upper lower stages column oldBill
          hist fees held τ t A fee η u pl seeds base width p e →
        let seq₀:=realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
          width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
        ∀ doors₀:∀ j≤bCount,ProjectionDoor (n:=n) (seq₀ j).F (seq₀ (j+1)).F,
          InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₀)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early H := by
  obtain ⟨early,positive,paid⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=material) J charge cost hflag hsite hd solved
  exact ⟨early,positive,paid blocks analytic hα guard hg⟩

/-- A purchased history retains its original graph, polar seeds and funded
starts, with the divided curvature bound on the same physical map. -/
def PricedQuarticTerminalHistoryWithCurvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late:ℝ) : Prop :=
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
      smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
      (originalCutoffBody_compact atlas chart i (valid i)) (originalCutoffBody_source atlas chart i (valid i))
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    ∃ seeds : seedBank held u (pl.smooth) (pl.immersive) (pl.door),∃ last>(0:ℝ),∀ desiredBound>(0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤desiredBound ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u (A*(termR τ t)) firstEntryₚ firstGradeₚ base ∧
        ∃ (width : Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale), (∀ l,(width l:ℝ)≤base) ∧
          (p:ℝ)≤base ∧ (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          (∀ a∈rooms.centers,outputPrice*((rates (rooms.chart a)).1*((e:ℝ)+(e:ℝ)/(p:ℝ))+
            (e:ℝ)*seeds.framePrice href imm chart charts a*(rates (rooms.chart a)).2)<packetRadius/4) ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e ∧
          let seq₁:=realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
            width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
          ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
            InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late

/-- Impose the curvature ceiling through the original base-width choice.
All comparisons are carried by the same widths and projection doors. -/
theorem PricedQuarticTerminalHistory.with_curvature
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (radius : ℝ) (L₀ α₀ axisPrice initialPrice : ℝ) (shapeOrder G : ℕ) (charge fund upper lower stages column bill : ℝ)
    (hist : «ι» → HistoryPrices) (fees : «ι» → FundedShapeCaps) (held τ : ℝ) (t : Fin (bCount+1) → ℝ) (A fee η : ℝ) (u : M → Amb)
    (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u)
    (J:ℕ) (early late bmax:ℝ) (bpos:0<bmax)
    (history:PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl)
    (curvature:∀ (seeds:seedBank held u (pl.smooth) (pl.immersive) (pl.door)) (base:Installation.FiniteInstallationFamily.Scale) (width:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),
      (base:ℝ)≤bmax → (base:ℝ)≤1 →
      MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
            tensor radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl seeds base width p e →
      let seq₁:=realize (n:=n) (recipe held) (graphColumnsₚ held u pl) (referenceGraph u physicalHeight s)
        width (fun j=>A*prefixRatio t j.castSucc) p (A*pulseR t)
      ∀ doors₁:∀ j≤bCount,ProjectionDoor (n:=n) (seq₁ j).F (seq₁ (j+1)).F,
        InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
          (ratios:=axisRatioₚ t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) J early late) :
    PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early late := by
  obtain ⟨seeds,last,lastPos,chooseBase⟩:=history
  refine ⟨seeds,last,lastPos,?_⟩
  intro desiredBound boundPos
  obtain ⟨base,under,unit,lastBound,tables,width,p,e,ordinary,pulse,terminal,ratio,small,comparison,run⟩:=
    chooseBase (min desiredBound bmax) (lt_min boundPos bpos)
  refine ⟨base,under.trans (min_le_left _ _),unit,lastBound,tables,width,p,e,
    ordinary,pulse,terminal,ratio,small,comparison,run,?_⟩
  exact curvature seeds base width p e (under.trans (min_le_right _ _)) unit run

/-- The terminal curvature price is fixed before every request sequence.
The later choices of ratio, amplitude and base width attach that same
price to the full original terminal history. -/
theorem original_measured_reference_curvature_history_before_request
    (tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model) (basis₀:Module.Basis (Fin n) ℝ Model)
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart:«ι»→M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (packetRadius:ℝ) (J:ℕ) (charge:ℝ) (cost:0≤charge) :
    ∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (held upper lower initialPrice stages:ℝ),0<lower → 0≤ initialPrice → 0≤stages →
      ∀ hist:«ι»→HistoryPrices,∃ H>0,∃ rmax>0,∃ amax>0,
      ∀ (τ:ℝ) (t:Fin (bCount+1)→ℝ),τ∈Ioc (0:ℝ) 1 → τ≤rmax → (∀ j,t j∈Ioc (0:ℝ) 1) →
      ∀ (A fee η:ℝ),A∈Ioc (0:ℝ) 1 → A*termR τ t≤amax → ∀ (u:M→Amb)
        (pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u),
      ∀ (radius L₀ α₀ axisPrice:ℝ) (shapeOrder G:ℕ) (fund column bill:ℝ)
        (fees:«ι»→FundedShapeCaps),J+1≤G →
      PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl →
      PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨early,positive,bought⟩:=original_measured_reference_curvature_purchase_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms) (material:=tensor) J charge cost hflag hsite hd solve
  refine ⟨early,positive,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  obtain ⟨H,hH,rmax,hr,amax,ha,consume⟩:=
    bought blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages lo initialNN stagesNN hist
  refine ⟨H,hH,rmax,hr,amax,ha,?_⟩
  intro τ t ht under rates A fee η aSmall amp u pl radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK history
  obtain ⟨bmax,hbmax,atBase⟩:=consume τ t ht under rates A fee η aSmall amp u pl
  apply PricedQuarticTerminalHistory.with_curvature
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl J early H bmax hbmax history
  intro seeds base width p e small unit run
  exact atBase seeds base width p e small unit radius L₀ α₀ axisPrice shapeOrder G fund column bill fees gradeOK run


/-- On a fixed original collar, pay the shape and two-column schedules
before choosing any held strength or request sequence. The supplied
history chooser is used with smaller ratio and amplitude ceilings, so
the transfer blocks, initial amplitude and reference data are retained. -/
theorem original_fixed_collar_terminal_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0<lower → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl := by
  classical
  let Idx:=↥rooms.centers
  let ec (a:Idx):=atlas.chart (rooms.chart a.1)
  let K (a:Idx):=Metric.closedBall ((ec a) a.1) (rooms.radius a.1/8)
  let Ω (a:Idx):=Metric.ball ((ec a) a.1) (rooms.radius a.1/4)
  have nested (a:Idx):K a⊆Ω a:=
    Metric.closedBall_subset_ball (by dsimp only [K,Ω]; linarith [rooms.positive a.1])
  have target (a:Idx):Ω a⊆(ec a).target:=by
    intro x hx
    have hr:=rooms.positive a.1
    have inside:=rooms.supported a.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius a.1/4≤rooms.radius a.1 by linarith) hx))
    exact U.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=purchasedRawDecode (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (rooms.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>radius) (fun _=>chargeNonnegative) (fun _=>radiusPositive)
  refine ⟨minimum,oneMinimum,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  let costs:=fun a:↥rooms.centers=>fundedShapePrices (fees (rooms.chart a.1)) (hist (rooms.chart a.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hc⟩ ⟨bill,hb⟩ ⟨axisPrice,hx⟩ 2
  obtain ⟨tiny,htiny,late,hlate,shape⟩:=summer held large costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=fullMenu) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny late hx htiny hlate
  let valid (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount ((2*n-1)-n)
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 valid
    outputPrice (packetRadius/4) (completePacketOutputBound_pos _ _).le (div_pos packetPositive (by norm_num))
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  intro ratioCap ratioCapPos amplitudeCap amplitudeCapPos
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    chooseHistory (min ratioCap (min t₀ (ratioPurchase.choose/2)))
      (lt_min ratioCapPos (lt_min posT (half_pos ratioPositive)))
      (min amplitudeCap aMax) (lt_min amplitudeCapPos posA)
  have scheduleRatio:τ≤t₀:=under.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ratioSmall:τ<ratioPurchase.choose:=lt_of_le_of_lt
    (under.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self ratioPositive)
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  let initialAmplitude:=installedQuarticAmplitude atlas blocks₁ analytic₁ guard₁ hg₁
  have ampOne:initialAmplitude≤1:=
    (installedQuarticAmplitude_spec atlas blocks₁ analytic₁ hα₁ guard₁ hg₁).2.1.le
  have selected (old:ℝ) (bound:old≤τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)):=
    spend τ A initialAmplitude old t ⟨hτ.1,scheduleRatio⟩
      ⟨hA.1,(hA.2.le.trans ampUnder).trans (min_le_right _ _)⟩ ht ampOne bound
  have rate:τ*(2*(1+(2:ℝ))*axisPrice)≤1:=
    (selected (τ^2*(initialAmplitude/4)/((bCount:ℝ)+2)) le_rfl).1
  refine ⟨η,hη,u,pl,?_⟩
  exact OriginalTightFeedbackHistory.spend_terminal
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
    (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
    hist fees held τ t A fee η u pl shapePositive enough hx hl hc hb
    (zero_lt_one.trans_le (oneMinimum.trans large)) hA.1 regular ranged outer layer
    hτ.2 tiny late reader threshold history ratioSmall shape columnFit rate
    (fun old bound=>(selected old bound).2)


/-- Choose the fixed collar's held threshold and curvature price before
all requests. Every later physical map is selected once from the supplied
history family, with its original funded widths and the same early price. -/
theorem original_fixed_collar_curvature_purchase
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (packetRadius : ℝ)
    (packetPositive:0<packetRadius) (radius:ℝ) (radiusPositive:0<radius)
    (shapeOrder J:ℕ) (shapePositive:1≤shapeOrder) (charge:ℝ) (chargeNonnegative:0≤charge)
    (regular:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) :
    ∃ minimum≥(1:ℝ),∃ early>0,∀ (blocks₁:PhysicalTransferBlocks atlas) (analytic₁:ℕ→ℝ)
      (hα₁:∀ j,0<analytic₁ j) (guard₁:ℝ) (hg₁:0<guard₁),
      ∀ (G:ℕ),shapeOrder+1≤G → J+1≤G → ∀ held≥minimum,
      ∀ (L₀ α₀ axisPrice initialPrice upper lower stages column bill fund:ℝ),
      0≤axisPrice → 0≤ initialPrice → 0<lower → 0≤stages → 0≤column → 0≤bill →
      ∀ (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps),
      (∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
          (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
          L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
          hist fees held τ t A fee η u pl) →
      ∃ H>0,
      ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),
        ∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
        ∃ t:Fin (bCount+1)→ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
        ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
        ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u:M→Amb,
          ∃ pl:OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
          PricedQuarticTerminalHistoryWithCurvature (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks₁) (analytic:=analytic₁)
      (hα:=hα₁) (guard:=guard₁) (hg:=hg₁) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius
      radius L₀ α₀ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held τ t A fee η u pl J early H := by
  obtain ⟨minimum,oneMinimum,payTerminal⟩:=original_fixed_collar_terminal_purchase
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius packetPositive
    radius radiusPositive shapeOrder shapePositive charge chargeNonnegative regular ranged outer layer
  obtain ⟨early,earlyPos,payCurvature⟩:=original_measured_reference_curvature_history_before_request
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor basis₀ href imm solve hd hflag hsite smoothWeight chart charts packetRadius J charge chargeNonnegative
  refine ⟨minimum,oneMinimum,early,earlyPos,?_⟩
  intro blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough high held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hi hl hs hc hb hist fees chooseHistory
  have priced:=payTerminal blocks₁ analytic₁ hα₁ guard₁ hg₁ G enough held large
    L₀ α₀ axisPrice initialPrice upper lower stages column bill fund hx hl hc hb hist fees chooseHistory
  obtain ⟨H,hH,rmax,hr,amax,ha,curve⟩:=
    payCurvature blocks₁ analytic₁ hα₁ guard₁ hg₁ held upper lower initialPrice stages hl hi hs hist
  refine ⟨H,hH,?_⟩
  intro ratioCap ratioPositive amplitudeCap amplitudePositive
  obtain ⟨τ,hτ,under,t,ht,maxA,maxAPos,ampUnder,fee,feePos,pickGraph⟩:=
    priced (min ratioCap rmax) (lt_min ratioPositive hr)
      (min amplitudeCap (min 1 amax)) (lt_min amplitudePositive (lt_min zero_lt_one ha))
  refine ⟨τ,hτ,under.trans (min_le_left _ _),t,ht,maxA,maxAPos,
    ampUnder.trans (min_le_left _ _),fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=pickGraph A hA
  have unitA:A≤1:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ampA:A≤amax:=
    hA.2.le.trans (ampUnder.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have amp:A*termR τ t≤amax:=
    (mul_le_of_le_one_right hA.1.le ratioOne).trans ampA
  refine ⟨η,hη,u,pl,?_⟩
  exact curve τ t hτ (under.trans (min_le_right _ _)) ht A fee η ⟨hA.1,unitA⟩ amp u pl
    radius L₀ α₀ axisPrice shapeOrder G fund column bill fees high history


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
    ∃ entry>0,entry≤1 ∧ ∀ h:ℝ,0<h→h≤entry→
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

/-- A horizontal start for the reserved metric supplies the reference used
in the complete measured material. The preferred atlas and the corrected
graph both retain the original height and its readout. -/
theorem original_metric_canonical_measured_starts
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              CanonicalGroupedMeasuredMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,buffered⟩ :=
    original_metric_preferred_buffered_starts_of_horizontalStart
      (originalMeasuredThreshold_spec large).1 g U hU Nmin
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charted,responding,?_⟩
  exact BufferedGaussianMaterialData.canonical_grouped_material
    (hh:=hh) (atlas:=atlas) large unit smoothRef immRef U Nmin buffered

end CanonicalMeasuredMaterial


section PreferredMeasuredGaussian

open Module GlobalEmbedding.Upgrade SignedPencils SignedPencils.P03 SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- The finite signed Gaussian charts and the full terminal histories use
one fixed winning rotation. Their core sets are the actual cutoff bodies
in the preferred material atlas. -/
def PreferredMeasuredGaussianProgram
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=names)
                  (material:=tensor) tolerance shapeOrder

/-- Price the chart readers on both signs after choosing the winning
rotation only once. The price menu and the shape purchase are obtained
from the same order of the original program. -/
theorem BufferedMeasuredPencilProgram.preferred_gaussian_program
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) {rad : ℝ}
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (program : BufferedMeasuredPencilProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) (material:=tensor) imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=names) (rawSmooth:=rawSmooth) tensor chart charts imm := by
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,pick⟩ := program
  obtain ⟨q,hq,p,hp,_,regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ :=
    pick (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial))
      (Metric.ball 0 1) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rotation,
    unit,reads,pair,stable,signs,complex,?_⟩
  intro order
  obtain ⟨r,κ,cap,hr,hκ,hcap,rawRooms,history⟩ := menus order
  have onto (k : PaidMark n M lowerₚ upperₚ) :
      Surjective (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε k) :=
    ((geom.choose_spec.2.2.1 k).1).1.1
  have priced (sg : ℝ) (hs : sg=1 ∨ sg= -1) :=
    (rawRooms sg hs).with_original_reader_bound href (materialPulseInterval 4).2.1
      spray rawSmooth hsf hds hd solve.2.1 onto
  obtain ⟨plus,hplus,payPlus⟩ := priced 1 (Or.inl rfl)
  obtain ⟨minus,hminus,payMinus⟩ := priced (-1) (Or.inr rfl)
  let total := max plus minus
  have readers (sg : ℝ) (hs : sg=1 ∨ sg= -1) : FiniteGaussianReaderRooms b «D» raw z m
      ρ sf θ d ds ε δ C code g orderₚ radius₁ B imm q p sg order r κ cap total := by
    rcases hs with rfl | rfl
    · exact payPlus _ (le_max_left _ _)
    · exact payMinus _ (le_max_right _ _)
  have compact (i : «ι») := originalCutoffBody_compact atlas chart i (cut i)
  obtain ⟨geometry,positive,both⟩ :=
    finite_signed_chart_geometry tensor chart (originalCutoffBody atlas chart) inChart compact readers
  exact ⟨r,κ,cap,total,geometry,hr,hκ,hcap,hplus.trans_le (le_max_left _ _),positive,both,history⟩


/-- The named cutoffs, actual integer and grouped frames whose selected
Gaussian pulse buys both signed chart menus and every H7 tolerance. -/
def FundedPreferredGaussianFiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            HistoryCoordinates.solvedWindow «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            HistoryCoordinates.GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            PreferredMeasuredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) (names:=names) tensor chart charts imm

/-- Keep the selected raw field and the integer table while passing the
same solved pulse, geometry, smooth flag switch and true scalar supports
to the preferred Gaussian program. -/
theorem FundedGroupedPencilFiber.preferred_gaussian_fiber
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedGroupedPencilFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names) (material:=tensor)
      imm r Nmin f₀ hf₀ t old bank w region) :
    FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=names)
      tensor chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,(@firsts),prices,?_⟩
  exact BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=«D») (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies)
    (atlas:=atlas) (names:=names) tensor chart charts href imm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solve geom program

/-- The actual row inventory, registered material tensor and preferred charts
are fixed before asking for a terminal tolerance. -/
def OriginalPreferredGaussianMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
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
        FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
          (registeredMaterialTensor n) chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

/-- Put the code in the open unit ball of its own register. For every
positive target error the original integer can still be elected in any
prescribed neighborhood of the original coordinates. -/
theorem CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : CanonicalGroupedMeasuredMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas) :
    OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by

  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,pick⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  let region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ) := Metric.ball 0 1
  have positiveVolume : 0 < volume region :=
    measure_ball_pos volume (0 : Fin ((«D».beforePulse+1)*colors n) → ℝ) zero_lt_one
  exact FundedGroupedPencilFiber.preferred_gaussian_fiber (hh:=hh) (seed:=seed)
    (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n)
    chart charts href imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w region (pick region positiveVolume)

/-- Apply the charted signed Gaussian menus and their terminal histories to
the original reserved metric on the preferred reference atlas. -/
theorem original_metric_preferred_gaussian_histories
    (large : originalMeasuredThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec large).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalPreferredGaussianMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_canonical_measured_starts large g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact CanonicalGroupedMeasuredMaterial.preferred_gaussian_histories (hh:=hh) (atlas:=atlas)
    smoothRef immRef U Nmin (fun i : indices => (i:M)) charts measured

end PreferredMeasuredGaussian

section CriticalReadingMatrices

open Module SignedPencils.P04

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
  refine ⟨?_,?_,?_,?_,rank,(real_matrix_complexification_rank _).trans rank,?_⟩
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

local notation "matrixNames" => inventoryMeasuredRowNames «D»
local notation:max "criticalMark" x:arg angle:arg pulse:arg => ((x,angle,pulse x) : PaidMark n M lowerₚ upperₚ)
local notation:max "criticalColumns" pulse:arg => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ
  radius₁ B spray (purchasedRawDecode (n:=n) q) (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))

/-- The explicit matrix of the full original held and Fourier packet in the
registered coordinates of this observation. -/
def OriginalCriticalPacketRows
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) : Prop :=
    let mark := criticalMark x angle pulse
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
    let full := completePacketOperator matrixNames frame G R
    let F := originalReadingMatrix co full
    let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
      frame (registeredMaterialTensor n) chart
    OriginalCompleteMatrixRows co matrixNames frame G R ∧
    F.rank=criticalDim n-n ∧ finrank ℝ F.mulVecLin.ker=n ∧
      (∀ Q : Old x,∀ i,F.mulVec (co Q) i=
        physical (originalChartTensorEquiv (registeredMaterialTensor n) chart Q) i) ∧
      ∃ lift : (Fin (criticalDim n-n)→ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ v,F.mulVec (co (lift v))=v) ∧ ∀ v,‖lift v‖≤price*‖v‖

/-- At any pulse field evaluate the chosen complete nominal row in the
registered coordinates of the original stress. Its matrix has the
critical codimension, an n-dimensional kernel, and the same action as
the purchased chart on every original stress. -/
theorem ElectedPulseGeometry.complete_registered_rows
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) :
    OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart := by
  let mark := criticalMark x angle pulse
  let co := originalStressCoordinates b chart
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  let R := originalFourierResidual «D» raw z sf ds x (fun i => (criticalColumns pulse i x).toLinearMap) angle
  let full := completePacketOperator matrixNames frame G R
  let F := originalReadingMatrix co full
  let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
    frame (registeredMaterialTensor n) chart

  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have same : R.domRestrict G.ker=
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (purchasedRawDecode (n:=n) q) mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      radius₁ B spray (purchasedRawDecode (n:=n) q) pulse x angle
  have hR : Surjective (R.domRestrict G.ker) := by
    rw [same]
    exact (rot.2.1 mark).2
  have rows := originalCompleteMatrixRows co matrixNames frame G R held.1 hR
  have total := rows.nullity
  change finrank ℝ F.mulVecLin.ker+((2*n-1)-n)=finrank ℝ G.ker at total
  rw [held.2.1] at total
  have chartRead : physical=chartNamedShape (registeredMaterialTensor n) chart full :=
    groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle matrixNames frame (registeredMaterialTensor n) chart
  refine ⟨rows,rows.rowRank,by omega,?_,?_⟩
  · intro Q i
    rw [chartRead]
    exact (congrFun (originalReadingMatrix_apply co full Q) i).trans
      (chartNamedShape_apply (registeredMaterialTensor n) chart full Q i).symm
  · obtain ⟨lift,price,positive,sectionEq,bound⟩ :=
      completePacketOperator_rightInverse matrixNames frame G R held.1 hR
    exact ⟨lift,price,positive,fun v => (originalReadingMatrix_apply co full (lift v)).trans (sectionEq v),bound⟩


/-- The actual Gaussian selection and finite signed rooms on the fixed
critical register. Matrix statements and all tolerances are properties
of this single selected rotation and spray. -/
def RegisteredPreferredGaussianProgram
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
              (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
              (src : x∈(extChartAt IM c).source),
              OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
                (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B') (q:=p) (spray:=live)
                pulse x angle frame src) ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g (registeredMaterialTensor n) chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=inventoryMeasuredRowNames «D»)
                  (material:=registeredMaterialTensor n) tolerance shapeOrder

theorem PreferredMeasuredGaussianProgram.registered_menus
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (source : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm) :
    RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩ := source
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,?_,menus⟩
  intro pulse x angle frame center hc
  exact ElectedPulseGeometry.complete_registered_rows (spray:=spray) imm rad geom rot
    pulse x angle frame hc



/-- The raw affine material, original integer and coupling carry both
registered matrices together with every price of their selected pulse. -/
def FundedRegisteredCriticalFiber
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            HistoryCoordinates.solvedWindow «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            HistoryCoordinates.GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            (∀ (mark : PaidMark n M lowerₚ upperₚ) (c : M) (src : mark.1∈(extChartAt IM c).source),
              OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
                (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) mark src) ∧
            RegisteredPreferredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) chart charts imm

theorem FundedPreferredGaussianFiber.registered_candidate
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
      (registeredMaterialTensor n) chart charts imm r Nmin f₀ hf₀ t old bank w region) :
    FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
      chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,(@firsts),prices,?_,?_⟩
  · intro mark c src
    exact ElectedPulseGeometry.registered_gamma_rows (rawSmooth:=smoothRaw) r geom mark src
  · exact PreferredMeasuredGaussianProgram.registered_menus
      (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas)
      chart charts imm r geom program

/-- The original preferred atlas with its canonical material coordinates,
held matrix and full critical matrix at the winning Gaussian rotation. -/
def OriginalRegisteredCriticalMaterial
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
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
        FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
          chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

theorem OriginalPreferredGaussianMaterial.registered_critical_material
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas chart charts) :
    OriginalRegisteredCriticalMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,chosen⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact FundedPreferredGaussianFiber.registered_candidate (hh:=hh) (seed:=seed)
    (atlas:=atlas) chart charts imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w (Metric.ball 0 1) chosen

/-- Choose the absolute dimension first, the prescribed metric and original
horizontal start next, and the raw material, coupling and rotation once. -/
theorem original_metric_registered_critical_starts
    (large : originalCriticalMeasurementThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec (originalCriticalMeasurementThreshold_spec large).1).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalRegisteredCriticalMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_preferred_gaussian_histories (originalCriticalMeasurementThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact OriginalPreferredGaussianMaterial.registered_critical_material (hh:=hh) (atlas:=atlas)
    immRef U Nmin (fun i : indices => (i:M)) charts measured

end CriticalReadingMatrices


section RegisteredMetricUnits

open Module SignedPencils.P04

section MetricCoordinates

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {N h : ℕ}

private theorem registered_stress_sum (co : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    ∑ j, v j • co.symm (Pi.single j 1)=co.symm v := by
  apply co.injective
  simp only [map_sum,map_smul,co.apply_symm_apply]
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

/-- The Gram matrix is evaluated in the very same registered unit
columns that supply the rows of the contraction. -/
def registeredFormMatrix (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))

theorem registeredFormMatrix_pair (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ)
    (v w : Fin N→ℝ) :
    dotProduct v ((registeredFormMatrix co F).mulVec w)=F (co.symm v) (co.symm w) := by
  have row (i : Fin N) :
      (registeredFormMatrix co F).mulVec w i=F (co.symm (Pi.single i 1)) (co.symm w) := by
    have sum := congrArg (F (co.symm (Pi.single i 1))) (registered_stress_sum co w)
    simp only [map_sum,map_smul,smul_eq_mul] at sum
    change (∑ j,F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))*w j)=_
    rw [←sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have sum := congrArg (fun u : U => F u (co.symm w)) (registered_stress_sum co v)
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at sum
  change (∑ i,v i*(registeredFormMatrix co F).mulVec w i)=_
  simpa only [row] using sum

theorem registeredFormMatrix_original (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (u v : U) :
    dotProduct (co u) ((registeredFormMatrix co F).mulVec (co v))=F u v := by
  simpa only [co.symm_apply_apply] using registeredFormMatrix_pair co F (co u) (co v)

def registeredCoordinateChange (first second : U≃ₗ[ℝ](Fin N→ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toMatrix' (first.symm.trans second).toLinearMap

theorem registeredCoordinateChange_apply (first second : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    (registeredCoordinateChange first second).mulVec v=second (first.symm v) :=
  LinearMap.toMatrix'_mulVec _ v

/-- Row values commute with the material coordinate change, column by
column. No change of output labels is made. -/
theorem originalReadingMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) :
    originalReadingMatrix second read*registeredCoordinateChange first second=originalReadingMatrix first read := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,registeredCoordinateChange_apply,originalReadingMatrix_apply]
  exact (LinearMap.toMatrix'_mulVec (read.comp first.symm.toLinearMap) (Pi.single j 1)).symm

/-- The two matrix presentations of the metric are congruent, with
the same change matrix that preserves all contraction rows. -/
theorem registeredFormMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    let T := registeredCoordinateChange first second
    T.transpose*(registeredFormMatrix second F)*T=registeredFormMatrix first F := by
  intro T
  have pair (v w : Fin N→ℝ) :
      dotProduct v ((T.transpose*(registeredFormMatrix second F)*T).mulVec w)=
        dotProduct v ((registeredFormMatrix first F).mulVec w) := by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    rw [registeredCoordinateChange_apply,registeredCoordinateChange_apply,registeredFormMatrix_original,
      registeredFormMatrix_pair]
  apply Matrix.ext
  intro i j
  simpa only [single_one_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply] using
    pair (Pi.single i 1) (Pi.single j 1)

def registeredUnitKernel (A : Matrix (Fin h) (Fin N) ℝ) (Gram : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N→ℝ) := {v | A.mulVec v=0 ∧ dotProduct v (Gram.mulVec v)=1}

theorem registeredUnitKernel_mem (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (v : Fin N→ℝ) :
    v∈registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) ↔
      co.symm v∈read.ker ∧ F (co.symm v) (co.symm v)=1 := by
  change (originalReadingMatrix co read).mulVec v=0 ∧ dotProduct v ((registeredFormMatrix co F).mulVec v)=1 ↔
    read (co.symm v)=0 ∧ F (co.symm v) (co.symm v)=1
  rw [registeredFormMatrix_pair,show (originalReadingMatrix co read).mulVec v=read (co.symm v) from
    LinearMap.toMatrix'_mulVec (read.comp co.symm.toLinearMap) v]

/-- The numerical unit kernel has its actual subspace topology.
Both directions of the identification are the original linear chart maps. -/
def registeredUnitKernelHomeomorph (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    {u : U // u∈read.ker ∧ F u u=1} ≃ₜ
      registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) where
  toFun u := ⟨co u.val,(registeredUnitKernel_mem co read F _).2 (by
    simpa only [co.symm_apply_apply] using u.property)⟩
  invFun v := ⟨co.symm v.val,(registeredUnitKernel_mem co read F _).1 v.property⟩
  left_inv u := Subtype.ext (co.symm_apply_apply u.val)
  right_inv v := Subtype.ext (co.apply_symm_apply v.val)
  continuous_toFun := (co.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (co.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _

end MetricCoordinates

/-- The coefficient of the prescribed tensor metric on registered stress
units. It is defined at the observed material point, in its actual chart. -/
def originalRegisteredMetricGram (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) : Matrix (Fin ((n+1).choose 2)) (Fin ((n+1).choose 2)) ℝ :=
  registeredFormMatrix (originalStressCoordinates b₀ chart) (stressMetricCLM g x)

theorem originalRegisteredMetricGram_pair (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) (Q T : Old x) :
    let co := originalStressCoordinates b₀ chart
    dotProduct (co Q) ((originalRegisteredMetricGram (g:=g) b₀ x chart).mulVec (co T))=
      stressMetricForm g x Q T :=
  registeredFormMatrix_original (originalStressCoordinates b₀ chart) (stressMetricCLM g x) Q T

theorem originalRegisteredMetricGram_positive (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) :
    (originalRegisteredMetricGram (g:=g) b₀ x chart).PosDef := by
  let co := originalStressCoordinates b₀ chart
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    change star (stressMetricForm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1)))=
      stressMetricForm g x (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))
    simpa only [star_trivial] using stressMetricForm_symm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1))
  · intro v hv
    have starv : star v=v := by funext j; rfl
    rw [starv]
    change 0<dotProduct v ((registeredFormMatrix co (stressMetricCLM g x)).mulVec v)
    rw [registeredFormMatrix_pair]
    apply stressMetricForm_pos
    exact fun zero => hv (co.symm.injective (zero.trans co.symm.map_zero.symm))

theorem originalRegisteredMetricGram_chart_change
    (first second : Basis (Fin n) ℝ Model) (x : M) {c d₀ : M}
    (hc : x∈(extChartAt IM c).source) (hd : x∈(extChartAt IM d₀).source) :
    let T := registeredCoordinateChange (originalStressCoordinates first hc) (originalStressCoordinates second hd)
    T.transpose*(originalRegisteredMetricGram (g:=g) second x hd)*T=originalRegisteredMetricGram (g:=g) first x hc :=
  registeredFormMatrix_change _ _ (stressMetricCLM g x)

private theorem registeredUnitKernel_exists (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) {h : ℕ} (read : Old x→ₗ[ℝ](Fin h→ℝ))
    (positive : 0<finrank ℝ read.ker) :
    (registeredUnitKernel (originalReadingMatrix (originalStressCoordinates b₀ chart) read)
      (originalRegisteredMetricGram (g:=g) b₀ x chart)).Nonempty := by
  let co := originalStressCoordinates b₀ chart
  letI : Nontrivial read.ker := Module.nontrivial_of_finrank_pos positive
  obtain ⟨v,nz⟩ := exists_ne (0 : read.ker)
  have nzv : v.val≠0 := fun hv => nz (Subtype.ext hv)
  let energy := stressMetricForm g x v.val v.val
  have good : 0<energy := stressMetricForm_pos g x v.val nzv
  let a := (Real.sqrt energy)⁻¹
  have normEq : a*a*energy=1 := by
    have hs := Real.sq_sqrt good.le
    dsimp only [a]
    field_simp [ne_of_gt (Real.sqrt_pos.2 good)] <;> nlinarith [hs]
  let T := a • v.val
  have ker : T∈read.ker := read.ker.smul_mem a v.property
  have unit : stressMetricForm g x T T=1 := by
    change stressMetricCLM g x (a • v.val) (a • v.val)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*energy)=1
    rwa [←mul_assoc]
  exact ⟨co T,(registeredUnitKernel_mem co read (stressMetricCLM g x) _).2 (by
    simpa only [co.symm_apply_apply] using And.intro ker unit)⟩

/-- The entire unit common kernel at the selected pulse is exactly the
Gram ellipsoid in the null space of its measured matrix. This also
produces a unit stress at each given material point. -/
theorem OriginalCriticalPacketRows.unit_kernel
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source)
    (rows : OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart) :
    let k : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let cols := electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
      (purchasedRawDecode (n:=n) q) (fun y => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse y))
    let R := originalFourierResidual «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    let full := completePacketOperator (inventoryMeasuredRowNames «D») frame G R
    let A := originalReadingMatrix co full
    let gram := originalRegisteredMetricGram (g:=g) b x chart
    gram.PosDef ∧ (registeredUnitKernel A gram).Nonempty ∧
      (∀ v,v∈registeredUnitKernel A gram ↔
        (co.symm v∈G.ker ∧ co.symm v∈R.ker) ∧ stressMetricForm g x (co.symm v) (co.symm v)=1) ∧
      ∃ e : {Q : Old x // Q∈full.ker ∧ stressMetricForm g x Q Q=1} ≃ₜ registeredUnitKernel A gram,
        (∀ Q,(e Q).val=co Q.val) ∧ ∀ v,(e.symm v).val=co.symm v.val := by
  intro k co G cols R full A gram
  have dim : finrank ℝ A.mulVecLin.ker=n := rows.2.2.1
  have oldDim := (originalReadingMatrix_kernelEquiv co full).finrank_eq.symm.trans dim
  refine ⟨originalRegisteredMetricGram_positive (g:=g) b x chart,
    registeredUnitKernel_exists (g:=g) b x chart full (by rw [oldDim]; exact pos),?_,?_⟩
  · intro v
    have eq := registeredUnitKernel_mem co full (stressMetricCLM g x) v
    rw [show full.ker=G.ker⊓R.ker from completePacketOperator_ker _ _ _ _] at eq
    exact eq
  · exact ⟨registeredUnitKernelHomeomorph co full (stressMetricCLM g x),fun _ => rfl,fun _ => rfl⟩

/-- Riesz identification on the fixed Euclidean space of registered
stress coordinates used by the finite-dimensional spectral reader. -/
def registeredStressCoordinateMetric (n : ℕ) :
    StressCoordinateModel n≃L[ℝ]StrongDual ℝ (StressCoordinateModel n) :=
  (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv

theorem registeredStressCoordinateMetric_positive (n : ℕ) (v : StressCoordinateModel n) (nz : v≠0) :
    0<registeredStressCoordinateMetric n v v :=
  real_inner_self_pos.mpr nz

/-- Forget the displayed matrices while retaining the finite signed rooms
and the entire terminal purchase of this same rotation. -/
theorem RegisteredPreferredGaussianProgram.to_preferred
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (source : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,_,menus⟩ := source
  exact ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩


section ReachedUnitStress

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {h : ℕ}

/-- Normalize a nonzero vector of the measured kernel in the prescribed material
metric. The column of the measured operator scales by the same real scalar. -/
theorem actual_row_normalize_stress (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source) (rowOp : Fibre→L[ℝ] CriticalEmbedding.E h)
    (v : Fibre) (null : v∈rowOp.ker) (nz : v≠0) :
    let co := originalChartTensorEquiv tensor hx
    let e := stressMetricForm g x (co.symm v) (co.symm v)
    let a := (Real.sqrt e)⁻¹
    0<a ∧ a • v∈rowOp.ker ∧ co.symm (a • v)=a • co.symm v ∧
      stressMetricForm g x (co.symm (a • v)) (co.symm (a • v))=1 := by
  intro co e a
  have old_ne : co.symm v≠0 :=
    fun zero => nz (co.symm.injective (zero.trans co.symm.map_zero.symm))
  have energy_pos : 0<e := stressMetricForm_pos g x (co.symm v) old_ne
  have root_pos : 0<Real.sqrt e := Real.sqrt_pos.2 energy_pos
  have scaled : a*a*e=1 := by
    have root_sq : (Real.sqrt e)^2=e := Real.sq_sqrt energy_pos.le
    dsimp only [a]
    field_simp [root_pos.ne'] <;> nlinarith [root_sq]
  refine ⟨inv_pos.mpr root_pos,rowOp.ker.smul_mem a null,co.symm.map_smul a v,?_⟩
  rw [co.symm.map_smul]
  change stressMetricCLM g x (a • co.symm v) (a • co.symm v)=1
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change a*(a*e)=1
  rwa [←mul_assoc]

/-- At the specified material point the measured surjection has kernel dimension
`n`. A vector of that very kernel is unit after transport back to the prescribed
stress metric, in the given chart of the measured operator. -/
theorem actual_full_row_unit_stress (b₀ : Basis (Fin n) ℝ Model) (data : NativeInventory IM M n pos)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (labels : Fin h ≃ Fin data.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (rowOp : Fibre→L[ℝ] CriticalEmbedding.E h) (onto : Surjective rowOp) :
    finrank ℝ rowOp.ker=n ∧ ∃ v∈rowOp.ker,
      stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
        ((originalChartTensorEquiv tensor hx).symm v)=1 := by
  have dimension := nominalNativeOutputDimension b₀ data tensor x labels
  have tangent : finrank ℝ Model=n := by simpa using b₀.equivFun.finrank_eq
  rw [tangent] at dimension
  have total := rowOp.toLinearMap.finrank_range_add_finrank_ker
  have full : LinearMap.range rowOp.toLinearMap=⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top,dimension] at total
  have nullity : finrank ℝ rowOp.ker=n := Nat.add_left_cancel total
  refine ⟨nullity,?_⟩
  letI : Nontrivial rowOp.ker := Module.nontrivial_of_finrank_pos (by rw [nullity]; exact pos)
  obtain ⟨v,ne⟩ := exists_ne (0 : rowOp.ker)
  have nz : v.val≠0 := fun zero => ne (Subtype.ext zero)
  obtain ⟨_,null,_,unit⟩ := actual_row_normalize_stress tensor g x hx rowOp v.val v.property nz
  exact ⟨_,null,unit⟩

end ReachedUnitStress


section MaterialStressBounds

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

theorem chart_stress_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (c : M) (K : Set M) (compact : IsCompact K)
    (inside : K⊆(extChartAt IM c).source) :
    ∃ lo>0,∃ hi>0,∀ x,∀ hx : x∈K,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inside hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  let chart := extChartAt IM c
  let ball := Metric.sphere (0:Fibre) 1
  let U : Set (Model×Fibre) := (chart '' K) ×ˢ ball
  let energy := nominalChartEnergy b₀ c tensor g
  have compactU : IsCompact U :=
    (compact.image_of_continuousOn ((continuousOn_extChartAt (I:=IM) c).mono inside)).prod (isCompact_sphere _ _)
  have cont : ContinuousOn energy U :=
    (nominalChartEnergy_continuousOn b₀ c tensor g).mono (by
      rintro ⟨y,v⟩ ⟨⟨x,hx,rfl⟩,_⟩
      exact ⟨chart.map_source (inside hx),mem_univ _⟩)
  have positive (w : Model×Fibre) (hw : w∈U) : 0<energy w := by
    rcases w with ⟨y,v⟩
    rcases hw with ⟨⟨x,hx,rfl⟩,hv⟩
    have nv : v≠0 := by
      intro zero
      have one := mem_sphere_zero_iff_norm.mp hv
      exact zero_ne_one (by simpa only [zero,norm_zero] using one)
    rw [show energy (chart x,v)=_ from nominalChartEnergy_original b₀ c tensor g x (inside hx) v]
    apply stressMetricForm_pos
    exact fun h => nv ((originalChartTensorEquiv tensor (inside hx)).symm.injective
      (h.trans (map_zero _).symm))
  have extrema : ∃ lo>0,∃ hi>0,∀ w∈U,lo≤energy w ∧ energy w≤hi := by
    by_cases ne : U.Nonempty
    · obtain ⟨p,hp,low⟩ := compactU.exists_isMinOn ne cont
      obtain ⟨q,hq,high⟩ := compactU.exists_isMaxOn ne cont
      exact ⟨_,positive p hp,_,positive q hq,fun _ h => ⟨low h,high h⟩⟩
    · exact ⟨1,zero_lt_one,1,zero_lt_one,fun w hw => False.elim (ne ⟨w,hw⟩)⟩
  obtain ⟨lo,hlo,hi,hhi,extreme⟩ := extrema
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro x hx v Q
  let co := originalChartTensorEquiv tensor (inside hx)
  let F (v : Fibre) := stressMetricForm g x (co.symm v) (co.symm v)
  change lo*‖v‖^2≤F v ∧ F v≤hi*‖v‖^2
  by_cases zero : v=0
  · subst v
    have F0 : F 0=0 := by
      change stressMetricCLM g x (co.symm 0) (co.symm 0)=0
      simp
    simp [F0]
  let u : Fibre := ‖v‖⁻¹ • v
  have normu : ‖u‖=1 := norm_smul_inv_norm zero
  have inU : (chart x,u)∈U := ⟨⟨x,hx,rfl⟩,mem_sphere_zero_iff_norm.mpr normu⟩
  have bounds := extreme _ inU
  have atx : energy (chart x,u)=F u := nominalChartEnergy_original b₀ c tensor g x (inside hx) u
  rw [atx] at bounds
  have back : ‖v‖ • u=v := by simp [u,smul_smul,norm_ne_zero_iff.mpr zero]
  have hom (a : ℝ) : F (a • u)=a^2*F u := by
    change stressMetricCLM g x (co.symm (a • u)) (co.symm (a • u))=a^2*F u
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*F u)=a^2*F u
    ring
  have mult : F v=F u*‖v‖^2 := by
    calc
      F v=F (‖v‖ • u) := congrArg F back.symm
      _=‖v‖^2*F u := hom _
      _=F u*‖v‖^2 := mul_comm _ _
  rw [mult]
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 (sq_nonneg _),mul_le_mul_of_nonneg_right bounds.2 (sq_nonneg _)⟩

/-- One pair of constants compares the prescribed material stress metric with the
fixed fibre norm on every purchased chart core. The constants are independent of
the terminal widths, the reached operator and the choice of vector. -/
theorem original_cutoff_stress_metric_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ lo>0,∃ hi>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  intro cut inChart
  have each (i : «ι») := chart_stress_bounds (g:=g) b₀ tensor (chart i)
    (originalCutoffBody atlas chart i) (originalCutoffBody_compact atlas chart i (cut i)) (inChart i)
  choose lower lowerPos upper upperPos holds using each
  obtain ⟨lo,hlo,pays⟩ := positive_floor_on_finset lower lowerPos Finset.univ
  let hi := 1+∑ i,upper i
  have sumNN : 0≤∑ i,upper i := Finset.sum_nonneg (fun i _ => (upperPos i).le)
  have hhi : 0<hi := add_pos_of_pos_of_nonneg zero_lt_one sumNN
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro i x hx v Q
  have db := holds i x hx v
  have hiBound : upper i≤hi := by
    have term := Finset.single_le_sum (f:=upper) (fun j (_ : j∈(Finset.univ : Finset «ι»)) => (upperPos j).le)
      (Finset.mem_univ i)
    exact term.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(mul_le_mul_of_nonneg_right (pays i (Finset.mem_univ i)) (sq_nonneg _)).trans db.1,
    db.2.trans (mul_le_mul_of_nonneg_right hiBound (sq_nonneg _))⟩


/-- All actual prescribed-unit vectors above the finite chart cores lie in one
compact subset of the fixed fibre separated from zero. In particular no choice
of a later kernel or a null-vector selector enters this subset. -/
theorem original_cutoff_unit_stress_compact (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ K : Set Fibre,IsCompact K ∧ ∃ gap>0,(∀ v∈K,gap≤‖v‖) ∧
      ∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
        let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
        stressMetricForm g x Q Q=1 → v∈K := by
  intro cut inChart
  obtain ⟨lo,loPos,hi,hiPos,bounds⟩ := original_cutoff_stress_metric_bounds
    (atlas:=atlas) (g:=g) b₀ tensor chart charts
  let lower : ℝ := 1/max 1 hi
  let upper : ℝ := max 1 (1/lo)
  let K : Set Fibre := Metric.closedBall 0 upper ∩ {v | lower≤‖v‖}
  have capPos : (0:ℝ)<max 1 hi := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
    lower,div_pos zero_lt_one capPos,fun _ h => h.2,?_⟩
  intro i x hx v Q unit
  have db := bounds i x hx v
  change lo*‖v‖^2≤stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q≤hi*‖v‖^2 at db
  rw [unit] at db
  have vn := norm_nonneg v
  have up : ‖v‖≤upper := by
    by_cases h : ‖v‖≤1
    · exact h.trans (le_max_left _ _)
    · have square : ‖v‖≤‖v‖^2 := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      have scaled : ‖v‖*lo≤1 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left square loPos.le).trans db.1
      exact ((le_div_iff₀ loPos).2 scaled).trans (le_max_right _ _)
  have down : lower≤‖v‖ := by
    apply (div_le_iff₀ capPos).2
    by_cases h : 1≤‖v‖
    · calc
        (1:ℝ)≤‖v‖*1 := by simpa only [mul_one] using h
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_left _ _) vn
    · have square : ‖v‖^2≤‖v‖ := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      calc
        (1:ℝ)≤hi*‖v‖^2 := db.2
        _≤hi*‖v‖ := mul_le_mul_of_nonneg_left square hiPos.le
        _=‖v‖*hi := mul_comm _ _
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_right _ _) vn
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using up,down⟩

end MaterialStressBounds


section LocalActualKernel

variable {Fibre W X : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "MaterialTotal" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "MaterialTotalModel" => (IM).prod 𝓘(ℝ,SymmetricSquare Model)

/-- The total-space lift of material chart coordinates, using the original
bundle trivialization and the chosen material tensor coordinates. -/
def localMaterialStress (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (p : Model×Fibre) : MaterialTotal :=
  (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph.symm
    ((extChartAt IM c).symm p.1,
      (NativeStress.coordinateEquiv b₀).symm ((chartMaterialStressFrame tensor b₀ c).symm p.2))

theorem localMaterialStress_at (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (x : M) (hx : x∈(extChartAt IM c).source) (v : Fibre) :
    localMaterialStress b₀ c tensor (extChartAt IM c x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv tensor hx).symm v) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun y : M => Old y) c
  let A := NativeStress.coordinateEquiv b₀
  let B₀ := chartMaterialStressFrame tensor b₀ c
  let Q := (originalChartTensorEquiv tensor hx).symm v
  let q₀ : MaterialTotal := TotalSpace.mk' (SymmetricSquare Model) x Q
  have source : q₀∈tr.source := tr.mem_source.mpr (by
    change x∈(chartAt Model c).source
    simpa only [extChartAt_source] using hx)
  have second : (tr q₀).2=A.symm (B₀.symm v) := by
    apply A.injective
    apply B₀.injective
    change nominalStressCoordinate b₀ c tensor q₀=B₀ (A (A.symm (B₀.symm v)))
    rw [A.apply_symm_apply,B₀.apply_symm_apply]
    exact (nominalStressCoordinate_at b₀ c tensor hx Q).trans ((originalChartTensorEquiv tensor hx).apply_symm_apply v)
  have inTr : (x,A.symm (B₀.symm v))=tr q₀ := Prod.ext (tr.coe_fst source).symm second.symm
  change tr.toOpenPartialHomeomorph.symm ((extChartAt IM c).symm ((extChartAt IM c) x),A.symm (B₀.symm v))=q₀
  rw [(extChartAt IM c).left_inv hx,inTr]
  exact tr.left_inv source

theorem localMaterialStress_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContMDiffOn 𝓘(ℝ,Model×Fibre) MaterialTotalModel ∞ (localMaterialStress b₀ c tensor)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let L := (NativeStress.coordinateEquiv b₀).symm.toContinuousLinearMap.comp
    (chartMaterialStressFrame tensor b₀ c).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have snd : ContDiff ℝ ∞ (fun p : Model×Fibre => L p.2) := L.contDiff.comp contDiff_snd
  have fst : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (extChartAt IM c).symm p.1) Ω :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
  have inTr (p : Model×Fibre) (hp : p∈Ω) : ((extChartAt IM c).symm p.1,L p.2)∈tr.target := by
    apply tr.mem_target.mpr
    change (extChartAt IM c).symm p.1∈(chartAt Model c).source
    simpa only [extChartAt_source] using (extChartAt IM c).map_target hp.1
  exact tr.contMDiffOn_symm.comp (fst.prodMk snd.contMDiff.contMDiffOn) inTr

private theorem localMaterialEnergy_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContDiffOn ℝ ∞ (nominalChartEnergy b₀ c tensor g)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let carrier := localMaterialStress b₀ c tensor
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have lift := localMaterialStress_smooth b₀ c tensor
  have foot : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (carrier p).proj) Ω :=
    fun p hp => (Bundle.contMDiffWithinAt_totalSpace.mp (lift p hp)).1
  have metric := (contMDiff_stressMetricCLM g).comp_contMDiffOn foot
  have value : ContMDiffOn 𝓘(ℝ,Model×Fibre) ((IM).prod 𝓘(ℝ,ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ (E:=fun _ : M => ℝ) (carrier p).proj
        (stressMetricCLM g (carrier p).proj (carrier p).snd (carrier p).snd)) Ω :=
    metric.clm_bundle_apply₂ lift lift
  intro p hp
  exact ((Bundle.contMDiffWithinAt_totalSpace.mp (value p hp)).2).contDiffWithinAt

private theorem reached_onto_near (row : X→Fibre→L[ℝ]W) (U : Set X) (op : IsOpen U)
    (cont : ContinuousOn row U) (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ O⊆U ∧ ∀ z∈O,Surjective (row z) := by
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨j,right⟩ := (row z₀).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let T := j.toContinuousLinearMap
  let A (z : X) := (row z).comp T
  have cA : ContinuousOn A U := cont.clm_comp continuousOn_const
  have base : A z₀=1 := by
    ext y
    exact LinearMap.congr_fun right y
  let O := U ∩ A ⁻¹' {f : W→L[ℝ]W | IsUnit f}
  have opened : IsOpen O := cA.isOpen_inter_preimage op Units.isOpen
  refine ⟨O,opened,⟨hz,by change IsUnit (A z₀); rw [base]; exact isUnit_one⟩,fun _ h => h.1,?_⟩
  intro z h
  obtain ⟨u,hu⟩ := (show IsUnit (A z) from h.2)
  have inverse : (row z).comp (T.comp (Ring.inverse (A z)))=ContinuousLinearMap.id ℝ W := by
    change A z*Ring.inverse (A z)=1
    rw [←hu,Ring.inverse_unit,u.mul_inv]
  exact fun y => ⟨(T.comp (Ring.inverse (A z))) y,DFunLike.congr_fun inverse y⟩

/-- Through the prescribed unit vector of the actual row at the center, transport
a kernel stress of the same differentiability class as the row and the material
chart parameter. The last equality identifies the section in the original stress
bundle throughout the chosen neighborhood. -/
theorem actual_row_local_unit_section (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (k : ℕ∞ω) (order : k≤∞)
    (U : Set X) (op : IsOpen U) (point : X→Model) (hp : ContDiffOn ℝ k point U)
    (inside : MapsTo point U (extChartAt IM c).target) (row : X→Fibre→L[ℝ]W) (hr : ContDiffOn ℝ k row U)
    (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) (v₀ : Fibre) (hk : v₀∈(row z₀).ker)
    (unit : let x := (extChartAt IM c).symm (point z₀)
      let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside hz))).symm v₀
      stressMetricForm g x Q Q=1) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ ∃ sub : O⊆U,∃ v : X→Fibre,v z₀=v₀ ∧ ContDiffOn ℝ k v O ∧
      ∃ S : X→MaterialTotal,ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O ∧
        ∀ z,∀ ha : z∈O,
          let x := (extChartAt IM c).symm (point z)
          let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside (sub ha)))).symm (v z)
          v z∈(row z).ker ∧ stressMetricForm g x Q Q=1 ∧ S z=TotalSpace.mk' (SymmetricSquare Model) x Q := by
  let chart := extChartAt IM c
  obtain ⟨Ω,opened,inΩ,subset,ontoNear⟩ := reached_onto_near row U op hr.continuousOn z₀ hz onto
  let p (z : X) := (row z).ker.starProjection v₀
  have sp : ContDiffOn ℝ k p Ω := (contDiffOn_kernel_starProjection row (hr.mono subset) ontoNear).clm_apply contDiffOn_const
  have fixed : p z₀=v₀ := (row z₀).ker.starProjection_mem_subspace_eq_self ⟨v₀,hk⟩
  let energy (z : X) := nominalChartEnergy b₀ c tensor g (point z,p z)
  have value (z : X) (v : Fibre) (h : z∈U) :
      nominalChartEnergy b₀ c tensor g (point z,v)=
        stressMetricForm g (chart.symm (point z))
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v)
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v) := by
    simpa only [chart.right_inv (inside h)] using
      nominalChartEnergy_original b₀ c tensor g (chart.symm (point z)) (chart.map_target (inside h)) v
  have se : ContDiffOn ℝ k energy Ω :=
    ((localMaterialEnergy_smooth (g:=g) b₀ c tensor).of_le order).comp ((hp.mono subset).prodMk sp)
      (fun _ h => ⟨inside (subset h),mem_univ _⟩)
  have eone : energy z₀=1 := by
    change nominalChartEnergy b₀ c tensor g (point z₀,p z₀)=1
    rw [fixed,value z₀ v₀ hz]
    exact unit
  let O := Ω ∩ energy ⁻¹' Ioi (0:ℝ)
  have openO : IsOpen O := se.continuousOn.isOpen_inter_preimage opened isOpen_Ioi
  have Osub : O⊆Ω := fun _ h => h.1
  have sub := Osub.trans subset
  have Pos (z : X) (h : z∈O) : 0<energy z := h.2
  let a (z : X) := (Real.sqrt (energy z))⁻¹
  let v (z : X) := a z • p z
  have sv : ContDiffOn ℝ k v O :=
    (((se.mono Osub).sqrt (fun z h => (Pos z h).ne')).inv (fun z h => (Real.sqrt_pos.2 (Pos z h)).ne')).smul
      (sp.mono Osub)
  let S (z : X) := localMaterialStress b₀ c tensor (point z,v z)
  have pair := (hp.mono sub).prodMk sv
  have lift : ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O :=
    ((localMaterialStress_smooth b₀ c tensor).of_le order).comp pair.contMDiffOn
      (fun _ h => ⟨inside (sub h),mem_univ _⟩)
  refine ⟨O,openO,⟨inΩ,by change 0<energy z₀; rw [eone]; exact zero_lt_one⟩,sub,v,?_,sv,S,lift,?_⟩
  · simp [v,a,eone,fixed]
  intro z haz x Q
  let hx : x∈chart.source := chart.map_target (inside (sub haz))
  let co := originalChartTensorEquiv tensor hx
  have pker : p z∈(row z).ker := (row z).ker.starProjection_apply_mem _
  have eqEnergy : energy z=stressMetricForm g x (co.symm (p z)) (co.symm (p z)) := value z _ (sub haz)
  have normEq : a z*a z*energy z=1 := by
    have hs := Real.sq_sqrt (Pos z haz).le
    dsimp only [a]
    field_simp [(Real.sqrt_pos.2 (Pos z haz)).ne'] <;> nlinarith [hs]
  refine ⟨(row z).ker.smul_mem _ pker,?_,?_⟩
  · change stressMetricCLM g x (co.symm (a z • p z)) (co.symm (a z • p z))=1
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a z*(a z*stressMetricForm g x (co.symm (p z)) (co.symm (p z)))=1
    rwa [←eqEnergy,←mul_assoc]
  · simpa only [S,x,chart,(extChartAt IM c).right_inv (inside (sub haz))] using localMaterialStress_at b₀ c tensor x hx (v z)

end LocalActualKernel



section WeightedMaterialHost

open CriticalEmbedding.Convergence.Smoothing

/-- The product norm keeps the larger of the two actual spatial prices. -/
theorem weighted_jet_pair {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (left : X₀→Y₀) (right : X₀→Z₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothLeft : ContDiffOn ℝ ∞ left Ω)
    (smoothRight : ContDiffOn ℝ ∞ right Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (leftPrice : WeightedJetBound J v B left R)
    (rightPrice : WeightedJetBound J v B right S) :
    WeightedJetBound J v B (fun z => (left z,right z)) (max R S) := by
  refine ⟨leftPrice.1.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  have hl := smoothLeft.contDiffAt (opened.mem_nhds (inside hx))
  have hr := smoothRight.contDiffAt (opened.mem_nhds (inside hx))
  rw [iteratedFDeriv_prodMk hl hr (by simp : (k:ℕ∞ω)≤∞),
    ContinuousMultilinearMap.opNorm_prod]
  rcases le_total ‖iteratedFDeriv ℝ k left x‖ ‖iteratedFDeriv ℝ k right x‖ with h | h
  · rw [max_eq_right h]
    exact (rightPrice.2 k hk x hx).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (leftPrice.2 k hk x hx).trans (le_max_left _ _)

/-- A purchased stem is constant in the material coordinate; its only
nonzero contribution to the full host price is its value. -/
theorem weighted_jet_constant {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (u : Y₀) (B : Set X₀) (v : {s:ℝ // 0<s}) (J : ℕ) :
    WeightedJetBound J v B (fun _ : X₀ => u) ‖u‖ := by
  refine ⟨norm_nonneg _,?_⟩
  intro k _ x _
  by_cases zero : k=0
  · simp only [zero,pow_zero,norm_iteratedFDeriv_zero,one_mul,le_refl]
  · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,mul_zero]
    exact norm_nonneg _

/-- Paying one further row derivative pays the full row derivative
field. The loss of one observation width is explicit. -/
theorem weighted_jet_fderiv {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field : X₀→Y₀) (B : Set X₀) (v : {s:ℝ // 0<s}) (J : ℕ) {R : ℝ}
    (price : WeightedJetBound (J+1) v B field R) :
    WeightedJetBound J v B (fderiv ℝ field) (R/(v:ℝ)) := by
  refine ⟨div_nonneg price.1 v.property.le,?_⟩
  intro k hk x hx
  rw [norm_iteratedFDeriv_fderiv]
  apply (le_div_iff₀ v.property).2
  calc
    ((v:ℝ)^k*‖iteratedFDeriv ℝ (k+1) field x‖)*(v:ℝ) =
        (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) field x‖ := by rw [pow_succ]; ring
    _≤R:=price.2 (k+1) (add_le_add hk le_rfl) x hx


/-- The actual changing reader acts on the actual changing complete
column. The bilinear Leibniz budget keeps both derivative families. -/
theorem weighted_jet_apply {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (reader : X₀→Y₀→L[ℝ]Z₀) (column : X₀→Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothReader : ContDiffOn ℝ ∞ reader Ω)
    (smoothColumn : ContDiffOn ℝ ∞ column Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (readerPrice : WeightedJetBound J v B reader R)
    (columnPrice : WeightedJetBound J v B column S) :
    WeightedJetBound J v B (fun z=>reader z (column z)) (2^J*R*S) := by
  have paidReader : JetBudget J v Ω B reader R :=
    ⟨smoothReader.of_le (by simp),readerPrice.1,readerPrice.2⟩
  have paidColumn : JetBudget J v Ω B column S :=
    ⟨smoothColumn.of_le (by simp),columnPrice.1,columnPrice.2⟩
  have paid := JetBudget.bilinear opened inside
    (ContinuousLinearMap.id ℝ (Y₀→L[ℝ]Z₀)) ContinuousLinearMap.norm_id_le paidReader paidColumn
  exact ⟨paid.2.1,paid.2.2⟩


/-- A finite named family uses the supremum norm. Its common derivative
price does not acquire a factor equal to the number of active labels. -/
theorem weighted_jet_finite_family {X₀ I₀ : Type*} {Y₀ : I₀→Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [∀ i,NormedAddCommGroup (Y₀ i)] [∀ i,NormedSpace ℝ (Y₀ i)]
    (field : (i:I₀)→X₀→Y₀ i) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside:B⊆Ω)
    (v:{s:ℝ // 0<s}) (J:ℕ) (R:ℝ) (hR:0≤R)
    (price:∀ i,WeightedJetBound J v B (field i) R) :
    WeightedJetBound J v B (fun z i=>field i z) R := by
  let family:=fun z i=>field i z
  have regular:ContDiffOn ℝ ∞ family Ω:=contDiffOn_pi.mpr smooth
  refine ⟨hR,?_⟩
  intro k hk x hx
  have reg:=regular.contDiffAt (opened.mem_nhds (inside hx))
  have same:iteratedFDeriv ℝ k family x=
      ContinuousMultilinearMap.pi (fun i=>iteratedFDeriv ℝ k (field i) x):=by
    apply ContinuousMultilinearMap.ext
    intro ξ
    funext i
    let proj:(∀ i,Y₀ i)→L[ℝ]Y₀ i:=ContinuousLinearMap.proj i
    have read:iteratedFDeriv ℝ k (field i) x=
        proj.compContinuousMultilinearMap (iteratedFDeriv ℝ k family x):=
      proj.iteratedFDeriv_comp_left reg (by simp : (k:ℕ∞ω)≤∞)
    exact (congrArg (fun T=>T ξ) read).symm
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k family x‖≤R
  rw [same,ContinuousMultilinearMap.opNorm_pi]
  calc
    _=‖(v:ℝ)^k • (fun i=>iteratedFDeriv ℝ k (field i) x)‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le _)]
    _≤R:=by
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro i
      change ‖(v:ℝ)^k • iteratedFDeriv ℝ k (field i) x‖≤R
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le _)]
      exact (price i).2 k hk x hx

/-- Assemble exactly the tuple consumed by the original finite-template
material solver: complete covector columns, the original reader, mask
and guard. The order of the finite names is retained. -/
def nativeMaterialRaw {X₀ S₀ I₀ : Type*}
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (z:X₀) (a:I₀) :=
  (columns a z,(reader a z,(mask a z,guard a z)))

theorem nativeMaterialRaw_smooth {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (Ω:Set X₀)
    (columnsSmooth:∀ a j,ContDiffOn ℝ ∞ (fun z=>columns a z j) Ω)
    (readerSmooth:∀ a,ContDiffOn ℝ ∞ (reader a) Ω)
    (maskSmooth:∀ a,ContDiffOn ℝ ∞ (mask a) Ω)
    (guardSmooth:∀ a,ContDiffOn ℝ ∞ (guard a) Ω) :
    ContDiffOn ℝ ∞ (nativeMaterialRaw count dim columns reader mask guard) Ω := by
  apply contDiffOn_pi.mpr
  intro a
  exact (contDiffOn_pi.mpr (columnsSmooth a)).prodMk
    ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))

theorem nativeMaterialRaw_weighted_jets {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω) (inside:B⊆Ω)
    (columnsSmooth:∀ a j,ContDiffOn ℝ ∞ (fun z=>columns a z j) Ω)
    (readerSmooth:∀ a,ContDiffOn ℝ ∞ (reader a) Ω)
    (maskSmooth:∀ a,ContDiffOn ℝ ∞ (mask a) Ω)
    (guardSmooth:∀ a,ContDiffOn ℝ ∞ (guard a) Ω)
    (v:{s:ℝ // 0<s}) (J:ℕ) (C R A₀ B₀:ℝ)
    (hC:0≤C) (hR:0≤R) (hA:0≤A₀) (hB:0≤B₀)
    (columnPrice:∀ a j,WeightedJetBound J v B (fun z=>columns a z j) C)
    (readerPrice:∀ a,WeightedJetBound J v B (reader a) R)
    (maskPrice:∀ a,WeightedJetBound J v B (mask a) A₀)
    (guardPrice:∀ a,WeightedJetBound J v B (guard a) B₀) :
    WeightedJetBound J v B (nativeMaterialRaw count dim columns reader mask guard)
      (max C (max R (max A₀ B₀))) := by
  let fee:=max C (max R (max A₀ B₀))
  have feeNonneg:0≤fee:=hC.trans (le_max_left _ _)
  apply weighted_jet_finite_family
    (fun a z=>(columns a z,(reader a z,(mask a z,guard a z)))) opened
  · intro a
    exact (contDiffOn_pi.mpr (columnsSmooth a)).prodMk
      ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))
  · exact inside
  · exact feeNonneg
  · intro a
    have masks:=weighted_jet_pair (mask a) (guard a) opened
      (maskSmooth a) (guardSmooth a) inside v J (maskPrice a) (guardPrice a)
    have right:=weighted_jet_pair (reader a) (fun z=>(mask a z,guard a z)) opened
      (readerSmooth a) ((maskSmooth a).prodMk (guardSmooth a)) inside v J (readerPrice a) masks
    have cols:=weighted_jet_finite_family (fun j z=>columns a z j) opened
      (columnsSmooth a) inside v J C hC (columnPrice a)
    exact weighted_jet_pair (columns a) (fun z=>(reader a z,(mask a z,guard a z))) opened
      (contDiffOn_pi.mpr (columnsSmooth a))
      ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))
      inside v J cols right

#print axioms weighted_jet_finite_family
#print axioms nativeMaterialRaw_weighted_jets


/-- Zeroth-order control of the same raw tuple is separate from its
higher spatial price, so the early primitive constant need not depend
on the subsequently requested derivative order. -/
theorem nativeMaterialRaw_norm {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (B:Set X₀) (C R A₀ B₀:ℝ) (hC:0≤C)
    (columnPrice:∀ z∈B,∀ a j,‖columns a z j‖≤C)
    (readerPrice:∀ z∈B,∀ a,‖reader a z‖≤R)
    (maskPrice:∀ z∈B,∀ a,‖mask a z‖≤A₀)
    (guardPrice:∀ z∈B,∀ a,‖guard a z‖≤B₀) :
    ∀ z∈B,‖nativeMaterialRaw count dim columns reader mask guard z‖≤
      max C (max R (max A₀ B₀)) := by
  let fee:=max C (max R (max A₀ B₀))
  have feeNonneg:0≤fee:=hC.trans (le_max_left _ _)
  intro z hz
  apply (pi_norm_le_iff_of_nonneg feeNonneg).mpr
  intro a
  change ‖(columns a z,(reader a z,(mask a z,guard a z)))‖≤fee
  simp only [Prod.norm_def]
  apply max_le
  · exact ((pi_norm_le_iff_of_nonneg hC).mpr (columnPrice z hz a)).trans (le_max_left _ _)
  · apply max_le
    · exact (readerPrice z hz a).trans ((le_max_left R _).trans (le_max_right C _))
    · apply max_le
      · exact (maskPrice z hz a).trans
          ((le_max_left A₀ B₀).trans ((le_max_right R _).trans (le_max_right C _)))
      · exact (guardPrice z hz a).trans
          ((le_max_right A₀ B₀).trans ((le_max_right R _).trans (le_max_right C _)))

#print axioms nativeMaterialRaw_norm

end WeightedMaterialHost

section SignedPhysicalMeans

open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : (CriticalEmbedding.E n)} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

/-- Orthogonal projection preserves the value of the original covector
on each member of the actual row kernel, for the metric carried by the chart. -/
theorem projected_mean_kernel_read (H : StrongDual ℝ Fibre) (v : (N.row y).ker) :
    N.metric y (N.projectMean y hy H : Fibre) v = H v := by
  have zero := metricKernelProjection_orthogonal (N.metric y) (N.row y) ((N.metric y).symm H)
    (v : Fibre) v.property
  rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at zero
  exact (sub_eq_zero.mp zero).symm

include hy in
/-- Realize a numerical covector on the kernel using the right input of
the chart metric. Positive definiteness on the diagonal gives injectivity
also for this input; the finite kernel and its dual have equal dimension. -/
theorem physical_right_kernel_read {dim : ℕ} (coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (u : CriticalEmbedding.E dim) (nonzero : u ≠ 0) :
    ∃ v : (N.row y).ker, v ≠ 0 ∧ ∀ w : (N.row y).ker,
      N.metric y (w : Fibre) v = inner ℝ (coordinates w) u := by
  let K := (N.row y).ker
  let A : K →L[ℝ] StrongDual ℝ K :=
    ((N.metric y).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  have inj : Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    by_contra hn
    have nv : (v : Fibre) ≠ 0 := fun eq => hn (Subtype.ext eq)
    have val : N.metric y (v : Fibre) v = 0 :=
      congrArg (fun l : StrongDual ℝ K => l v) zero
    exact (N.positive y hy v nv).ne' val
  have dimEq : Module.finrank ℝ K = Module.finrank ℝ (StrongDual ℝ K) :=
    (InnerProductSpace.toDual ℝ K).toLinearEquiv.finrank_eq
  have onto : Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimEq).mp inj
  let l : StrongDual ℝ K := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E dim) u).comp
    coordinates.toContinuousLinearMap
  obtain ⟨v,hv⟩ := onto l
  have read (w : K) : N.metric y (w : Fibre) v = inner ℝ (coordinates w) u :=
    (congrArg (fun s : StrongDual ℝ K => s w) hv).trans (real_inner_comm (coordinates w) u)
  refine ⟨v,?_,read⟩
  intro zero
  have eq := read (coordinates.symm u)
  rw [coordinates.apply_symm_apply,zero] at eq
  have van : inner ℝ u u = 0 := by simpa using eq.symm
  exact nonzero ((inner_self_eq_zero (𝕜:=ℝ)).mp van)

/-- Positive true mean-column readings on every prescribed-unit member
of the reached kernel give the signed condition in the material menu's
own coordinates. Neither those coordinates nor the auxiliary inner
product must be orthonormal for the prescribed metric. -/
theorem physical_menu_signed_of_unit_stresses
    (P : PhysicalMeanMenu N y hy Ω) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x ∈ (extChartAt IM c).source)
    (positive : ∀ v : Fibre, v ∈ (N.row y).ker →
      let Q := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q = 1 → ∃ j, 0 < P.column j v) : P.Signed := by
  intro u nonzero
  obtain ⟨v,nv,read⟩ := physical_right_kernel_read (hy:=hy) P.coordinates u nonzero
  obtain ⟨a,ker,_,unit⟩ := actual_row_normalize_stress tensor g x hx (N.row y) v v.property
    (fun eq => nv (Subtype.ext eq))
  obtain ⟨j,hj⟩ := positive _ ker unit
  have pos : 0 < P.column j v := by
    rw [map_smul,smul_eq_mul] at hj
    by_contra h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos a.le (le_of_not_gt h))) hj
  refine ⟨j,?_⟩
  change 0 < inner ℝ (P.coordinates (N.projectMean y hy (P.column j))) u
  rw [← read]
  exact (show 0 < N.metric y (N.projectMean y hy (P.column j) : Fibre) v by
      rw [projected_mean_kernel_read]; exact pos)

/-- Place each chosen angular law on its own tagged copy of the physical
source. This gives one menu even when the marked charts used different
dimensions. Integration on a sheet remains integration under its original law. -/
private theorem measurable_physical_sheet {J : Type*} (Θ : J → Type*)
    [m : ∀ j, MeasurableSpace (Θ j)] (j : J) : MeasurableEmbedding (@Sigma.mk J Θ j) where
  injective := fun _ _ h => by cases h; rfl
  measurable := Measurable.of_le_map (iInf_le _ j)
  measurableSet_image' := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk j '' s))
    by_cases eq : i = j
    · subst i
      have inj : Injective (@Sigma.mk J Θ j) := fun _ _ h => by cases h; rfl
      rw [inj.preimage_image]; exact hs
    · have empty : Sigma.mk i ⁻¹' (Sigma.mk j '' s) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨θ,_,same⟩
        have projected := congrArg Sigma.fst same
        exact eq projected.symm
      rw [empty]; exact MeasurableSet.empty

def physical_tagged_menu {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (Θ : Fin count → Type*) [∀ j, MeasurableSpace (Θ j)]
    (law : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (law j)) :
    PhysicalMeanMenu N y hy (Sigma Θ) where
  count := count
  count_pos := hc
  dim := dim
  coordinates := coords
  law j := (law j).map (Sigma.mk j)
  mark _ t := mark t.1 t.2
  integrable j := (measurable_physical_sheet Θ j).integrable_map_iff.mpr (integrable j)

theorem physical_tagged_column {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (Θ : Fin count → Type*) [∀ j, MeasurableSpace (Θ j)]
    (law : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (law j))
    (j : Fin count) :
    (physical_tagged_menu (hy:=hy) hc coords Θ law mark integrable).column j =
      N.primaryColumn y (law j) (mark j) :=
  (measurable_physical_sheet Θ j).integral_map (fun t : Sigma Θ => N.primaryIntegrand y (mark t.1 t.2))

/-- A signed menu fills a positive ball and gives a one-patch physical
cover with its original columns and its original moment solver. -/
theorem signed_physical_cover (P : PhysicalMeanMenu N y hy Ω) (signed : P.Signed) :
    ∃ r>0, Metric.closedBall (0 : CriticalEmbedding.E P.dim) r ⊆ convexHull ℝ (range P.vector) ∧
    ∃ A : PhysicalMeanCover N y hy Ω, (∀ i,A.menu i = P) ∧
      ∀ (a : ℕ) (C : ℝ) (H : StrongDual ℝ Fibre) (v : (N.row y).ker),
        A.leading (A.selected a C H) v = H v := by
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.count_pos⟩⟩
  have sign (v : CriticalEmbedding.E P.dim) (hv : v≠0) :
      ∃ i,0 < inner ℝ v (P.vector i) := by
    obtain ⟨i,h⟩ := signed v hv
    exact ⟨i,by rw [real_inner_comm]; exact h⟩
  obtain ⟨ε,r,he,hr,stable⟩ := finite_positive_span_stable P.vector sign
  have «hull» := (stable P.vector (fun j => by simpa using he.le)).2
  let A : PhysicalMeanCover N y hy Ω :=
    { count := 1, menu := fun _ => P, signed := fun _ => signed, mask := fun _ => 1,
      guard := fun _ => 1, partition := by simp }
  refine ⟨r,hr,«hull»,A,fun _ => rfl,?_⟩
  intro a C H v
  exact sub_eq_zero.mp (A.selected_kills_kernel a C H v v.property)


include hy in
/-- The shape identity and surjectivity of the physical row force its
normal frame to be injective, including when the row uses a nonorthogonal
choice of stress coordinates. -/
theorem physical_mean_frame_injective : Injective (N.frame y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let l := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) v
  let p := (l.comp (N.row y)).toLinearMap.comp N.stress.symm.toLinearMap
  have eq : p.comp (symmetricSquareQuotient Model) = 0 := by
    apply TensorProduct.ext'
    intro a b
    change inner ℝ v (N.row y (N.stress.symm (symmetricSquareProduct Model a b))) = 0
    rw [N.shape y hy,real_inner_smul_right,(N.frame y).adjoint_inner_right,hv,inner_zero_left,mul_zero]
  have vanish (w : SymmetricSquare Model) : p w = 0 := by
    induction w using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun eq t
  obtain ⟨t,ht⟩ := N.onto y hy v
  have val := vanish (N.stress t)
  change inner ℝ v (N.row y (N.stress.symm (N.stress t))) = 0 at val
  rw [N.stress.symm_apply_apply,ht] at val
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp val

include hy in
/-- Both physical ground amplitudes cannot vanish at a P04 sample. If
they did, both metric-row coefficients would vanish and the second
matrix of the true jet would be zero. Its phase Gram would then be zero,
contradicting the positive diagonal at the same sample. -/
theorem physical_sample_ground_positive (basis : Basis (Fin n) ℝ Model)
    (dC : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt N.stress (N.metric y) basis (N.row y) dC ξ right left H) :
    0 < N.groundEnergy y ξ (right 0) (right 1) := by
  by_contra hbad
  have sum := le_of_not_gt hbad
  unfold NormalMeanChart.groundEnergy at sum
  have null (i : Fin 2) : N.groundVector y ξ (right i) = 0 := by
    apply norm_eq_zero.mp
    fin_cases i <;> nlinarith [norm_nonneg (N.groundVector y ξ (right 0)),
      norm_nonneg (N.groundVector y ξ (right 1)),
      sq_nonneg ‖N.groundVector y ξ (right 0)‖,sq_nonneg ‖N.groundVector y ξ (right 1)‖]
  let coeff := fun i => metricRowCoefficient (N.metric y) (N.row y)
    (mixedStressCovector N.stress ξ (right i))
  have coeffZero (i : Fin 2) : coeff i = 0 := by
    let sharp := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
    apply sharp.symm.injective
    apply physical_mean_frame_injective (hy:=hy)
    simpa only [map_zero] using null i
  let T := nativePhysicalPair N.stress (N.metric y) basis (N.row y) dC ξ right left
  have second : T.2 = 0 := by
    have each (i : Fin 2) :
        (fullShapeJetTable N.stress (N.metric y) basis (N.row y,dC) ξ (right i) left).2 = 0 := by
      ext a b
      change coeff i (dC (basis a) (left b)) = 0
      simp only [coeffZero,ContinuousLinearMap.zero_apply]
    change openedRightTable _ = 0
    simp only [each,openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
  have diagonal := gram.diag_pos (i:=0)
  have zero : phaseRowGram T.1 T.2 0 0 = 0 := by rw [second]; simp [phaseRowGram]
  exact diagonal.ne' zero

include hy in
/-- For the very same physical sample, the signed rank-one reading keeps
its strict sign after the Gaussian mass and both true right polarizations
have been inserted. -/
theorem physical_sample_signed_integrand (basis : Basis (Fin n) ℝ Model)
    (dC : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt N.stress (N.metric y) basis (N.row y) dC ξ right left H)
    (mass sg : ℝ) (hm : 0 < mass) (v : Fibre)
    (sign : 0 < sg * mixedStressCovector N.stress ξ ξ v) :
    0 < sg * N.primaryIntegrand y (N.complexColumnMark y ξ (right 0) (right 1) mass) v := by
  rw [N.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have energy := physical_sample_ground_positive (hy:=hy) basis dC ξ right left H physical
  calc
    0 < (mass * (1/2:ℝ) * N.groundEnergy y ξ (right 0) (right 1)) *
          (sg * mixedStressCovector N.stress ξ ξ v) := mul_pos (mul_pos (mul_pos hm (by norm_num)) energy) sign
    _ = _ := by ring

/-- A positive-mass original law preserves a strict sign on its whole
domain. The integral here is the full covector computed by the endpoint
program, evaluated on the requested stress. -/
theorem signed_physical_integral (μ : Measure Ω) (positive : 0 < μ univ) (mark : Ω → MeanAngularMark n)
    (hi : Integrable (fun θ => N.primaryIntegrand y (mark θ)) μ) (sg : ℝ) (v : Fibre)
    (one : ∀ θ,0 < sg * N.primaryIntegrand y (mark θ) v) :
    0 < sg * N.primaryColumn y μ mark v := by
  rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply hi,← integral_const_mul]
  let f := fun θ => sg * N.primaryIntegrand y (mark θ) v
  have fi : Integrable f μ :=
    (((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi).const_mul sg)
  apply (integral_pos_iff_support_of_nonneg (f:=f) (fun θ => (one θ).le) fi).mpr
  have full : Function.support f = univ := Set.eq_univ_iff_forall.mpr fun θ => (one θ).ne'
  rw [full]; exact positive


/-- Combine original angular spaces and their true unprojected readings
on one material fiber. The same tagged columns go into the endpoint's
exponential zero-moment weights and its projected solver. -/
theorem physical_cover_of_funded_columns {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x ∈ (extChartAt IM c).source)
    (Θ : Fin count → Type*) [∀ j,MeasurableSpace (Θ j)]
    (μ : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (μ j))
    (paid : ∀ v : Fibre,v ∈ (N.row y).ker →
      let Q := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q = 1 →
        ∃ j,0 < μ j univ ∧ ∀ t : Θ j,0 < N.primaryIntegrand y (mark j t) v) :
    let P := physical_tagged_menu (hy:=hy) hc coords Θ μ mark integrable
    P.Signed ∧ (∀ j,P.column j=N.primaryColumn y (μ j) (mark j)) ∧
      (∑ j,P.positiveWeight j • P.vector j=0) ∧
      ∃ r>0,Metric.closedBall (0 : CriticalEmbedding.E P.dim) r ⊆ convexHull ℝ (range P.vector) ∧
        ∃ A : PhysicalMeanCover N y hy (Sigma Θ), (∀ i,A.menu i=P) ∧
          ∀ (a : ℕ) (C : ℝ) (H : StrongDual ℝ Fibre) (v : (N.row y).ker),
            A.leading (A.selected a C H) v = H v := by
  intro P
  have col (j : Fin count) : P.column j=N.primaryColumn y (μ j) (mark j) :=
    physical_tagged_column (hy:=hy) hc coords Θ μ mark integrable j
  have sign : P.Signed := by
    apply physical_menu_signed_of_unit_stresses P tensor g x hx
    intro v hv unit
    obtain ⟨j,mass,here⟩ := paid v hv unit
    refine ⟨j,?_⟩
    rw [col]
    simpa only [one_mul] using
      signed_physical_integral (N:=N) (y:=y) (μ j) mass (mark j) (integrable j) 1 v
        (fun t => by simpa only [one_mul] using here t)
  exact ⟨sign,col,P.positiveWeight_moment sign,signed_physical_cover P sign⟩


section OriginalAngularSheet

variable {r : ℕ} {A P K κ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
  {C₀ : Fibre →L[ℝ] CriticalEmbedding.E h} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h}

/-- The cell's original parameter is fixed while both coordinates of
its shape jet vary with the reached map. -/
def frozen_mean_jet (N : NormalMeanChart Fibre h F e σ) (p : A) (z : Model) :=
  (p,(N.row z,fderiv ℝ N.row z))

theorem frozen_mean_jet_smooth (N : NormalMeanChart Fibre h F e σ) (p : A) :
    ContDiffOn ℝ ∞ (frozen_mean_jet N p) N.domain :=
  contDiffOn_const.prodMk (N.rowSmooth.prodMk (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)))

variable (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (source : NativeCubicCenter r N.stress metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))
  (stem : A)

def frozen_mean_point (p : Model × NativeMarkSource r cell.d) :=
  (frozen_mean_jet N stem p.1,p.2)

variable (opened : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
  {μ : Measure (NativeMarkSource r cell.d)} {L₀ : Set (NativeMarkSource r cell.d)}
  (works : cell.works N.stress metric basis source μ L₀ (frozen_mean_jet N stem y))

include hy opened smooth works in
/-- The two polarizations, Hessian and section point come from the
purchased cell. Its auxiliary metric changes to the reached physical
metric by the kernel identity on the full jet. -/
def frozen_purchased_angular_field (positive : ∀ w : Fibre,w≠0 → 0<metric w w) :
    NativeAngularField N basis (fderiv ℝ N.row)
      (fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)))
      (y,cell.sectionPoint (frozen_mean_jet N stem y)) := by
  let Z := NativeMarkSource r cell.d
  let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
  let inc := frozen_mean_point (N:=N) cell stem
  let G := B ∩ inc ⁻¹' cell.guard
  have ob : IsOpen B := N.openDomain.preimage continuous_fst
  have reg : ContDiffOn ℝ ∞ inc B :=
    ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
  have og : IsOpen G := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (ob.mem_nhds hp.1) ((reg.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (opened.mem_nhds hp.2))
  have track := reg.mono (show G ⊆ B from inter_subset_left)
  have maps : MapsTo inc G cell.guard := fun _ h => h.2
  have angle : ContDiffOn ℝ ∞ (fun p => source.chart (1,cell.angle (inc p))) G :=
    source.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (smooth.2.2.2.comp track maps))
  refine ⟨G,og,⟨hy,works.1⟩,fun _ h => h.1,fun p => cell.right (inc p),
    fun p => cell.left (inc p),fun p => cell.hessian (inc p),angle,
    fun i => (smooth.1 i).comp track maps,fun i => (smooth.2.1 i).comp track maps,
    smooth.2.2.1.comp track maps,?_⟩
  intro p hp
  have samples := works.2.2.2.2.2.2.2.2.2.2.2.1
  exact native_ground_sample_metric N.stress (N.row p.1) (N.onto p.1 hp.1) metric (N.metric p.1)
    positive (N.positive p.1 hp.1) basis _ _ _ _ _ (samples (inc p) hp.2).1

/-- The compact restriction retains the original positive Haar mass. -/
theorem original_body_mass {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    [ν.IsAddHaarMeasure] (L : Set Z) (hc : IsCompact L) (pos : 0 < ν L) :
    0 < compactMaterialHaar L ν univ := by
  have same := congrArg (fun m : Measure Z => m univ) (compactMaterialHaar_spec L ν hc).2
  have mass : compactMaterialHaar L ν univ = ν L := by
    simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ] using same
  exact mass.symm ▸ pos


include hy opened smooth works in
/-- Integrate both true polarizations over the original compact Haar
source. Strict signed spectral readings on this sheet pass to its full
covector column, with the elected chart Jacobian and packet weight. -/
theorem purchased_angular_column (positive : ∀ w : Fibre,w≠0 → 0<metric w w)
    (compact : IsCompact L₀) (mass : 0<μ L₀) [μ.IsAddHaarMeasure]
    (coord : Model ≃L[ℝ] (Fin n → ℝ)) {dim : ℕ}
    (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (a : ℝ) (ha : 0<a) (hs : a≤cell.scale)
    (J : ℝ) (hJ : 0<J) (scalar : L₀→ℝ) (continuousScalar : Continuous scalar)
    (positiveScalar : ∀ t, 0<scalar t) :
    let raw := frozen_mean_jet N stem y
    let pt := fun t : L₀ => (raw,cell.sectionPoint raw + a • t.val)
    let ξ := fun t => source.chart (1,cell.angle (pt t))
    let H := fun t => markHessianForm (cell.hessian (pt t)) coord Complex.imCLM
    let mark := fun t => N.complexColumnMark y (ξ t) (cell.right (pt t) 0) (cell.right (pt t) 1)
      (J * nativeGaussianMass (H t) * scalar t)
    Integrable (fun t => N.primaryIntegrand y (mark t)) (compactMaterialHaar L₀ μ) ∧
      0 < compactMaterialHaar L₀ μ univ ∧
      ∀ (sg : ℝ) (v : Fibre), (∀ t,0 < sg * mixedStressCovector N.stress (ξ t) (ξ t) v) →
        (∀ t,0 < sg * N.primaryIntegrand y (mark t) v) ∧
        0 < sg * N.primaryColumn y (compactMaterialHaar L₀ μ) mark v := by
  intro raw pt ξ H mark
  let G := frozen_purchased_angular_field (N:=N) (hy:=hy) (metric:=metric) (basis:=basis)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=opened) (smooth:=smooth) (works:=works) positive
  let b := cell.sectionPoint raw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := works
  have maps : MapsTo (fun t => (y,b + a • t)) L₀ G.guard := by
    intro t ht
    exact ⟨hy,(fiber a ha hs).1 ht⟩
  let P₀ := G.fiberMenu (μ:=μ) L₀ compact y hy b a maps (fun _ => 1) continuous_const
    scalar continuousScalar coord frame J
  let index : Fin P₀.count := ⟨0,one_pos⟩
  obtain ⟨law,marks,_⟩ := G.fiberMenu_column (μ:=μ) L₀ compact y hy b a maps
    (fun _ => 1) continuous_const scalar continuousScalar coord frame J
  have sameLaw : P₀.law index = compactMaterialHaar L₀ μ := by
    simpa [withDensity_const] using law
  have sameMark : P₀.mark index = mark := funext fun t => marks t
  have int := P₀.integrable index
  rw [sameLaw,sameMark] at int
  have positiveMass := original_body_mass μ L₀ compact mass
  refine ⟨int,positiveMass,?_⟩
  intro sg v signed
  have sign (t : L₀) : 0 < sg * N.primaryIntegrand y (mark t) v := by
    let p := (y,b+a • t.val)
    have here : p ∈ G.guard := maps t.property
    have damping : ∀ w : Model,w≠0 → 0 < H t w w := G.damping_definite coord here
    have hm := mul_pos (mul_pos hJ (nativeGaussianMass_pos _ damping)) (positiveScalar t)
    exact physical_sample_signed_integrand (hy:=hy) basis (fderiv ℝ N.row y) (ξ t)
      (cell.right (pt t)) (cell.left (pt t)) (cell.hessian (pt t)) (G.physical p here)
      _ sg hm v (signed t)
  exact ⟨sign,signed_physical_integral (N:=N) (y:=y) _ positiveMass mark int sg v sign⟩

end OriginalAngularSheet


section TerminalWeakSpeeds

open Installation.TerminalShapeBudget Endpoint GlobalEmbedding.NormalPolar

private theorem finite_diagonal_basis_inner {q₁:ℕ} (gain:Fin q₁→ℝ)
    (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
    inner ℝ (basis₁ i)
      ((∑ j:Fin q₁,(innerSL ℝ (basis₁ j)).smulRight (gain j • basis₁ j)) v) =
      inner ℝ (basis₁ i) v*gain i := by
  classical
  intro basis₁
  rw [_root_.sum_apply,inner_sum,Finset.sum_eq_single i]
  · change inner ℝ (basis₁ i) (inner ℝ (basis₁ i) v • (gain i • basis₁ i))=_
    rw [real_inner_smul_right,real_inner_smul_right,basis₁.inner_eq_ite,if_pos rfl,mul_one]
  · intro j _ different
    change inner ℝ (basis₁ i) (inner ℝ (basis₁ j) v • (gain j • basis₁ j))=0
    rw [real_inner_smul_right,real_inner_smul_right,basis₁.inner_eq_ite,
      if_neg (Ne.symm different),mul_zero,mul_zero]
  · simp

/-- The actual complete terminal frame has gain one on its pulse and
spare coordinates. This projection retains precisely those coordinates. -/
def terminalNonordinaryProjection {n₁ p₁ q₁:ℕ} (frame:OldFrame n₁ p₁ q₁) :
    CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁ := by
  classical
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  exact ∑ i:Fin q₁,(innerSL ℝ (basis₁ i)).smulRight
    ((if frame.kind i=.ordinary then (0:ℝ) else 1) • basis₁ i)

theorem terminalNonordinaryProjection_coordinate {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) (terminalNonordinaryProjection frame v)=
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v*
        (if frame.kind i=.ordinary then (0:ℝ) else 1) := by
  classical
  exact finite_diagonal_basis_inner (fun j=>if frame.kind j=.ordinary then 0 else 1) v i

theorem terminalHeldStrength_coordinate {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁)
    (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) (terminalHeldStrength frame C y v)=
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v*frame.gain C i y := by
  exact finite_diagonal_basis_inner (fun j=>frame.gain C j y) v i

/-- This is a contraction even when the ordinary gains approach zero. -/
theorem terminalNonordinaryProjection_contraction {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁) :
    ‖terminalNonordinaryProjection frame v‖≤‖v‖ := by
  classical
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  have square : ‖terminalNonordinaryProjection frame v‖^2≤‖v‖^2 := by
    rw [←basis₁.sum_sq_norm_inner_right (terminalNonordinaryProjection frame v),
      ←basis₁.sum_sq_norm_inner_right v]
    apply Finset.sum_le_sum
    intro i _
    rw [terminalNonordinaryProjection_coordinate]
    by_cases ordinary:frame.kind i=.ordinary
    · simp only [if_pos ordinary,mul_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
      exact sq_nonneg _
    · simp only [if_neg ordinary,mul_one,le_refl]
  nlinarith only [square,norm_nonneg (terminalNonordinaryProjection frame v),norm_nonneg v]

/-- The exact multiplier identity holds for every real value of C; no
reciprocal-strength lower bound is used on the retained coordinates. -/
theorem terminalNonordinaryProjection_held {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁) :
    (terminalNonordinaryProjection frame).comp (terminalHeldStrength frame C y)=
      terminalNonordinaryProjection frame := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  apply (EuclideanSpace.basisFun (Fin q₁) ℝ).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  change inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i)
    (terminalNonordinaryProjection frame (terminalHeldStrength frame C y v))=_
  rw [terminalNonordinaryProjection_coordinate,terminalHeldStrength_coordinate,
    terminalNonordinaryProjection_coordinate]
  by_cases ordinary:frame.kind i=.ordinary
  · simp only [if_pos ordinary,mul_zero]
  · have gain:frame.gain C i y=1:=by
      cases kind:frame.kind i with
      | ordinary => exact False.elim (ordinary kind)
      | pulse => simp only [OldFrame.gain,kind]
      | spare => simp only [OldFrame.gain,kind]
    simp only [if_neg ordinary,gain,mul_one]

theorem terminalNonordinaryProjection_held_norm {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁)
    (v:CriticalEmbedding.E q₁) :
    ‖terminalNonordinaryProjection frame v‖≤‖terminalHeldStrength frame C y v‖ := by
  have same:=congrArg (fun L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁=>L v)
    (terminalNonordinaryProjection_held frame C y)
  rw [←same]
  exact terminalNonordinaryProjection_contraction frame (terminalHeldStrength frame C y v)

/-- Every vector supported in the pulse and spare coordinates is fixed,
including all vectors in the original weak bank once its named slots
have been identified. -/
theorem terminalNonordinaryProjection_fixed {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁)
    (supported:∀ i:Fin q₁,frame.kind i=.ordinary →
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v=0) :
    terminalNonordinaryProjection frame v=v := by
  classical
  apply (EuclideanSpace.basisFun (Fin q₁) ℝ).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    terminalNonordinaryProjection_coordinate]
  by_cases ordinary:frame.kind i=.ordinary
  · rw [if_pos ordinary,supported i ordinary,zero_mul]
  · rw [if_neg ordinary,mul_one]

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget in
/-- The complete physical terminal frame is the original diagonal
followed by the two actual polar operators. Hence it dominates the
original weak projection uniformly in the later held strength. -/
theorem physical_terminal_nonordinary_floor {n₁ q₁ p₁ d₁:ℕ}
    {Reg La Do Co:Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (w:Window Reg La Do Co n₁ d₁ p₁) (frame:OldFrame n₁ p₁ q₁)
    (f₀ f₁:CriticalEmbedding.E n₁→CriticalEmbedding.E p₁)
    (y:CriticalEmbedding.E n₁) (hC:1≤w.C)
    (image:LinearMap.range (frame.frame y).toLinearMap=firstJetNormal (fderiv ℝ w.old y))
    (cut:∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1)
    (middle:fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y) :
    let G:=terminalHeldStrength frame w.C y
    let V:=(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ‖V‖≤1 ∧ ∀ v:CriticalEmbedding.E q₁,
      ‖terminalNonordinaryProjection frame v‖≤‖V v‖ := by
  intro G V inject
  obtain ⟨upper,exactNorm⟩:=terminal_frame_from_funded_normals w frame f₀ f₁ y hC
    image cut middle inject
  refine ⟨upper,fun v=>?_⟩
  rw [(exactNorm v).2]
  exact terminalNonordinaryProjection_held_norm frame w.C y v

/-- Allow the ordinary directions to degenerate in the compact family.
The lower condition concerns only the specified, unchanged weak read. -/
theorem compact_projection_preserving_frames {q₁ p₁:ℕ} {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (W:CriticalEmbedding.E q₁→L[ℝ]WeakSpace) (B:ℝ) :
    IsCompact {L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁ |
      ‖L‖≤B ∧ ∀ v:CriticalEmbedding.E q₁,‖W v‖≤‖L v‖} := by
  let H:Set (CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁):=
    ⋂ v:CriticalEmbedding.E q₁,{L|‖W v‖≤‖L v‖}
  have closed:IsClosed H:=isClosed_iInter fun v=>
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ (CriticalEmbedding.E p₁) v).continuous.norm)
  have same:{L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁ |
      ‖L‖≤B ∧ ∀ v:CriticalEmbedding.E q₁,‖W v‖≤‖L v‖}=
      Metric.closedBall 0 B∩H:=by
    ext L
    simp only [Metric.mem_closedBall,dist_zero_right,H,mem_inter_iff,mem_iInter,mem_setOf_eq]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right closed

end TerminalWeakSpeeds

section JointMarkedMean

open MeasureTheory Metric SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.Convergence.Smoothing
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JFrame" => (JOut →L[ℝ] CriticalEmbedding.E (criticalDim n))
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
local notation "JHost" => (JRaw × JFrame)
local notation "JDual" => StrongDual ℝ Fibre
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

/-- The ambient normal vector uses the actual frame and both entries of
the measured covector. No choice of frame coordinates is made here. -/
def jointPhysicalGround (C : Fibre →L[ℝ] JOut) (frame : JFrame)
    (ξ u : StrongDual ℝ Model) : CriticalEmbedding.E (criticalDim n) :=
  frame ((InnerProductSpace.toDual ℝ JOut).symm
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u)))


/-- The full original Gaussian parameters before the spatial width is
inserted. The first coordinate is the actual angular displacement,
so every sampling radius, including zero, is read from one function. -/
def jointPhysicalGaussianRaw (p : NativeMarkSource r cell.d × JHost) :
    StrongDual ℝ Model ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
        ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
          (CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)))) :=
  let raw := p.2.1
  let pt := (raw,cell.sectionPoint raw+p.1)
  let ξ := src.chart (1,cell.angle pt)
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  (ξ,(markHessianForm (cell.hessian pt) coord Complex.imCLM,
    (markHessianForm (cell.hessian pt) coord Complex.reCLM,
      (jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt 0),
       jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt 1)))))

private theorem jointPhysicalGaussianRaw_paid
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    {w : JRaw} (t : NativeMarkSource r cell.d)
    (within : (w,cell.sectionPoint w+t)∈cell.guard)
    (onto : Surjective w.2.1) (bought : cell.works tensor metric basis src μ L w) (b : JFrame) :
    ContDiffAt ℝ ∞ (jointPhysicalGaussianRaw tensor metric basis src cell) (t,(w,b)) ∧
      ∀ u:Model,u≠0 →
        0<(jointPhysicalGaussianRaw tensor metric basis src cell (t,(w,b))).2.1 u u := by
  let Θ := NativeMarkSource r cell.d
  let p : Θ×JHost := (t,(w,b))
  let raw : Θ×JHost → JRaw := fun x=>x.2.1
  let pt : Θ×JHost → JRaw×Θ := fun x=>(raw x,cell.sectionPoint (raw x)+x.1)
  let ξ := fun x:Θ×JHost=>src.chart (1,cell.angle (pt x))
  let ground := fun i (x:Θ×JHost)=>
    jointPhysicalGround tensor metric (raw x).2.1 x.2.2 (ξ x) (cell.right (pt x) i)
  have sr : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.sectionPoint (raw x)) p :=
    bought.2.1.comp p sr.contDiffAt
  have sp : ContDiffAt ℝ ∞ pt p :=
    sr.contDiffAt.prodMk (sec.add contDiff_fst.contDiffAt)
  have face : ContDiffAt ℝ ∞ ξ p :=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds within)).comp p sp))
  have hess : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.hessian (pt x)) p :=
    (rg.2.2.1.contDiffAt (og.mem_nhds within)).comp p sp
  have forms (part:ℂ→L[ℝ]ℝ) :
      ContDiffAt ℝ ∞ (fun x:Θ×JHost=>
        markHessianForm (cell.hessian (pt x)) (EuclideanSpace.equiv (Fin n) ℝ) part) p := by
    have entries (i j:Fin n) : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.hessian (pt x) i j) p :=
      contDiffAt_pi.mp (contDiffAt_pi.mp hess i) j
    unfold markHessianForm materialPhaseBilinear
    fun_prop
  have row : ContDiff ℝ ∞ (fun x:Θ×JHost=>(raw x).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sr)
  have inv := (metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have gr (i:Fin 2) : ContDiffAt ℝ ∞ (ground i) p := by
    have ri := ((rg.1 i).contDiffAt (og.mem_nhds within)).comp p sp
    have mixed := face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p ri)
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.clm_apply
      (sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inv))
  refine ⟨face.prodMk ((forms Complex.imCLM).prodMk
    ((forms Complex.reCLM).prodMk ((gr 0).prodMk (gr 1)))),?_⟩
  have physical := (bought.2.2.2.2.2.2.2.2.2.2.2.1 (pt p) within).1
  exact markHessianForm_definite (cell.hessian (pt p)) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1



/-- A paid open raw box gives the actual smooth locus of the complete
Gaussian parameters. The angular coordinate is the original
displacement and the guard is checked before composition. -/
theorem jointPhysicalGaussianRaw_smooth_domain
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w) :
    let U:Set (NativeMarkSource r cell.d × JHost) :=
      {p | p.2.1∈O ∧ (p.2.1,cell.sectionPoint p.2.1+p.1)∈cell.guard}
    IsOpen U ∧ ContDiffOn ℝ ∞ (jointPhysicalGaussianRaw tensor metric basis src cell) U := by
  intro U
  let Θ:=NativeMarkSource r cell.d
  let raw:Θ×JHost→JRaw:=fun p=>p.2.1
  let pt:Θ×JHost→JRaw×Θ:=fun p=>(raw p,cell.sectionPoint (raw p)+p.1)
  let base:Set (Θ×JHost):=raw ⁻¹' O
  have sr:ContDiff ℝ ∞ raw:=contDiff_fst.comp contDiff_snd
  have ob:IsOpen base:=opened.preimage sr.continuous
  have sec:ContDiffOn ℝ ∞ (fun p:Θ×JHost=>cell.sectionPoint (raw p)) base:=by
    intro p hp
    exact ((bought (raw p) hp).2.1.comp p sr.contDiffAt).contDiffWithinAt
  have sp:ContDiffOn ℝ ∞ pt base:=
    sr.contDiffOn.prodMk (sec.add contDiffOn_fst)
  have op:IsOpen U:=isOpen_iff_mem_nhds.mpr fun p hp=>
    inter_mem (ob.mem_nhds hp.1)
      ((sp.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds (og.mem_nhds hp.2))
  refine ⟨op,?_⟩
  intro p hp
  exact (jointPhysicalGaussianRaw_paid tensor metric basis src cell positive L μ og rg
    p.1 hp.2 (onto p.2.1 hp.1) (bought p.2.1 hp.1) p.2.2).1.contDiffWithinAt

/-- Reading the joint parameters at an actual normal chart gives its
two original ambient ground vectors. The stem and angular point are
unchanged, and the real and imaginary forms come from the same Hessian. -/
theorem jointPhysicalGaussianRaw_at_chart
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) (stem:A)
    (a:ℝ) (θ:NativeMarkSource r cell.d)
    (hs:N₀.stress=tensor) (hm:N₀.metric y₀=metric) :
    let raw:JRaw := (stem,(N₀.row y₀,fderiv ℝ N₀.row y₀))
    let pt := (raw,cell.sectionPoint raw+a • θ)
    let ξ := src.chart (1,cell.angle pt)
    let coord := EuclideanSpace.equiv (Fin n) ℝ
    jointPhysicalGaussianRaw tensor metric basis src cell (a • θ,(raw,N₀.frame y₀)) =
      (ξ,(markHessianForm (cell.hessian pt) coord Complex.imCLM,
        (markHessianForm (cell.hessian pt) coord Complex.reCLM,
          (N₀.groundVector y₀ ξ (cell.right pt 0),N₀.groundVector y₀ ξ (cell.right pt 1))))) := by
  intro raw pt ξ coord
  simp only [jointPhysicalGaussianRaw,jointPhysicalGround,NormalMeanChart.groundVector,hs,hm] <;> rfl

#print axioms jointPhysicalGaussianRaw_at_chart

/-- Evaluate the original Gaussian covector while the material stem,
whole row, whole derivative and normal frame all vary. -/
def jointPhysicalHaarIntegrand (a : ℝ) (p : NativeMarkSource r cell.d × JHost) : JDual :=
  let raw := p.2.1
  let pt := (raw,cell.sectionPoint raw + a • p.1)
  let ξ := src.chart (1,cell.angle pt)
  let ground := fun i : Fin 2 =>
    jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt i)
  let H := markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  (nativeGaussianMass H * (1/2:ℝ) * (‖ground 0‖^2+‖ground 1‖^2)) •
    mixedStressCovector tensor ξ ξ

def jointPhysicalHaarColumn (a : ℝ) (L : Set (NativeMarkSource r cell.d))
    (μ : Measure (NativeMarkSource r cell.d)) (z : JHost) : JDual :=
  ∫ θ : L,jointPhysicalHaarIntegrand tensor metric basis src cell a (θ.val,z) ∂compactMaterialHaar L μ

/-- Agreement is for the complete covector. In particular the ambient
frame is evaluated at the same material point as the two polarizations. -/
theorem jointPhysicalHaarColumn_at_chart
    (a : ℝ) (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (stem : A)
    (hs : N₀.stress=tensor) (hm : N₀.metric y₀=metric) :
    let raw : JRaw := (stem,(N₀.row y₀,fderiv ℝ N₀.row y₀))
    let pt := fun t : L => (raw,cell.sectionPoint raw+a • t.val)
    let mark := fun t : L =>
      let ξ := src.chart (1,cell.angle (pt t))
      let H := markHessianForm (cell.hessian (pt t)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      N₀.complexColumnMark y₀ ξ (cell.right (pt t) 0) (cell.right (pt t) 1)
        (1*nativeGaussianMass H*1)
    jointPhysicalHaarColumn tensor metric basis src cell a L μ (raw,N₀.frame y₀)=
      N₀.primaryColumn y₀ (compactMaterialHaar L μ) mark := by
  intro raw pt mark
  unfold jointPhysicalHaarColumn NormalMeanChart.primaryColumn
  apply integral_congr_ae
  filter_upwards with θ
  dsimp only [mark]
  rw [N₀.complexColumnMark_value]
  simp only [NormalMeanChart.groundEnergy,NormalMeanChart.groundVector,hs,hm,one_mul,mul_one] <;> rfl

/-- On an open box of paid raw triples the actual angular sections and
their Hessians give a jointly smooth Haar column. The variable normal
frame is a full ambient operator and need not be fixed over the box. -/
theorem jointPhysicalHaarColumn_scale_smooth
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O : Set (ℝ×JHost)) (opened : IsOpen O) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (sur : ∀ z∈O,Surjective z.2.1.2.1)
    (bought : ∀ z∈O,cell.works tensor metric basis src μ L z.2.1)
    (fits:∀ z∈O,∀ t∈L,(z.2.1,cell.sectionPoint z.2.1+z.1 • t)∈cell.guard) :
    ContDiffOn ℝ ∞ (fun z:ℝ×JHost=>jointPhysicalHaarColumn tensor metric basis src cell z.1 L μ z.2) O := by
  classical
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ) := (compactMaterialHaar_spec L μ compact).1
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×(ℝ×JHost) → JRaw := fun p => p.2.2.1
  let section₀ : Θ×(ℝ×JHost) → Θ := fun p => cell.sectionPoint (raw p)
  let point : Θ×(ℝ×JHost) → JRaw×Θ := fun p => (raw p,section₀ p+p.2.1 • p.1)
  let base : Set (Θ×(ℝ×JHost)) := Prod.snd ⁻¹' O
  let W : Set (Θ×(ℝ×JHost)) := base ∩ point ⁻¹' cell.guard
  have bo : IsOpen base := opened.preimage continuous_snd
  have sraw : ContDiff ℝ ∞ raw := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have sec : ContDiffOn ℝ ∞ section₀ base := by
    intro p hp
    exact ((bought p.2 hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have sp : ContDiffOn ℝ ∞ point base :=
    sraw.contDiffOn.prodMk (sec.add ((contDiff_fst.comp contDiff_snd).contDiffOn.smul contDiffOn_fst))
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (bo.mem_nhds hp.1) ((sp.contDiffAt (bo.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (og.mem_nhds hp.2))
  have sw := sp.mono (show W⊆base from inter_subset_left)
  have within : MapsTo point W cell.guard := fun _ hp => hp.2
  let face := fun p : Θ×(ℝ×JHost) => src.chart (1,cell.angle (point p))
  have faceReg : ContDiffOn ℝ ∞ face W :=
    src.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (rg.2.2.2.comp sw within))
  have sr (j : Fin 2) := (rg.1 j).comp sw within
  have hess := rg.2.2.1.comp sw within
  have sample (p : Θ×(ℝ×JHost)) (hp : p∈W) :=
    ((bought p.2 hp.1).2.2.2.2.2.2.2.2.2.2.2.1 (point p) hp.2).1
  have massReg := nativeHessian_standard_mass_smoothOn W (fun p => cell.hessian (point p))
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hess i) j)
    (fun p hp => (sample p hp).2.2.1) (fun p hp => (sample p hp).2.2.2.2.1)
  have rowReg : ContDiff ℝ ∞ (fun p : Θ×(ℝ×JHost) => (raw p).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sraw)
  have inverse : ContDiffOn ℝ ∞ (fun p : Θ×(ℝ×JHost) => metricRowRightInverse metric (raw p).2.1) W := by
    intro p hp
    exact ((metricRowRightInverse_smooth metric positive _ (sur p.2 hp.1)).comp p rowReg.contDiffAt).contDiffWithinAt
  let ground := fun i (p : Θ×(ℝ×JHost)) =>
    jointPhysicalGround tensor metric (raw p).2.1 p.2.2.2 (face p) (cell.right (point p) i)
  have groundReg (i : Fin 2) : ContDiffOn ℝ ∞ (ground i) W := by
    have mixed : ContDiffOn ℝ ∞
        (fun p => mixedStressCovector tensor (face p) (cell.right (point p) i)) W :=
      faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn (sr i))
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.clm_apply
      (sharp.toContinuousLinearMap.contDiff.comp_contDiffOn (mixed.clm_comp inverse))
  have pair : ContDiffOn ℝ ∞ (fun p => mixedStressCovector tensor (face p) (face p)) W :=
    faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn faceReg)
  have energy : ContDiffOn ℝ ∞ (fun p => ‖ground 0 p‖^2+‖ground 1 p‖^2) W := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((groundReg 0).inner ℝ (groundReg 0)).add ((groundReg 1).inner ℝ (groundReg 1))
  have smooth : ContDiffOn ℝ ∞ (fun p:Θ×(ℝ×JHost)=>jointPhysicalHaarIntegrand tensor metric basis src cell p.2.1 (p.1,p.2.2)) W :=
    ((massReg.mul contDiffOn_const).mul energy).smul pair
  have image (z₀ : ℝ×JHost) (hz : z₀∈O) (t : L) : (t.val,z₀)∈W := by
    exact ⟨hz,fits z₀ hz t.val t.property⟩
  exact compact_parameter_integral_smoothOn (compactMaterialHaar L μ) W ow O opened _
    smooth Subtype.val continuous_subtype_val image


/-- Smoothness at a fixed positive displacement. -/
theorem jointPhysicalHaarColumn_smooth
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (a : ℝ) (ha : 0<a) (small : a≤cell.scale)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O : Set JHost) (opened : IsOpen O) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (sur : ∀ z∈O,Surjective z.1.2.1)
    (bought : ∀ z∈O,cell.works tensor metric basis src μ L z.1) :
    ContDiffOn ℝ ∞ (jointPhysicalHaarColumn tensor metric basis src cell a L μ) O := by
  classical
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ) := (compactMaterialHaar_spec L μ compact).1
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×JHost → JRaw := fun p => p.2.1
  let section₀ : Θ×JHost → Θ := fun p => cell.sectionPoint (raw p)
  let point : Θ×JHost → JRaw×Θ := fun p => (raw p,section₀ p+a • p.1)
  let base : Set (Θ×JHost) := Prod.snd ⁻¹' O
  let W : Set (Θ×JHost) := base ∩ point ⁻¹' cell.guard
  have bo : IsOpen base := opened.preimage continuous_snd
  have sraw : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffOn ℝ ∞ section₀ base := by
    intro p hp
    exact ((bought p.2 hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have sp : ContDiffOn ℝ ∞ point base :=
    sraw.contDiffOn.prodMk (sec.add (contDiffOn_const.smul contDiffOn_fst))
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (bo.mem_nhds hp.1) ((sp.contDiffAt (bo.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (og.mem_nhds hp.2))
  have sw := sp.mono (show W⊆base from inter_subset_left)
  have within : MapsTo point W cell.guard := fun _ hp => hp.2
  let face := fun p : Θ×JHost => src.chart (1,cell.angle (point p))
  have faceReg : ContDiffOn ℝ ∞ face W :=
    src.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (rg.2.2.2.comp sw within))
  have sr (j : Fin 2) := (rg.1 j).comp sw within
  have hess := rg.2.2.1.comp sw within
  have sample (p : Θ×JHost) (hp : p∈W) :=
    ((bought p.2 hp.1).2.2.2.2.2.2.2.2.2.2.2.1 (point p) hp.2).1
  have massReg := nativeHessian_standard_mass_smoothOn W (fun p => cell.hessian (point p))
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hess i) j)
    (fun p hp => (sample p hp).2.2.1) (fun p hp => (sample p hp).2.2.2.2.1)
  have rowReg : ContDiff ℝ ∞ (fun p : Θ×JHost => (raw p).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sraw)
  have inverse : ContDiffOn ℝ ∞ (fun p : Θ×JHost => metricRowRightInverse metric (raw p).2.1) W := by
    intro p hp
    exact ((metricRowRightInverse_smooth metric positive _ (sur p.2 hp.1)).comp p rowReg.contDiffAt).contDiffWithinAt
  let ground := fun i (p : Θ×JHost) =>
    jointPhysicalGround tensor metric (raw p).2.1 p.2.2 (face p) (cell.right (point p) i)
  have groundReg (i : Fin 2) : ContDiffOn ℝ ∞ (ground i) W := by
    have mixed : ContDiffOn ℝ ∞
        (fun p => mixedStressCovector tensor (face p) (cell.right (point p) i)) W :=
      faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn (sr i))
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffOn.clm_apply
      (sharp.toContinuousLinearMap.contDiff.comp_contDiffOn (mixed.clm_comp inverse))
  have pair : ContDiffOn ℝ ∞ (fun p => mixedStressCovector tensor (face p) (face p)) W :=
    faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn faceReg)
  have energy : ContDiffOn ℝ ∞ (fun p => ‖ground 0 p‖^2+‖ground 1 p‖^2) W := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((groundReg 0).inner ℝ (groundReg 0)).add ((groundReg 1).inner ℝ (groundReg 1))
  have smooth : ContDiffOn ℝ ∞ (jointPhysicalHaarIntegrand tensor metric basis src cell a) W :=
    ((massReg.mul contDiffOn_const).mul energy).smul pair
  have image (z₀ : JHost) (hz : z₀∈O) (t : L) : (t.val,z₀)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := bought z₀ hz
    exact ⟨hz,(fiber a ha small).1 t.property⟩
  exact compact_parameter_integral_smoothOn (compactMaterialHaar L μ) W ow O opened _
    smooth Subtype.val continuous_subtype_val image


/-- A cell purchased on a union of full raw balls has a smaller closed
tube carrying uniform prices in every shape, jet, stem and frame
direction. The centers assigned to this particular cell can form an
open part of the nominal compact family. -/
theorem jointPhysicalHaarColumn_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (a : ℝ) (ha : 0<a) (small : a≤cell.scale)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard) (ρ bmax : ℝ) (hρ : 0<ρ)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw, _root_.Dist.dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∀ J:ℕ,∃ price>0,∀ v∈V,∀ w : JRaw,_root_.Dist.dist w v≤δ₀ →
      ∀ b : JFrame,‖b‖≤bmax →
        let f := jointPhysicalHaarColumn tensor metric basis src cell a L μ
        ‖f (w,b)‖≤price ∧ ∀ k≤J,‖iteratedFDeriv ℝ k f (w,b)‖≤price := by
  classical
  let «near» : Set JRaw := ⋃ v : V,Metric.ball (v:JRaw) ρ
  have on : IsOpen «near» := isOpen_iUnion fun _ => Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w => w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  obtain ⟨d,hd,stable⟩ := compact_full_row_rank_radius (row '' B) (kB.image cr)
    (by rintro _ ⟨v,hv,rfl⟩; exact onto v hv)
  let δ₀ := min d (ρ/3)
  have hd₀ : 0<δ₀ := lt_min hd (by positivity)
  have gap : δ₀<ρ := (min_le_right _ _).trans_lt (by linarith)
  let tube : Set JRaw := (fun p:JRaw×JRaw => p.1+p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0:JRaw) δ₀)
  have closedV : IsCompact (closure V) :=
    kB.of_isClosed_subset isClosed_closure (closure_minimal inside kB.isClosed)
  have kt : IsCompact tube :=
    (closedV.prod (isCompact_closedBall (0:JRaw) δ₀)).image (continuous_fst.add continuous_snd)
  let O : Set JHost := {z | z.1∈«near» ∧ Surjective z.1.2.1}
  have oo : IsOpen O := (on.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  have room (w : JRaw) (hw : w∈tube) : w∈«near» ∧ Surjective (row w) := by
    obtain ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩ := hw
    have hu : ‖u‖≤δ₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : _root_.Dist.dist (x+u) x ≤ δ₀ := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (ρ-δ₀) (sub_pos.mpr gap)
    refine ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr ?_⟩,?_⟩
    · exact (dist_triangle _ x _).trans_lt (by linarith)
    · have base : x∈B := (closure_minimal inside kB.isClosed) inV
      apply stable _ ⟨x,base,rfl⟩ _
      exact ((purchasedRawDistance (x+u) x).mp dx).2.1.trans (min_le_left _ _)
  let K₀ : Set JHost := tube ×ˢ Metric.closedBall (0:JFrame) bmax
  have k₀ : IsCompact K₀ := kt.prod (isCompact_closedBall _ _)
  have sub : K₀⊆O := fun z hz => room z.1 hz.1
  let f₁ := jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have reg : ContDiffOn ℝ ∞ f₁ O := by
    apply jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha small L compact μ O oo og rg
      (fun z hz => hz.2)
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz.1
    exact bought v.val v.property z.1 (Metric.mem_ball.mp hv).le
  refine ⟨δ₀,hd₀,gap.le,?_⟩
  intro J
  obtain ⟨price,hp,bnd⟩ := compactChartFiniteOrders J (fun _ : Unit => f₁)
    (fun _ => K₀) (fun _ => O) (fun _ => k₀) (fun _ => oo) (fun _ => sub)
    (fun _ => reg.of_le (by simp))
  refine ⟨price,hp,?_⟩
  intro v hv w hw b hb
  have mem : (w,b)∈K₀ := by
    refine ⟨⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm] using hw
    · change v+(w-v)=w
      abel
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  refine ⟨?_,fun k hk => bnd () k hk (w,b) mem⟩
  simpa only [norm_iteratedFDeriv_zero] using bnd () 0 (Nat.zero_le _) (w,b) mem

private theorem joint_ground_pair_pos
    (C : Fibre →L[ℝ] JOut) (dC : Model →L[ℝ] Fibre →L[ℝ] JOut)
    (b : JFrame) (inject : Injective b) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt tensor metric basis C dC ξ right left H) :
    0 < ‖jointPhysicalGround tensor metric C b ξ (right 0)‖^2 +
        ‖jointPhysicalGround tensor metric C b ξ (right 1)‖^2 := by
  by_contra hbad
  have sum := le_of_not_gt hbad
  have null (i : Fin 2) : jointPhysicalGround tensor metric C b ξ (right i) = 0 := by
    apply norm_eq_zero.mp
    fin_cases i <;> nlinarith [norm_nonneg (jointPhysicalGround tensor metric C b ξ (right 0)),
      norm_nonneg (jointPhysicalGround tensor metric C b ξ (right 1)),
      sq_nonneg ‖jointPhysicalGround tensor metric C b ξ (right 0)‖,sq_nonneg ‖jointPhysicalGround tensor metric C b ξ (right 1)‖]
  let coeff := fun i => metricRowCoefficient metric C
    (mixedStressCovector tensor ξ (right i))
  have coeffZero (i : Fin 2) : coeff i = 0 := by
    let sharp := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
    apply sharp.symm.injective
    apply inject
    simpa only [map_zero] using null i
  let T := nativePhysicalPair tensor metric basis C dC ξ right left
  have second : T.2 = 0 := by
    have each (i : Fin 2) :
        (fullShapeJetTable tensor metric basis (C,dC) ξ (right i) left).2 = 0 := by
      ext a b
      change coeff i (dC (basis a) (left b)) = 0
      simp only [coeffZero,ContinuousLinearMap.zero_apply]
    change openedRightTable _ = 0
    simp only [each,openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
  have diagonal := gram.diag_pos (i:=0)
  have zero : phaseRowGram T.1 T.2 0 0 = 0 := by rw [second]; simp [phaseRowGram]
  exact diagonal.ne' zero

def jointHaarWeight (a : ℝ) (p : NativeMarkSource r cell.d × JHost) : ℝ :=
  let pt := (p.2.1,cell.sectionPoint p.2.1+a • p.1)
  let ξ := src.chart (1,cell.angle pt)
  let ground := fun i : Fin 2 => jointPhysicalGround tensor metric p.2.1.2.1 p.2.2 ξ (cell.right pt i)
  let H := markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  nativeGaussianMass H * (1/2:ℝ) * (‖ground 0‖^2+‖ground 1‖^2)

theorem jointHaarWeight_paid
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (a : ℝ)
    (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    {w : JRaw} (t : NativeMarkSource r cell.d) (within : (w,cell.sectionPoint w+a • t)∈cell.guard)
    (onto : Surjective w.2.1) (bought : cell.works tensor metric basis src μ L w) (b : JFrame) :
    let p : NativeMarkSource r cell.d × JHost := (t,(w,b))
    ContinuousAt (jointHaarWeight tensor metric basis src cell a) p ∧
    ContinuousAt (jointPhysicalHaarIntegrand tensor metric basis src cell a) p ∧
    (Injective b → 0<jointHaarWeight tensor metric basis src cell a p) := by
  intro p
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×JHost → JRaw := fun x => x.2.1
  let pt : Θ×JHost → JRaw×Θ := fun x => (raw x,cell.sectionPoint (raw x)+a • x.1)
  let ξ := fun x : Θ×JHost => src.chart (1,cell.angle (pt x))
  let ground := fun i (x : Θ×JHost) =>
    jointPhysicalGround tensor metric (raw x).2.1 x.2.2 (ξ x) (cell.right (pt x) i)
  have sample := bought.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : pt p∈cell.guard := within
  have sr : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffAt ℝ ∞ (fun x : Θ×JHost => cell.sectionPoint (raw x)) p :=
    bought.2.1.comp p sr.contDiffAt
  have sp : ContDiffAt ℝ ∞ pt p := sr.contDiffAt.prodMk
    (sec.add (contDiffAt_const.smul contDiff_fst.contDiffAt))
  have face : ContDiffAt ℝ ∞ ξ p :=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds hp)).comp p sp))
  have massSmooth := nativeHessian_standard_mass_smoothOn cell.guard cell.hessian
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp rg.2.2.1 i) j)
    (fun x hx => (sample x hx).1.2.2.1) (fun x hx => (sample x hx).1.2.2.2.2.1)
  have hm := (massSmooth.contDiffAt (og.mem_nhds hp)).comp p sp
  have row : ContDiff ℝ ∞ (fun x : Θ×JHost => (raw x).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sr)
  have inv := (metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have gr (i : Fin 2) : ContDiffAt ℝ ∞ (ground i) p := by
    have ri := ((rg.1 i).contDiffAt (og.mem_nhds hp)).comp p sp
    have mixed := face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p ri)
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.clm_apply
      (sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inv))
  have weights : ContinuousAt (jointHaarWeight tensor metric basis src cell a) p :=
    (hm.continuousAt.mul continuousAt_const).mul
      ((((gr 0).continuousAt.norm.pow 2).add ((gr 1).continuousAt.norm.pow 2)))
  have square := face.clm_comp
    ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p face)
  refine ⟨weights,weights.smul square.continuousAt,?_⟩
  intro inject
  have test := (sample (pt p) hp).1
  have damping := markHessianForm_definite (cell.hessian (pt p)) (EuclideanSpace.equiv (Fin n) ℝ)
    test.2.2.1 test.2.2.2.2.1
  exact mul_pos (mul_pos (nativeGaussianMass_pos _ damping) (by norm_num))
    (joint_ground_pair_pos tensor metric basis w.2.1 w.2.2 b inject (ξ p)
      (cell.right (pt p)) (cell.left (pt p)) (cell.hessian (pt p)) test)


private theorem compact_signed_raw_tube (ρ : ℝ) (hρ : 0<ρ)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ H : Set JRaw, IsCompact H ∧
      (∀ v∈V,∀ w,_root_.Dist.dist w v≤δ₀ → w∈H) ∧
      ∀ w∈H,Surjective w.2.1 ∧ ∃ v∈V,_root_.Dist.dist w v<ρ := by
  classical
  let «near» : Set JRaw := ⋃ v : V,Metric.ball (v:JRaw) ρ
  have on : IsOpen «near» := isOpen_iUnion fun _ => Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w => w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  obtain ⟨d,hd,stable⟩ := compact_full_row_rank_radius (row '' B) (kB.image cr)
    (by rintro _ ⟨v,hv,rfl⟩; exact onto v hv)
  let δ₀ := min d (ρ/3)
  have hd₀ : 0<δ₀ := lt_min hd (by positivity)
  have gap : δ₀<ρ := (min_le_right _ _).trans_lt (by linarith)
  let tube : Set JRaw := (fun p:JRaw×JRaw => p.1+p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0:JRaw) δ₀)
  have closedV : IsCompact (closure V) :=
    kB.of_isClosed_subset isClosed_closure (closure_minimal inside kB.isClosed)
  have kt : IsCompact tube :=
    (closedV.prod (isCompact_closedBall (0:JRaw) δ₀)).image (continuous_fst.add continuous_snd)
  have room (w : JRaw) (hw : w∈tube) : w∈«near» ∧ Surjective (row w) := by
    obtain ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩ := hw
    have hu : ‖u‖≤δ₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : _root_.Dist.dist (x+u) x ≤ δ₀ := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (ρ-δ₀) (sub_pos.mpr gap)
    refine ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr ?_⟩,?_⟩
    · exact (dist_triangle _ x _).trans_lt (by linarith)
    · have base : x∈B := (closure_minimal inside kB.isClosed) inV
      apply stable _ ⟨x,base,rfl⟩ _
      exact ((purchasedRawDistance (x+u) x).mp dx).2.1.trans (min_le_left _ _)
  refine ⟨δ₀,hd₀,gap.le,tube,kt,?_,?_⟩
  · intro v hv w hw
    refine ⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm] using hw
    · change v+(w-v)=w
      abel
  · intro w hw
    obtain ⟨hn,hs⟩ := room w hw
    obtain ⟨v,m⟩ := mem_iUnion.mp hn
    exact ⟨hs,v.val,v.property,Metric.mem_ball.mp m⟩

/-- Every original Haar scale down to zero uses one positive Gaussian
weight on the same compact family. The center itself supplies the
missing angular endpoint at scale zero. -/
theorem compact_joint_signed_weight
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ strength frameBound : ℝ) (hs : 0<strength) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    ∃ «λ₀»>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
      (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      «λ₀»≤jointHaarWeight tensor metric basis src cell a (t,(w,b)) := by
  classical
  let Θ := NativeMarkSource r cell.d
  let offsets : Set Θ := (fun p:ℝ×Θ => p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ko : IsCompact offsets := (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames : Set JFrame := {b | ‖b‖≤frameBound ∧ ∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖}
  let V := offsets ×ˢ (H ×ˢ frames)
  have kv : IsCompact V := ko.prod (kH.prod (compact_held_normal_frames strength frameBound))
  let weight := jointHaarWeight tensor metric basis src cell 1
  have atV (z : Θ×JHost) (hz : z∈V) : ContinuousAt weight z ∧ 0<weight z := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard := by
      rw [one_smul,←off]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases az : a=0
      · simpa only [az,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm az)) (ha.2.trans small)).1 ht
    have inj : Injective z.2.2 := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v zero
      by_contra nonzero
      have lower := hz.2.2.2 v
      rw [zero,norm_zero] at lower
      exact (not_lt_of_ge lower) (mul_pos (inv_pos.mpr hs) (norm_pos_iff.mpr nonzero))
    have price := jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2
    exact ⟨price.1,price.2.2 inj⟩
  obtain ⟨«λ₀»,«hλ»,low⟩ : ∃ «λ₀»>0,∀ z∈V,«λ₀»≤weight z := by
    by_cases ne : V.Nonempty
    · obtain ⟨p,hp,minimal⟩ := kv.exists_isMinOn ne (fun z hz => (atV z hz).1.continuousWithinAt)
      exact ⟨weight p,(atV p hp).2,fun _ hz => minimal hz⟩
    · exact ⟨1,zero_lt_one,fun z hz => False.elim (ne ⟨z,hz⟩)⟩
  refine ⟨«λ₀»,«hλ»,?_⟩
  intro a ha t ht w hw b hb coercive
  have mem : (a • t,(w,b))∈V := ⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,hb,coercive⟩
  simpa only [weight,jointHaarWeight,one_smul] using low _ mem


/-- A single actual Haar measure and sampling cell retain a positive
integrated sign on a whole tube of raw triples. The lower bound is
chosen before its angular scale, physical frame, stress and late stem. -/
theorem jointPhysicalHaarColumn_signed_tube_before_strength
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass : 0<μ L)
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw,_root_.Dist.dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∀ strength:ℝ,0<strength → ∃ floor>0,∀ v∈V,∀ w : JRaw,_root_.Dist.dist w v≤δ₀ →
      ∀ b:JFrame,‖b‖≤frameBound → (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
        (∀ t∈L,
                let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
                ρ≤sg*mixedStressCovector tensor ξ ξ q) →
        floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b) q := by
  classical
  obtain ⟨δ₀,hd,lδ,H,kH,inc,raw⟩ := compact_signed_raw_tube ρ hρ B V kB inside onto
  have works (w:JRaw) (hw:w∈H) : cell.works tensor metric basis src μ L w := by
    obtain ⟨v,hv,close⟩ := (raw w hw).2
    exact bought v hv w close.le
  refine ⟨δ₀,hd,lδ,?_⟩
  intro strength hs
  obtain ⟨«λ₀»,«hλ»,paid⟩ := compact_joint_signed_weight tensor metric basis src cell positive
    L compact μ og rg ρ strength frameBound hs small H kH (fun w hw => (raw w hw).1) works
  let ν := compactMaterialHaar L μ
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec L μ compact).1
  have nz : 0<ν univ := original_body_mass μ L compact mass
  have positiveMass : 0<ν.real univ := ENNReal.toReal_pos nz.ne' (measure_ne_top ν univ)
  refine ⟨«λ₀»*ρ*ν.real univ,mul_pos (mul_pos «hλ» hρ) positiveMass,?_⟩
  intro v hv w close b hb lower a ha haρ q sg signed
  have hw := inc v hv w close
  have work := works w hw
  let f₁ := fun t:L => jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b))
  have ct : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => by
    have more := work
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := more
    have hit := (fiber a ha (haρ.trans small)).1 t.property
    have atPoint := (jointHaarWeight_paid tensor metric basis src cell positive a L μ og rg
      t.val hit (raw w hw).1 work b).2.1
    let lifted : L → NativeMarkSource r cell.d × JHost := fun θ => (θ.val,(w,b))
    have liftCont : Continuous lifted := continuous_subtype_val.prodMk continuous_const
    exact ContinuousAt.comp' (f := lifted) (x := t) atPoint liftCont.continuousAt
  have ih : Integrable f₁ ν := by
    rw [←integrableOn_univ]
    exact ct.continuousOn.integrableOn_compact isCompact_univ
  have compare (t:L) : «λ₀»*ρ≤sg*f₁ t q := by
    let ξ := src.chart (1,cell.angle (w,cell.sectionPoint w+a • t.val))
    let weight := jointHaarWeight tensor metric basis src cell a (t.val,(w,b))
    have lw : «λ₀»≤weight := paid a ⟨ha.le,haρ⟩ t t.property w hw b hb lower
    have ltq : ρ≤sg*mixedStressCovector tensor ξ ξ q := signed t t.property
    calc
      «λ₀»*ρ ≤ weight*(sg*mixedStressCovector tensor ξ ξ q) :=
        mul_le_mul lw ltq hρ.le («hλ».le.trans lw)
      _ = sg*f₁ t q := by change _=sg*(weight*mixedStressCovector tensor ξ ξ q); ring
  have hi := integral_mono (integrable_const («λ₀»*ρ))
    (((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp ih).const_mul sg) compare
  change «λ₀»*ρ*ν.real univ≤sg*(∫ t,f₁ t ∂ν) q
  rw [ContinuousLinearMap.integral_apply ih,←integral_const_mul]
  simpa only [integral_const,smul_eq_mul,mul_comm (ν.real univ) («λ₀»*ρ)] using hi

theorem jointPhysicalHaarColumn_signed_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass : 0<μ L)
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ strength frameBound : ℝ) (hρ : 0<ρ) (hs : 0<strength) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw,_root_.Dist.dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ floor>0,∀ v∈V,∀ w : JRaw,_root_.Dist.dist w v≤δ₀ →
      ∀ b:JFrame,‖b‖≤frameBound → (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
        (∀ t∈L,
                let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
                ρ≤sg*mixedStressCovector tensor ξ ξ q) →
        floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b) q := by
  obtain ⟨δ₀,hδ,small,purchase⟩:=
    jointPhysicalHaarColumn_signed_tube_before_strength tensor metric basis src cell positive
      L compact μ mass og rg ρ frameBound hρ small B V kB inside onto bought
  exact ⟨δ₀,hδ,small,purchase strength hs⟩


/-- Bound the whole Gaussian covector for every angular scale in the closed
interval. At scale zero the angular point is the original chosen section. -/
private theorem compact_joint_haar_column_upper
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    ∃ M₀>0,∀ a∈Icc 0 ρ,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
      ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀ := by
  classical
  let Θ := NativeMarkSource r cell.d
  let shifts : Set Θ := (fun p:ℝ×Θ => p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ks : IsCompact shifts :=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let K₀ := shifts ×ˢ (H ×ˢ Metric.closedBall (0:JFrame) frameBound)
  have kk : IsCompact K₀ := ks.prod (kH.prod (isCompact_closedBall _ _))
  let fn := jointPhysicalHaarIntegrand tensor metric basis src cell 1
  have atShift (z:Θ×JHost) (hz:z∈K₀) : ContinuousAt fn z := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,shift⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard := by
      rw [one_smul,←shift]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases atZero : a=0
      · simpa only [atZero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm atZero)) (ha.2.trans small)).1 ht
    exact (jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2).2.1
  obtain ⟨bound,cap⟩ := kk.bddAbove_image
    (show ContinuousOn (fun z=>‖fn z‖) K₀ from fun z hz=>(atShift z hz).norm.continuousWithinAt)
  let ν := compactMaterialHaar L μ
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec L μ compact).1
  have nonneg : 0≤ν.real univ := ENNReal.toReal_nonneg
  refine ⟨1+ν.real univ*max bound 0,by positivity,?_⟩
  intro a ha w hw b hb
  let lift : L → Θ×JHost := fun t=>(a • t.val,(w,b))
  have hLift : ∀ t, lift t∈K₀ := by
    intro t
    exact ⟨⟨(a,t.val),⟨ha,t.property⟩,rfl⟩,hw,
      by simpa only [Metric.mem_closedBall,dist_zero_right] using hb⟩
  have liftCont : Continuous lift :=
    (continuous_const.smul continuous_subtype_val).prodMk continuous_const
  have cf : Continuous (fun t=>fn (lift t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp' (f := lift) (x := t) (atShift _ (hLift t)) liftCont.continuousAt
  have ih : Integrable (fun t=>fn (lift t)) ν := by
    rw [←integrableOn_univ]
    exact cf.continuousOn.integrableOn_compact isCompact_univ
  have same (t:L) :
      jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b))=fn (lift t) := by
    simp only [fn,lift,jointPhysicalHaarIntegrand,one_smul]
  change ‖∫ t:L,jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b)) ∂ν‖≤_
  simp_rw [same]
  calc
    ‖∫ t:L,fn (lift t) ∂ν‖ ≤ ∫ t:L,‖fn (lift t)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _:L,max bound 0 ∂ν :=
      integral_mono ih.norm (integrable_const _) (fun t=>
        (cap ⟨lift t,hLift t,rfl⟩).trans (le_max_left _ _))
    _ = ν.real univ*max bound 0 := by simp only [integral_const,smul_eq_mul]
    _ ≤ 1+ν.real univ*max bound 0 := by linarith


/-- A single whole-row perturbation radius and coefficient norm cover all
angular scales, including the center, before the scale is chosen. -/
theorem jointPhysicalHaarColumn_uniform_scale_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ M₀>0,
      (∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 ρ,∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k (jointPhysicalHaarColumn tensor metric basis src cell a L μ) (w,b)‖≤price := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨M₀,hM,bound⟩ := compact_joint_haar_column_upper tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,M₀,hM,fun v hv w close b hb a ha=>
    bound a ha w (contain v hv w close) b hb,?_⟩
  intro J
  let nearRaw : Set JRaw := ⋃ v:V,Metric.ball (v:JRaw) ρ
  have on : IsOpen nearRaw := isOpen_iUnion fun _=>Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w=>w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  let W : Set JHost := {z | z.1∈nearRaw ∧ Surjective z.1.2.1}
  have ow : IsOpen W := (on.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  let K₀ := H ×ˢ Metric.closedBall (0:JFrame) frameBound
  have kk : IsCompact K₀ := kH.prod (isCompact_closedBall _ _)
  have kw : K₀⊆W := by
    intro z hz
    obtain ⟨v,hv,close⟩ := («near» z.1 hz.1).2
    exact ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr close⟩,(«near» z.1 hz.1).1⟩
  let Θ:=NativeMarkSource r cell.d
  let Base:=ℝ×JHost
  let raw:Base×Θ→JRaw:=fun p=>p.1.2.1
  let pt:Base×Θ→JRaw×Θ:=fun p=>(raw p,cell.sectionPoint (raw p)+p.1.1 • p.2)
  let base:Set (Base×Θ):={p | p.1.2∈W}
  let G:Set (Base×Θ):=base∩pt ⁻¹' cell.guard
  have openBase:IsOpen base:=ow.preimage (continuous_snd.comp continuous_fst)
  have ok(w:JHost)(hw:w∈W):cell.works tensor metric basis src μ L w.1:=by
    obtain ⟨v,insideV⟩:=mem_iUnion.mp hw.1
    exact bought v.val v.property w.1 (Metric.mem_ball.mp insideV).le
  have sraw:ContDiff ℝ ∞ raw:=contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have sec:ContDiffOn ℝ ∞ (fun p:Base×Θ=>cell.sectionPoint (raw p)) base:=by
    intro p hp
    exact ((ok _ hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have ptReg:ContDiffOn ℝ ∞ pt base:=sraw.contDiffOn.prodMk
    (sec.add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul contDiffOn_snd))
  have openG:IsOpen G:=ptReg.continuousOn.isOpen_inter_preimage openBase og
  let U:Set Base:={z|z.2∈W ∧ ∀t∈L,(z,t)∈G}
  have opened:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have sub:({z}:Set Base)×ˢL⊆G:=by rintro ⟨_,t⟩ ⟨rfl,ht⟩; exact hz.2 t ht
    obtain ⟨V₀,V₁,oV,_,center,support,within⟩:=
      generalized_tube_lemma isCompact_singleton compact openG sub
    filter_upwards [(ow.preimage continuous_snd).mem_nhds hz.1,oV.mem_nhds (center (mem_singleton z))]
      with q hq inV
    exact ⟨hq,fun t ht=>within ⟨inV,support ht⟩⟩
  let shell:Set Base:=Icc 0 ρ ×ˢ K₀
  have admissible:shell⊆U:=by
    intro z hz
    have good:=ok z.2 (kw hz.2)
    refine ⟨kw hz.2,fun t ht=>⟨kw hz.2,?_⟩⟩
    change (z.2.1,cell.sectionPoint z.2.1+z.1 • t)∈cell.guard
    by_cases zero:z.1=0
    · simpa only [zero,zero_smul,add_zero] using good.1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=good
      exact (fiber z.1 (lt_of_le_of_ne hz.1.1 (Ne.symm zero)) (hz.1.2.trans small)).1 ht
  let F:Base→JDual:=fun z=>jointPhysicalHaarColumn tensor metric basis src cell z.1 L μ z.2
  have regular:ContDiffOn ℝ ∞ F U:=jointPhysicalHaarColumn_scale_smooth tensor metric basis src cell
    positive L compact μ U opened og rg (fun z hz=>hz.1.2) (fun z hz=>ok z.2 hz.1)
    (fun z hz t ht=>(hz.2 t ht).2)
  have sliceJet(k:ℕ):ContinuousOn (fun z:Base=>iteratedFDeriv ℝ k (fun q=>F (z.1,q)) z.2) U:=by
    let inc:=ContinuousLinearMap.inr ℝ ℝ JHost
    let pull : (Base [×k]→L[ℝ] JDual) →L[ℝ] (JHost [×k]→L[ℝ] JDual) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k=>inc)
    have full:ContinuousOn (fun z:Base=>pull (iteratedFDeriv ℝ k F z)) U:=
      pull.continuous.comp_continuousOn (fun z hz=>
        ((regular.contDiffAt (opened.mem_nhds hz)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    apply full.congr
    intro z hz
    let base₀:Base:=(z.1,0)
    let shifted:=fun w:Base=>F (base₀+w)
    let zone:Set Base:=(fun w:Base=>base₀+w) ⁻¹' U
    have op:IsOpen zone:=opened.preimage (continuous_const.add continuous_id)
    have sh:ContDiffOn ℝ ∞ shifted zone:=regular.comp (contDiffOn_const.add contDiffOn_id) (fun _ h=>h)
    have domain:IsOpen (inc ⁻¹' zone):=op.preimage inc.continuous
    have path(q:JHost):base₀+inc q=(z.1,q):=by simp [inc,base₀]
    have atZ:inc z.2∈zone:=by change base₀+inc z.2∈U; rwa [path]
    have rule:=inc.iteratedFDerivWithin_comp_right sh op.uniqueDiffOn domain.uniqueDiffOn atZ
      (i:=k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k domain atZ,
      iteratedFDerivWithin_of_isOpen k op atZ] at rule
    have same:(fun q=>F (z.1,q))=shifted ∘ inc:=funext fun q=>congrArg F (path q).symm
    rw [same,rule]
    change (iteratedFDeriv ℝ k (fun q=>F (base₀+q)) (inc z.2)).compContinuousLinearMap
      (fun _=>inc)=_
    rw [iteratedFDeriv_comp_add_left,path] <;> rfl
  have kShell:IsCompact shell:=isCompact_Icc.prod kk
  have each(k:ℕ):∃ B₀>0,∀z∈shell,‖iteratedFDeriv ℝ k (fun q=>F (z.1,q)) z.2‖≤B₀:=by
    obtain ⟨c,cap⟩:=kShell.exists_bound_of_continuousOn ((sliceJet k).mono admissible)
    exact ⟨max c 1,zero_lt_one.trans_le (le_max_right _ _),fun z hz=>(cap z hz).trans (le_max_left _ _)⟩
  choose fee positiveFee cap using each
  let price:=∑k∈Finset.range (J+1),fee k
  have term {k:ℕ} (hk:k≤J):fee k≤price:=Finset.single_le_sum
    (fun j _=>(positiveFee j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨price,(positiveFee 0).trans_le (term (Nat.zero_le _)),?_⟩
  intro a ha v hv w hw frame boundFrame k hk
  exact (cap k (a,(w,frame)) ⟨ha,contain v hv w hw,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using boundFrame⟩).trans (term hk)

/-- At a prescribed displacement, project the uniform tube price. -/
theorem jointPhysicalHaarColumn_upper_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ M₀>0,
      (∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀) ∧
      ∀ a∈Ioc 0 ρ,∀ J:ℕ,∃ price>0,∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k (jointPhysicalHaarColumn tensor metric basis src cell a L μ) (w,b)‖≤price := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨M₀,hM,bound⟩ := compact_joint_haar_column_upper tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,M₀,hM,fun v hv w close b hb a ha=>
    bound a ha w (contain v hv w close) b hb,?_⟩
  intro a ha J
  let nearRaw : Set JRaw := ⋃ v:V,Metric.ball (v:JRaw) ρ
  have on : IsOpen nearRaw := isOpen_iUnion fun _=>Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w=>w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  let W : Set JHost := {z | z.1∈nearRaw ∧ Surjective z.1.2.1}
  have ow : IsOpen W := (on.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  let K₀ := H ×ˢ Metric.closedBall (0:JFrame) frameBound
  have kk : IsCompact K₀ := kH.prod (isCompact_closedBall _ _)
  have kw : K₀⊆W := by
    intro z hz
    obtain ⟨v,hv,close⟩ := («near» z.1 hz.1).2
    exact ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr close⟩,(«near» z.1 hz.1).1⟩
  let columnAt := jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have reg : ContDiffOn ℝ ∞ columnAt W := by
    apply jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha.1 (ha.2.trans small)
      L compact μ W ow og rg (fun z hz=>hz.2)
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz.1
    exact bought v.val v.property z.1 (Metric.mem_ball.mp hv).le
  obtain ⟨price,hp,allJets⟩ := compactChartFiniteOrders J (fun _:Unit=>columnAt)
    (fun _=>K₀) (fun _=>W) (fun _=>kk) (fun _=>ow) (fun _=>kw) (fun _=>reg.of_le (by simp))
  refine ⟨price,hp,?_⟩
  intro v hv w close b hb k hk
  exact allJets () k hk (w,b)
    ⟨contain v hv w close,by simpa only [Metric.mem_closedBall,dist_zero_right] using hb⟩



/-- The original Hessian has one positive quadratic floor on the compact
raw tube. Its complete Gaussian parameters have finite joint prices on
that same tube. The floor and tube precede all derivative orders and all
angular sampling scales. Empty parameter bodies and dimension zero use
the same statement. -/
private theorem compact_joint_gaussian_raw
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    let raw := jointPhysicalGaussianRaw tensor metric basis src cell
    ∃ «λ»>0,
      (∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
        ∀ u:Model,«λ»*‖u‖^2≤(raw (a • t,(w,b))).2.1 u u) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k raw (a • t,(w,b))‖≤price := by
  classical
  intro raw
  let Θ := NativeMarkSource r cell.d
  let offsets : Set Θ := (fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ko : IsCompact offsets :=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames : Set JFrame := Metric.closedBall 0 frameBound
  let V : Set (Θ×JHost) := offsets ×ˢ (H ×ˢ frames)
  have kv : IsCompact V := ko.prod (kH.prod (isCompact_closedBall _ _))
  have atV (z:Θ×JHost) (hz:z∈V) :
      ContDiffAt ℝ ∞ raw z ∧ ∀ u:Model,u≠0 → 0<(raw z).2.1 u u := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+z.1)∈cell.guard := by
      rw [←off]
      by_cases az:a=0
      · simpa only [az,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm az)) (ha.2.trans small)).1 ht
    exact jointPhysicalGaussianRaw_paid tensor metric basis src cell positive L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2
  let sphereBody := V ×ˢ Metric.sphere (0:Model) 1
  have ks : IsCompact sphereBody := kv.prod (isCompact_sphere _ _)
  have cr : ContinuousOn raw V := fun z hz=>(atV z hz).1.continuousAt.continuousWithinAt
  have form : ContinuousOn (fun q:(Θ×JHost)×Model=>(raw q.1).2.1) sphereBody :=
    cr.snd.fst.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have cont : ContinuousOn (fun q:(Θ×JHost)×Model=>(raw q.1).2.1 q.2 q.2) sphereBody :=
    (form.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨«λ»,«hλ»,unit⟩ := ks.exists_forall_le' cont (a:=0) (by
    intro q hq
    apply (atV q.1 hq.1).2 q.2
    intro zero
    have h := hq.2
    simpa [zero] using h)
  have floor (p:Θ×JHost) (hp:p∈V) (y:Model) : «λ»*‖y‖^2≤(raw p).2.1 y y := by
    by_cases z:y=0
    · simp [z]
    have pos := norm_pos_iff.mpr z
    let u := ‖y‖⁻¹ • y
    have nu : ‖u‖=1 := by
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
    have read := unit (p,u) ⟨hp,by simpa [Metric.mem_sphere,dist_zero_right] using nu⟩
    have recover : ‖y‖ • u=y := by simp [u,smul_smul,pos.ne']
    have scale : (raw p).2.1 y y=‖y‖^2*(raw p).2.1 u u := by
      calc _ = (raw p).2.1 (‖y‖ • u) (‖y‖ • u) := by rw [recover]
           _ = _ := by simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul];ring
    rw [scale,mul_comm «λ»]
    exact mul_le_mul_of_nonneg_left read (sq_nonneg _)
  have placed (a:ℝ) (ha:a∈Icc 0 ρ) (t:Θ) (ht:t∈L) (w:JRaw) (hw:w∈H)
      (b:JFrame) (hb:‖b‖≤frameBound) : (a • t,(w,b))∈V :=
    ⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,by simpa only [Metric.mem_closedBall,dist_zero_right] using hb⟩
  refine ⟨«λ»,«hλ»,fun a ha t ht w hw b hb=>floor _ (placed a ha t ht w hw b hb),?_⟩
  intro J
  have each (k:ℕ) : ∃ fee>0,∀ p∈V,‖iteratedFDeriv ℝ k raw p‖≤fee := by
    have continuous : ContinuousOn (iteratedFDeriv ℝ k raw) V := fun p hp=>
      ((atV p hp).1.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,bound⟩ := kv.exists_bound_of_continuousOn continuous
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),
      fun p hp=>(bound p hp).trans (le_max_left _ _)⟩
  choose fee pos bounds using each
  let price := ∑ k∈Finset.range (J+1),fee k
  have term {k:ℕ} (hk:k≤J) : fee k≤price :=
    Finset.single_le_sum (fun j _=>(pos j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨price,(pos 0).trans_le (term (Nat.zero_le J)),?_⟩
  intro a ha t ht w hw b hb k hk
  exact (bounds k _ (placed a ha t ht w hw b hb)).trans (term hk)

/-- A smaller closed neighborhood of the original nominal compact set
pays the pointwise Gaussian Hessian and all full joint derivatives,
without using a later selected coefficient record's floor. -/
theorem jointPhysicalGaussianRaw_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    let raw := jointPhysicalGaussianRaw tensor metric basis src cell
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ «λ»>0,
      (∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,∀ t∈L,∀ u:Model,«λ»*‖u‖^2≤(raw (a • t,(w,b))).2.1 u u) ∧
      ∀ J:ℕ,∃ price>0,∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ a∈Icc 0 ρ,∀ t∈L,∀ k≤J,
          ‖iteratedFDeriv ℝ k raw (a • t,(w,b))‖≤price := by
  intro raw
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨«λ»,«hλ»,floor,jets⟩ := compact_joint_gaussian_raw tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,«λ»,«hλ»,?_,?_⟩
  · intro v hv w hw b hb a ha t ht
    exact floor a ha t ht w (contain v hv w hw) b hb
  · intro J
    obtain ⟨price,hp,pay⟩ := jets J
    exact ⟨price,hp,fun v hv w hw b hb a ha t ht k hk=>
      pay a ha t ht w (contain v hv w hw) b hb k hk⟩

#print axioms jointPhysicalGaussianRaw_tube

/-- A joint parameter price becomes a spatial weighted price only after
the complete parameter field has its own weighted jet budget. The
budget includes order zero and every component of that field. -/
theorem weighted_spatial_operator_comp_price {X₁ A₂ B₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (row:X₁→A₂) (op:A₂→B₂) {Ω Z:Set X₁} {U:Set A₂}
    (openΩ:IsOpen Ω) (openU:IsOpen U)
    (sr:ContDiffOn ℝ ∞ row Ω) (so:ContDiffOn ℝ ∞ op U)
    (x:X₁) (hx:x∈Ω) (observed:x∈Z) (inside:row x∈U)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R price:ℝ)
    (rowPrice:WeightedJetBound J v Z row R)
    (outerPrice:∀ l≤J,‖iteratedFDeriv ℝ l op (row x)‖≤price)
    (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (op ∘ row) x‖≤
      (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J := by
  let φ:=fun t:X₁=>x+(v:ℝ) • t
  have smoothφ:ContDiff ℝ ∞ φ:=contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have center:φ 0=x:=by simp [φ]
  have atCenter:(0:X₁)∈φ ⁻¹' Ω:=by
    change φ 0∈Ω
    rwa [center]
  have atOuter:(row ∘ φ) 0∈U:=by simpa only [comp_apply,center] using inside
  have innerSmooth:ContDiffOn ℝ ∞ (row ∘ φ) (φ ⁻¹' Ω):=
    sr.comp smoothφ.contDiffOn (fun _ h=>h)
  have fees (l:ℕ) (hl:l≤k) :
      ‖iteratedFDeriv ℝ l op ((row ∘ φ) 0)‖≤price:=by
    simpa only [comp_apply,center] using outerPrice l (hl.trans hk)
  have bound:=spatial_operator_comp_price (row ∘ φ) op
    (openΩ.preimage smoothφ.continuous) openU innerSmooth so 0 atCenter atOuter J k hk price fees
  let H:=1+((J:ℝ)+1)*R
  have rNonneg:0≤R:=rowPrice.1
  have oneH:1≤H:=by
    dsimp only [H]
    apply le_add_of_nonneg_right
    positivity
  have scaleNonneg:0≤spatialRowJetScale (row ∘ φ) (0:X₁) J:=
    zero_le_one.trans (le_max_left _ _)
  have scale:spatialRowJetScale (row ∘ φ) (0:X₁) J≤H:=by
    apply max_le oneH
    calc
      _≤∑ _l∈Finset.range (J+1),R:=by
        apply Finset.sum_le_sum
        intro l hl
        exact bounded_material_dilated_jet row observed rowPrice l
          (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
      _=((J:ℝ)+1)*R:=by simp [nsmul_eq_mul]
      _≤H:=le_add_of_nonneg_left zero_le_one
  have pNonneg:0≤price:=(norm_nonneg _).trans (outerPrice 0 (Nat.zero_le _))
  have factorial:(k.factorial:ℝ)≤(J.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le hk
  have powers:(spatialRowJetScale (row ∘ φ) (0:X₁) J)^k≤H^J:=
    (pow_le_pow_left₀ scaleNonneg scale k).trans (pow_le_pow_right₀ oneH hk)
  have final:‖iteratedFDeriv ℝ k (fun t:X₁=>(op ∘ row) (x+(v:ℝ) • t)) 0‖≤
      (J.factorial:ℝ)*price*H^J:=
    bound.trans (mul_le_mul (mul_le_mul_of_nonneg_right factorial pNonneg) powers
      (pow_nonneg scaleNonneg _) (mul_nonneg (Nat.cast_nonneg _) pNonneg))
  rwa [norm_material_dilated_jet] at final

/-- The host contains the actual full row, its actual spatial derivative
and the same ambient normal frame. Only the material stem is frozen. -/
def frozen_mean_host (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (z:Model) : JHost :=
  (frozen_mean_jet N₀ stem z,N₀.frame z)

theorem frozen_mean_host_smooth (N₀:NormalMeanChart Fibre h F e σ) (stem:A) :
    ContDiffOn ℝ ∞ (frozen_mean_host N₀ stem) N₀.domain :=
  (frozen_mean_jet_smooth N₀ stem).prodMk N₀.frameSmooth


/-- A separately purchased derivative-row budget enters the original
host directly. In particular an early bound for that field is retained
without replacing it by a quotient of a later observation width. -/
theorem frozen_mean_host_weighted_of_jet (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R R₁ S:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (derivativePrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v Z (frozen_mean_host N₀ stem)
      (max (max ‖stem‖ (max R R₁)) S) := by
  have derivativeSmooth:=N₀.rowSmooth.fderiv_of_isOpen N₀.openDomain (m:=∞) (by simp)
  have pairPaid:=weighted_jet_pair N₀.row (fderiv ℝ N₀.row) N₀.openDomain
    N₀.rowSmooth derivativeSmooth inside v J rowPrice derivativePrice
  have rawPaid:=weighted_jet_pair (fun _ : Model=>stem)
    (fun z=>(N₀.row z,fderiv ℝ N₀.row z)) N₀.openDomain
    contDiffOn_const (N₀.rowSmooth.prodMk derivativeSmooth) inside v J
    (weighted_jet_constant stem Z v J) pairPaid
  exact weighted_jet_pair (frozen_mean_jet N₀ stem) N₀.frame N₀.openDomain
    (frozen_mean_jet_smooth N₀ stem) N₀.frameSmooth inside v J rawPaid framePrice



/-- The early joint Gaussian fee becomes a spatial fee through the
actual row, derivative row and ambient frame of the chosen chart.
The fixed angular displacement and stem are charged at order zero;
the positive spatial orders use their actual constant derivatives. -/
theorem jointPhysicalGaussianRaw_from_spatial_jet
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (θ:NativeMarkSource r cell.d)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R R₁ S price:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (x:Model) (hx:x∈Z) (rawIn:frozen_mean_jet N₀ stem x∈O)
    (guard:(frozen_mean_jet N₀ stem x,cell.sectionPoint (frozen_mean_jet N₀ stem x)+θ)∈cell.guard)
    (outerPrice:∀ k≤J,‖iteratedFDeriv ℝ k (jointPhysicalGaussianRaw tensor metric basis src cell)
      (θ,frozen_mean_host N₀ stem x)‖≤price) (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun z=>jointPhysicalGaussianRaw tensor metric basis src cell (θ,frozen_mean_host N₀ stem z)) x‖≤
      (J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max ‖θ‖ (max (max ‖stem‖ (max R R₁)) S))^J := by
  let U:Set (NativeMarkSource r cell.d × JHost):=
    {p | p.2.1∈O ∧ (p.2.1,cell.sectionPoint p.2.1+p.1)∈cell.guard}
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain tensor metric basis src cell
    positive L μ og rg O opened onto bought
  let host:=fun z:Model=>(θ,frozen_mean_host N₀ stem z)
  have smooth:ContDiffOn ℝ ∞ host N₀.domain:=
    contDiffOn_const.prodMk (frozen_mean_host_smooth N₀ stem)
  have hostPrice:WeightedJetBound J v Z host
      (max ‖θ‖ (max (max ‖stem‖ (max R R₁)) S)):=
    weighted_jet_pair (fun _:Model=>θ) (frozen_mean_host N₀ stem) N₀.openDomain
      contDiffOn_const (frozen_mean_host_smooth N₀ stem) inside v J
      (weighted_jet_constant θ Z v J)
      (frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPrice jetPrice framePrice)
  exact weighted_spatial_operator_comp_price host (jointPhysicalGaussianRaw tensor metric basis src cell)
    N₀.openDomain openU smooth smoothU x (inside hx) hx ⟨rawIn,guard⟩
    v J _ price hostPrice outerPrice k hk

#print axioms jointPhysicalGaussianRaw_from_spatial_jet


/-- Pulling a weighted jet table back through a contraction preserves
its price, including order zero. No cardinality or dimension factor is
introduced by the two material-coordinate projections. -/
theorem weighted_jet_precompose_contraction {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (P:X₀→L[ℝ]Y₀) (normP:‖P‖≤1) (f:Y₀→Z₀)
    {Ω B:Set Y₀} {K:Set X₀} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ f Ω)
    (inside:B⊆Ω) (maps:MapsTo P K B) (v:{t:ℝ // 0<t}) (J:ℕ) {R:ℝ}
    (paid:WeightedJetBound J v B f R) :
    WeightedJetBound J v K (f ∘ P) R := by
  refine ⟨paid.1,?_⟩
  intro k hk x hx
  have atB:=maps hx
  have op:IsOpen (P ⁻¹' Ω):=opened.preimage P.continuous
  have inΩ:=inside atB
  have identify:=P.iteratedFDerivWithin_comp_right smooth opened.uniqueDiffOn op.uniqueDiffOn
    inΩ (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k op inΩ,
    iteratedFDerivWithin_of_isOpen k opened inΩ] at identify
  have product : (∏ _i:Fin k,‖P‖)≤1 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (pow_le_one₀ (norm_nonneg P) normP (n:=k))
  have bound:‖iteratedFDeriv ℝ k (f ∘ P) x‖≤‖iteratedFDeriv ℝ k f (P x)‖:=by
    rw [identify]
    exact ((iteratedFDeriv ℝ k f (P x)).norm_compContinuousLinearMap_le (fun _=>P)).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left product (norm_nonneg (iteratedFDeriv ℝ k f (P x))))
  exact (mul_le_mul_of_nonneg_left bound (pow_nonneg v.property.le _)).trans (paid.2 k hk _ atB)

/-- The linear angular map has only its value and first derivative to
pay. All higher derivatives vanish, while a material width at most one
does not enlarge the first derivative. -/
theorem weighted_jet_linear_map {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (P:X₀→L[ℝ]Y₀) (K:Set X₀) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) (value operator:ℝ) (hvalue:0≤value)
    (point:∀ x∈K,‖P x‖≤value) (normP:‖P‖≤operator) :
    WeightedJetBound J v K P (max value operator) := by
  refine ⟨hvalue.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  rcases k with _|k
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (point x hx).trans (le_max_left _ _)
  rcases k with _|k
  · rw [norm_iteratedFDeriv_one,P.fderiv,pow_one]
    exact (mul_le_of_le_one_left (norm_nonneg P) small).trans
      (normP.trans (le_max_right _ _))
  · have derivative:fderiv ℝ (P:X₀→Y₀)=(fun _=>P):=funext fun z=>P.fderiv
    have zero:‖iteratedFDeriv ℝ (k+1+1) (P:X₀→Y₀) x‖=0:=by
      rw [←norm_iteratedFDeriv_fderiv,derivative,iteratedFDeriv_succ_const]
      exact norm_zero
    simpa only [zero,mul_zero] using (hvalue.trans (le_max_left value operator))

/-- Material width is a separate variable. The full original Gaussian
host depends on the angle and spatial point through exactly these two
maps, and is independent of that width coordinate. -/
def frozen_mean_joint_host {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (a:ℝ)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) (p:Θ×(ℝ×Model)) :
    NativeMarkSource r cell.d × JHost :=
  (a • project p.1,frozen_mean_host N₀ stem p.2.2)

theorem frozen_mean_joint_host_smooth {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (a:ℝ)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) :
    ContDiffOn ℝ ∞ (frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      {p:Θ×(ℝ×Model) | p.2.2∈N₀.domain} := by
  have angle:ContDiff ℝ ∞ (fun p:Θ×(ℝ×Model)=>a • project p.1):=
    (project.contDiff.comp contDiff_fst).const_smul a
  exact angle.contDiffOn.prodMk
    ((frozen_mean_host_smooth N₀ stem).comp (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun _ h=>h))

/-- Both angle and observer derivatives are taken before evaluating a
particular mark. The constant price uses the original angular radius
and the actual full row, derivative-row and frame prices. -/
theorem frozen_mean_joint_host_weighted {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) (radius a angularBound:ℝ)
    (ha:a∈Icc 0 radius) (hangular:0≤angularBound)
    (Kθ:Set Θ) (angleBound:∀ θ∈Kθ,‖θ‖≤angularBound)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) {R R₁ S:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈Kθ ∧ p.2.2∈Z}
      (frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      (max (radius*‖project‖*max angularBound 1) (max (max ‖stem‖ (max R R₁)) S)) := by
  let domain:Set (Θ×(ℝ×Model)) := {p | p.2.2∈N₀.domain}
  let K:Set (Θ×(ℝ×Model)) := {p | p.1∈Kθ ∧ p.2.2∈Z}
  let spatial:(Θ×(ℝ×Model))→L[ℝ]Model :=
    (ContinuousLinearMap.snd ℝ ℝ Model).comp (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  have spatialNorm:‖spatial‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.2.2‖≤1*‖p‖
    rw [one_mul]
    exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans
      (le_max_right ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖))
  have inDomain:K⊆domain:=fun _ hp=>inside hp.2
  have op:IsOpen domain:=N₀.openDomain.preimage spatial.continuous
  have nativePrice:=frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPrice jetPrice framePrice
  have lifted:=weighted_jet_precompose_contraction (K:=K) spatial spatialNorm (frozen_mean_host N₀ stem)
    N₀.openDomain (frozen_mean_host_smooth N₀ stem) inside (fun _ hp=>hp.2) v J nativePrice
  let angular:(Θ×(ℝ×Model))→L[ℝ]NativeMarkSource r cell.d :=
    a • project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))
  let angularPrice:=radius*‖project‖*max angularBound 1
  have hr:0≤radius:=ha.1.trans ha.2
  have pricePos:0≤angularPrice:=by dsimp only [angularPrice];positivity
  have projectNorm:‖project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖≤‖project‖:=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_fst_le ℝ Θ (ℝ×Model)) (norm_nonneg project))
  have normAngular:‖angular‖≤angularPrice:=by
    calc ‖angular‖=a*‖project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖:=by
           change ‖a • project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖=_
           rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
         _≤radius*‖project‖:=mul_le_mul ha.2 projectNorm (norm_nonneg _) hr
         _≤angularPrice:=by
           simpa only [angularPrice,mul_one] using
             mul_le_mul_of_nonneg_left (le_max_right angularBound 1) (mul_nonneg hr (norm_nonneg project))
  have value (p:Θ×(ℝ×Model)) (hp:p∈K) : ‖angular p‖≤angularPrice:=by
    calc ‖angular p‖=a*‖project p.1‖:=by
           change ‖a • project p.1‖=_
           rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
         _≤a*(‖project‖*angularBound):=
           mul_le_mul_of_nonneg_left ((project.le_opNorm p.1).trans
             (mul_le_mul_of_nonneg_left (angleBound p.1 hp.1) (norm_nonneg project))) ha.1
         _≤radius*(‖project‖*angularBound):=
           mul_le_mul_of_nonneg_right ha.2 (mul_nonneg (norm_nonneg project) hangular)
         _≤angularPrice:=by
           dsimp only [angularPrice]
           rw [←mul_assoc]
           exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hr (norm_nonneg project))
  have anglePrice:WeightedJetBound J v K angular angularPrice:=by
    simpa only [max_self] using
      weighted_jet_linear_map angular K v small J angularPrice angularPrice pricePos value normAngular
  have smoothLift:ContDiffOn ℝ ∞ (frozen_mean_host N₀ stem ∘ spatial) domain:=
    (frozen_mean_host_smooth N₀ stem).comp spatial.contDiff.contDiffOn (fun _ h=>h)
  exact weighted_jet_pair angular (frozen_mean_host N₀ stem ∘ spatial) op
    angular.contDiff.contDiffOn smoothLift inDomain v J anglePrice lifted


/-- The full joint parameter estimate of the actual Gaussian family.
Both the angular and spatial derivatives are priced before the width
coordinate is evaluated, using the original paid angular guard. -/
theorem jointPhysicalGaussianRaw_from_joint_jet {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d)
    (radius a angularBound:ℝ) (ha:a∈Icc 0 radius) (hangular:0≤angularBound)
    (Kθ:Set Θ) (angleBound:∀ θ∈Kθ,‖θ‖≤angularBound)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) {R R₁ S price:ℝ} (hprice:0≤price)
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (rawIn:∀ z∈Z,frozen_mean_jet N₀ stem z∈O)
    (guard:∀ θ∈Kθ,∀ z∈Z,
      (frozen_mean_jet N₀ stem z,cell.sectionPoint (frozen_mean_jet N₀ stem z)+a • project θ)∈cell.guard)
    (outerPrice:∀ θ∈Kθ,∀ z∈Z,∀ k≤J,
      ‖iteratedFDeriv ℝ k (jointPhysicalGaussianRaw tensor metric basis src cell)
        (a • project θ,frozen_mean_host N₀ stem z)‖≤price) :
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈Kθ ∧ p.2.2∈Z}
      (jointPhysicalGaussianRaw tensor metric basis src cell ∘
        frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (radius*‖project‖*max angularBound 1)
          (max (max ‖stem‖ (max R R₁)) S))^J) := by
  let host:=frozen_mean_joint_host (cell:=cell) N₀ stem a project
  let domain:Set (Θ×(ℝ×Model)) := {p | p.2.2∈N₀.domain}
  have op:IsOpen domain:=N₀.openDomain.preimage (continuous_snd.comp continuous_snd)
  have smooth:ContDiffOn ℝ ∞ host domain:=frozen_mean_joint_host_smooth (cell:=cell) N₀ stem a project
  have hostPrice:=frozen_mean_joint_host_weighted (cell:=cell) N₀ stem project radius a angularBound
    ha hangular Kθ angleBound inside v small J rowPrice jetPrice framePrice
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain tensor metric basis src cell
    positive L μ og rg O opened onto bought
  have budgetPos:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk p hp
  exact weighted_spatial_operator_comp_price host (jointPhysicalGaussianRaw tensor metric basis src cell)
    op openU smooth smoothU p (inside hp.2) hp ⟨rawIn p.2.2 hp.2,guard p.1 hp.1 p.2.2 hp.2⟩
    v J _ price hostPrice (fun l hl=>outerPrice p.1 hp.1 p.2.2 hp.2 l hl) k hk

#print axioms weighted_jet_precompose_contraction
#print axioms frozen_mean_joint_host_weighted
#print axioms jointPhysicalGaussianRaw_from_joint_jet

/-- The full spatial host contains the frozen stem, actual row, actual
row derivative and actual normal frame. The one-width derivative loss
is retained instead of identifying parameter jets with spatial jets. -/
theorem frozen_mean_host_weighted_jets (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R S:ℝ}
    (rowPrice:WeightedJetBound (J+1) v Z N₀.row R)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v Z (frozen_mean_host N₀ stem)
      (max (max ‖stem‖ (max R (R/(v:ℝ)))) S) := by
  have rowPaid:WeightedJetBound J v Z N₀.row R :=
    ⟨rowPrice.1,fun k hk=>rowPrice.2 k (hk.trans (Nat.le_succ J))⟩
  exact frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPaid
    (weighted_jet_fderiv N₀.row Z v J rowPrice) framePrice

/-- The complete actual physical column receives the chain-rule cost.
Smoothness of the outer Haar integral is proved from the original paid
cell; spatial derivatives come from the actual host's separate budget. -/
theorem jointPhysicalHaarColumn_weighted_spatial_price
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (x:Model) (hx:x∈N₀.domain) {Z:Set Model} (observed:x∈Z)
    (within:frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (hostPrice price:ℝ)
    (hostJets:WeightedJetBound J v Z (frozen_mean_host N₀ stem) hostPrice)
    (columnJets:∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price)
    (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z)) x‖≤
        (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*hostPrice)^J := by
  have smooth:=jointPhysicalHaarColumn_smooth tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought
  exact weighted_spatial_operator_comp_price (frozen_mean_host N₀ stem)
    (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
    N₀.openDomain opened (frozen_mean_host_smooth N₀ stem) smooth x hx observed within
    v J hostPrice price hostJets columnJets k hk



/-- Consume the complete row and frame budgets in the actual complete
Haar column. All orders use the same original cell, law, angular scale,
stem and observation set. -/
theorem jointPhysicalHaarColumn_from_spatial_row_frame
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain)
    (within:∀ x∈Z,frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R S price:ℝ) (hprice:0≤price)
    (rowPrice:WeightedJetBound (J+1) v Z N₀.row R)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (columnJets:∀ x∈Z,∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price) :
    WeightedJetBound J v Z
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (max ‖stem‖ (max R (R/(v:ℝ)))) S)^J) := by
  have hostPrice:=frozen_mean_host_weighted_jets N₀ stem inside v J rowPrice framePrice
  have nonneg:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  exact jointPhysicalHaarColumn_weighted_spatial_price tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought N₀ stem x (inside hx)
    hx (within x hx) v J _ price hostPrice (columnJets x hx) k hk


/-- Apply the actual complete-column chain rule after the row,
derivative row and frame have each been paid at the same scale. -/
theorem jointPhysicalHaarColumn_from_spatial_jet
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain)
    (within:∀ x∈Z,frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hprice:0≤price)
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (derivativePrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (columnJets:∀ x∈Z,∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price) :
    WeightedJetBound J v Z
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) := by
  have hostPrice:=frozen_mean_host_weighted_of_jet N₀ stem inside v J
    rowPrice derivativePrice framePrice
  have nonneg:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  exact jointPhysicalHaarColumn_weighted_spatial_price tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought N₀ stem x (inside hx)
    hx (within x hx) v J _ price hostPrice (columnJets x hx) k hk

#print axioms weighted_spatial_operator_comp_price
#print axioms jointPhysicalHaarColumn_weighted_spatial_price
#print axioms frozen_mean_host_weighted_jets
#print axioms frozen_mean_host_weighted_of_jet
#print axioms jointPhysicalHaarColumn_from_spatial_jet
#print axioms jointPhysicalHaarColumn_from_spatial_row_frame


/-- The frozen anchor does not contribute to the spatial oscillation.
All three actual variable fields remain in the same full host. -/
theorem frozen_mean_host_sub_norm_le
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (y₀ z:Model) {η:ℝ}
    (nonneg:0≤η) (row:‖N₀.row z-N₀.row y₀‖≤η)
    (derivative:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frame:‖N₀.frame z-N₀.frame y₀‖≤η) :
    ‖frozen_mean_host N₀ stem z-frozen_mean_host N₀ stem y₀‖≤η := by
  change max (max ‖stem-stem‖
    (max ‖N₀.row z-N₀.row y₀‖ ‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖))
    ‖N₀.frame z-N₀.frame y₀‖≤η
  rw [sub_self,norm_zero]
  exact max_le (max_le nonneg (max_le row derivative)) frame

/-- Use the paid joint first derivative on the actual convex host box.
Small changes of the original row, its derivative and the full normal
frame give small changes of the complete original Haar covector. -/
theorem jointPhysicalHaarColumn_frozen_oscillation
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (convex:Convex ℝ O)
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ u∈O,Surjective u.1.2.1)
    (bought:∀ u∈O,cell.works tensor metric basis src μ L u.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (y₀ z:Model)
    (atBase:frozen_mean_host N₀ stem y₀∈O)
    (atPoint:frozen_mean_host N₀ stem z∈O)
    {η price:ℝ} (hη:0≤η) (hprice:0≤price)
    (row:‖N₀.row z-N₀.row y₀‖≤η)
    (derivative:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frame:‖N₀.frame z-N₀.frame y₀‖≤η)
    (paid:∀ u∈O,‖iteratedFDeriv ℝ 1
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ) u‖≤price) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (frozen_mean_host N₀ stem z)-
      jointPhysicalHaarColumn tensor metric basis src cell a L μ (frozen_mean_host N₀ stem y₀)‖≤
        price*η := by
  let column:=jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have regular:ContDiffOn ℝ ∞ column O :=
    jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha small
      L compact μ O opened og rg sur bought
  have derivativePrice (u:JHost) (hu:u∈O) : ‖fderiv ℝ column u‖≤price := by
    simpa only [norm_iteratedFDeriv_one] using paid u hu
  have actual:=convex.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu=>(regular.contDiffAt (opened.mem_nhds hu)).differentiableAt (by simp))
    derivativePrice atBase atPoint
  exact actual.trans (mul_le_mul_of_nonneg_left
    (frozen_mean_host_sub_norm_le N₀ stem y₀ z hη row derivative frame) hprice)

#print axioms frozen_mean_host_sub_norm_le
#print axioms jointPhysicalHaarColumn_frozen_oscillation

/-- The bare stress covector is quadratic in the original angular
covector. Its bound contains no normal-frame gain and no held strength. -/
theorem mixedStressCovector_norm_le (ξ u:StrongDual ℝ Model) :
    ‖mixedStressCovector tensor ξ u‖≤
      ‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖*‖u‖ := by
  let contract:=contractionKernelCovectorOperator tensor.toLinearMap
  change ‖ξ.comp (contract u)‖≤‖contract‖*‖ξ‖*‖u‖
  calc
    ‖ξ.comp (contract u)‖≤‖ξ‖*‖contract u‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖ξ‖*(‖contract‖*‖u‖):=
      mul_le_mul_of_nonneg_left (contract.le_opNorm u) (norm_nonneg _)
    _=‖contract‖*‖ξ‖*‖u‖:=by ring

def bareAngularStressPrice (amplitude:ℝ) : ℝ :=
  1+‖contractionKernelCovectorOperator tensor.toLinearMap‖*amplitude^2

theorem bareAngularStressPrice_pos (amplitude:ℝ) :
    0<bareAngularStressPrice tensor amplitude := by
  dsimp only [bareAngularStressPrice]
  positivity

/-- A paid zeroth Gaussian-frequency bound supplies one early bare
stress price for all of the original angular points. -/
theorem mixedStressCovector_price (amplitude:ℝ) (ξ:StrongDual ℝ Model)
    (bound:‖ξ‖≤amplitude) :
    ‖mixedStressCovector tensor ξ ξ‖≤bareAngularStressPrice tensor amplitude := by
  calc
    ‖mixedStressCovector tensor ξ ξ‖≤
        ‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖*‖ξ‖:=
      mixedStressCovector_norm_le tensor ξ ξ
    _=‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖^2:=by ring
    _≤‖contractionKernelCovectorOperator tensor.toLinearMap‖*amplitude^2:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (norm_nonneg _)
    _≤bareAngularStressPrice tensor amplitude:=by
      dsimp only [bareAngularStressPrice]
      linarith

/-- Separate the original positive Gaussian and ground weight from its
bare angular covector, without changing the selected material column. -/
theorem jointPhysicalHaarIntegrand_factor (a:ℝ) (p:NativeMarkSource r cell.d × JHost) :
    let pt:=(p.2.1,cell.sectionPoint p.2.1+a • p.1)
    let ξ:=src.chart (1,cell.angle pt)
    jointPhysicalHaarIntegrand tensor metric basis src cell a p=
      jointHaarWeight tensor metric basis src cell a p • mixedStressCovector tensor ξ ξ := rfl

/-- Nonnegativity of the actual weight needs no uniform lower singular
value of the frame. Positivity can be purchased after held is chosen. -/
theorem jointHaarWeight_nonnegative
    (a:ℝ) (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    {w:JRaw} (bought:cell.works tensor metric basis src μ L w)
    (t:NativeMarkSource r cell.d) (within:(w,cell.sectionPoint w+a • t)∈cell.guard)
    (frame:JFrame) :
    0≤jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  let pt:=(w,cell.sectionPoint w+a • t)
  let ξ:=src.chart (1,cell.angle pt)
  let H:=markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have physical:=(bought.2.2.2.2.2.2.2.2.2.2.2.1 pt within).1
  have definite:=markHessianForm_definite (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1
  have mass:0<nativeGaussianMass H:=nativeGaussianMass_pos _ definite
  change 0≤nativeGaussianMass H*(1/2:ℝ)*
    (‖jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt 0)‖^2+
      ‖jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt 1)‖^2)
  exact mul_nonneg (mul_nonneg mass.le (by norm_num)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Continuity and integrability are for the same original law on its
original compact body and the same complete covector integrand. -/
theorem jointPhysicalHaarColumn_integrable
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) :
    Integrable (fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame)))
      (compactMaterialHaar L μ) := by
  letI : CompactSpace L:=isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ):=(compactMaterialHaar_spec L μ compact).1
  have continuous:Continuous
      (fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have work:=bought
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
    have within:=(fiber a ha small).1 t.property
    have atPoint:=(jointHaarWeight_paid tensor metric basis src cell positive a L μ og rg
      t.val within onto bought frame).2.1
    let lifted:L→NativeMarkSource r cell.d × JHost:=fun θ=>(θ.val,(w,frame))
    have liftCont:Continuous lifted:=continuous_subtype_val.prodMk continuous_const
    exact ContinuousAt.comp' (f := lifted) (x := t) atPoint liftCont.continuousAt
  rw [←integrableOn_univ]
  exact continuous.continuousOn.integrableOn_compact isCompact_univ

/-- Compare the norm of the complete original Haar column with its own
positive reading. The common ground weight cancels in this relative
estimate, so its constant is fixed before held and before any lower
bound on that weight. -/
theorem jointPhysicalHaarColumn_self_price
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) (q:Fibre) {radius bound:ℝ} (radiusPos:0<radius) (boundNonneg:0≤bound)
    (angular:∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
      ‖mixedStressCovector tensor ξ ξ‖≤bound ∧ radius≤mixedStressCovector tensor ξ ξ q) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖≤
      (bound/radius)*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  let ν:=compactMaterialHaar L μ
  let field:=fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))
  have integrable:Integrable field ν:=
    jointPhysicalHaarColumn_integrable tensor metric basis src cell positive a ha small
      L compact μ og rg onto bought frame
  have compare (t:L) : ‖field t‖≤(bound/radius)*(field t q) := by
    let pt:=(w,cell.sectionPoint w+a • t.val)
    let ξ:=src.chart (1,cell.angle pt)
    let weight:=jointHaarWeight tensor metric basis src cell a (t.val,(w,frame))
    let covector:=mixedStressCovector tensor ξ ξ
    have work:=bought
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
    have weightNonneg:0≤weight:=
      jointHaarWeight_nonnegative tensor metric basis src cell a L μ bought
        t.val ((fiber a ha small).1 t.property) frame
    have bounds:‖covector‖≤bound ∧ radius≤covector q:=angular t.val t.property
    calc
      ‖field t‖=weight*‖covector‖:=by
        change ‖weight • covector‖=_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg weightNonneg]
      _≤weight*bound:=mul_le_mul_of_nonneg_left bounds.1 weightNonneg
      _=(bound/radius)*(weight*radius):=by field_simp [radiusPos.ne'] <;> ring
      _≤(bound/radius)*(weight*covector q):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bounds.2 weightNonneg)
          (div_nonneg boundNonneg radiusPos.le)
      _=(bound/radius)*(field t q):=rfl
  have scalarIntegrable:Integrable (fun t:L=>(bound/radius)*(field t q)) ν:=
    ((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp integrable).const_mul _
  calc
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖=
        ‖∫ t,field t ∂ν‖:=rfl
    _≤∫ t,‖field t‖ ∂ν:=norm_integral_le_integral_norm _
    _≤∫ t,(bound/radius)*(field t q) ∂ν:=integral_mono integrable.norm scalarIntegrable compare
    _=(bound/radius)*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q:=by
      change (∫ t,(bound/radius)*(field t q) ∂ν)=(bound/radius)*((∫ t,field t ∂ν) q)
      rw [integral_const_mul,ContinuousLinearMap.integral_apply integrable]

/-- The same relative column estimate can be bought directly from the
early frequency bound of the original Gaussian template. -/
theorem jointPhysicalHaarColumn_self_price_of_frequency
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) (q:Fibre) {radius amplitude:ℝ} (radiusPos:0<radius)
    (angular:∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
      ‖ξ‖≤amplitude ∧ radius≤mixedStressCovector tensor ξ ξ q) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖≤
      (bareAngularStressPrice tensor amplitude/radius)*
        jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  apply jointPhysicalHaarColumn_self_price tensor metric basis src cell positive a ha small
    L compact μ og rg onto bought frame q radiusPos (bareAngularStressPrice_pos tensor amplitude).le
  intro t ht
  exact ⟨mixedStressCovector_price tensor amplitude _ (angular t ht).1,(angular t ht).2⟩


/-- The original right covector in the complete frame coordinates,
before applying the actual physical frame. -/
def jointPhysicalRightLift (C:Fibre→L[ℝ]JOut)
    (ξ u:StrongDual ℝ Model) : JOut :=
  (InnerProductSpace.toDual ℝ JOut).symm
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u))

theorem jointPhysicalGround_eq_lift (C:Fibre→L[ℝ]JOut) (frame:JFrame)
    (ξ u:StrongDual ℝ Model) :
    jointPhysicalGround tensor metric C frame ξ u=
      frame (jointPhysicalRightLift tensor metric C ξ u) := rfl

/-- Only the two actual Gaussian grounds need survive. The ordinary
part of the complete frame may be singular in this limiting test. -/
theorem jointHaarWeight_pos_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (a:ℝ) (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    {w:JRaw} (bought:cell.works tensor metric basis src μ L w)
    (t:NativeMarkSource r cell.d) (within:(w,cell.sectionPoint w+a • t)∈cell.guard)
    (W:JOut→L[ℝ]WeakSpace) (frame:JFrame)
    (preserves:∀ v:JOut,‖W v‖≤‖frame v‖)
    (seen:∃ i:Fin 2,let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    0<jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  let pt:=(w,cell.sectionPoint w+a • t)
  let ξ:=src.chart (1,cell.angle pt)
  let ground:=fun i:Fin 2=>jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt i)
  let H:=markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have physical:=(bought.2.2.2.2.2.2.2.2.2.2.2.1 pt within).1
  have definite:=markHessianForm_definite (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1
  have mass:0<nativeGaussianMass H:=nativeGaussianMass_pos _ definite
  obtain ⟨i,visible⟩:=seen
  have speed:0<‖ground i‖:=
    (norm_pos_iff.mpr visible).trans_le
      (preserves (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i)))
  have energy:0<‖ground 0‖^2+‖ground 1‖^2:=by
    have square:0<‖ground i‖^2:=pow_pos speed 2
    fin_cases i <;> nlinarith only [square,sq_nonneg ‖ground 0‖,sq_nonneg ‖ground 1‖]
  change 0<nativeGaussianMass H*(1/2:ℝ)*(‖ground 0‖^2+‖ground 1‖^2)
  exact mul_pos (mul_pos mass (by norm_num)) energy

/-- Compactness is taken over the genuine weak-preserving frame family.
The positive fee is chosen before every frame and every held strength;
no inverse lower bound for the ordinary coordinates is present. -/
theorem compact_joint_signed_weight_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ frameBound:ℝ) (small:ρ≤cell.scale)
    (H:Set JRaw) (kH:IsCompact H) (onto:∀ w∈H,Surjective w.2.1)
    (bought:∀ w∈H,cell.works tensor metric basis src μ L w)
    (W:JOut→L[ℝ]WeakSpace)
    (seen:∀ w∈H,∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    ∃ «λ₀»>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ frame:JFrame,‖frame‖≤frameBound →
      (∀ v:JOut,‖W v‖≤‖frame v‖) →
      «λ₀»≤jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  classical
  let Θ:=NativeMarkSource r cell.d
  let offsets:Set Θ:=(fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ×ˢL)
  have ko:IsCompact offsets:=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames:Set JFrame:={frame|‖frame‖≤frameBound ∧ ∀ v:JOut,‖W v‖≤‖frame v‖}
  let V:=offsets×ˢ(H×ˢframes)
  have kv:IsCompact V:=ko.prod (kH.prod (compact_projection_preserving_frames W frameBound))
  let weight:=jointHaarWeight tensor metric basis src cell 1
  have atV (z:Θ×JHost) (hz:z∈V) : ContinuousAt weight z ∧ 0<weight z:=by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    have work:=bought z.2.1 hz.2.1
    have hit:(z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard:=by
      rw [one_smul,←off]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases zero:a=0
      · simpa only [zero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm zero)) (ha.2.trans small)).1 ht
    have continuous:ContinuousAt weight z:=
      (jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
        z.1 hit (onto _ hz.2.1) work z.2.2).1
    have visible:∃ i:Fin 2,
        let pt:=(z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)
        let ξ:=src.chart (1,cell.angle pt)
        W (jointPhysicalRightLift tensor metric z.2.1.2.1 ξ (cell.right pt i))≠0:=by
      simpa only [one_smul,←off] using seen z.2.1 hz.2.1 a ha t ht
    exact ⟨continuous,jointHaarWeight_pos_of_projected_right tensor metric basis src cell
      1 L μ work z.1 hit W z.2.2 hz.2.2.2 visible⟩
  obtain ⟨«λ₀»,«hλ»,lower⟩:∃ «λ₀»>0,∀ z∈V,«λ₀»≤weight z:=by
    by_cases nonempty:V.Nonempty
    · obtain ⟨z,hz,minimal⟩:=kv.exists_isMinOn nonempty
        (fun p hp=>(atV p hp).1.continuousWithinAt)
      exact ⟨weight z,(atV z hz).2,fun _ hp=>minimal hp⟩
    · exact ⟨1,zero_lt_one,fun z hz=>False.elim (nonempty ⟨z,hz⟩)⟩
  refine ⟨«λ₀»,«hλ»,?_⟩
  intro a ha t ht w hw frame bound preserved
  have member:(a • t,(w,frame))∈V:=⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,bound,preserved⟩
  simpa only [weight,jointHaarWeight,one_smul] using lower _ member

/-- The original Haar column keeps a common strictly positive reading
throughout the purchased raw tube. Its price is independent of the
later ordinary contraction because the same selected right lift is
already seen by the unchanged weak projection. -/
theorem jointPhysicalHaarColumn_signed_tube_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass:0<μ L)
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ frameBound:ℝ) (hρ:0<ρ) (small:ρ≤cell.scale)
    (B V:Set JRaw) (kB:IsCompact B) (inside:V⊆B) (onto:∀ v∈B,Surjective v.2.1)
    (bought:∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤ρ→cell.works tensor metric basis src μ L w)
    (W:JOut→L[ℝ]WeakSpace)
    (seen:∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤ρ→∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ floor>0,∀ v∈V,∀ w:JRaw,_root_.Dist.dist w v≤δ₀ →
      ∀ frame:JFrame,‖frame‖≤frameBound →
      (∀ u:JOut,‖W u‖≤‖frame u‖) → ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
      (∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
        ρ≤sg*mixedStressCovector tensor ξ ξ q) →
      floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contained,raw⟩:=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  have works (w:JRaw) (hw:w∈H) : cell.works tensor metric basis src μ L w:=by
    obtain ⟨v,hv,close⟩:=(raw w hw).2
    exact bought v hv w close.le
  have visibility (w:JRaw) (hw:w∈H) :
      ∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0:=by
    obtain ⟨v,hv,close⟩:=(raw w hw).2
    exact seen v hv w close.le
  obtain ⟨«λ₀»,«hλ»,priced⟩:=compact_joint_signed_weight_of_projected_right
    tensor metric basis src cell positive L compact μ og rg ρ frameBound small H kH
      (fun w hw=>(raw w hw).1) works W visibility
  let ν:=compactMaterialHaar L μ
  letI : CompactSpace L:=isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν:=(compactMaterialHaar_spec L μ compact).1
  have nonzero:0<ν univ:=original_body_mass μ L compact mass
  have massPositive:0<ν.real univ:=ENNReal.toReal_pos nonzero.ne' (measure_ne_top ν univ)
  refine ⟨δ₀,hd,below,«λ₀»*ρ*ν.real univ,mul_pos (mul_pos «hλ» hρ) massPositive,?_⟩
  intro v hv w close frame upper preserved a ha smallScale q sg signed
  have member:=contained v hv w close
  let field:=fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))
  have integrable:Integrable field ν:=
    jointPhysicalHaarColumn_integrable tensor metric basis src cell positive a ha
      (smallScale.trans small) L compact μ og rg (raw w member).1 (works w member) frame
  have compare (t:L) : «λ₀»*ρ≤sg*field t q:=by
    let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t.val))
    let weight:=jointHaarWeight tensor metric basis src cell a (t.val,(w,frame))
    have lower:«λ₀»≤weight:=priced a ⟨ha.le,smallScale⟩ t t.property w member frame upper preserved
    have test:ρ≤sg*mixedStressCovector tensor ξ ξ q:=signed t t.property
    calc
      «λ₀»*ρ≤weight*(sg*mixedStressCovector tensor ξ ξ q):=
        mul_le_mul lower test hρ.le («hλ».le.trans lower)
      _=sg*field t q:=by
        change _=sg*(weight*mixedStressCovector tensor ξ ξ q)
        ring
  have integral:=integral_mono (integrable_const («λ₀»*ρ))
    (((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp integrable).const_mul sg) compare
  change «λ₀»*ρ*ν.real univ≤sg*(∫ t,field t ∂ν) q
  rw [ContinuousLinearMap.integral_apply integrable,←integral_const_mul]
  simpa only [integral_const,smul_eq_mul,mul_comm (ν.real univ) («λ₀»*ρ)] using integral


/-- Both original right lifts, read at the actual displaced angular
point, before the physical frame is applied. -/
def jointPhysicalRightPair (p:NativeMarkSource r cell.d×JRaw) : Fin 2→JOut :=
  let pt:=(p.2,cell.sectionPoint p.2+p.1)
  let ξ:=src.chart (1,cell.angle pt)
  fun i=>jointPhysicalRightLift tensor metric p.2.2.1 ξ (cell.right pt i)

theorem jointPhysicalRightPair_continuousAt
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (t:NativeMarkSource r cell.d)
    (within:(w,cell.sectionPoint w+t)∈cell.guard)
    (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w) :
    ContinuousAt (jointPhysicalRightPair tensor metric basis src cell) (t,w) := by
  let Θ:=NativeMarkSource r cell.d
  let p:Θ×JRaw:=(t,w)
  let pt:Θ×JRaw→JRaw×Θ:=fun x=>(x.2,cell.sectionPoint x.2+x.1)
  let ξ:=fun x:Θ×JRaw=>src.chart (1,cell.angle (pt x))
  have sectionSmooth : ContDiffAt ℝ ∞ (fun x:Θ×JRaw=>cell.sectionPoint x.2) p:=
    bought.2.1.comp p contDiff_snd.contDiffAt
  have joint:ContDiffAt ℝ ∞ pt p:=
    contDiff_snd.contDiffAt.prodMk (sectionSmooth.add contDiff_fst.contDiffAt)
  have face:ContDiffAt ℝ ∞ ξ p:=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds within)).comp p joint))
  have row:ContDiff ℝ ∞ (fun x:Θ×JRaw=>x.2.2.1):=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have inverse:=(metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have each (i:Fin 2) :
      ContDiffAt ℝ ∞ (fun x:Θ×JRaw=>jointPhysicalRightPair tensor metric basis src cell x i) p:=by
    have right:=((rg.1 i).contDiffAt (og.mem_nhds within)).comp p joint
    have mixed:=face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p right)
    let sharp:=(InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inverse)
  exact (contDiffAt_pi.mpr each).continuousAt

/-- A moving weak read is allowed, including the actual orthogonal
output coordinate change. The compact minimum is taken before any
physical frame is supplied. Only the two selected grounds are priced. -/
theorem compact_joint_projected_ground_energy {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ:ℝ) (small:ρ≤cell.scale)
    (H:Set JRaw) (kH:IsCompact H) (onto:∀ w∈H,Surjective w.2.1)
    (bought:∀ w∈H,cell.works tensor metric basis src μ L w)
    (W:JRaw→JOut→L[ℝ]WeakSpace) (continuous:ContinuousOn W H)
    (seen:∀ w∈H,∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      W w (jointPhysicalRightPair tensor metric basis src cell (a • t,w) i)≠0) :
    ∃ energy>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ frame:JFrame,
      (∀ u:JOut,‖W w u‖≤‖frame u‖) →
      let raw:=jointPhysicalGaussianRaw tensor metric basis src cell (a • t,(w,frame))
      energy≤‖raw.2.2.2.1‖^2+‖raw.2.2.2.2‖^2 := by
  classical
  let Θ:=NativeMarkSource r cell.d
  let offsets:Set Θ:=(fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ×ˢL)
  let K:=offsets×ˢH
  let pair:=jointPhysicalRightPair tensor metric basis src cell
  let value:=fun z:Θ×JRaw=>‖W z.2 (pair z 0)‖^2+‖W z.2 (pair z 1)‖^2
  have ko:IsCompact offsets:=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  have kK:IsCompact K:=ko.prod kH
  have pairContinuous:ContinuousOn pair K:=by
    intro z hz
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    have work:=bought z.2 hz.2
    have within:(z.2,cell.sectionPoint z.2+z.1)∈cell.guard:=by
      rw [←off]
      by_cases zero:a=0
      · simpa only [zero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm zero)) (ha.2.trans small)).1 ht
    exact (jointPhysicalRightPair_continuousAt tensor metric basis src cell positive L μ
      og rg z.1 within (onto z.2 hz.2) work).continuousWithinAt
  have weakContinuous:ContinuousOn (fun z:Θ×JRaw=>W z.2) K:=
    continuous.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have valueContinuous:ContinuousOn value K:=by
    have first:=weakContinuous.clm_apply ((continuousOn_pi.mp pairContinuous) 0)
    have second:=weakContinuous.clm_apply ((continuousOn_pi.mp pairContinuous) 1)
    exact (first.norm.pow 2).add (second.norm.pow 2)
  have positiveValue (z:Θ×JRaw) (hz:z∈K) : 0<value z:=by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    obtain ⟨i,visible⟩:=seen z.2 hz.2 a ha t ht
    have normPositive:0<‖W z.2 (pair z i)‖:=by
      apply norm_pos_iff.mpr
      simpa only [←off,pair] using visible
    have square:0<‖W z.2 (pair z i)‖^2:=pow_pos normPositive 2
    dsimp only [value]
    fin_cases i <;> nlinarith only
      [square,sq_nonneg ‖W z.2 (pair z 0)‖,sq_nonneg ‖W z.2 (pair z 1)‖]
  obtain ⟨energy,energyPos,lower⟩:∃ energy>0,∀ z∈K,energy≤value z:=by
    by_cases nonempty:K.Nonempty
    · obtain ⟨z,hz,minimal⟩:=kK.exists_isMinOn nonempty valueContinuous
      exact ⟨value z,positiveValue z hz,fun _ hp=>minimal hp⟩
    · exact ⟨1,zero_lt_one,fun z hz=>False.elim (nonempty ⟨z,hz⟩)⟩
  refine ⟨energy,energyPos,?_⟩
  intro a ha t ht w hw frame preserved
  have member:(a • t,w)∈K:=⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw⟩
  have first:‖W w (pair (a • t,w) 0)‖^2≤‖frame (pair (a • t,w) 0)‖^2:=
    pow_le_pow_left₀ (norm_nonneg _) (preserved _) 2
  have second:‖W w (pair (a • t,w) 1)‖^2≤‖frame (pair (a • t,w) 1)‖^2:=
    pow_le_pow_left₀ (norm_nonneg _) (preserved _) 2
  exact (lower _ member).trans (add_le_add first second)


/-- A nonzero named weak covector is still detected by the unchanged
part of the original terminal multiplier. This uses the actual weak
slot names rather than independence of the full output covectors. -/
theorem terminalNonordinaryProjection_sees_named_weak {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁))
    (visible:nativeWeakOutputRead names covector≠0) :
    terminalNonordinaryProjection frame
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)≠0 := by
  classical
  intro vanished
  apply visible
  ext i
  let slot:=names.symm (.inr (.inr i))
  let vector:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector
  have coordinate:=terminalNonordinaryProjection_coordinate frame vector slot
  rw [vanished,inner_zero_right,if_neg (kinds i),mul_one] at coordinate
  change covector (EuclideanSpace.basisFun (Fin q₁) ℝ slot)=0
  calc
    covector (EuclideanSpace.basisFun (Fin q₁) ℝ slot)=
        inner ℝ vector (EuclideanSpace.basisFun (Fin q₁) ℝ slot):=
      (InnerProductSpace.toDual_symm_apply).symm
    _=inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ slot) vector:=real_inner_comm _ _
    _=0:=coordinate.symm

theorem jointPhysicalRightLift_seen_by_terminal {n₁ p₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ h)
    (names:Fin h≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (C:Fibre→L[ℝ]JOut) (ξ u:StrongDual ℝ Model)
    (visible:nativeWeakOutputRead names (metricRowCoefficient metric C (mixedStressCovector tensor ξ u))≠0) :
    terminalNonordinaryProjection frame (jointPhysicalRightLift tensor metric C ξ u)≠0 :=
  terminalNonordinaryProjection_sees_named_weak frame names kinds
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u)) visible


/-- A quantitative read of one of the two actual right covectors gives
the original Gaussian pair energy with no loss. The physical frame
only has to dominate this very read. -/
theorem jointPhysicalGaussianRaw_ground_energy_of_weak_read {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (p:NativeMarkSource r cell.d×JHost) (weak:StrongDual ℝ JOut→L[ℝ]WeakSpace)
    {radius:ℝ} (nonnegative:0≤radius)
    (seen:let pt:=(p.2.1,cell.sectionPoint p.2.1+p.1)
      let ξ:=src.chart (1,cell.angle pt)
      radius≤‖weak (metricRowCoefficient metric p.2.1.2.1
        (mixedStressCovector tensor ξ (cell.right pt 0)))‖)
    (preserved:∀ covector:StrongDual ℝ JOut,
      ‖weak covector‖≤‖p.2.2 ((InnerProductSpace.toDual ℝ JOut).symm covector)‖) :
    let raw:=jointPhysicalGaussianRaw tensor metric basis src cell p
    radius^2≤‖raw.2.2.2.1‖^2+‖raw.2.2.2.2‖^2 := by
  let raw:=jointPhysicalGaussianRaw tensor metric basis src cell p
  have speed:radius≤‖raw.2.2.2.1‖:=seen.trans (preserved _)
  have square:radius^2≤‖raw.2.2.2.1‖^2:=pow_le_pow_left₀ nonnegative speed 2
  exact square.trans (le_add_of_nonneg_right (sq_nonneg _))


/-- The named weak read has norm at most the preserved terminal part.
There is no factor equal to the number of weak slots. -/
theorem nativeWeakOutputRead_norm_le_terminal_projection {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁)) :
    ‖nativeWeakOutputRead names covector‖≤
      ‖terminalNonordinaryProjection frame
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  let slot:=names.symm (.inr (.inr i))
  let vector:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector
  have coordinate:=terminalNonordinaryProjection_coordinate frame vector slot
  rw [if_neg (kinds i),mul_one] at coordinate
  have same:covector (basis₁ slot)=inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector):=by
    calc
      covector (basis₁ slot)=inner ℝ vector (basis₁ slot):=
        (InnerProductSpace.toDual_symm_apply).symm
      _=inner ℝ (basis₁ slot) vector:=real_inner_comm _ _
      _=inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector):=coordinate.symm
  change ‖covector (basis₁ slot)‖≤‖terminalNonordinaryProjection frame vector‖
  rw [same]
  calc
    ‖inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector)‖≤
      ‖basis₁ slot‖*‖terminalNonordinaryProjection frame vector‖:=norm_inner_le_norm _ _
    _=‖terminalNonordinaryProjection frame vector‖:=by rw [basis₁.norm_eq_one,one_mul]

theorem nativeWeakOutputRead_norm_le_of_projection {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (physical:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁)
    (preserved:∀ v:CriticalEmbedding.E q₁,
      ‖terminalNonordinaryProjection frame v‖≤‖physical v‖)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁)) :
    ‖nativeWeakOutputRead names covector‖≤
      ‖physical ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)‖ :=
  (nativeWeakOutputRead_norm_le_terminal_projection frame names kinds covector).trans (preserved _)

end JointMarkedMean

section EarlyTemplateHaarPrice

open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))
local notation "Frames₁" => (Out₁ →L[ℝ] CriticalEmbedding.E (criticalDim n))

/-- A price is purchased before the eventual output basis and normal
frame, for all the indexed cells of the same sampling template.
The integrating measure stays at the original nominated center of each
cell while its stem, entire row and entire jet move in the paid tube. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (a : ℝ) (ha : 0<a) (hs : a≤r₀) (framePrice : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun k:T.centers =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤framePrice →
        ‖column k (w,b)‖≤price ∧ ∀ l≤J,‖iteratedFDeriv ℝ l (column k) (w,b)‖≤price := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∀ J:ℕ,∃ price>0,∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤d →
        ∀ b:Frames₁,‖b‖≤framePrice →
          ‖column k (w,b)‖≤price ∧ ∀ l≤J,‖iteratedFDeriv ℝ l (column k) (w,b)‖≤price := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    refine jointPhysicalHaarColumn_tube tensor metric basis (T.source k.val) (T.cell k)
      positive a ha (hs.trans scale) (body x _) (compact x _) (law x _) og rg r₀ framePrice
      T.positive (nominal '' anchors) (family k) kb incl onto ?_
    rintro _ ⟨z,hz,rfl⟩ w hw
    obtain ⟨dp,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp hw
    exact (test z hz w.1 dp w.2.1 dc w.2.2 dj
      (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  choose d pos ds cost using each
  obtain ⟨d₁,positiveD,smallD⟩ := positive_floor_on_finset d pos Finset.univ
  refine ⟨min r₀ d₁,lt_min T.positive positiveD,min_le_left _ _,?_⟩
  intro J
  choose p hp bounds using fun k:T.centers => cost k J
  let M₀ := 1+∑ k,p k
  have total : 0≤∑ k,p k := Finset.sum_nonneg fun k _ => (hp k).le
  have le (k:T.centers) : p k≤M₀ := by
    have h₁ := Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  refine ⟨M₀,by dsimp only [M₀]; linarith,?_⟩
  intro k z hz w hw b hb
  have v : nominal z.val∈family k := ⟨z,hz,rfl⟩
  have bound := bounds k _ v w (hw.trans ((min_le_right _ _).trans (smallD k (Finset.mem_univ k)))) b hb
  exact ⟨bound.1.trans (le k),fun l hl => (bound.2 l hl).trans (le k)⟩


/-- First price the complete original Haar columns on a joint closed
tube, then select a finite list of fixed material anchors inside that
same tolerance. The zeroth-order price is selected before the later
derivative order. The original amplitude and original measures remain
fixed throughout. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (a : ℝ) (ha : 0<a) (hs : a≤r₀) (framePrice : ℝ) :
    ∃ δ₀ : ℝ,∃ hδ₀ : 0<δ₀,∃ below : δ₀≤r₀,
      ∃ R : (T.smaller δ₀ hδ₀ below).AnchoredFamily,
        let column := fun l:Fin R.count =>
          jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
            (body (R.nomination l) (T.cell (R.index l)).d)
            (law (R.nomination l) (T.cell (R.index l)).d)
        ∃ M₀>0,
          (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤framePrice →
              ‖column l (R.raw l C D₁,b)‖≤M₀) ∧
          ∀ J:ℕ,∃ price>0,
            ∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤framePrice →
              ∀ k≤J,‖iteratedFDeriv ℝ k (column l) (R.raw l C D₁,b)‖≤price := by
  classical
  obtain ⟨δ₀,hδ₀,below,priced⟩ :=
    T.joint_haar_prices positive cp ca haar compact a ha hs framePrice
  let smallT := T.smaller δ₀ hδ₀ below
  obtain ⟨R⟩ := smallT.anchored_family
  let column := fun l:Fin R.count =>
    jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
      (body (R.nomination l) (T.cell (R.index l)).d)
      (law (R.nomination l) (T.cell (R.index l)).d)
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ₀)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀) :
      _root_.Dist.dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    exact (purchasedRawDistance (R.raw l C D₁)
      (z.val,outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z)).mpr
        ⟨(R.stem_near l z hz).le.trans (by linarith only [hδ₀]),hC,hD⟩
  obtain ⟨M₀,hM₀,zeroPrice⟩ := priced 0
  refine ⟨δ₀,hδ₀,below,R,M₀,hM₀,?_,?_⟩
  · intro l z hz C hC D₁ hD b hb
    exact (zeroPrice (R.index l) z (R.inside l hz)
      (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb).1
  · intro J
    obtain ⟨price,hprice,fullPrice⟩ := priced J
    refine ⟨price,hprice,?_⟩
    intro l z hz C hC D₁ hD b hb k hk
    exact (fullPrice (R.index l) z (R.inside l hz)
      (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb).2 k hk

/-- The priced anchored column is literally the physical primary
column of any actual normal chart having this stress, metric, row,
whole derivative and ambient frame. This keeps both real Gaussian
polarizations and the original, unnormalized Haar mass. -/
theorem ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.physical_column_eq
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    {T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀}
    (R:T.AnchoredFamily) (l:Fin R.count) (a:ℝ)
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (hs:N₀.stress=tensor) (hm:N₀.metric y₀=metric) :
    let c:=T.cell (R.index l)
    let src:=T.source (R.index l).val
    let L₀:=body (R.nomination l) c.d
    let ν:=compactMaterialHaar L₀ (law (R.nomination l) c.d)
    let raw₀:=R.raw l (N₀.row y₀) (fderiv ℝ N₀.row y₀)
    let point:=fun t:L₀=>(raw₀,c.sectionPoint raw₀+a • t.val)
    let mark:=fun t:L₀=>
      let ξ:=src.chart (1,c.angle (point t))
      let H:=markHessianForm (c.hessian (point t)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      N₀.complexColumnMark y₀ ξ (c.right (point t) 0) (c.right (point t) 1)
        (1*nativeGaussianMass H*1)
    jointPhysicalHaarColumn tensor metric basis src c a L₀ (law (R.nomination l) c.d)
      (raw₀,N₀.frame y₀)=N₀.primaryColumn y₀ ν mark := by
  exact jointPhysicalHaarColumn_at_chart tensor metric basis (T.source (R.index l).val)
    (T.cell (R.index l)) a (body (R.nomination l) (T.cell (R.index l)).d)
    (law (R.nomination l) (T.cell (R.index l)).d) N₀ y₀ (R.stem l) hs hm


#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.physical_column_eq

/-- For each fixed funded strength the original finite template has a
strict signed integrated floor even as the angular scale approaches
zero. All tested stresses, both signs, the late stem, full jet and
normal frame may be supplied after the common tube and floor. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor_before_strength
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∀ strength:ℝ,0<strength → ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∀ strength:ℝ,0<strength → ∃ l>0,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
          ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
            l≤sg*column k a (w,b) q := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      obtain ⟨ds,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp hw
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    obtain ⟨d,hd,below,floorAt⟩ := jointPhysicalHaarColumn_signed_tube_before_strength tensor metric basis
      (T.source k.val) (T.cell k) positive (body x _) (compact x _) (law x _) (mass x _)
      og rg r₀ frameBound T.positive scale (nominal '' anchors)
      (family k) kb incl onto wf
    refine ⟨d,hd,below,?_⟩
    intro strength strengthPos
    obtain ⟨l,hl,pay⟩:=floorAt strength strengthPos
    refine ⟨l,hl,?_⟩
    intro z hz w hw b hb floorB a ha sl q hq sg hsg
    obtain ⟨dp,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp (hw.trans below)
    have node := (T.haar_box k z hz w.1 dp w.2.1 dc w.2.2 dj q hq sg hsg).2 a ha sl
    exact pay _ ⟨z,hz,rfl⟩ w hw b hb floorB a ha sl q sg (fun θ hθ => (node.1 θ hθ).1.le)
  choose d hd below floorAt using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset d hd Finset.univ
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,?_⟩
  intro strength strengthPos
  choose floor hf good using fun k=>floorAt k strength strengthPos
  obtain ⟨γ,hγ,fee⟩ := positive_floor_on_finset floor hf Finset.univ
  refine ⟨γ,hγ,?_⟩
  intro k z hz w hw b hb floorB a ha sl q hq sg hsg
  exact (fee k (Finset.mem_univ k)).trans (good k z hz w
    (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb floorB a ha sl q hq sg hsg)

theorem ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q := by
  intro anchors nominal column
  obtain ⟨δ₀,hδ,small,purchase⟩:=
    T.joint_signed_haar_floor_before_strength positive cp ca haar compact mass frameBound
  exact ⟨δ₀,hδ,small,purchase strength strengthPos⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor_before_strength
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor

/-- All angular scales of the same finite template use one zeroth-order
bound on the entire integrated strong dual, even at angular scale zero. -/
theorem ReferenceOutputRoom.SamplingTemplate.uniform_angular_haar_norms
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k → ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ →
        ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 r₀,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∃ c>0,
        (∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤c) ∧
        ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 r₀,∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤d →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      obtain ⟨ds,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp hw
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    exact jointPhysicalHaarColumn_uniform_scale_tube tensor metric basis (T.source k.val) (T.cell k)
      positive (body x _) (compact x _) (law x _) og rg r₀ frameBound T.positive scale
      (nominal '' anchors) (family k) kb incl onto wf
  choose d hd below c hc good jets using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset d hd Finset.univ
  let M₀ := 1+∑ k,c k
  have nonneg : 0≤∑ k,c k := Finset.sum_nonneg fun k _ => (hc k).le
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,M₀,by dsimp only [M₀]; linarith,?_,?_⟩
  · intro k z hz w hw b hb a ha
    have h₁ := good k (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb a ha
    have h₂ : c k≤∑ i,c i := Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  · intro J
    choose price positivePrice jet using fun k:T.centers=>jets k J
    have prices : 0≤∑ k,price k := Finset.sum_nonneg fun k _=>(positivePrice k).le
    refine ⟨1+∑ k,price k,by linarith,?_⟩
    intro a ha k z hz w hw b hb l hl
    have b₁ := jet k a ha (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb l hl
    have b₂ : price k≤∑ i,price i := Finset.single_le_sum (fun i _=>(positivePrice i).le) (Finset.mem_univ k)
    linarith

theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_norms_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k → ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ →
        ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤M₀) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨δ₀,positiveδ,small,M₀,positiveM,value,all⟩:=
    T.uniform_angular_haar_norms positive cp ca haar compact frameBound
  refine ⟨δ₀,positiveδ,small,M₀,positiveM,value,?_⟩
  intro a ha J
  obtain ⟨cost,positiveCost,jets⟩:=all J
  exact ⟨cost,positiveCost,jets a ⟨ha.1.le,ha.2⟩⟩

/-- Choose a single perturbation radius, complete-column bound and signed
floor before the angular scale, the late frame and the tested stress. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_strength
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,(∀ strength:ℝ,0<strength → ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
      (∀ a∈Icc 0 r₀, ‖column k a (w,b)‖≤M₀) ∧
      ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q)) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨du,hdu,bu,M₀,hM,upper,jets⟩ := T.joint_haar_norms_before_scale positive cp ca haar compact frameBound
  obtain ⟨dl,hdl,bl,lowerAt⟩ :=
    T.joint_signed_haar_floor_before_strength positive cp ca haar compact mass frameBound
  refine ⟨min du dl,lt_min hdu hdl,(min_le_left _ _).trans bu,M₀,hM,?_,?_⟩
  · intro strength strengthPos
    obtain ⟨γ,hγ,lower⟩:=lowerAt strength strengthPos
    refine ⟨γ,hγ,?_⟩
    intro k z hz w hw b hb
    exact ⟨upper k z hz w (hw.trans (min_le_left _ _)) b hb,
      lower k z hz w (hw.trans (min_le_right _ _)) b hb⟩
  · intro a ha J
    obtain ⟨price,hp,jet⟩ := jets a ha J
    exact ⟨price,hp,fun k z hz w hw b hb l hl=>
      jet k z hz w (hw.trans (min_le_left _ _)) b hb l hl⟩

theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,∃ γ>0,(∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
      (∀ a∈Icc 0 r₀, ‖column k a (w,b)‖≤M₀) ∧
      ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q)) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨δ₀,hδ,small,M₀,hM,lowerAt,jets⟩:=
    T.joint_haar_prices_before_strength positive cp ca haar compact mass frameBound
  obtain ⟨γ,hγ,both⟩:=lowerAt strength strengthPos
  exact ⟨δ₀,hδ,small,M₀,hM,γ,hγ,both,jets⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_strength
#print axioms jointPhysicalHaarColumn_scale_smooth
#print axioms jointPhysicalHaarColumn_uniform_scale_tube
#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_angular_haar_norms
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_scale

/-- The original finite anchor list, complete-column bound and signed
coordinate-free floor are all bought before the angular scale. For a
fixed positive scale the same anchored closed tube carries every
finite derivative order, without shrinking its radius. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    ∃ δ₀ : ℝ,∃ hδ₀ : 0<δ₀,∃ below : δ₀≤r₀,
      ∃ R : (T.smaller δ₀ hδ₀ below).AnchoredFamily,
        let column := fun (l:Fin R.count) (a:ℝ) =>
          jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
            (body (R.nomination l) (T.cell (R.index l)).d)
            (law (R.nomination l) (T.cell (R.index l)).d)
        ∃ M₀>0,∃ γ>0,
          (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤frameBound →
              (∀ a∈Icc 0 r₀,‖column l a (R.raw l C D₁,b)‖≤M₀) ∧
              ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a∈Ioc 0 r₀,
                ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
                  γ≤sg*column l a (R.raw l C D₁,b) q)) ∧
          ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ l:Fin R.count,
            ∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤frameBound → ∀ k≤J,
              ‖iteratedFDeriv ℝ k (column l a) (R.raw l C D₁,b)‖≤price := by
  classical
  obtain ⟨δ₀,hδ₀,below,M₀,hM,γ,hγ,priced,jets⟩ :=
    T.joint_haar_prices_before_scale positive cp ca haar compact mass strength frameBound strengthPos
  let smallT := T.smaller δ₀ hδ₀ below
  obtain ⟨R⟩ := smallT.anchored_family
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ₀)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀) :
      _root_.Dist.dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    exact (purchasedRawDistance (R.raw l C D₁)
      (z.val,outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z)).mpr
        ⟨(R.stem_near l z hz).le.trans (by linarith only [hδ₀]),hC,hD⟩
  refine ⟨δ₀,hδ₀,below,R,M₀,hM,γ,hγ,?_,?_⟩
  · intro l z hz C hC D₁ hD b hb
    have both := priced (R.index l) z (R.inside l hz) (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb
    exact ⟨both.1,fun inject a ha=>both.2 inject a ha.1 ha.2⟩
  · intro a ha J
    obtain ⟨price,hp,jet⟩ := jets a ha J
    exact ⟨price,hp,fun l z hz C hC D₁ hD b hb k hk=>
      jet (R.index l) z (R.inside l hz) (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb k hk⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices_before_scale


/-- The finite-difference estimate on an anchored column uses a convex
slice with its original fixed stem. The open ambient box is paid by
the original sampling template, and every derivative is evaluated on
that same slice and the original Haar law. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_column_oscillation
    {tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model} {metric:Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis:Basis (Fin n) ℝ Model}
    {packet:A₁→Fibre→L[ℝ]Full₁} {angular:A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress:A₁→Fibre} {sign:A₁→ℝ} {r₀:ℝ}
    {law:B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body:B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T:ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (haar:∀ x d,(law x d).IsAddHaarMeasure) (compact:∀ x d,IsCompact (body x d))
    {δ₀:ℝ} (hδ:0<δ₀) (small:δ₀≤r₀) (R:(T.smaller δ₀ hδ small).AnchoredFamily)
    (l:Fin R.count) (nominal:room.core ×ˢ orthogonalOutputActions Out₁)
    (inWindow:nominal∈R.window l) (a:ℝ) (ha:0<a) (ar:a≤r₀)
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    {upper η price:ℝ} (hη:0≤η) (hp:0≤price)
    (rowBase:‖N₀.row y₀-outputOrbitShape (room.shape packet) nominal‖≤δ₀/2)
    (rowPoint:‖N₀.row z-outputOrbitShape (room.shape packet) nominal‖≤δ₀/2)
    (jetBase:‖fderiv ℝ N₀.row y₀-outputOrbitJet (room.jet angular) nominal‖≤δ₀/2)
    (jetPoint:‖fderiv ℝ N₀.row z-outputOrbitJet (room.jet angular) nominal‖≤δ₀/2)
    (frameBase:‖N₀.frame y₀‖≤upper) (framePoint:‖N₀.frame z‖≤upper)
    (rowChange:‖N₀.row z-N₀.row y₀‖≤η)
    (jetChange:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frameChange:‖N₀.frame z-N₀.frame y₀‖≤η)
    (onto:∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) nominal‖<δ₀→Surjective C) :
    let column:=jointPhysicalHaarColumn tensor metric basis
      (T.source (R.index l).val) (T.cell (R.index l)) a
      (body (R.nomination l) (T.cell (R.index l)).d)
      (law (R.nomination l) (T.cell (R.index l)).d)
    (∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) nominal‖≤δ₀ →
      ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) nominal‖≤δ₀ →
      ∀ b:Frames₁,‖b‖≤upper → ‖iteratedFDeriv ℝ 1 column (R.raw l C D₁,b)‖≤price) →
    ‖column (frozen_mean_host N₀ (R.stem l) z)-
      column (frozen_mean_host N₀ (R.stem l) y₀)‖≤price*η := by
  classical
  intro column priced
  let Cnom:=outputOrbitShape (room.shape packet) nominal
  let Dnom:=outputOrbitJet (room.jet angular) nominal
  let rawNom:Raw₁:=(nominal.val,(Cnom,Dnom))
  let O:Set (Raw₁×Frames₁):=Metric.ball rawNom δ₀ ×ˢ Set.univ
  let K₀:Set (Raw₁×Frames₁):=
    ({R.stem l} ×ˢ (Metric.closedBall Cnom (δ₀/2) ×ˢ Metric.closedBall Dnom (δ₀/2))) ×ˢ
      Metric.closedBall 0 upper
  have openO:IsOpen O:=Metric.isOpen_ball.prod isOpen_univ
  have convexK:Convex ℝ K₀:=
    ((convex_singleton (R.stem l)).prod
      ((convex_closedBall Cnom (δ₀/2)).prod (convex_closedBall Dnom (δ₀/2)))).prod
        (convex_closedBall (0:Frames₁) upper)
  have halfSmall:δ₀/2<δ₀:=by linarith
  have thirdSmall:δ₀/3<δ₀:=by linarith
  have included:K₀⊆O:=by
    intro u hu
    refine ⟨?_,mem_univ _⟩
    rw [Metric.mem_ball]
    change max (_root_.Dist.dist u.1.1 nominal.val)
      (max (_root_.Dist.dist u.1.2.1 Cnom) (_root_.Dist.dist u.1.2.2 Dnom))<δ₀
    have stem:u.1.1=R.stem l:=mem_singleton_iff.mp hu.1.1
    rw [stem]
    exact max_lt ((R.stem_near l nominal inWindow).trans thirdSmall)
      (max_lt ((Metric.mem_closedBall.mp hu.1.2.1).trans_lt halfSmall)
        ((Metric.mem_closedBall.mp hu.1.2.2).trans_lt halfSmall))
  obtain ⟨_,_,scale,_,og,rg,test⟩:=T.paid (R.index l)
  letI:(law (R.nomination l) (T.cell (R.index l)).d).IsAddHaarMeasure:=haar _ _
  have sur:∀ u∈O,Surjective u.1.2.1:=by
    intro u hu
    apply onto
    have «near»:_root_.Dist.dist u.1 rawNom<δ₀:=Metric.mem_ball.mp hu.1
    have rowDist:_root_.Dist.dist u.1.2.1 Cnom<δ₀:=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt «near»
    exact purchasedRowDistanceLt rowDist
  have works:∀ u∈O,(T.cell (R.index l)).works tensor metric basis
      (T.source (R.index l).val)
      (law (R.nomination l) (T.cell (R.index l)).d)
      (body (R.nomination l) (T.cell (R.index l)).d) u.1:=by
    intro u hu
    have «near»:_root_.Dist.dist u.1 rawNom≤r₀:=(Metric.mem_ball.mp hu.1).le.trans small
    obtain ⟨stem,row,jet⟩ := (purchasedRawDistance u.1 rawNom).mp «near»
    exact (test nominal (R.inside l inWindow) u.1.1 stem u.1.2.1 row u.1.2.2 jet
      (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) nominal:Fibre)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign nominal.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  have regular:ContDiffOn ℝ ∞ column O:=
    jointPhysicalHaarColumn_smooth tensor metric basis (T.source (R.index l).val)
      (T.cell (R.index l)) positive a ha (ar.trans scale)
      (body (R.nomination l) (T.cell (R.index l)).d) (compact _ _)
      (law (R.nomination l) (T.cell (R.index l)).d) O openO og rg sur works
  have first (u:Raw₁×Frames₁) (hu:u∈K₀):‖fderiv ℝ column u‖≤price:=by
    have row:‖u.1.2.1-Cnom‖≤δ₀ :=
      ((purchasedClosedBall u.1.2.1 Cnom).mp hu.1.2.1).trans halfSmall.le
    have jet:‖u.1.2.2-Dnom‖≤δ₀ :=
      ((purchasedClosedBall u.1.2.2 Dnom).mp hu.1.2.2).trans halfSmall.le
    have frame:‖u.2‖≤upper:=by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hu.2
    have atRaw:=priced u.1.2.1 row u.1.2.2 jet u.2 frame
    have same:R.raw l u.1.2.1 u.1.2.2=u.1:=by
      apply Prod.ext
      · exact (mem_singleton_iff.mp hu.1.1).symm
      · rfl
    rw [same] at atRaw
    simpa only [norm_iteratedFDeriv_one] using atRaw
  have base:frozen_mean_host N₀ (R.stem l) y₀∈K₀:=by
    refine ⟨⟨by simp,?_,?_⟩,?_⟩
    · exact (purchasedClosedBall _ _).mpr rowBase
    · exact (purchasedClosedBall _ _).mpr jetBase
    · simpa only [Metric.mem_closedBall,dist_zero_right] using frameBase
  have point:frozen_mean_host N₀ (R.stem l) z∈K₀:=by
    refine ⟨⟨by simp,?_,?_⟩,?_⟩
    · exact (purchasedClosedBall _ _).mpr rowPoint
    · exact (purchasedClosedBall _ _).mpr jetPoint
    · simpa only [Metric.mem_closedBall,dist_zero_right] using framePoint
  have actual:=convexK.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu=>(regular.contDiffAt (openO.mem_nhds (included hu))).differentiableAt (by simp))
    first base point
  exact actual.trans (mul_le_mul_of_nonneg_left
    (frozen_mean_host_sub_norm_le N₀ (R.stem l) y₀ z hη rowChange jetChange frameChange) hp)

#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_column_oscillation


/-- Control the two actual right columns on the half-radius material tube
before choosing an angular dilation, a frame or a reached state. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_right_of_compact
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (compact : ∀ x d,IsCompact (body x d)) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    (∀ k:T.centers,IsCompact (closure ((fun z:anchors=>nominal z.val) '' T.window k))) →
    ∃ K>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤r₀/2 →
      ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
        let c:=T.cell k
        let p:=(w,c.sectionPoint w+a • θ)
        max ‖c.right p 0‖ ‖c.right p 1‖ ≤ K ∧ p∈c.guard := by
  classical
  intro anchors nominal closures
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ K>0,∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤r₀/2 →
        ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          let c:=T.cell k
          let p:=(w,c.sectionPoint w+a • θ)
          max ‖c.right p 0‖ ‖c.right p 1‖ ≤ K ∧ p∈c.guard := by
    let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have wf : ∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      obtain ⟨ds,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp hw
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    let c:=T.cell k
    let Θ:=NativeMarkSource 96 c.d
    let H:Set Raw₁:=(fun t:Raw₁×Raw₁=>t.1+t.2) ''
      (closure (family k) ×ˢ Metric.closedBall 0 (r₀/2))
    have cpH:IsCompact H:=
      ((closures k).prod
        (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
    have active (w:Raw₁) (hw:w∈H):c.works tensor metric basis (T.source k.val) (law x _) (body x _) w:=by
      obtain ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩:=hw
      obtain ⟨v,hv,nearby⟩:=Metric.mem_closure_iff.mp hs (r₀/2) (half_pos T.positive)
      apply wf v hv
      change _root_.Dist.dist (s+u) v≤r₀
      have half:_root_.Dist.dist (s+u) s≤r₀/2:=by
        rw [dist_eq_norm,add_sub_cancel_left]
        simpa only [Metric.mem_closedBall,dist_zero_right] using hu
      exact (dist_triangle _ s _).trans (by linarith only [half,nearby])
    let L:=body x c.d
    let F:Set Θ:=(fun t:ℝ×Θ=>t.1 • t.2) '' (Icc 0 r₀ ×ˢ L)
    have cpF:IsCompact F:=(isCompact_Icc.prod (compact x _)).image (continuous_fst.smul continuous_snd)
    let f:=fun p:Raw₁×Θ=>(p.1,c.sectionPoint p.1+p.2)
    have cont:ContinuousOn c.sectionPoint H:=fun w hw=>(active w hw).2.1.continuousAt.continuousWithinAt
    have smooth:ContinuousOn f (H ×ˢ F):=continuous_fst.continuousOn.prodMk
      ((cont.comp continuous_fst.continuousOn (show MapsTo Prod.fst (H ×ˢ F) H from fun _ hp=>hp.1)).add continuous_snd.continuousOn)
    have inside:MapsTo f (H ×ˢ F) c.guard:=by
      rintro ⟨w,t⟩ ⟨hw,ht⟩
      obtain ⟨⟨a,θ⟩,⟨ha,hθ⟩,rfl⟩:=ht
      have ok:=active w hw
      change (w,c.sectionPoint w+a • θ)∈c.guard
      by_cases az:a=0
      · simpa only [az,zero_smul,add_zero] using ok.1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=ok
      exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm az)) (ha.2.trans scale)).1 hθ
    have reg (l:Fin 2):ContinuousOn (fun p=>c.right (f p) l) (H ×ˢ F):=
      (rg.1 l).continuousOn.comp smooth inside
    obtain ⟨«D»,bound⟩:=(cpH.prod cpF).exists_bound_of_continuousOn
      (f:=fun p=>(c.right (f p) 0,c.right (f p) 1)) ((reg 0).prodMk (reg 1))
    refine ⟨|«D»| + 1,by positivity,?_⟩
    intro v hv w hw a ha θ hθ c₁ p
    have mem:w∈H:=⟨(v,w-v),⟨subset_closure hv,by simpa only [Metric.mem_closedBall,dist_zero_right,
      dist_eq_norm,sub_zero] using hw⟩,by change v+(w-v)=w; abel⟩
    have hit:(w,a • θ)∈H ×ˢ F:=⟨mem,⟨(a,θ),⟨ha,hθ⟩,rfl⟩⟩
    exact ⟨(bound _ hit).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)),inside hit⟩
  choose K pos pay using each
  refine ⟨1+∑ k,K k,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun k _=>(pos k).le),?_⟩
  intro k z hz w hw a ha θ hθ c p
  have h:=pay k (nominal z.val) ⟨z,hz,rfl⟩ w hw a ha θ hθ
  have one:=Finset.single_le_sum (fun l _=>(pos l).le) (Finset.mem_univ k)
  exact ⟨h.1.trans (one.trans (le_add_of_nonneg_left zero_le_one)),h.2⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.joint_right_of_compact

/-- Control the two actual right columns on the half-radius material tube
before choosing an angular dilation, a frame or a reached state. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_right_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    ∃ K>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤r₀/2 →
      ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
        let c:=T.cell k
        let p:=(w,c.sectionPoint w+a • θ)
        max ‖c.right p 0‖ ‖c.right p 1‖ ≤ K ∧ p∈c.guard := by
  classical
  intro anchors nominal
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u:Stem₁) (hu:u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  apply T.joint_right_of_compact compact
  intro k
  apply kb.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ kb.isClosed
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z.val,z.property,rfl⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.joint_right_before_scale

/-- The finite original sampling template buys a common damping floor
and an early zeroth-order price for the complete Gaussian parameters.
Every higher joint derivative is then priced on the same raw tube,
before the angular scale, the material center or a later state. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_gaussian_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let raw := fun k:T.centers=>
      jointPhysicalGaussianRaw tensor metric basis (T.source k.val) (T.cell k)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ «λ»>0,∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          (∀ u:Model,«λ»*‖u‖^2≤(raw k (a • θ,(w,b))).2.1 u u) ∧
          ‖raw k (a • θ,(w,b))‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,_root_.Dist.dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ∀ l≤J,‖iteratedFDeriv ℝ l (raw k) (a • θ,(w,b))‖≤price := by
  classical
  intro anchors nominal raw
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u:Stem₁) (hu:u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∃ «λ»>0,
        (∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
            ∀ u:Model,«λ»*‖u‖^2≤(raw k (a • θ,(w,b))).2.1 u u) ∧
        ∀ J:ℕ,∃ price>0,∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤d →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
            ∀ l≤J,‖iteratedFDeriv ℝ l (raw k) (a • θ,(w,b))‖≤price := by
    let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,_root_.Dist.dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      obtain ⟨ds,dc,dj⟩ := (purchasedRawDistance w (nominal z.val)).mp hw
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    exact jointPhysicalGaussianRaw_tube tensor metric basis (T.source k.val) (T.cell k)
      positive (body x _) (compact x _) (law x _) og rg r₀ frameBound T.positive scale
      (nominal '' anchors) (family k) kb incl onto wf
  choose radius posRadius below lower posLower floor jets using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset radius posRadius Finset.univ
  obtain ⟨«λ»,«hλ»,lowerLe⟩ := positive_floor_on_finset lower posLower Finset.univ
  choose value posValue valuePrice using fun k:T.centers=>jets k 0
  let M₀ := 1+∑ k,value k
  have sumValue : 0≤∑ k,value k := Finset.sum_nonneg fun k _=>(posValue k).le
  have valLe (k:T.centers) : value k≤M₀ := by
    have h := Finset.single_le_sum (fun j _=>(posValue j).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,«λ»,«hλ»,M₀,
    by dsimp only [M₀];linarith,?_,?_⟩
  · intro k z hz w hw b hb a ha θ hθ
    have close := hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))
    refine ⟨fun u=>?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (lowerLe k (Finset.mem_univ k)) (sq_nonneg ‖u‖)).trans
        (floor k (nominal z.val) ⟨z,hz,rfl⟩ w close b hb a ha θ hθ u)
    · have paid := valuePrice k (nominal z.val) ⟨z,hz,rfl⟩ w close b hb a ha θ hθ 0 le_rfl
      have paid₀ : ‖raw k (a • θ,(w,b))‖≤value k := by
        simpa only [norm_iteratedFDeriv_zero] using paid
      exact paid₀.trans (valLe k)
  · intro J
    choose price posPrice priceBound using fun k:T.centers=>jets k J
    have sumPrice : 0≤∑ k,price k := Finset.sum_nonneg fun k _=>(posPrice k).le
    refine ⟨1+∑ k,price k,by linarith,?_⟩
    intro k z hz w hw b hb a ha θ hθ l hl
    have h₁ := priceBound k (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb a ha θ hθ l hl
    have h₂ := Finset.single_le_sum (fun j _=>(posPrice j).le) (Finset.mem_univ k)
    linarith

/-- Any fixed anchors chosen inside the already paid radius inherit
the same Gaussian floor and value price. This statement consumes the
given anchors and keeps their actual cells, stems and original laws. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_gaussian_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (frameBound : ℝ) :
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ «λ»>0,∃ M₀>0,
      ∀ (δ:ℝ) (hδ:0<δ) (below:δ≤r₀),δ≤δ₀ →
      ∀ R:(T.smaller δ hδ below).AnchoredFamily,
        let raw := fun l:Fin R.count=>
          jointPhysicalGaussianRaw tensor metric basis (T.source (R.index l).val) (T.cell (R.index l))
        (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
          ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ →
          ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body (R.nomination l) (T.cell (R.index l)).d,
            (∀ u:Model,«λ»*‖u‖^2≤(raw l (a • θ,(R.raw l C D₁,b))).2.1 u u) ∧
              ‖raw l (a • θ,(R.raw l C D₁,b))‖≤M₀) ∧
        ∀ J:ℕ,∃ price>0,∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
          ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ →
          ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body (R.nomination l) (T.cell (R.index l)).d,∀ k≤J,
            ‖iteratedFDeriv ℝ k (raw l) (a • θ,(R.raw l C D₁,b))‖≤price := by
  obtain ⟨δ₀,hδ₀,small,«λ»,«hλ»,M₀,hM,zero,all⟩ :=
    T.joint_gaussian_prices_before_scale positive cp ca compact frameBound
  refine ⟨δ₀,hδ₀,small,«λ»,«hλ»,M₀,hM,?_⟩
  intro δ hδ below paid R raw
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ) :
      _root_.Dist.dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    apply le_trans (b:=δ) _ paid
    exact (purchasedRawDistance (R.raw l C D₁)
      (z.val,outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z)).mpr
        ⟨(R.stem_near l z hz).le.trans (by linarith only [hδ]),hC,hD⟩
  constructor
  · intro l z hz C hC D₁ hD b hb a ha θ hθ
    exact zero (R.index l) z (R.inside l hz) (R.raw l C D₁)
      («near» l z hz C hC D₁ hD) b hb a ha θ hθ
  · intro J
    obtain ⟨price,hprice,bound⟩ := all J
    refine ⟨price,hprice,?_⟩
    intro l z hz C hC D₁ hD b hb a ha θ hθ k hk
    exact bound (R.index l) z (R.inside l hz) (R.raw l C D₁)
      («near» l z hz C hC D₁ hD) b hb a ha θ hθ k hk

#print axioms ReferenceOutputRoom.SamplingTemplate.joint_gaussian_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_gaussian_prices_before_scale

end EarlyTemplateHaarPrice


/-- Use the original local graph of the surjective row with its actual
orthogonal coordinate projection. Its inverse coordinate map has norm
at most two throughout the selected domain, including a zero kernel. -/
theorem exists_normalized_mean_kernel_graph (N₀ : NormalMeanChart Fibre h F e σ)
    (y₀ : Model) (atN : y₀∈N₀.domain) :
    ∃ c : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,c.domain⊆N₀.domain ∧
      c.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      ∀ z∈c.domain,‖c.inclusion z‖≤2 := by
  classical
  obtain ⟨U,op,here,sub,A₀,reg,chart⟩ := exists_local_kernel_chart N₀.row N₀.openDomain
    N₀.rowSmooth atN (N₀.onto y₀ atN)
  choose eqv forward backward using chart
  let K := (N₀.row y₀).ker
  have center (v:K) : A₀ y₀ v=(v:Fibre) := by
    have same (w:K) : (eqv y₀ here).symm w=w := by
      calc
        _ = K.orthogonalProjectionOnto (w:Fibre) := backward y₀ here w
        _ = w := K.orthogonalProjectionOnto_mem_subspace_eq_self w
    have fix : eqv y₀ here v=v := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (same (eqv y₀ here v)).symm
    exact (forward y₀ here v).symm.trans (congrArg (fun w:K => (w:Fibre)) fix)
  have bound : ‖A₀ y₀‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [center,one_mul] using (le_refl ‖v‖)
  let W := U∩{z | ‖A₀ z‖<(2:ℝ)}
  have openW : IsOpen W :=
    (reg.continuousOn.norm).isOpen_inter_preimage op (isOpen_Iio (a:=(2:ℝ)))
  have yw : y₀∈W := ⟨here,bound.trans_lt (by norm_num)⟩
  exact ⟨{
      domain:=W,isOpen_domain:=openW,center_mem:=yw,inclusion:=A₀,
      smooth_inclusion:=reg.mono inter_subset_left,coordinates:=K.orthogonalProjectionOnto,
      fiberEquiv:=fun z hz => eqv z hz.1,
      inclusion_eq:=fun z hz v => (forward z hz.1 v).symm,
      coordinates_eq:=fun z hz w => (backward z hz.1 w).symm},
    fun z hz => sub hz.1,rfl,fun _ hz=>hz.2.le⟩

/-- In the actual moving kernel the inverse of these same coordinates
uses the inclusion of the graph. Consequently an isometric center
basis costs at most two on every selected point. -/
theorem normalized_mean_graph_coordinate_bound
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model)
    (graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀)
    {m₀ : ℕ} (coordinates : (N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (isometric : ∀ v,‖coordinates.symm v‖=‖v‖)
    {z : Model} (hz : z∈graph.domain) (cap : ‖graph.inclusion z‖≤2) :
    let read := (graph.fiberEquiv z hz).symm.trans coordinates
    ∀ v,‖read.symm v‖≤2*‖v‖ := by
  intro read v
  change ‖(graph.fiberEquiv z hz (coordinates.symm v) : Fibre)‖≤2*‖v‖
  rw [←graph.inclusion_eq]
  exact ((graph.inclusion z).le_opNorm (coordinates.symm v)).trans
    (by rw [isometric]; exact mul_le_mul_of_nonneg_right cap (norm_nonneg v))



section NormalizedGraphReaderPrice

open CriticalEmbedding.Convergence.Smoothing

/-- The chosen center coordinates and the chosen center projection form
one constant linear map on operators. Only the actual row projection
is differentiated later. -/
def normalizedMeanReaderLift (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) :
    (Fibre→L[ℝ]Fibre)→L[ℝ](StrongDual ℝ Fibre→L[ℝ]CriticalEmbedding.E m₀) :=
  let fixed:=coordinates.toContinuousLinearMap.comp graph.coordinates
  let pre:=(ContinuousLinearMap.compL ℝ (StrongDual ℝ Fibre) Fibre Fibre).flip
    metric.symm.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ Fibre) Fibre (CriticalEmbedding.E m₀)) fixed).comp pre

theorem normalizedMeanReaderLift_norm (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) :
    ‖normalizedMeanReaderLift N₀ y₀ graph coordinates metric‖≤
      ‖metric.symm.toContinuousLinearMap‖ := by
  have coordNorm (u:(N₀.row y₀).ker):‖coordinates u‖=‖u‖:=by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using (isometric (coordinates u)).symm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro P
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro H
  change ‖coordinates (graph.coordinates (P (metric.symm H)))‖≤
    (‖metric.symm.toContinuousLinearMap‖*‖P‖)*‖H‖
  rw [coordNorm,projected]
  calc
    _≤‖P (metric.symm H)‖:=(N₀.row y₀).ker.norm_orthogonalProjectionOnto_apply_le _
    _≤‖P‖*‖metric.symm H‖:=P.le_opNorm _
    _≤‖P‖*(‖metric.symm.toContinuousLinearMap‖*‖H‖):=
      mul_le_mul_of_nonneg_left (metric.symm.toContinuousLinearMap.le_opNorm H) (norm_nonneg _)
    _=_:=by ring

/-- This is the same endpoint reader, using its original fixed graph.
No replacement of the graph or of the chart metric is made. -/
theorem normalizedMeanReaderLift_eq (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (z:Model) (same:N₀.metric z=metric) :
    nativeMeanGraphRead N₀ graph coordinates z =
      normalizedMeanReaderLift N₀ y₀ graph coordinates metric
        (metricKernelProjection metric (N₀.row z)) := by
  unfold nativeMeanGraphRead
  rw [same]
  rfl

theorem normalizedMeanGraphRead_norm (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (z:Model) (same:N₀.metric z=metric)
    (K:ℝ) (projectionPrice:‖metricKernelProjection metric (N₀.row z)‖≤K) :
    ‖nativeMeanGraphRead N₀ graph coordinates z‖≤
      ‖metric.symm.toContinuousLinearMap‖*K := by
  rw [normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z same]
  calc
    _≤‖normalizedMeanReaderLift N₀ y₀ graph coordinates metric‖*
        ‖metricKernelProjection metric (N₀.row z)‖:=
      (normalizedMeanReaderLift N₀ y₀ graph coordinates metric).le_opNorm _
    _≤‖metric.symm.toContinuousLinearMap‖*
        ‖metricKernelProjection metric (N₀.row z)‖:=
      mul_le_mul_of_nonneg_right
        (normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric) (norm_nonneg _)
    _≤_:=mul_le_mul_of_nonneg_left projectionPrice (norm_nonneg _)

/-- The normalized reader pays exactly the actual row's spatial chain
rule and the fixed inverse metric. The changing graph inclusion does
not enter this reader's derivative budget. -/
theorem normalizedMeanGraphRead_weighted_jets (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ q:Fibre,q≠0→0<metric q q)
    (same:EqOn N₀.metric (fun _=>metric) N₀.domain)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R price:ℝ)
    (hprice:0≤price) (rowPrice:WeightedJetBound J v Z N₀.row R)
    (projectionPrice:∀ z∈Z,FullMeanReaderJetPrice metric J price (N₀.row z)) :
    WeightedJetBound J v Z (nativeMeanGraphRead N₀ graph coordinates)
      (‖metric.symm.toContinuousLinearMap‖*
        ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J)) := by
  let U:Set (Fibre→L[ℝ]CriticalEmbedding.E h):={C | Surjective C}
  let op:(Fibre→L[ℝ]CriticalEmbedding.E h)→Fibre→L[ℝ]Fibre:=metricKernelProjection metric
  let actual:=op ∘ N₀.row
  let lift:=normalizedMeanReaderLift N₀ y₀ graph coordinates metric
  have oU:IsOpen U:=CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have regOp:ContDiffOn ℝ ∞ op U:=
    contDiffOn_metricKernelProjection (fun _=>metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _=>positive) (fun _ h=>h)
  have regActual:ContDiffOn ℝ ∞ actual N₀.domain:=
    regOp.comp N₀.rowSmooth (fun z hz=>N₀.onto z hz)
  have liftNorm:‖lift‖≤‖metric.symm.toContinuousLinearMap‖:=
    normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric
  have rNonneg:0≤R:=rowPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  have atN:=inside hx
  have sameRead:nativeMeanGraphRead N₀ graph coordinates=ᶠ[𝓝 x] lift ∘ actual:=
    (N₀.openDomain.mem_nhds atN).mono fun z hz=>
      normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z (same hz)
  have actualPrice:=weighted_spatial_operator_comp_price N₀.row op N₀.openDomain oU
    N₀.rowSmooth regOp x atN hx (N₀.onto x atN) v J R price rowPrice
      (fun l hl=>(projectionPrice x hx).2.1 l hl) k hk
  have outer:=lift.norm_iteratedFDeriv_comp_left
    (regActual.contDiffAt (N₀.openDomain.mem_nhds atN)) (by simp : (k:ℕ∞ω)≤∞)
  calc
    _=(v:ℝ)^k*‖iteratedFDeriv ℝ k (lift ∘ actual) x‖:=by
      rw [(sameRead.iteratedFDeriv ℝ k).eq_of_nhds]
    _≤(v:ℝ)^k*(‖lift‖*‖iteratedFDeriv ℝ k actual x‖):=
      mul_le_mul_of_nonneg_left outer (pow_nonneg v.property.le _)
    _≤(v:ℝ)^k*(‖metric.symm.toContinuousLinearMap‖*‖iteratedFDeriv ℝ k actual x‖):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right liftNorm (norm_nonneg _)) (pow_nonneg v.property.le _)
    _=‖metric.symm.toContinuousLinearMap‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k actual x‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left actualPrice (norm_nonneg _)

#print axioms normalizedMeanReaderLift_norm
#print axioms normalizedMeanGraphRead_norm
#print axioms normalizedMeanGraphRead_weighted_jets


/-- Project the complete priced physical column with the same normalized
kernel reader. Every derivative of the reader and of the original
column is included, with one fixed graph and one fixed inverse metric. -/
theorem normalizedMeanGraphColumn_weighted_jets
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ q:Fibre,q≠0→0<metric q q)
    (same:EqOn N₀.metric (fun _=>metric) N₀.domain)
    (column:Model→StrongDual ℝ Fibre)
    (smoothColumn:ContDiffOn ℝ ∞ column N₀.domain)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R price S:ℝ)
    (hprice:0≤price) (rowPrice:WeightedJetBound J v Z N₀.row R)
    (projectionPrice:∀ z∈Z,FullMeanReaderJetPrice metric J price (N₀.row z))
    (columnPrice:WeightedJetBound J v Z column S) :
    WeightedJetBound J v Z
      (fun z=>nativeMeanGraphRead N₀ graph coordinates z (column z))
      (2^J*(‖metric.symm.toContinuousLinearMap‖*
        ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J))*S) := by
  have readerPrice:=normalizedMeanGraphRead_weighted_jets N₀ y₀ graph coordinates
    projected isometric metric positive same inside v J R price hprice rowPrice projectionPrice
  exact weighted_jet_apply (nativeMeanGraphRead N₀ graph coordinates) column N₀.openDomain
    (nativeMeanGraphRead_smooth N₀ graph coordinates) smoothColumn inside v J readerPrice columnPrice

#print axioms normalizedMeanGraphColumn_weighted_jets


/-- A first derivative bound on the same convex row tube controls the
actual normalized reader. Its fixed graph coordinates do not vary. -/
theorem normalizedMeanGraphRead_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (metricAtBase:N₀.metric y₀=metric) (metricAtPoint:N₀.metric z=metric)
    (O:Set (Fibre→L[ℝ]CriticalEmbedding.E h)) (opened:IsOpen O) (convex:Convex ℝ O)
    (sur:∀ C₀∈O,Surjective C₀) (atBase:N₀.row y₀∈O) (atPoint:N₀.row z∈O)
    {K₀ η:ℝ} (hK:0≤K₀) (hη:0≤η)
    (paid:∀ C₀∈O,FullMeanReaderJetPrice metric 1 K₀ C₀)
    (row:‖N₀.row z-N₀.row y₀‖≤η) :
    ‖nativeMeanGraphRead N₀ graph coordinates z-nativeMeanGraphRead N₀ graph coordinates y₀‖≤
      (‖metric.symm.toContinuousLinearMap‖*K₀)*η := by
  let op:(Fibre→L[ℝ]CriticalEmbedding.E h)→Fibre→L[ℝ]Fibre:=metricKernelProjection metric
  let lift:=normalizedMeanReaderLift N₀ y₀ graph coordinates metric
  have regular:ContDiffOn ℝ ∞ op O :=
    contDiffOn_metricKernelProjection (fun _=>metric) id contDiffOn_const
      contDiff_id.contDiffOn (fun _ _=>positive) sur
  have first (C₀:Fibre→L[ℝ]CriticalEmbedding.E h) (hc:C₀∈O) :
      ‖fderiv ℝ op C₀‖≤K₀ := by
    simpa only [norm_iteratedFDeriv_one] using (paid C₀ hc).2.1 1 le_rfl
  have projectionPrice:‖op (N₀.row z)-op (N₀.row y₀)‖≤K₀*η :=
    (convex.norm_image_sub_le_of_norm_fderiv_le
      (fun C₀ hc=>(regular.contDiffAt (opened.mem_nhds hc)).differentiableAt (by simp))
      first atBase atPoint).trans (mul_le_mul_of_nonneg_left row hK)
  rw [normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z metricAtPoint,
    normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric y₀ metricAtBase]
  change ‖lift (op (N₀.row z))-lift (op (N₀.row y₀))‖≤_
  rw [←map_sub]
  calc
    _≤‖lift‖*‖op (N₀.row z)-op (N₀.row y₀)‖:=lift.le_opNorm _
    _≤‖metric.symm.toContinuousLinearMap‖*(K₀*η):=
      mul_le_mul (normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric)
        projectionPrice (norm_nonneg _) (norm_nonneg _)
    _=(‖metric.symm.toContinuousLinearMap‖*K₀)*η:=(mul_assoc _ _ _).symm

/-- The actual coordinate vector uses both the change of its complete
column and the change of its same normalized reader. -/
theorem normalizedMeanGraphColumn_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (metricAtBase:N₀.metric y₀=metric) (metricAtPoint:N₀.metric z=metric)
    (O:Set (Fibre→L[ℝ]CriticalEmbedding.E h)) (opened:IsOpen O) (convex:Convex ℝ O)
    (sur:∀ C₀∈O,Surjective C₀) (atBase:N₀.row y₀∈O) (atPoint:N₀.row z∈O)
    {K₀ η price M₀:ℝ} (hK:0≤K₀) (hη:0≤η) (hp:0≤price) (hM:0≤M₀)
    (paid:∀ C₀∈O,FullMeanReaderJetPrice metric 1 K₀ C₀)
    (row:‖N₀.row z-N₀.row y₀‖≤η) (column:Model→StrongDual ℝ Fibre)
    (atBaseColumn:‖column y₀‖≤M₀)
    (columnChange:‖column z-column y₀‖≤price*η) :
    ‖nativeMeanGraphRead N₀ graph coordinates z (column z)-
      nativeMeanGraphRead N₀ graph coordinates y₀ (column y₀)‖≤
        (‖metric.symm.toContinuousLinearMap‖*K₀)*(price+M₀)*η := by
  let read:=nativeMeanGraphRead N₀ graph coordinates
  have readerChange:=normalizedMeanGraphRead_oscillation N₀ y₀ z graph coordinates
    projected isometric metric positive metricAtBase metricAtPoint O opened convex
    sur atBase atPoint hK hη paid row
  have readerPrice:=normalizedMeanGraphRead_norm N₀ y₀ graph coordinates projected isometric
    metric z metricAtPoint K₀ (paid (N₀.row z) atPoint).1
  have split : read z (column z)-read y₀ (column y₀)=
      read z (column z-column y₀)+(read z-read y₀) (column y₀) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  change ‖read z (column z)-read y₀ (column y₀)‖≤_
  rw [split]
  calc
    _≤‖read z (column z-column y₀)‖+‖(read z-read y₀) (column y₀)‖:=norm_add_le _ _
    _≤‖read z‖*‖column z-column y₀‖+‖read z-read y₀‖*‖column y₀‖:=
      add_le_add ((read z).le_opNorm _) ((read z-read y₀).le_opNorm _)
    _≤(‖metric.symm.toContinuousLinearMap‖*K₀)*(price*η)+
        ((‖metric.symm.toContinuousLinearMap‖*K₀)*η)*M₀:=
      add_le_add
        (mul_le_mul readerPrice columnChange (norm_nonneg _) (by positivity))
        (mul_le_mul readerChange atBaseColumn (norm_nonneg _) (by positivity))
    _=_:=by ring

#print axioms normalizedMeanGraphRead_oscillation
#print axioms normalizedMeanGraphColumn_oscillation

end NormalizedGraphReaderPrice

/-- The unit stress comparison pays for a coordinate covector through
the right input of the actual chart metric. The same physical column
and the same prescribed-unit stress are used on both sides. -/
theorem physical_menu_coordinate_floor
    (P₀ : PhysicalMeanMenu N y hy Ω) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (margin U₀ G₀ K₀ : ℝ) (hm : 0<margin) (hU : 0<U₀) (hG : 0<G₀) (hK : 0<K₀)
    (metricPrice : ‖(N.metric y).toContinuousLinearMap‖≤K₀)
    (liftPrice : ∀ u,‖P₀.coordinates.symm u‖≤G₀*‖u‖)
    (unitPrice : ∀ q:Fibre,let Q:=(originalChartTensorEquiv tensor hx).symm q
        stressMetricForm g₀ x Q Q=1 → ‖q‖≤U₀)
    (physical : ∀ q:Fibre,q∈(N.row y).ker →
      let Q:=(originalChartTensorEquiv tensor hx).symm q
      stressMetricForm g₀ x Q Q=1 → ∃ j,margin≤P₀.column j q) :
    ∀ u:CriticalEmbedding.E P₀.dim,‖u‖=1 →
      ∃ j,margin/(K₀*G₀*U₀)≤ inner ℝ (P₀.vector j) u := by
  intro u unitU
  have nu : u≠0 := by intro zero; simp only [zero,norm_zero] at unitU; norm_num at unitU
  obtain ⟨v,nv,dual⟩ := physical_right_kernel_read (hy:=hy) P₀.coordinates u nu
  let co := originalChartTensorEquiv tensor hx
  let a := (Real.sqrt (stressMetricForm g₀ x (co.symm (v:Fibre)) (co.symm (v:Fibre))))⁻¹
  obtain ⟨ha,ker,_,energy⟩ := actual_row_normalize_stress tensor g₀ x hx (N.row y)
    (v:Fibre) v.property (fun zero => nv (Subtype.ext zero))
  let q : Fibre := a • (v:Fibre)
  have uq : ‖q‖≤U₀ := unitPrice q energy
  let w := P₀.coordinates.symm u
  have wu : ‖(w:Fibre)‖≤G₀ := by simpa only [w,unitU,mul_one] using liftPrice u
  have readOne : N.metric y (w:Fibre) (v:Fibre)=1 := by
    rw [dual,show P₀.coordinates w=u from P₀.coordinates.apply_symm_apply u,
      real_inner_self_eq_norm_sq,unitU,one_pow]
  have readScale : N.metric y (w:Fibre) q=a := by
    change N.metric y (w:Fibre) (a • (v:Fibre))=a
    rw [map_smul,smul_eq_mul,readOne,mul_one]
  have scaleBound : a≤K₀*G₀*U₀ := calc
    a = ‖N.metric y (w:Fibre) q‖ := by rw [readScale,Real.norm_eq_abs,abs_of_pos ha]
    _ ≤ ‖N.metric y (w:Fibre)‖*‖q‖ := (N.metric y (w:Fibre)).le_opNorm q
    _ ≤ (K₀*G₀)*U₀ := by
      apply mul_le_mul _ uq (norm_nonneg q) (mul_nonneg hK.le hG.le)
      exact ((N.metric y).toContinuousLinearMap.le_opNorm (w:Fibre)).trans
        (mul_le_mul metricPrice wu (norm_nonneg _) hK.le)
  obtain ⟨j,good⟩ := physical q ker energy
  change margin≤P₀.column j (a • (v:Fibre)) at good
  rw [map_smul,smul_eq_mul] at good
  have positive : 0<P₀.column j v :=
    pos_of_mul_pos_right (hm.trans_le good) ha.le
  have value : inner ℝ (P₀.vector j) u=P₀.column j v := by
    change inner ℝ (P₀.coordinates (N.projectMean y hy (P₀.column j))) u=_
    rw [←dual,projected_mean_kernel_read]
  refine ⟨j,?_⟩
  rw [value,div_le_iff₀ (mul_pos (mul_pos hK hG) hU),mul_comm]
  exact good.trans (mul_le_mul_of_nonneg_right scaleBound positive.le)

/-- One positive coordinate margin works on every original cutoff core.
The numerical margin is chosen before the chart point, the realized
row, the moving graph and its finite list of actual physical columns. -/
theorem original_cutoff_coordinate_margin_all
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ (Ω₁:Type*) [MeasurableSpace Ω₁],∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω₁), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ≤ inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨S,kS,_,_,_,unit⟩ := original_cutoff_unit_stress_compact (atlas:=atlas)
    (g:=g₀) b₀ tensor chart charts
  obtain ⟨U,up⟩ := kS.bddAbove_image continuous_norm.continuousOn
  let cap := max 1 U
  let cost := max 1 ‖metric.toContinuousLinearMap‖
  have hc : 0<cap := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0<cost := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨physicalMargin/(cost*2*cap),div_pos hp (mul_pos (mul_pos hm (by norm_num)) hc),?_⟩
  intro Ω₁ measurable i x hx h₁ F₁ e₁ σ₁ N₁ z hz P₁ same coords pay
  letI : MeasurableSpace Ω₁ := measurable
  refine physical_menu_coordinate_floor P₁ tensor g₀ x (inside i hx) physicalMargin
    cap 2 cost hp hc (by norm_num) hm ?_ coords ?_ pay
  · rw [same]
    exact le_max_right _ _
  · intro q Q hq
    exact (up ⟨q,unit i x hx q hq,rfl⟩).trans (le_max_right _ _)

theorem original_cutoff_coordinate_margin
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ≤ inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨γ,hγ,works⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) b₀ tensor g₀
    chart charts metric physicalMargin hp
  exact ⟨γ,hγ,works Ω⟩

#print axioms exists_normalized_mean_kernel_graph
#print axioms original_cutoff_coordinate_margin


section QuantitativeKernelGraph

variable {X₀ S₀ W₀ Y₀ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]

/-- The inverse estimate uses the genuine finite-dimensional operator.
It also applies to the zero space. -/
theorem near_identity_equiv_with_inverse_bound (a : Y₀ →L[ℝ] Y₀)
    («near» : ‖a - ContinuousLinearMap.id ℝ Y₀‖ ≤ (1:ℝ)/2) :
    ∃ q : Y₀ ≃L[ℝ] Y₀, q.toContinuousLinearMap = a ∧
      ‖q.symm.toContinuousLinearMap‖ ≤ 2 := by
  have lower (v : Y₀) : ‖v‖ ≤ 2 * ‖a v‖ := by
    have split : v = a v - (a - ContinuousLinearMap.id ℝ Y₀) v := by simp
    have bound : ‖v‖ ≤ ‖a v‖ + ((1:ℝ)/2) * ‖v‖ := by
      calc
        ‖v‖ = ‖a v - (a - ContinuousLinearMap.id ℝ Y₀) v‖ := congrArg norm split
        _ ≤ ‖a v‖ + ‖(a - ContinuousLinearMap.id ℝ Y₀) v‖ := norm_sub_le _ _
        _ ≤ ‖a v‖ + ((1:ℝ)/2) * ‖v‖ := add_le_add le_rfl
          (((a - ContinuousLinearMap.id ℝ Y₀).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right «near» (norm_nonneg v)))
    linarith
  have injective : Injective a := by
    intro u v same
    have zero : a (u-v) = 0 := by rw [map_sub,same,sub_self]
    have bound := lower (u-v)
    rw [zero,norm_zero,mul_zero] at bound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  let q := (LinearEquiv.ofBijective a.toLinearMap
    ⟨injective,LinearMap.surjective_of_injective injective⟩).toContinuousLinearEquiv
  refine ⟨q,rfl,?_⟩
  apply q.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num)
  intro v
  have same : a (q.symm v) = v := q.apply_symm_apply v
  simpa only [same] using lower (q.symm v)

/-- The numerical row radius uses the actual inverse on the center
kernel complement. It is fixed before any spatial ball is tested. -/
def nativeKernelRowCost (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) : ℝ :=
  1 + ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖

theorem nativeKernelRowCost_pos (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) :
    0 < nativeKernelRowCost b₀ onto := by
  unfold nativeKernelRowCost
  positivity

/-- Any already paid right inverse bounds the same orthogonal
complement inverse. The projection is the original center projection. -/
theorem kernel_complement_inverse_eq_projection_rightInverse
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (R₀ : W₀ →L[ℝ] S₀)
    (right : RightInverse R₀ b₀) :
    (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap =
      b₀.kerᗮ.orthogonalProjectionOnto.comp R₀ := by
  ext w
  apply (supportedRankKernelComplementEquiv b₀ onto).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change w = b₀ (b₀.kerᗮ.orthogonalProjectionOnto (R₀ w))
  rw [b₀.ker.orthogonalProjectionOnto_orthogonal]
  change w = b₀ (R₀ w - b₀.ker.starProjection (R₀ w))
  have killed : b₀ (b₀.ker.starProjection (R₀ w)) = 0 :=
    (b₀.ker.orthogonalProjectionOnto (R₀ w)).property
  rw [map_sub,killed,sub_zero]
  exact (right w).symm

theorem nativeKernelRowCost_le_of_rightInverse
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (R₀ : W₀ →L[ℝ] S₀)
    (right : RightInverse R₀ b₀) {K₀ : ℝ} (price : ‖R₀‖ ≤ K₀) :
    nativeKernelRowCost b₀ onto ≤ 1 + K₀ := by
  have invPrice :
      ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ ≤ ‖R₀‖ := by
    rw [kernel_complement_inverse_eq_projection_rightInverse b₀ onto R₀ right]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    exact (b₀.kerᗮ.norm_orthogonalProjectionOnto_apply_le (R₀ w)).trans (R₀.le_opNorm w)
  exact add_le_add le_rfl (invPrice.trans price)

/-- The actual left and right blocks have the same center inverse fee;
the product-coordinate norm introduces no extra dimension factor. -/
theorem kernel_blocks_norm_le (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀)
    (c₀ : S₀ →L[ℝ] W₀) :
    ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ ≤
        ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ * ‖c₀‖ ∧
      ‖supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ ≤
        ‖(supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap‖ * ‖c₀‖ := by
  let q := (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖q (c₀ ((u:S₀)+0))‖ ≤ (‖q‖*‖c₀‖)*‖u‖
    rw [add_zero]
    calc
      _ ≤ ‖q‖ * ‖c₀ (u:S₀)‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖c₀‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (c₀.le_opNorm (u:S₀)) (norm_nonneg _)
      _ = _ := by ring
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖q (c₀ (0+(u:S₀)))‖ ≤ (‖q‖*‖c₀‖)*‖u‖
    rw [zero_add]
    calc
      _ ≤ ‖q‖ * ‖c₀ (u:S₀)‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖c₀‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (c₀.le_opNorm (u:S₀)) (norm_nonneg _)
      _ = _ := by ring

/-- A numerical ball of rows pays both the actual invertible right
block and the norm of the original kernel parametrization. -/
theorem kernel_parametrization_normalized_of_row
    (b₀ : S₀ →L[ℝ] W₀) (onto : Surjective b₀) (c₀ : S₀ →L[ℝ] W₀)
    («near» : nativeKernelRowCost b₀ onto * ‖c₀-b₀‖ < (1:ℝ)/4) :
    (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)).IsInvertible ∧
      ‖supportedKernelParametrization b₀ onto c₀‖ ≤ 2 := by
  let q := (supportedRankKernelComplementEquiv b₀ onto).symm.toContinuousLinearMap
  have fee : ‖q‖ ≤ nativeKernelRowCost b₀ onto := by
    change ‖q‖ ≤ 1+‖q‖
    linarith
  have paid : ‖q‖*‖c₀-b₀‖ < (1:ℝ)/4 :=
    (mul_le_mul_of_nonneg_right fee (norm_nonneg _)).trans_lt «near»
  have leftEq :
      supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀) =
      supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto (c₀-b₀)) := by
    have vanish : supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto b₀) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      change q (b₀ ((u:S₀)+0)) = 0
      rw [add_zero,show b₀ (u:S₀) = 0 from u.property,map_zero]
    simp only [map_sub,vanish,sub_zero]
  have rightEq :
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) -
        ContinuousLinearMap.id ℝ b₀.kerᗮ =
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto (c₀-b₀)) := by
    simp only [map_sub,supportedRankKernelChartOperator_right]
  have leftPrice :
      ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ < (1:ℝ)/4 := by
    rw [leftEq]
    exact (kernel_blocks_norm_le b₀ onto (c₀-b₀)).1.trans_lt paid
  have rightPrice :
      ‖supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) -
        ContinuousLinearMap.id ℝ b₀.kerᗮ‖ ≤ (1:ℝ)/2 := by
    rw [rightEq]
    exact ((kernel_blocks_norm_le b₀ onto (c₀-b₀)).2.trans_lt paid).le.trans (by norm_num)
  obtain ⟨e₀,same,inversePrice⟩ := near_identity_equiv_with_inverse_bound
    (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)) rightPrice
  refine ⟨⟨e₀,same⟩,?_⟩
  have graphPrice : ‖supportedRankKernelGraph b₀ onto c₀‖ ≤ (1:ℝ)/2 := by
    unfold supportedRankKernelGraph supportedKernelBlockGraph
    rw [norm_neg,←same,ContinuousLinearMap.inverse_equiv]
    calc
      _ ≤ ‖e₀.symm.toContinuousLinearMap‖ *
          ‖supportedKernelLeftBlock (supportedRankKernelChartOperator b₀ onto c₀)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2*((1:ℝ)/4) :=
        mul_le_mul inversePrice leftPrice.le (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  change ‖(u:S₀)+(supportedRankKernelGraph b₀ onto c₀ u:S₀)‖ ≤ 2*‖u‖
  calc
    _ ≤ ‖u‖+‖supportedRankKernelGraph b₀ onto c₀ u‖ := norm_add_le _ _
    _ ≤ ‖u‖+((1:ℝ)/2)*‖u‖ := add_le_add le_rfl
      (((supportedRankKernelGraph b₀ onto c₀).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right graphPrice (norm_nonneg _)))
    _ ≤ _ := by nlinarith [norm_nonneg u]

/-- The domain of this normalized graph is the displayed numerical
row neighborhood. It is not chosen by a later continuity shrink. -/
theorem exists_quantitative_normalized_kernel_graph
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀) (atCenter : y₀∈O₀)
    (onto : Surjective (B₀ y₀)) :
    ∃ graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀,
      graph.domain = O₀ ∩ {z | nativeKernelRowCost (B₀ y₀) onto *
        ‖B₀ z-B₀ y₀‖ < (1:ℝ)/4} ∧
      graph.coordinates = (B₀ y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization (B₀ y₀) onto (B₀ z) := by
  classical
  let U₀ := O₀ ∩ {z | nativeKernelRowCost (B₀ y₀) onto *
    ‖B₀ z-B₀ y₀‖ < (1:ℝ)/4}
  have continuousPrice : ContinuousOn
      (fun z => nativeKernelRowCost (B₀ y₀) onto * ‖B₀ z-B₀ y₀‖) O₀ :=
    continuousOn_const.mul (regular.continuousOn.sub continuousOn_const).norm
  have openU : IsOpen U₀ :=
    continuousPrice.isOpen_inter_preimage opened (isOpen_Iio (a:=(1:ℝ)/4))
  have centerU : y₀∈U₀ := ⟨atCenter,by norm_num⟩
  have blocks (z : X₀) (hz : z∈U₀) :=
    kernel_parametrization_normalized_of_row (B₀ y₀) onto (B₀ z) hz.2
  have charts (z : X₀) (hz : z∈U₀) :=
    kernelParametrization_chart (B₀ y₀) onto (B₀ z) (blocks z hz).1
  choose eqv forward backward using charts
  let inclusion := fun z => supportedKernelParametrization (B₀ y₀) onto (B₀ z)
  have smoothInclusion : ContDiffOn ℝ ∞ inclusion U₀ := by
    intro z hz
    obtain ⟨e₀,same⟩ := (blocks z hz).1
    exact (supportedKernelParametrization_contDiffAt (B₀ y₀) onto (B₀ z) e₀ same.symm).comp_contDiffWithinAt z ((regular.mono (show U₀⊆O₀ from inter_subset_left)) z hz)
  exact ⟨{
      domain:=U₀,isOpen_domain:=openU,center_mem:=centerU,
      inclusion:=inclusion,smooth_inclusion:=smoothInclusion,
      coordinates:=(B₀ y₀).ker.orthogonalProjectionOnto,
      fiberEquiv:=eqv,inclusion_eq:=fun z hz u => (forward z hz u).symm,
      coordinates_eq:=fun z hz u => (backward z hz u).symm},
    rfl,rfl,fun z hz => (blocks z hz).2,fun _ => rfl⟩

/-- Test a preselected closed spatial ball in the same graph. A paid
first spatial derivative gives its actual row oscillation. -/
theorem quantitative_kernel_graph_closedBall
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀)
    (onto : Surjective (B₀ y₀))
    (graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀)
    (domain : graph.domain=O₀∩{z | nativeKernelRowCost (B₀ y₀) onto *
      ‖B₀ z-B₀ y₀‖<(1:ℝ)/4})
    {s₀ w₀ R₀ : ℝ} (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : nativeKernelRowCost (B₀ y₀) onto * R₀ * s₀ < w₀/4) :
    Metric.closedBall y₀ s₀⊆graph.domain := by
  have derivative (z : X₀) (hz : z∈Metric.closedBall y₀ s₀) :
      ‖fderiv ℝ B₀ z‖ ≤ R₀/w₀ := by
    apply (le_div_iff₀ hw).2
    simpa only [mul_comm] using first z hz
  intro z hz
  rw [domain]
  refine ⟨inside hz,?_⟩
  have oscillation := (convex_closedBall y₀ s₀).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (regular.contDiffAt (opened.mem_nhds (inside hu))).differentiableAt (by simp))
    derivative (Metric.mem_closedBall_self hs) hz
  have distance : ‖z-y₀‖≤s₀ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have scaled : nativeKernelRowCost (B₀ y₀) onto * (R₀/w₀*s₀)<(1:ℝ)/4 := by
    rw [show nativeKernelRowCost (B₀ y₀) onto * (R₀/w₀*s₀) =
      (nativeKernelRowCost (B₀ y₀) onto*R₀*s₀)/w₀ by ring]
    apply (div_lt_iff₀ hw).2
    exact small.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left
    (oscillation.trans (mul_le_mul_of_nonneg_left distance (div_nonneg hR hw.le)))
    (nativeKernelRowCost_pos (B₀ y₀) onto).le).trans_lt scaled

/-- An early bound for an already chosen right inverse can be used in
the same numerical test. The tested graph and spatial ball do not change. -/
theorem quantitative_kernel_graph_closedBall_of_rightInverse
    (B₀ : X₀ → S₀ →L[ℝ] W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀)
    (onto : Surjective (B₀ y₀))
    (graph : KernelAtlasChart B₀ (B₀ y₀).ker y₀)
    (domain : graph.domain=O₀∩{z | nativeKernelRowCost (B₀ y₀) onto *
      ‖B₀ z-B₀ y₀‖<(1:ℝ)/4})
    (inverse : W₀→L[ℝ]S₀) (right : RightInverse inverse (B₀ y₀))
    {K₀ s₀ w₀ R₀ : ℝ} (price : ‖inverse‖≤K₀)
    (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    Metric.closedBall y₀ s₀⊆graph.domain := by
  apply quantitative_kernel_graph_closedBall B₀ opened regular y₀ onto graph domain hs hw hR inside first
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (nativeKernelRowCost_le_of_rightInverse (B₀ y₀) onto inverse right price) hR) hs).trans_lt small


/-- Invertibility of the genuine complement block proves surjectivity
of the same nearby row, before a normal-mean domain is constructed. -/
theorem kernel_row_surjective_of_right_block
    (b₀ : S₀→L[ℝ]W₀) (onto : Surjective b₀) (c₀ : S₀→L[ℝ]W₀)
    (invertible :
      (supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀)).IsInvertible) :
    Surjective c₀ := by
  obtain ⟨e₀,same⟩ := invertible
  let base := supportedRankKernelComplementEquiv b₀ onto
  have rightValue (u : b₀.kerᗮ) :
      supportedKernelRightBlock (supportedRankKernelChartOperator b₀ onto c₀) u =
        base.symm (c₀ (u:S₀)) := by
    change base.symm (c₀ (0+(u:S₀)))=base.symm (c₀ (u:S₀))
    rw [zero_add]
  intro w
  refine ⟨(e₀.symm (base.symm w):S₀),?_⟩
  apply base.symm.injective
  rw [←rightValue,←same]
  exact e₀.apply_symm_apply (base.symm w)

theorem kernel_row_surjective_of_row
    (b₀ : S₀→L[ℝ]W₀) (onto : Surjective b₀) (c₀ : S₀→L[ℝ]W₀)
    («near» : nativeKernelRowCost b₀ onto*‖c₀-b₀‖<(1:ℝ)/4) :
    Surjective c₀ :=
  kernel_row_surjective_of_right_block b₀ onto c₀
    (kernel_parametrization_normalized_of_row b₀ onto c₀ «near»).1

/-- The numerical derivative test supplies the original surjective-row
locus on the prescribed ball. No normal-mean neighborhood is assumed. -/
theorem quantitative_kernel_surjective_closedBall
    (B₀ : X₀→S₀→L[ℝ]W₀) {O₀ : Set X₀} (opened : IsOpen O₀)
    (regular : ContDiffOn ℝ ∞ B₀ O₀) (y₀ : X₀) (atCenter : y₀∈O₀)
    (onto : Surjective (B₀ y₀))
    (inverse : W₀→L[ℝ]S₀) (right : RightInverse inverse (B₀ y₀))
    {K₀ s₀ w₀ R₀ : ℝ} (price : ‖inverse‖≤K₀)
    (hs : 0≤s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆O₀)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ B₀ z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    ∀ z∈Metric.closedBall y₀ s₀,Surjective (B₀ z) := by
  obtain ⟨graph,domain,_,_,_⟩ :=
    exists_quantitative_normalized_kernel_graph B₀ opened regular y₀ atCenter onto
  have included := quantitative_kernel_graph_closedBall_of_rightInverse
    B₀ opened regular y₀ onto graph domain inverse right price hs hw hR inside first small
  intro z hz
  have atGraph := included hz
  rw [domain] at atGraph
  exact kernel_row_surjective_of_row (B₀ y₀) onto (B₀ z) atGraph.2


end QuantitativeKernelGraph

/-- The reached normal mean uses that same explicit graph, with the
fixed center orthogonal projection and inclusion norm at most two. -/
theorem exists_normalized_mean_kernel_graph_quantitative
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=N₀.domain∩{z | nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN) *
        ‖N₀.row z-N₀.row y₀‖<(1:ℝ)/4} ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) :=
  exists_quantitative_normalized_kernel_graph N₀.row N₀.openDomain N₀.rowSmooth
    y₀ atN (N₀.onto y₀ atN)

#print axioms near_identity_equiv_with_inverse_bound
#print axioms kernel_complement_inverse_eq_projection_rightInverse
#print axioms nativeKernelRowCost_le_of_rightInverse
#print axioms kernel_blocks_norm_le
#print axioms kernel_parametrization_normalized_of_row
#print axioms exists_quantitative_normalized_kernel_graph
#print axioms quantitative_kernel_graph_closedBall
#print axioms quantitative_kernel_graph_closedBall_of_rightInverse
#print axioms exists_normalized_mean_kernel_graph_quantitative


/-- The same full metric-row price already contains a genuine right
inverse and its value bound; no additional spectral premise is added. -/
theorem normalized_mean_kernel_cost_of_metric_price
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀)) :
    nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN)≤1+K₀ :=
  nativeKernelRowCost_le_of_rightInverse (N₀.row y₀) (N₀.onto y₀ atN)
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1

/-- Construct the normalized graph on a prescribed spatial ball using
the original metric inverse fee and the actual first row derivative.
The ball is chosen before this construction and is the literal domain. -/
theorem exists_normalized_mean_kernel_graph_on_ball
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ s₀ w₀ R₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀))
    (hs : 0<s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆N₀.domain)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ N₀.row z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=Metric.ball y₀ s₀ ∧ graph.domain⊆N₀.domain ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) := by
  obtain ⟨old,domain,projected,bound,formula⟩ :=
    exists_normalized_mean_kernel_graph_quantitative N₀ y₀ atN
  have closedIncluded := quantitative_kernel_graph_closedBall_of_rightInverse
    N₀.row N₀.openDomain N₀.rowSmooth y₀ (N₀.onto y₀ atN) old domain
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1
    hs.le hw hR inside first small
  have included : Metric.ball y₀ s₀⊆old.domain :=
    fun _ hz => closedIncluded (Metric.ball_subset_closedBall hz)
  let graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀ :=
    {domain:=Metric.ball y₀ s₀,isOpen_domain:=Metric.isOpen_ball,
      center_mem:=Metric.mem_ball_self hs,inclusion:=old.inclusion,
      smooth_inclusion:=old.smooth_inclusion.mono included,coordinates:=old.coordinates,
      fiberEquiv:=fun z hz => old.fiberEquiv z (included hz),
      inclusion_eq:=fun z hz u => old.inclusion_eq z (included hz) u,
      coordinates_eq:=fun z hz u => old.coordinates_eq z (included hz) u}
  exact ⟨graph,rfl,fun _ hz => inside (Metric.ball_subset_closedBall hz),
    projected,fun z hz => bound z (included hz),formula⟩

#print axioms kernel_row_surjective_of_right_block
#print axioms kernel_row_surjective_of_row
#print axioms quantitative_kernel_surjective_closedBall
#print axioms normalized_mean_kernel_cost_of_metric_price
#print axioms exists_normalized_mean_kernel_graph_on_ball


section OriginalFrameOscillation

open CriticalEmbedding.Convergence.Smoothing

/-- A genuine unweighted first spatial price pays the variation of the
same full frame on a prescribed ball. The fee is not divided by its
radius, and can be bought before the physical observation width. -/
theorem normal_mean_frame_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀) :
    ∀ z∈Metric.closedBall y₀ s₀,
      ‖N₀.frame z-N₀.frame y₀‖≤R₀*s₀ ∧
      ‖N₀.frame z‖≤‖N₀.frame y₀‖+R₀*s₀ := by
  have first (z:Model) (hz:z∈Metric.closedBall y₀ s₀) : ‖fderiv ℝ N₀.frame z‖≤R₀ := by
    simpa only [pow_one,one_mul,norm_iteratedFDeriv_one] using paid.2 1 le_rfl z hz
  intro z hz
  have raw:‖N₀.frame z-N₀.frame y₀‖≤R₀*‖z-y₀‖ :=
    (convex_closedBall y₀ s₀).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(N₀.frameSmooth.contDiffAt (N₀.openDomain.mem_nhds (inside hu))).differentiableAt (by simp)) first (Metric.mem_closedBall_self hs) hz
  have distance:‖z-y₀‖≤s₀ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have changePrice:=raw.trans (mul_le_mul_of_nonneg_left distance paid.1)
  refine ⟨changePrice,?_⟩
  calc
    ‖N₀.frame z‖=‖(N₀.frame z-N₀.frame y₀)+N₀.frame y₀‖:=by rw [sub_add_cancel]
    _≤‖N₀.frame z-N₀.frame y₀‖+‖N₀.frame y₀‖:=norm_add_le _ _
    _≤R₀*s₀+‖N₀.frame y₀‖:=add_le_add changePrice le_rfl
    _=‖N₀.frame y₀‖+R₀*s₀:=add_comm _ _

theorem normal_mean_frame_small_on_ball
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀ η:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀)
    (atCenter:‖N₀.frame y₀‖≤1) (small:R₀*s₀≤η) :
    ∀ z∈Metric.closedBall y₀ s₀,‖N₀.frame z-N₀.frame y₀‖≤η ∧ ‖N₀.frame z‖≤1+η := by
  intro z hz
  obtain ⟨variation,value⟩:=normal_mean_frame_oscillation N₀ y₀ hs inside paid z hz
  exact ⟨variation.trans small,value.trans (add_le_add atCenter small)⟩

#print axioms normal_mean_frame_oscillation
#print axioms normal_mean_frame_small_on_ball

end OriginalFrameOscillation

end SignedPhysicalMeans

end RegisteredMetricUnits
set_option quotPrecheck true


section QuantitativeMaterialPartition

open CriticalEmbedding.Convergence.Smoothing

/-- A packing constant is purchased on one fixed compact model ball.
It is independent of every later center, positive scale and finite
family of material labels. -/
theorem uniform_material_packing_price {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
    (ratio : ℝ) :
    ∃ K : ℕ,0<K ∧ ∀ {κ : Type*} [Fintype κ]
      (points : κ→X₀) (center : X₀) (scale : ℝ),0<scale →
      (∀ i,_root_.Dist.dist (points i) center≤ratio*scale) →
      (∀ i j,i≠j→scale<_root_.Dist.dist (points i) (points j)) →
      Fintype.card κ≤K := by
  classical
  have cover : (Metric.closedBall (0:X₀) ratio)⊆
      ⋃ x:X₀,Metric.ball x (1/3:ℝ) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨net,covered⟩ := (isCompact_closedBall (0:X₀) ratio).elim_finite_subcover
    (fun x:X₀=>Metric.ball x (1/3:ℝ)) (fun _=>Metric.isOpen_ball) cover
  refine ⟨net.card+1,Nat.succ_pos _,?_⟩
  intro κ _ points center scale hs bounded separated
  let unit := fun i:κ=>scale⁻¹ • (points i-center)
  have inBall (i:κ) : unit i∈Metric.closedBall (0:X₀) ratio := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖scale⁻¹ • (points i-center)‖≤ratio
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs]
    have paid := mul_le_mul_of_nonneg_left (bounded i) (inv_nonneg.mpr hs.le)
    rw [dist_eq_norm] at paid
    calc
      scale⁻¹*‖points i-center‖≤scale⁻¹*(ratio*scale) := paid
      _=ratio := by field_simp [hs.ne']
  have each (i:κ) : ∃ p∈net,_root_.Dist.dist (unit i) p<(1/3:ℝ) := by
    obtain ⟨p,hp,close⟩ := mem_iUnion₂.mp (covered (inBall i))
    exact ⟨p,hp,Metric.mem_ball.mp close⟩
  choose point member «near» using each
  let choosePoint : κ→↥net := fun i=>⟨point i,member i⟩
  have injective : Injective choosePoint := by
    intro i j eqn
    by_contra different
    have projected := congrArg Subtype.val eqn
    have same : point i=point j := projected
    have nearI : _root_.Dist.dist (unit i) (point j)<(1/3:ℝ) := by
      simpa only [same] using «near» i
    have close : _root_.Dist.dist (unit i) (unit j)<(2/3:ℝ) :=
      (dist_triangle (unit i) (point j) (unit j)).trans_lt (by
        rw [dist_comm (point j) (unit j)]
        linarith only [nearI,«near» j])
    have scaleEq : _root_.Dist.dist (unit i) (unit j)=_root_.Dist.dist (points i) (points j)/scale := by
      change _root_.Dist.dist (scale⁻¹ • (points i-center)) (scale⁻¹ • (points j-center))=_
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs]
      have sameDiff : (points i-center)-(points j-center)=points i-points j := by abel
      rw [sameDiff,dist_eq_norm,div_eq_inv_mul]
    rw [scaleEq] at close
    have far : (1:ℝ)<_root_.Dist.dist (points i) (points j)/scale :=
      (one_lt_div hs).2 (separated i j different)
    linarith
  have card : Fintype.card κ≤net.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective choosePoint injective
  exact card.trans (Nat.le_succ _)

/-- Within a finite cover, select a maximal separated family separately
in each original chart. Every discarded center remains within the
original separation scale of a retained center in the same chart. -/
theorem finite_material_separated_selection {P₀ L₀ X₀ : Type*}
    [PseudoMetricSpace X₀] (source : Finset P₀) (owner : P₀→L₀)
    (point : P₀→X₀) (scale : ℝ) (hs : 0≤scale) :
    ∃ selected : Finset P₀,selected⊆source ∧
      (∀ x∈selected,∀ y∈selected,x≠y→owner x=owner y→scale<_root_.Dist.dist (point x) (point y)) ∧
      ∀ x∈source,∃ y∈selected,owner y=owner x ∧ _root_.Dist.dist (point x) (point y)≤scale := by
  classical
  let separated := fun I:Finset P₀=>
    ∀ x∈I,∀ y∈I,x≠y→owner x=owner y→scale<_root_.Dist.dist (point x) (point y)
  let choices := source.powerset.filter separated
  have inhabited : choices.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    simp [separated]
  obtain ⟨I,hI,maximal⟩ := choices.exists_max_image Finset.card inhabited
  have member := Finset.mem_filter.mp hI
  have subset : I⊆source := Finset.mem_powerset.mp member.1
  have apart : separated I := member.2
  refine ⟨I,subset,apart,?_⟩
  intro x hx
  by_contra failure
  have out : x∉I := by
    intro hit
    exact failure ⟨x,hit,rfl,by simpa using hs⟩
  have far (y:P₀) (hy:y∈I) (same:owner y=owner x) :
      scale<_root_.Dist.dist (point x) (point y) := by
    apply lt_of_not_ge
    intro «near»
    exact failure ⟨y,hy,same,«near»⟩
  have enlarged : separated (insert x I) := by
    intro a ha c hc distinct same
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rcases Finset.mem_insert.mp hc with rfl|hc
      · exact (distinct rfl).elim
      · exact far c hc same.symm
    · rcases Finset.mem_insert.mp hc with rfl|hc
      · simpa only [dist_comm] using far a ha same
      · exact apart a ha c hc distinct same
  have admissible : insert x I∈choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hx subset),enlarged⟩
  have bound := maximal (insert x I) admissible
  rw [Finset.card_insert_of_notMem out] at bound
  omega

/-- The finite physical cover retains the original chart of each
selected point. Separation is imposed before any smooth weight or
Gaussian table is chosen; no material radius is reduced. -/
theorem finite_separated_material_cover {L₀ : Type*}
    (charts : L₀→OpenPartialHomeomorph M Model) (owner : M→L₀)
    (point : M→Model) (target : ∀ x,point x∈(charts (owner x)).target)
    (material : ∀ x,(charts (owner x)).symm (point x)=x)
    (scale : ℝ) (hs : 0<scale) :
    ∃ I : Finset M,
      (∀ x∈I,∀ y∈I,x≠y→owner x=owner y→scale<_root_.Dist.dist (point x) (point y)) ∧
      ∀ p:M,∃ x∈I,p∈(charts (owner x)).source ∧
        _root_.Dist.dist ((charts (owner x)) p) (point x)<2*scale := by
  classical
  let B := fun x:M=>(charts (owner x)).source ∩
    (charts (owner x)) ⁻¹' Metric.ball (point x) scale
  have opened (x:M) : IsOpen (B x) :=
    (charts (owner x)).continuousOn.isOpen_inter_preimage
      (charts (owner x)).open_source Metric.isOpen_ball
  have covers : (univ:Set M)⊆⋃x,B x := by
    intro x _
    have src : x∈(charts (owner x)).source := by
      simpa only [material x] using (charts (owner x)).map_target (target x)
    have same : (charts (owner x)) x=point x :=
      (congrArg (fun p:M=>(charts (owner x)) p) (material x).symm).trans
        ((charts (owner x)).right_inv (target x))
    refine mem_iUnion.mpr ⟨x,src,?_⟩
    change (charts (owner x)) x∈Metric.ball (point x) scale
    rw [same]
    exact Metric.mem_ball_self hs
  obtain ⟨fine,cover⟩ := isCompact_univ.elim_finite_subcover B opened covers
  obtain ⟨I,_,apart,«near»⟩ :=
    finite_material_separated_selection fine owner point scale hs.le
  refine ⟨I,apart,?_⟩
  intro p
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp (cover (mem_univ p))
  obtain ⟨y,hy,same,distance⟩ := «near» x hx
  refine ⟨y,hy,?_,?_⟩
  · simpa only [same] using hp.1
  · rw [same]
    exact (dist_triangle ((charts (owner x)) p) (point x) (point y)).trans_lt
      (by have close:=Metric.mem_ball.mp hp.2; linarith)

/-- Only the local support multiplicity enters the derivative price of
a finite sum. Every derivative outside the original closed support is
zero, so the total number of material labels is irrelevant. -/
theorem weighted_jet_sum_overlap {X₀ Y₀ κ : Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field : κ→X₀→Y₀) {Ω B : Set X₀} (opened : IsOpen Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J K : ℕ) {R : ℝ}
    (price : ∀ i,WeightedJetBound J v B (field i) R)
    (nonneg : 0≤R)
    (overlap : ∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (field i))).card≤K) :
    WeightedJetBound J v B (fun x=>∑ i,field i x) ((K:ℝ)*R) := by
  classical
  refine ⟨mul_nonneg (Nat.cast_nonneg _) nonneg,?_⟩
  intro k hk x hx
  have regular (i:κ) (_:i∈(Finset.univ:Finset κ)) : ContDiffAt ℝ k (field i) x :=
    ((smooth i).contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply regular]
  let live := Finset.univ.filter (fun i:κ=>x∈tsupport (field i))
  have zero (i:κ) (off:x∉tsupport (field i)) :
      iteratedFDeriv ℝ k (field i) x=0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h=>off ((tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=field i) k) h))
  have reduce : (∑ i,iteratedFDeriv ℝ k (field i) x)=
      ∑ i∈live,iteratedFDeriv ℝ k (field i) x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ off
    exact zero i (fun h=>off (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  rw [reduce]
  calc
    (v:ℝ)^k*‖∑ i∈live,iteratedFDeriv ℝ k (field i) x‖≤
        (v:ℝ)^k*∑ i∈live,‖iteratedFDeriv ℝ k (field i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _=∑ i∈live,(v:ℝ)^k*‖iteratedFDeriv ℝ k (field i) x‖ := by
      rw [Finset.mul_sum]
    _≤∑ _i∈live,R := Finset.sum_le_sum (fun i _=>(price i).2 k hk x hx)
    _=(live.card:ℝ)*R := by simp
    _≤(K:ℝ)*R := mul_le_mul_of_nonneg_right (by exact_mod_cast overlap x hx) nonneg

end QuantitativeMaterialPartition


section MaterialPartitionCoordinates

/-- A physical weight read in its owning chart, extended by zero to the
entire Euclidean model. -/
def materialChartPart (e : OpenPartialHomeomorph M Model) (mask : M→ℝ) : Model→ℝ :=
  e.target.indicator (mask ∘ (e.symm:Model→M))

theorem materialChartPart_on_target (e : OpenPartialHomeomorph M Model) (mask : M→ℝ) :
    EqOn (materialChartPart e mask) (mask ∘ (e.symm:Model→M)) e.target := by
  intro z hz
  exact indicator_of_mem hz _

theorem materialChartPart_on_source (e : OpenPartialHomeomorph M Model) (mask : M→ℝ)
    {p : M} (hp : p∈e.source) : materialChartPart e mask (e p)=mask p := by
  have eqn := materialChartPart_on_target e mask (e.map_source hp)
  simpa only [Function.comp_apply,e.left_inv hp] using eqn

/-- Closed physical support lies wholly inside the chart, so its image
is compact and disjoint from every point of the model boundary. -/
theorem materialChartPart_tsupport (e : OpenPartialHomeomorph M Model) (mask : M→ℝ)
    (supported : tsupport mask⊆e.source) :
    tsupport (materialChartPart e mask)=e '' tsupport mask := by
  let part := materialChartPart e mask
  have compact : IsCompact (e '' tsupport mask) :=
    (isClosed_tsupport mask).isCompact.image_of_continuousOn (e.continuousOn.mono supported)
  have live : Function.support part⊆e '' tsupport mask := by
    intro z nz
    by_cases hz : z∈e.target
    · have eqn := materialChartPart_on_target e mask hz
      have hp : mask (e.symm z)≠0 := fun h => nz (eqn.trans h)
      exact ⟨e.symm z,subset_tsupport mask hp,e.right_inv hz⟩
    · exact (nz (indicator_of_notMem hz _)).elim
  refine le_antisymm (closure_minimal live compact.isClosed) ?_
  rintro _ ⟨p,hp,rfl⟩
  by_contra off
  have vanish : part=ᶠ[𝓝 (e p)] 0 := notMem_tsupport_iff_eventuallyEq.mp off
  have src := supported hp
  have «near» : ∀ᶠ q in 𝓝 p,part (e q)=0 :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds src)).tendsto.eventually vanish
  have localZero : mask=ᶠ[𝓝 p] 0 := by
    filter_upwards [e.open_source.mem_nhds src,«near»] with q hq hzero
    exact (materialChartPart_on_source e mask hq).symm.trans hzero
  exact (notMem_tsupport_iff_eventuallyEq.mpr localZero) hp

theorem materialChartPart_regular (e : OpenPartialHomeomorph M Model)
    (atlas : e∈IsManifold.maximalAtlas IM ∞ M) (mask : M→ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (supported : tsupport mask⊆e.source) :
    ContDiff ℝ ∞ (materialChartPart e mask) ∧ HasCompactSupport (materialChartPart e mask) := by
  have supportEq := materialChartPart_tsupport e mask supported
  have compact : IsCompact (e '' tsupport mask) :=
    (isClosed_tsupport mask).isCompact.image_of_continuousOn (e.continuousOn.mono supported)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z∈e.target
    · have pull := ((smooth (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt
      exact pull.congr_of_eventuallyEq ((e.open_target.mem_nhds hz).mono (fun _ h => materialChartPart_on_target e mask h))
    · have off : z∉tsupport (materialChartPart e mask) := by
        rw [supportEq]
        rintro ⟨p,hp,rfl⟩
        exact hz (e.map_source (supported hp))
      have zero : ContDiffAt ℝ ∞ (fun _ : Model => (0:ℝ)) z := contDiffAt_const
      exact zero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp off)
  · change IsCompact (tsupport (materialChartPart e mask))
    rwa [supportEq]

/-- The original half-ball support and full outer buffer imply all
smoothness and support obligations for an active Euclidean window. -/
theorem euclidean_material_part (e : OpenPartialHomeomorph M Model)
    (atlas : e∈IsManifold.maximalAtlas IM ∞ M) (mask : M→ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (center : Model) (r : ℝ) (active : Set Model)
    (physical : tsupport mask⊆e.source ∩ e ⁻¹' Metric.ball center (r/2))
    (buffer : Metric.closedBall center r⊆e.target∩active) :
    let part := materialChartPart e mask
    ContDiff ℝ ∞ part ∧ HasCompactSupport part ∧
      tsupport part=e '' tsupport mask ∧ tsupport part⊆Metric.ball center (r/2) ∧
      tsupport part⊆active ∧ EqOn part (mask ∘ (e.symm:Model→M)) e.target ∧
      e.source.indicator (part ∘ (e:M→Model))=mask := by
  intro part
  have src : tsupport mask⊆e.source := fun _ h => (physical h).1
  obtain ⟨regular,compact⟩ := materialChartPart_regular e atlas mask smooth src
  have supportEq := materialChartPart_tsupport e mask src
  have inside : tsupport part⊆Metric.ball center (r/2) := by
    rw [show tsupport part=e '' tsupport mask from supportEq]
    rintro _ ⟨p,hp,rfl⟩
    exact (physical hp).2
  refine ⟨regular,compact,supportEq,inside,?_,materialChartPart_on_target e mask,?_⟩
  · intro z hz
    have h := Metric.mem_ball.mp (inside hz)
    have nn : 0≤_root_.Dist.dist z center := dist_nonneg
    exact (buffer (Metric.mem_closedBall.mpr (by linarith))).2
  · funext p
    by_cases hp : p∈e.source
    · rw [indicator_of_mem hp]
      exact materialChartPart_on_source e mask hp
    · rw [indicator_of_notMem hp]
      exact (image_eq_zero_of_notMem_tsupport (fun ht => hp (src ht))).symm


/-- The original finite partition in Euclidean coordinates. Extending the
owning-chart evaluations back by zero recovers the same partition at
every material point. All derivative orders up to any specified finite
order have one global bound, including outside the active windows. -/
theorem finite_euclidean_material_partition {κ : Type*} [Fintype κ]
    (P : SmoothPartitionOfUnity κ IM M (Set.univ:Set M))
    (e : κ→OpenPartialHomeomorph M Model) (atlas : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (center : κ→Model) (r : κ→ℝ) (active : κ→Set Model)
    (physical : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source ∩ (e i) ⁻¹' Metric.ball (center i) (r i/2))
    (buffer : ∀ i,Metric.closedBall (center i) (r i)⊆(e i).target ∩ active i) :
    let part := fun i => materialChartPart (e i) (P i)
    (∀ i,ContDiff ℝ ∞ (part i) ∧ HasCompactSupport (part i) ∧
      tsupport (part i)=e i '' tsupport (P i : M→ℝ) ∧ tsupport (part i)⊆active i ∧
      (∀ z,part i z∈Set.Icc (0:ℝ) 1) ∧
      (∀ z∈(e i).target,∀ k:ℕ,iteratedFDeriv ℝ k (part i) z=
        iteratedFDeriv ℝ k ((P i : M→ℝ) ∘ ((e i).symm:Model→M)) z) ∧
      ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k (part i))⊆active i) ∧
    (∀ p:M,∑ i,(e i).source.indicator ((part i) ∘ (e i:M→Model)) p=1) ∧
    ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (part i) z‖≤C := by
  classical
  intro part
  have each (i : κ) := euclidean_material_part (e i) (atlas i) (P i) (P i).contMDiff
    (center i) (r i) (active i) (physical i) (buffer i)
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨regular,compact,same,_,inside,read,_⟩ := each i
    refine ⟨regular,compact,same,inside,?_,?_,?_⟩
    · intro z
      by_cases hz : z∈(e i).target
      · rw [show part i z=P i ((e i).symm z) from read hz]
        exact ⟨P.nonneg i _,P.le_one i _⟩
      · have zero : part i z=0 := indicator_of_notMem hz _
        rw [zero]
        exact ⟨le_rfl,zero_le_one⟩
    · intro z hz k
      have germ : part i=ᶠ[𝓝 z] ((P i : M→ℝ) ∘ ((e i).symm:Model→M)) :=
        ((e i).open_target.mem_nhds hz).mono (fun _ ht => read ht)
      exact (germ.iteratedFDeriv ℝ k).eq_of_nhds
    · intro k
      exact (tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=part i) k).trans inside
  · intro p
    have back (i : κ) : (e i).source.indicator ((part i) ∘ (e i:M→Model)) p=P i p :=
      congrFun (each i).2.2.2.2.2.2 p
    simpa only [back,finsum_fintype] using P.sum_eq_one (Set.mem_univ p)
  · intro J
    have bounded (i : κ) (k : Fin (J+1)) :
        ∃ B:ℝ, 0≤B ∧ ∀ z,‖iteratedFDeriv ℝ k.val (part i) z‖≤B := by
      let f := iteratedFDeriv ℝ k.val (part i)
      have regular : Continuous f := (each i).1.continuous_iteratedFDeriv (by simp)
      have compact : HasCompactSupport f := (each i).2.1.iteratedFDeriv (𝕜:=ℝ) k.val
      have image := compact.isCompact_range regular
      obtain ⟨bound,price⟩ := image.bddAbove_image continuous_norm.continuousOn
      exact ⟨max bound 0,le_max_right _ _,fun z => (price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
    choose B positive price using bounded
    let total := ∑ i,∑ k,B i k
    have nonneg (i : κ) : 0≤∑ k,B i k := Finset.sum_nonneg (fun k _ => positive i k)
    have htotal : 0≤total := Finset.sum_nonneg (fun i _ => nonneg i)
    refine ⟨total+1,by linarith,?_⟩
    intro i k hk z
    let k' : Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have inner₁ : B i k'≤∑ l,B i l :=
      Finset.single_le_sum (fun l _ => positive i l) (Finset.mem_univ k')
    have outer₁ : (∑ l,B i l)≤total := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    exact (price i k' z).trans (inner₁.trans (outer₁.trans (by linarith)))


/-- Reassembling the chart weights in an observing chart preserves
the normalized sum and its complete derivative in each order. The
local chart transition is used only where the owning chart contains
the material point. -/
theorem material_partition_observer_jets {κ : Type*} [Fintype κ]
    (P : SmoothPartitionOfUnity κ IM M (Set.univ:Set M))
    (e : κ→OpenPartialHomeomorph M Model)
    (supported : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source)
    (obs : OpenPartialHomeomorph M Model) (atlas : obs∈IsManifold.maximalAtlas IM ∞ M) :
    let W := fun i z => (e i).source.indicator
      ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)
    (∀ i,W i=(P i : M→ℝ) ∘ (obs.symm:Model→M)) ∧
      (∀ z,∑ i,W i z=1) ∧
      (∀ i,ContDiffOn ℝ ∞ (W i) obs.target) ∧
      (∀ z∈obs.target,∀ k:ℕ,
        (∑ i,iteratedFDeriv ℝ k (W i) z)=iteratedFDeriv ℝ k (fun _ : Model => (1:ℝ)) z) ∧
      ∀ K : Set Model,IsCompact K → K⊆obs.target → ∀ J:ℕ,∃ B>0,
        ∀ z∈K,∀ i,∀ k≤J,‖iteratedFDeriv ℝ k (W i) z‖≤B := by
  classical
  intro W
  have back (i : κ) : W i=(P i : M→ℝ) ∘ (obs.symm:Model→M) := by
    funext z
    by_cases h : obs.symm z∈(e i).source
    · change (e i).source.indicator ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)=_
      rw [indicator_of_mem h]
      exact materialChartPart_on_source (e i) (P i) h
    · change (e i).source.indicator ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)=_
      rw [indicator_of_notMem h]
      exact (image_eq_zero_of_notMem_tsupport (fun hs => h (supported i hs))).symm
  have normalization (z : Model) : ∑ i,W i z=1 := by
    simp only [back,Function.comp_apply]
    simpa only [finsum_fintype] using P.sum_eq_one (Set.mem_univ (obs.symm z))
  have smooth (i : κ) : ContDiffOn ℝ ∞ (W i) obs.target := by
    rw [back]
    intro z hz
    exact ((((P i).contMDiff (obs.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt).contDiffWithinAt
  refine ⟨back,normalization,smooth,?_,?_⟩
  · intro z hz k
    have derivatives (i : κ) (_ : i∈(Finset.univ:Finset κ)) : ContDiffAt ℝ k (W i) z :=
      ((smooth i).contDiffAt (obs.open_target.mem_nhds hz)).of_le (by simp)
    have identity : (fun p => ∑ i,W i p)=(fun _ : Model => (1:ℝ)) := funext normalization
    rw [←iteratedFDeriv_fun_sum_apply derivatives,identity]
  · intro K compact within J
    let charge (z : Model) := ∑ i,∑ k : Fin (J+1),‖iteratedFDeriv ℝ k.val (W i) z‖
    have continuous (i : κ) (k : Fin (J+1)) : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k.val (W i) z‖) K := by
      have hc := (smooth i).continuousOn_iteratedFDerivWithin (m:=k.val) (by simp)
        obs.open_target.uniqueDiffOn
      have eqn := iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=W i) k.val obs.open_target
      have ordinary : ContinuousOn (iteratedFDeriv ℝ k.val (W i)) obs.target :=
        hc.congr (fun _ h => (eqn h).symm)
      exact ordinary.norm.mono within
    have cc : ContinuousOn charge K := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun k _ => (continuous i k).domRestrict))
    obtain ⟨bound,paid⟩ := compact.bddAbove_image cc
    refine ⟨max bound 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro z hz i k h
    let k' : Fin (J+1) := ⟨k,Nat.lt_succ_of_le h⟩
    have one : ‖iteratedFDeriv ℝ k (W i) z‖≤∑ l : Fin (J+1),‖iteratedFDeriv ℝ l.val (W i) z‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg (iteratedFDeriv ℝ l.val (W i) z)) (Finset.mem_univ k')
    have all : (∑ l : Fin (J+1),‖iteratedFDeriv ℝ l.val (W i) z‖)≤charge z :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ => norm_nonneg (iteratedFDeriv ℝ (k : Fin (J+1)).val (W j) z)))
        (Finset.mem_univ i)
    exact one.trans (all.trans ((paid ⟨z,hz,rfl⟩).trans (le_max_left _ _)))

end MaterialPartitionCoordinates


section ActiveMaterialRefinement

/-- Finite selection is made after every original material point has received
its own active window. The selected indices still name those same charts
and windows; each half ball keeps a compact collar inside the full window.
The smooth partition is chosen only after these inclusions are available. -/
theorem finite_active_material_refinement
    (e : M→OpenPartialHomeomorph M Model) (point : M→Model) (active : M→Set Model)
    (target : ∀ x,point x∈(e x).target) (material : ∀ x,(e x).symm (point x)=x)
    (opened : ∀ x,IsOpen (active x)) (present : ∀ x,point x∈active x) :
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x,0<width x ∧ Metric.closedBall (point x) (width x)⊆active x ∩ (e x).target) ∧
      (∀ x∈I,gap≤width x/2) ∧
      (∀ p:M,∃ x∈I,p∈(e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)) ∧
      (∀ x∈I,let core := (e x).symm '' Metric.closedBall (point x) (width x/2)
        IsCompact core ∧
        (e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)⊆core ∧
        core⊆(e x).source ∩ (e x) ⁻¹' active x) ∧
      ∃ part : SmoothPartitionOfUnity ↥I IM M (univ:Set M),
        part.IsSubordinate (fun i => (e i.val).source ∩
          (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2)) ∧
        ∀ p:M,∑ i,part i p=1 := by
  classical
  have each (x:M) : ∃ d>0,
      Metric.closedBall (point x) d⊆active x ∩ (e x).target := by
    obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.mp
      ((opened x).inter (e x).open_target) (point x) ⟨present x,target x⟩
    exact ⟨r/2,half_pos positive,
      (Metric.closedBall_subset_ball (half_lt_self positive)).trans inside⟩
  choose width positive paid using each
  let U (x:M) := (e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)
  have openU (x:M) : IsOpen (U x) :=
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  have atSource (x:M) : x∈(e x).source := by
    simpa only [material x] using (e x).map_target (target x)
  have coordinates (x:M) : (e x) x=point x := by
    calc
      (e x) x=(e x) ((e x).symm (point x)) :=
        congrArg (fun p:M => (e x) p) (material x).symm
      _=point x := (e x).right_inv (target x)
  have fullCover : (univ:Set M)⊆⋃ x,U x := by
    intro p _
    refine mem_iUnion.mpr ⟨p,atSource p,?_⟩
    change (e p) p∈Metric.ball (point p) (width p/2)
    rw [coordinates p]
    exact Metric.mem_ball_self (half_pos (positive p))
  obtain ⟨I,selected⟩ := isCompact_univ.elim_finite_subcover U openU fullCover
  have covers (p:M) : ∃ x∈I,p∈U x :=
    mem_iUnion₂.mp (selected (mem_univ p))
  have finiteFloor (J:Finset M) : ∃ d>0,∀ x∈J,d≤width x/2 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x J _ ih =>
      obtain ⟨d,hd,bound⟩ := ih
      refine ⟨min (width x/2) d,lt_min (half_pos (positive x)) hd,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (bound z hz)
  obtain ⟨gap,gapPos,floor⟩ := finiteFloor I
  have union : (univ:Set M)⊆⋃ i:↥I,U i.val := by
    intro p _
    obtain ⟨x,hx,member⟩ := covers p
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,member⟩
  obtain ⟨part,subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ
    (fun i:↥I => U i.val) (fun i => openU i.val) union
  refine ⟨I,width,gap,gapPos,fun x=>⟨positive x,paid x⟩,floor,covers,?_,part,subordinate,?_⟩
  · intro x _
    have inner : Metric.closedBall (point x) (width x/2)⊆Metric.ball (point x) (width x) :=
      Metric.closedBall_subset_ball (half_lt_self (positive x))
    have innerTarget : Metric.closedBall (point x) (width x/2)⊆(e x).target :=
      inner.trans (Metric.ball_subset_closedBall.trans ((paid x).trans inter_subset_right))
    refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
      ((e x).continuousOn_symm.mono innerTarget),?_,?_⟩
    · intro p hp
      exact ⟨(e x) p,Metric.ball_subset_closedBall hp.2,(e x).left_inv hp.1⟩
    · rintro _ ⟨z,hz,rfl⟩
      have zPaid := paid x (Metric.ball_subset_closedBall (inner hz))
      refine ⟨(e x).map_target zPaid.2,?_⟩
      simpa only [(e x).right_inv zPaid.2] using zPaid.1
  · intro p
    simpa only [finsum_fintype] using part.sum_eq_one (mem_univ p)

#print axioms finite_active_material_refinement

end ActiveMaterialRefinement

/-- One finite choice supplies both the physical partition and its globally
smooth Euclidean representatives. The full buffers lie in the active
windows selected before the partition, and every requested derivative
order has one bound for all of these same representatives. -/
theorem finite_active_euclidean_partition
    (e : M→OpenPartialHomeomorph M Model) (maximal : ∀ x,e x∈IsManifold.maximalAtlas IM ∞ M)
    (point : M→Model) (active : M→Set Model)
    (target : ∀ x,point x∈(e x).target) (material : ∀ x,(e x).symm (point x)=x)
    (opened : ∀ x,IsOpen (active x)) (present : ∀ x,point x∈active x) :
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x,0<width x ∧ Metric.closedBall (point x) (width x)⊆active x ∩ (e x).target) ∧
      (∀ x∈I,gap≤width x/2) ∧
      (∀ p:M,∃ x∈I,p∈(e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)) ∧
      ∃ P : SmoothPartitionOfUnity ↥I IM M (univ:Set M),
        P.IsSubordinate (fun i => (e i.val).source ∩
          (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2)) ∧
        (∀ p:M,∑ i,P i p=1) ∧
        let part := fun i:↥I => materialChartPart (e i.val) (P i)
        (∀ i,ContDiff ℝ ∞ (part i) ∧ HasCompactSupport (part i) ∧
          tsupport (part i)⊆active i.val ∧
          EqOn (part i) ((P i : M→ℝ) ∘ ((e i.val).symm:Model→M)) (e i.val).target ∧
          (∀ z,part i z∈Icc (0:ℝ) 1) ∧
          (∀ z∈(e i.val).target,∀ k:ℕ,iteratedFDeriv ℝ k (part i) z=
            iteratedFDeriv ℝ k ((P i : M→ℝ) ∘ ((e i.val).symm:Model→M)) z) ∧
          ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k (part i))⊆active i.val) ∧
        (∀ p:M,∑ i,(e i.val).source.indicator ((part i) ∘ (e i.val:M→Model)) p=1) ∧
        ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (part i) z‖≤C := by
  classical
  obtain ⟨I,width,gap,positive,paid,floor,cover,collars,P,subordinate,sum⟩ :=
    finite_active_material_refinement e point active target material opened present
  have buffer (i:↥I) :
      Metric.closedBall (point i.val) (width i.val)⊆(e i.val).target ∩ active i.val :=
    fun _ hz => ⟨((paid i.val).2 hz).2,((paid i.val).2 hz).1⟩
  have physical (i:↥I) :
      tsupport (P i : M→ℝ)⊆(e i.val).source ∩
        (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2) := subordinate i
  have realised := finite_euclidean_material_partition P (fun i:↥I => e i.val)
    (fun i => maximal i.val) (fun i => point i.val) (fun i => width i.val)
    (fun i => active i.val) physical buffer
  obtain ⟨each,total,prices⟩ := realised
  refine ⟨I,width,gap,positive,paid,floor,cover,P,subordinate,sum,?_,total,prices⟩
  intro i
  obtain ⟨regular,compact,_,inside,range,jets,support⟩ := each i
  exact ⟨regular,compact,inside,materialChartPart_on_target (e i.val) (P i),range,jets,support⟩

#print axioms finite_active_euclidean_partition


section SquaredMaterialPartition

variable {κ : Type*} [Fintype κ]
  (P : SmoothPartitionOfUnity κ 𝓘(ℝ,CriticalEmbedding.E n) M (univ:Set M))

/-- The denominator is evaluated on the already selected physical
partition. It is positive at every material point, even when no global
inhabitedness assumption is made on the manifold or the index type. -/
def materialPartitionEnergy (x:M) : ℝ := ∑ i,(P i x)^2

theorem materialPartitionEnergy_pos (x:M) : 0<materialPartitionEnergy P x := by
  obtain ⟨i,positive⟩ := P.exists_pos_of_mem (mem_univ x)
  have term : (P i x)^2≤materialPartitionEnergy P x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (P j x)) (Finset.mem_univ i)
  exact (sq_pos_of_pos positive).trans_le term

theorem materialPartitionEnergy_contMDiff :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialPartitionEnergy P) := by
  change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x:M => ∑ i,(P i x)^2)
  exact ContMDiff.sum (t:=Finset.univ) (fun i _ => (P i).contMDiff.pow 2)

/-- A smooth amplitude is obtained by normalising the entire finite
vector of weights, before any Gaussian family is selected. No square
root of an individual partition function is taken. -/
def materialSquareAmplitude (i:κ) (x:M) : ℝ :=
  P i x * (Real.sqrt (materialPartitionEnergy P x))⁻¹

theorem materialSquareAmplitude_contMDiff (i:κ) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialSquareAmplitude P i) := by
  have reciprocal : ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (fun x:M => (Real.sqrt (materialPartitionEnergy P x))⁻¹) := by
    intro x
    have positive := materialPartitionEnergy_pos P x
    exact ((Real.contDiffAt_sqrt positive.ne').inv (Real.sqrt_pos.2 positive).ne').comp_contMDiffAt
      (materialPartitionEnergy_contMDiff P x)
  exact (P i).contMDiff.mul reciprocal

theorem materialSquareAmplitude_nonneg (i:κ) (x:M) :
    0≤materialSquareAmplitude P i x :=
  mul_nonneg (P.nonneg i x) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem materialSquareAmplitude_sum_sq (x:M) :
    ∑ i,(materialSquareAmplitude P i x)^2=1 := by
  unfold materialSquareAmplitude
  simp_rw [mul_pow]
  rw [←Finset.sum_mul,inv_pow,Real.sq_sqrt (materialPartitionEnergy_pos P x).le]
  change materialPartitionEnergy P x * (materialPartitionEnergy P x)⁻¹=1
  exact mul_inv_cancel₀ (materialPartitionEnergy_pos P x).ne'

theorem materialSquareAmplitude_le_one (i:κ) (x:M) :
    materialSquareAmplitude P i x≤1 := by
  have leSum : (materialSquareAmplitude P i x)^2≤∑ j,(materialSquareAmplitude P j x)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [materialSquareAmplitude_sum_sq] at leSum
  nlinarith [materialSquareAmplitude_nonneg P i x]

theorem materialSquareAmplitude_support (i:κ) :
    Function.support (materialSquareAmplitude P i)=Function.support (P i : M→ℝ) := by
  ext x
  have nonzero : (Real.sqrt (materialPartitionEnergy P x))⁻¹≠0 :=
    inv_ne_zero (Real.sqrt_pos.2 (materialPartitionEnergy_pos P x)).ne'
  change P i x * (Real.sqrt (materialPartitionEnergy P x))⁻¹≠0 ↔ P i x≠0
  simp only [mul_ne_zero_iff,nonzero,and_true]

theorem materialSquareAmplitude_tsupport (i:κ) :
    tsupport (materialSquareAmplitude P i)=tsupport (P i : M→ℝ) := by
  change closure (Function.support (materialSquareAmplitude P i))=closure (Function.support (P i : M→ℝ))
  rw [materialSquareAmplitude_support]

/-- The weights consumed by the mean table are exactly the squares of
these smooth amplitudes, with the same material supports and index set. -/
def materialSquarePartition : SmoothPartitionOfUnity κ IM M (univ:Set M) where
  toFun i := ⟨fun x => (materialSquareAmplitude P i x)^2,
    (materialSquareAmplitude_contMDiff P i).pow 2⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := sq_nonneg _
  sum_eq_one' x _ := by
    change (∑ᶠ i,(materialSquareAmplitude P i x)^2)=1
    simpa only [finsum_fintype] using materialSquareAmplitude_sum_sq P x
  sum_le_one' x := by
    change (∑ᶠ i,(materialSquareAmplitude P i x)^2)≤1
    simpa only [finsum_fintype] using (materialSquareAmplitude_sum_sq P x).le

theorem materialSquarePartition_apply (i:κ) (x:M) :
    materialSquarePartition P i x=(materialSquareAmplitude P i x)^2 := rfl

theorem materialSquarePartition_tsupport (i:κ) :
    tsupport (materialSquarePartition P i : M→ℝ)=tsupport (P i : M→ℝ) := by
  have same : Function.support (materialSquarePartition P i : M→ℝ)=
      Function.support (materialSquareAmplitude P i) := by
    ext x
    change (materialSquareAmplitude P i x)^2≠0 ↔ materialSquareAmplitude P i x≠0
    constructor
    · intro nonzero zero
      exact nonzero (by rw [zero]; norm_num)
    · exact fun nonzero => pow_ne_zero _ nonzero
  change closure (Function.support (materialSquarePartition P i : M→ℝ))=_
  rw [same]
  exact materialSquareAmplitude_tsupport P i

theorem materialSquarePartition_subordinate {U : κ→Set M} (subordinate : P.IsSubordinate U) :
    (materialSquarePartition P).IsSubordinate U := by
  intro i
  rw [materialSquarePartition_tsupport]
  exact subordinate i

theorem materialSquarePartition_chart_square (e : OpenPartialHomeomorph M Model) (i:κ) :
    materialChartPart e (materialSquarePartition P i)=
      (fun z => (materialChartPart e (materialSquareAmplitude P i) z)^2) := by
  funext z
  by_cases hz : z∈e.target
  · simp only [materialChartPart,indicator_of_mem hz,Function.comp_apply,materialSquarePartition_apply]
  · simp only [materialChartPart,indicator_of_notMem hz,zero_pow (by decide : (2:ℕ)≠0)]

/-- The same chart extension works for both the energy weights and the
actual smooth amplitudes. Squaring the latter recovers the former on
the whole Euclidean model, including outside the chart. -/
theorem materialSquarePartition_chart
    (e : κ→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (source : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source) :
    let amplitude := fun i => materialChartPart (e i) (materialSquareAmplitude P i)
    (∀ i,ContDiff ℝ ∞ (amplitude i) ∧ HasCompactSupport (amplitude i) ∧
      tsupport (amplitude i)=e i '' tsupport (P i : M→ℝ) ∧
      materialChartPart (e i) (materialSquarePartition P i)=(fun z => (amplitude i z)^2)) ∧
    (∀ x:M,∑ i,(e i).source.indicator (fun x => (amplitude i ((e i) x))^2) x=1) ∧
    ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (amplitude i) z‖≤C := by
  classical
  intro amplitude
  have supports (i:κ) : tsupport (materialSquareAmplitude P i)⊆(e i).source := by
    rw [materialSquareAmplitude_tsupport]
    exact source i
  have regular (i:κ) := materialChartPart_regular (e i) (maximal i)
    (materialSquareAmplitude P i) (materialSquareAmplitude_contMDiff P i) (supports i)
  refine ⟨?_,?_,?_⟩
  · intro i
    exact ⟨(regular i).1,(regular i).2,
      (materialChartPart_tsupport (e i) (materialSquareAmplitude P i) (supports i)).trans
        (congrArg (fun K:Set M => e i '' K) (materialSquareAmplitude_tsupport P i)),
      materialSquarePartition_chart_square P (e i) i⟩
  · intro x
    have each (i:κ) :
        (e i).source.indicator (fun x => (amplitude i ((e i) x))^2) x=(materialSquareAmplitude P i x)^2 := by
      by_cases hx : x∈(e i).source
      · rw [indicator_of_mem hx]
        exact congrArg (fun t:ℝ => t^2) (materialChartPart_on_source (e i) (materialSquareAmplitude P i) hx)
      · rw [indicator_of_notMem hx]
        have zero : materialSquareAmplitude P i x=0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (supports i h))
        rw [zero]
        norm_num
    simpa only [each] using materialSquareAmplitude_sum_sq P x
  · intro J
    have bounded (i:κ) (k:Fin (J+1)) :
        ∃ B:ℝ,0≤B ∧ ∀ z,‖iteratedFDeriv ℝ k.val (amplitude i) z‖≤B := by
      let f := iteratedFDeriv ℝ k.val (amplitude i)
      have continuous : Continuous f := (regular i).1.continuous_iteratedFDeriv (by simp)
      have compact : HasCompactSupport f := (regular i).2.iteratedFDeriv (𝕜:=ℝ) k.val
      obtain ⟨B,price⟩ := (compact.isCompact_range continuous).bddAbove_image continuous_norm.continuousOn
      exact ⟨max B 0,le_max_right _ _,fun z =>
        (price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
    choose B nonneg bound using bounded
    let total := ∑ i,∑ k,B i k
    have nn (i:κ) : 0≤∑ k,B i k := Finset.sum_nonneg (fun k _ => nonneg i k)
    have totalNN : 0≤total := Finset.sum_nonneg (fun i _ => nn i)
    refine ⟨total+1,by linarith,?_⟩
    intro i k hk z
    let j:Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have inRow : B i j≤∑ l,B i l :=
      Finset.single_le_sum (fun l _ => nonneg i l) (Finset.mem_univ j)
    have inTotal : (∑ l,B i l)≤total :=
      Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ i)
    exact (bound i j z).trans (inRow.trans (inTotal.trans (by linarith)))

#print axioms materialSquarePartition
#print axioms materialSquarePartition_chart

end SquaredMaterialPartition

section QuantitativeMaterialNormalization

open CriticalEmbedding.Convergence.Smoothing

/-- A scalar factor and a vector factor retain all Leibniz terms in the
same observation scale. -/
theorem weighted_jet_scalar_product {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (scalar : X₀→ℝ) (vector : X₀→Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothScalar : ContDiffOn ℝ ∞ scalar Ω)
    (smoothVector : ContDiffOn ℝ ∞ vector Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (scalarPrice : WeightedJetBound J v B scalar R)
    (vectorPrice : WeightedJetBound J v B vector S) :
    WeightedJetBound J v B (fun x=>scalar x • vector x) (2^J*R*S) := by
  have paidScalar : JetBudget J v Ω B scalar R :=
    ⟨smoothScalar.of_le (by simp),scalarPrice.1,scalarPrice.2⟩
  have paidVector : JetBudget J v Ω B vector S :=
    ⟨smoothVector.of_le (by simp),vectorPrice.1,vectorPrice.2⟩
  have paid := JetBudget.bilinear opened inside
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]Y₀→L[ℝ]Y₀)
    ContinuousLinearMap.opNorm_lsmul_le paidScalar paidVector
  exact ⟨paid.2.1,paid.2.2⟩

/-- The energy of the unnormalised physical bumps has a price depending
on the overlap bound, rather than the number of selected rooms. -/
theorem weighted_material_energy_price {X₀ κ : Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (bump : κ→X₀→ℝ) {Ω B : Set X₀} (opened : IsOpen Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (bump i) Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J K : ℕ) {R : ℝ} (nonneg : 0≤R)
    (price : ∀ i,WeightedJetBound J v B (bump i) R)
    (overlap : ∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) :
    WeightedJetBound J v B (fun x=>∑ i,(bump i x)^2) ((K:ℝ)*(2^J*R*R)) := by
  classical
  have squared (i:κ) : WeightedJetBound J v B (fun x=>(bump i x)^2) (2^J*R*R) := by
    simpa only [smul_eq_mul,pow_two] using
      weighted_jet_scalar_product (bump i) (bump i) opened (smooth i) (smooth i)
        inside v J (price i) (price i)
  have support (i:κ) : tsupport (fun x=>(bump i x)^2)⊆tsupport (bump i) := by
    apply closure_mono
    intro x hx
    change (bump i x)^2≠0 at hx
    change bump i x≠0
    exact fun zero=>hx (by rw [zero]; norm_num)
  apply weighted_jet_sum_overlap (fun i x=>(bump i x)^2) opened
    (fun i=>(smooth i).pow 2) inside v J K squared (by positivity)
  intro x hx
  exact (Finset.card_le_card (by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,support i (Finset.mem_filter.mp hi).2⟩)).trans
      (overlap x hx)

/-- A bump equal to one gives a fixed energy floor. At most K supported
bumps, each between zero and one, give the matching upper bound. -/
theorem material_bump_energy_range {X₀ κ : Type*} [TopologicalSpace X₀] [Fintype κ]
    (bump : κ→X₀→ℝ) (x:X₀) (K:ℕ)
    (range : ∀ i,bump i x∈Icc (0:ℝ) 1)
    (covered : ∃ i,bump i x=1)
    (overlap : (Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) :
    (∑ i,(bump i x)^2)∈Icc (1:ℝ) (K:ℝ) := by
  classical
  obtain ⟨i,one⟩ := covered
  have lower : (1:ℝ)≤∑ j,(bump j x)^2 := by
    simpa only [one,one_pow] using
      (Finset.single_le_sum (fun j _=>sq_nonneg (bump j x)) (Finset.mem_univ i))
  let live := Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))
  have reduce : (∑ i,(bump i x)^2)=∑ i∈live,(bump i x)^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ off
    have zero : bump i x=0 := image_eq_zero_of_notMem_tsupport
      (fun h=>off (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
    simp only [zero,zero_pow (by decide : (2:ℕ)≠0)]
  refine ⟨lower,?_⟩
  rw [reduce]
  calc
    (∑ i∈live,(bump i x)^2)≤∑ _i∈live,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [(range i).1,(range i).2]
    _=(live.card:ℝ) := by simp
    _≤(K:ℝ) := by exact_mod_cast overlap

/-- The reciprocal square root is priced once on a fixed scalar
interval. The lower endpoint is one, before a bump family is selected. -/
theorem reciprocal_sqrt_interval_price (J K : ℕ) :
    ∃ price>0,∀ x∈Icc (1:ℝ) (K:ℝ),∀ k≤J,
      ‖iteratedFDeriv ℝ k (fun t:ℝ=>(Real.sqrt t)⁻¹) x‖≤price := by
  let op := fun t:ℝ=>(Real.sqrt t)⁻¹
  have smooth : ContDiffOn ℝ ∞ op (Ioi (0:ℝ)) := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv
      (Real.sqrt_pos.2 hx).ne').contDiffWithinAt
  obtain ⟨price,hprice,bound⟩ := compactChartFiniteOrders J
    (fun _:Unit=>op) (fun _=>Icc (1:ℝ) (K:ℝ)) (fun _=>Ioi (0:ℝ))
    (fun _=>isCompact_Icc) (fun _=>isOpen_Ioi)
    (fun _ x hx=>lt_of_lt_of_le zero_lt_one hx.1)
    (fun _=>smooth.of_le (by simp))
  exact ⟨price,hprice,fun x hx k hk=>bound () k hk x hx⟩

/-- The square normalisation has one price for every finite family of
bumps with the purchased overlap and jet bounds. The price is selected
before the family and before its positive observation width. -/
theorem normalized_material_amplitude_price (J K : ℕ) (R:ℝ) (nonneg:0≤R) :
    ∃ C>0,∀ {X₀ κ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [Fintype κ]
      (bump:κ→X₀→ℝ) (Ω B:Set X₀),IsOpen Ω →
      (∀ i,ContDiffOn ℝ ∞ (bump i) Ω) → B⊆Ω →
      (∀ x∈Ω,∃ i,bump i x=1) →
      (∀ i, ∀ x∈B,bump i x∈Icc (0:ℝ) 1) →
      (∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (bump i))).card≤K) →
      ∀ v:{s:ℝ // 0<s},(∀ i,WeightedJetBound J v B (bump i) R) →
      ∀ i,WeightedJetBound J v B
        (fun x=>bump i x*(Real.sqrt (∑ j,(bump j x)^2))⁻¹) C := by
  classical
  obtain ⟨price,hprice,bound⟩ := reciprocal_sqrt_interval_price J K
  let energyFee := (K:ℝ)*(2^J*R*R)
  let rootFee := (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*energyFee)^J
  let amplitudeFee := 2^J*R*rootFee
  refine ⟨max amplitudeFee 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro X₀ κ _ _ _ bump Ω B opened smooth inside covered range overlap v paid i
  let energy := fun x:X₀=>∑ j,(bump j x)^2
  let reciprocal := fun x:X₀=>(Real.sqrt (energy x))⁻¹
  have energySmooth : ContDiffOn ℝ ∞ energy Ω :=
    ContDiffOn.sum (s:=Finset.univ) (fun j _=>(smooth j).pow 2)
  have positive (x:X₀) (hx:x∈Ω) : 0<energy x := by
    obtain ⟨j,one⟩ := covered x hx
    have lower := Finset.single_le_sum
      (fun l (_:l∈(Finset.univ:Finset κ))=>sq_nonneg (bump l x)) (Finset.mem_univ j)
    rw [one,one_pow] at lower
    exact zero_lt_one.trans_le lower
  have reciprocalSmooth : ContDiffOn ℝ ∞ reciprocal Ω := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (positive x hx).ne').inv
      (Real.sqrt_pos.2 (positive x hx)).ne').comp_contDiffWithinAt x (energySmooth x hx)
  have energyPrice : WeightedJetBound J v B energy energyFee :=
    weighted_material_energy_price bump opened smooth inside v J K nonneg paid overlap
  have opSmooth : ContDiffOn ℝ ∞ (fun t:ℝ=>(Real.sqrt t)⁻¹) (Ioi (0:ℝ)) := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv
      (Real.sqrt_pos.2 hx).ne').contDiffWithinAt
  have rootPrice : WeightedJetBound J v B reciprocal rootFee := by
    refine ⟨by dsimp only [rootFee,energyFee]; positivity,?_⟩
    intro k hk x hx
    have interval := material_bump_energy_range bump x K
      (fun j=>range j x hx) (covered x (inside hx)) (overlap x hx)
    exact weighted_spatial_operator_comp_price energy (fun t:ℝ=>(Real.sqrt t)⁻¹)
      opened isOpen_Ioi energySmooth opSmooth x (inside hx) hx (positive x (inside hx))
      v J energyFee price energyPrice (fun l hl=>bound _ interval l hl) k hk
  have amplitudePrice := weighted_jet_scalar_product (bump i) reciprocal opened
    (smooth i) reciprocalSmooth inside v J (paid i) rootPrice
  refine ⟨zero_le_one.trans (le_max_right _ _),?_⟩
  intro k hk x hx
  exact (amplitudePrice.2 k hk x hx).trans (le_max_left _ _)

section PhysicalBumpNormalization

variable {κ : Type*} [Fintype κ]
  (bump : κ→M→ℝ) (smooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (bump i))
  (nonneg : ∀ i x,0≤bump i x) (covered : ∀ x,∃ i,bump i x=1)

include nonneg covered in
theorem material_bump_sum_pos (x : M) : 0 < ∑ i, bump i x := by
  obtain ⟨i,one⟩ := covered x
  have lower : bump i x ≤ ∑ j, bump j x :=
    Finset.single_le_sum (fun j _ => nonneg j x) (Finset.mem_univ i)
  rw [one] at lower
  exact zero_lt_one.trans_le lower

/-- This is the physical partition passed to the original square
amplitude construction. It normalises the chosen bumps directly. -/
def normalizedMaterialPartition : SmoothPartitionOfUnity κ IM M (univ:Set M) where
  toFun i := ⟨fun x=>bump i x/(∑ j,bump j x),by
    have total : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x:M=>∑ j,bump j x) :=
      ContMDiff.sum (t:=Finset.univ) (fun j _=>smooth j)
    intro x
    exact (smooth i x).div₀ (total x) (material_bump_sum_pos bump nonneg covered x).ne'⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := div_nonneg (nonneg i x) (material_bump_sum_pos bump nonneg covered x).le
  sum_eq_one' x _ := by
    change (∑ᶠ i,bump i x/(∑ j,bump j x))=1
    rw [finsum_fintype,←Finset.sum_div]
    exact div_self (material_bump_sum_pos bump nonneg covered x).ne'
  sum_le_one' x := by
    change (∑ᶠ i,bump i x/(∑ j,bump j x))≤1
    rw [finsum_fintype,←Finset.sum_div,div_self
      (material_bump_sum_pos bump nonneg covered x).ne']

theorem normalizedMaterialPartition_tsupport (i:κ) :
    tsupport (normalizedMaterialPartition bump smooth nonneg covered i : M→ℝ)=tsupport (bump i) := by
  apply congrArg closure
  ext x
  change bump i x/(∑ j,bump j x)≠0 ↔ bump i x≠0
  simp only [div_ne_zero_iff,(material_bump_sum_pos bump nonneg covered x).ne',and_true]

/-- Squaring after this normalisation gives exactly the original bumps
divided by their Euclidean energy. The same partition and same labels
are retained for every subsequent Gaussian table. -/
theorem normalizedMaterialPartition_amplitude (i:κ) (x:M) :
    materialSquareAmplitude (normalizedMaterialPartition bump smooth nonneg covered) i x=
      bump i x*(Real.sqrt (∑ j,(bump j x)^2))⁻¹ := by
  classical
  let total := ∑ j,bump j x
  let energy := ∑ j,(bump j x)^2
  have ht : 0<total := material_bump_sum_pos bump nonneg covered x
  have he : 0<energy := by
    obtain ⟨j,one⟩ := covered x
    have lower := Finset.single_le_sum (fun l _=>sq_nonneg (bump l x)) (Finset.mem_univ j)
    rw [one,one_pow] at lower
    exact zero_lt_one.trans_le lower
  have eqn : materialPartitionEnergy (normalizedMaterialPartition bump smooth nonneg covered) x=
      energy/total^2 := by
    change (∑ j,(bump j x/total)^2)=energy/total^2
    simp_rw [div_pow]
    exact (Finset.sum_div ..).symm
  rw [materialSquareAmplitude,eqn,Real.sqrt_div he.le,Real.sqrt_sq ht.le]
  change (bump i x/total)*(Real.sqrt energy/total)⁻¹=bump i x*(Real.sqrt energy)⁻¹
  field_simp [ht.ne',(Real.sqrt_pos.2 he).ne']

end PhysicalBumpNormalization

end QuantitativeMaterialNormalization

section QuantitativePhysicalBumps

open CriticalEmbedding.Convergence.Smoothing

/-- The chart count is fixed before a material refinement. Each chart
contributes at most the model packing constant to any support overlap. -/
theorem uniform_material_chart_overlap {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
    {L₀ : Type*} [Fintype L₀] (ratio:ℝ) :
    ∃ K:ℕ,∀ {P₀:Type*} (I:Finset P₀) (owner:P₀→L₀) (points:P₀→X₀)
      (centers:L₀→X₀) (scale:ℝ),0<scale →
      (∀ x∈I,∀ y∈I,x≠y→owner x=owner y→scale<_root_.Dist.dist (points x) (points y)) →
      (I.filter (fun i=>_root_.Dist.dist (points i) (centers (owner i))≤ratio*scale)).card≤K := by
  classical
  obtain ⟨K,_,packing⟩ := uniform_material_packing_price (X₀:=X₀) ratio
  refine ⟨Fintype.card L₀*K,?_⟩
  intro P₀ I owner points centers scale hs apart
  let active := I.filter (fun i=>_root_.Dist.dist (points i) (centers (owner i))≤ratio*scale)
  let labels := ↥active
  let fibre := fun l:L₀=>{i:labels // owner i.val=l}
  have fibrePrice (l:L₀) : Fintype.card (fibre l)≤K := by
    apply packing (fun i:fibre l=>points i.val.val) (centers l) scale hs
    · intro i
      have h := (Finset.mem_filter.mp i.val.property).2
      simpa only [i.property] using h
    · intro i j different
      have distinct : i.val.val≠j.val.val := by
        intro eqn
        exact different (Subtype.ext (Subtype.ext eqn))
      exact apart i.val.val (Finset.mem_filter.mp i.val.property).1
        j.val.val (Finset.mem_filter.mp j.val.property).1 distinct
        (i.property.trans j.property.symm)
  let code : labels→Σ l:L₀,fibre l := fun i=>⟨owner i.val,⟨i,rfl⟩⟩
  have injective : Injective code := by
    intro i j h
    exact congrArg (fun p:Σ l:L₀,fibre l=>p.2.val) h
  have bound : Fintype.card labels≤Fintype.card L₀*K := calc
    Fintype.card labels≤Fintype.card (Σ l:L₀,fibre l) :=
      Fintype.card_le_of_injective code injective
    _=∑ l:L₀,Fintype.card (fibre l) := Fintype.card_sigma
    _≤∑ _l:L₀,K := Finset.sum_le_sum (fun l _=>fibrePrice l)
    _=Fintype.card L₀*K := by simp
  simpa only [labels,Fintype.card_coe] using bound

/-- One fixed smooth profile is used at every material scale. Its inner
and outer radii are two and four in the rescaled model coordinates. -/
def materialBumpProfile : ContDiffBump (0:Model) :=
  ⟨2,4,by norm_num,by norm_num⟩

def materialScaledBump (center:Model) (scale:{s:ℝ // 0<s}) (z:Model) : ℝ :=
  materialBumpProfile ((scale:ℝ)⁻¹ • (z-center))

theorem materialScaledBump_contDiff (center:Model) (scale:{s:ℝ // 0<s}) :
    ContDiff ℝ ∞ (materialScaledBump center scale) :=
  materialBumpProfile.contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul (scale:ℝ)⁻¹)

theorem materialScaledBump_range (center:Model) (scale:{s:ℝ // 0<s}) (z:Model) :
    materialScaledBump center scale z∈Icc (0:ℝ) 1 :=
  ⟨materialBumpProfile.nonneg,materialBumpProfile.le_one⟩

theorem materialScaledBump_one (center:Model) (scale:{s:ℝ // 0<s}) {z:Model}
    (close:_root_.Dist.dist z center≤2*(scale:ℝ)) : materialScaledBump center scale z=1 := by
  apply materialBumpProfile.one_of_mem_closedBall
  change _root_.Dist.dist ((scale:ℝ)⁻¹ • (z-center)) 0≤2
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos scale.property,
    ←div_eq_inv_mul]
  exact (div_le_iff₀ scale.property).2 (by simpa only [dist_eq_norm] using close)

theorem materialScaledBump_support (center:Model) (scale:{s:ℝ // 0<s}) :
    Function.support (materialScaledBump center scale)=Metric.ball center (4*(scale:ℝ)) := by
  ext z
  change (scale:ℝ)⁻¹ • (z-center)∈Function.support materialBumpProfile ↔
    z∈Metric.ball center (4*(scale:ℝ))
  rw [materialBumpProfile.support_eq]
  simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos scale.property]
  change (scale:ℝ)⁻¹*‖z-center‖<4 ↔ _root_.Dist.dist z center<4*(scale:ℝ)
  rw [←div_eq_inv_mul,div_lt_iff₀ scale.property,dist_eq_norm]

theorem materialScaledBump_tsupport (center:Model) (scale:{s:ℝ // 0<s}) :
    tsupport (materialScaledBump center scale)=Metric.closedBall center (4*(scale:ℝ)) := by
  rw [tsupport,materialScaledBump_support,
    closure_ball center (mul_pos (by norm_num : (0:ℝ)<4) scale.property).ne']

/-- A single global profile price pays every translation and dilation
in the original material observation scale. -/
theorem materialScaledBump_prices (J:ℕ) :
    ∃ B>0,∀ center:Model,∀ scale:{s:ℝ // 0<s},
      WeightedJetBound J scale (univ:Set Model) (materialScaledBump center scale) B := by
  classical
  have bounded (k:Fin (J+1)) : ∃ B:ℝ,0≤B ∧
      ∀ z:Model,‖iteratedFDeriv ℝ k.val (materialBumpProfile:Model→ℝ) z‖≤B := by
    let f := iteratedFDeriv ℝ k.val (materialBumpProfile:Model→ℝ)
    have smooth : Continuous f := materialBumpProfile.contDiff.continuous_iteratedFDeriv (by simp)
    have compact : HasCompactSupport f := materialBumpProfile.hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) k.val
    obtain ⟨B,price⟩ := (compact.isCompact_range smooth).bddAbove_image continuous_norm.continuousOn
    exact ⟨max B 0,le_max_right _ _,fun z=>(price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
  choose bound nonneg paid using bounded
  let B := (∑ k:Fin (J+1),bound k)+1
  have positive : 0<B := by
    have h : 0 ≤ ∑ k : Fin (J+1), bound k :=
      Finset.sum_nonneg (fun k _ => nonneg k)
    exact add_pos_of_nonneg_of_pos h zero_lt_one
  refine ⟨B,positive,?_⟩
  intro center scale
  refine ⟨positive.le,?_⟩
  intro k hk z _
  let u := (scale:ℝ)⁻¹ • (z-center)
  have rescaled : (fun t:Model=>materialScaledBump center scale (z+(scale:ℝ) • t))=
      (fun t:Model=>materialBumpProfile (u+t)) := by
    funext t
    apply congrArg (materialBumpProfile:Model→ℝ)
    change (scale:ℝ)⁻¹ • (z+(scale:ℝ) • t-center)=u+t
    rw [show z+(scale:ℝ) • t-center=(z-center)+(scale:ℝ) • t by abel,
      smul_add,smul_smul,inv_mul_cancel₀ scale.property.ne',one_smul]
  have translate : ‖iteratedFDeriv ℝ k (fun t:Model=>materialBumpProfile (u+t)) 0‖=
      ‖iteratedFDeriv ℝ k (materialBumpProfile:Model→ℝ) u‖ := by
    simpa only [one_smul,one_pow,one_mul] using
      norm_material_dilated_jet (materialBumpProfile:Model→ℝ) u ⟨1,one_pos⟩ k
  rw [←norm_material_dilated_jet (materialScaledBump center scale) z scale k,rescaled,translate]
  let index:Fin (J+1):=⟨k,Nat.lt_succ_of_le hk⟩
  exact (paid index u).trans ((Finset.single_le_sum (fun l _=>nonneg l)
    (Finset.mem_univ index)).trans (by dsimp only [B]; linarith))

/-- Push one fixed profile through its original chart and extend it by
zero. The closed outer ball will be required to lie inside that chart. -/
def materialPhysicalBump (chart:OpenPartialHomeomorph M Model) (center:Model)
    (scale:{s:ℝ // 0<s}) : M→ℝ :=
  chart.source.indicator (materialScaledBump center scale ∘ (chart:M→Model))

theorem materialPhysicalBump_tsupport
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0<s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    tsupport (materialPhysicalBump chart center scale)⊆
      chart.symm '' Metric.closedBall center (4*(scale:ℝ)) := by
  have compact : IsCompact (chart.symm '' Metric.closedBall center (4*(scale:ℝ))) :=
    (isCompact_closedBall center (4*(scale:ℝ))).image_of_continuousOn
      (chart.symm.continuousOn.mono buffer)
  apply closure_minimal _ compact.isClosed
  intro x hx
  have src : x∈chart.source := by
    by_contra off
    exact hx (indicator_of_notMem off _)
  have live : materialScaledBump center scale (chart x)≠0 := by
    simpa only [materialPhysicalBump,indicator_of_mem src,Function.comp_apply] using hx
  have inside : chart x∈Metric.closedBall center (4*(scale:ℝ)) := by
    rw [←materialScaledBump_tsupport]
    exact subset_tsupport _ live
  exact ⟨chart x,inside,chart.left_inv src⟩

theorem materialPhysicalBump_contMDiff
    (chart:OpenPartialHomeomorph M Model) (maximal:chart∈IsManifold.maximalAtlas IM ∞ M)
    (center:Model) (scale:{s:ℝ // 0<s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialPhysicalBump chart center scale) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z,hz,rfl⟩ := materialPhysicalBump_tsupport chart center scale buffer hx
  have src := chart.map_target (buffer hz)
  have regular := (materialScaledBump_contDiff center scale).contDiffAt.contMDiffAt.comp
    (chart.symm z) (contMDiffAt_of_mem_maximalAtlas maximal src)
  apply regular.congr_of_eventuallyEq
  filter_upwards [chart.open_source.mem_nhds src] with y hy
  exact indicator_of_mem hy _

theorem materialPhysicalBump_range
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0<s}) (x:M) :
    materialPhysicalBump chart center scale x∈Icc (0:ℝ) 1 := by
  by_cases src:x∈chart.source
  · simpa only [materialPhysicalBump,indicator_of_mem src,Function.comp_apply] using
      materialScaledBump_range center scale (chart x)
  · simp only [materialPhysicalBump,indicator_of_notMem src]
    exact ⟨le_rfl,zero_le_one⟩

theorem materialPhysicalBump_one
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0<s}) {x:M}
    (src:x∈chart.source) (close:_root_.Dist.dist (chart x) center≤2*(scale:ℝ)) :
    materialPhysicalBump chart center scale x=1 := by
  rw [materialPhysicalBump,indicator_of_mem src]
  exact materialScaledBump_one center scale close

theorem materialPhysicalBump_chart
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0<s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    materialChartPart chart (materialPhysicalBump chart center scale)=materialScaledBump center scale := by
  funext z
  by_cases hz:z∈chart.target
  · rw [materialChartPart_on_target chart _ hz]
    simp only [Function.comp_apply,materialPhysicalBump,indicator_of_mem (chart.map_target hz),
      chart.right_inv hz]
  · rw [materialChartPart,indicator_of_notMem hz]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro live
    rw [materialScaledBump_tsupport] at live
    exact hz (buffer live)


theorem materialPhysicalBump_support_read
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0<s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) {x:M}
    (live:x∈tsupport (materialPhysicalBump chart center scale)) :
    x∈chart.source ∧ _root_.Dist.dist (chart x) center≤4*(scale:ℝ) := by
  obtain ⟨z,hz,rfl⟩ := materialPhysicalBump_tsupport chart center scale buffer live
  exact ⟨chart.map_target (buffer hz),by
    rw [chart.right_inv (buffer hz)]
    exact Metric.mem_closedBall.mp hz⟩

/-- This selects the physical bumps and their square-amplitude base
once. The overlap constant precedes the charts, source centers, scale
and finite selection. Every support remains in the originally named
chart and in the radius-eight source ball. -/
theorem exists_quantitative_material_partition {L₀:Type*} [Fintype L₀] :
    ∃ K:ℕ,∀ (charts:L₀→OpenPartialHomeomorph M Model),
      (∀ l,charts l∈IsManifold.maximalAtlas IM ∞ M) →
      ∀ (owner:M→L₀) (point:M→Model),
      (∀ x,point x∈(charts (owner x)).target) →
      (∀ x,(charts (owner x)).symm (point x)=x) →
      ∀ scale:{s:ℝ // 0<s},
      (∀ x,Metric.closedBall (point x) (4*(scale:ℝ))⊆(charts (owner x)).target) →
      ∃ (I:Finset M) (P:SmoothPartitionOfUnity ↥I IM M (univ:Set M)),
        let bump:=fun i:↥I=>materialPhysicalBump (charts (owner i.val)) (point i.val) scale
        (∀ p:M,∃ x∈I,p∈(charts (owner x)).source ∧
          _root_.Dist.dist ((charts (owner x)) p) (point x)<2*(scale:ℝ)) ∧
        P.IsSubordinate (fun i=>(charts (owner i.val)).source ∩
          (charts (owner i.val)) ⁻¹' Metric.ball (point i.val) (8*(scale:ℝ))) ∧
        (∀ i,tsupport (P i:M→ℝ)=tsupport (bump i)) ∧
        (∀ p:M,(Finset.univ.filter (fun i:↥I=>p∈tsupport (bump i))).card≤K) ∧
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (bump i) ∧
          materialChartPart (charts (owner i.val)) (bump i)=materialScaledBump (point i.val) scale) ∧
        ∀ i p,materialSquareAmplitude P i p=
          bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹ := by
  classical
  obtain ⟨K,packing⟩ := uniform_material_chart_overlap (X₀:=Model) (L₀:=L₀) 4
  refine ⟨K,?_⟩
  intro charts maximal owner point target material scale buffer
  obtain ⟨I,apart,cover⟩ := finite_separated_material_cover
    charts owner point target material scale scale.property
  let bump:=fun i:↥I=>materialPhysicalBump (charts (owner i.val)) (point i.val) scale
  have smooth (i:↥I) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (bump i) :=
    materialPhysicalBump_contMDiff _ (maximal _) _ _ (buffer i.val)
  have nonneg (i:↥I) (p:M) : 0≤bump i p :=
    (materialPhysicalBump_range _ _ _ p).1
  have covered (p:M) : ∃ i:↥I,bump i p=1 := by
    obtain ⟨x,hx,src,«near»⟩ := cover p
    exact ⟨⟨x,hx⟩,materialPhysicalBump_one _ _ _ src «near».le⟩
  let P:=normalizedMaterialPartition bump smooth nonneg covered
  have support (i:↥I) : tsupport (P i:M→ℝ)=tsupport (bump i) :=
    normalizedMaterialPartition_tsupport bump smooth nonneg covered i
  refine ⟨I,P,cover,?_,support,?_,?_,?_⟩
  · intro i x live
    rw [support i] at live
    obtain ⟨src,«near»⟩ := materialPhysicalBump_support_read _ _ _ (buffer i.val) live
    refine ⟨src,Metric.mem_ball.mpr ?_⟩
    linarith only [«near»,scale.property]
  · intro p
    let «near»:=I.filter (fun x=>_root_.Dist.dist (point x) ((charts (owner x)) p)≤4*(scale:ℝ))
    let live:=Finset.univ.filter (fun i:↥I=>p∈tsupport (bump i))
    have localPrice : «near».card≤K :=
      packing I owner point (fun l=>(charts l) p) scale scale.property apart
    let code : ↥live→↥«near» := fun i=>
      ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,by
        have h := (materialPhysicalBump_support_read _ _ _ (buffer i.val.val)
          (Finset.mem_filter.mp i.property).2).2
        simpa only [dist_comm] using h⟩⟩
    have injective : Injective code := by
      intro i j eqn
      have same := congrArg Subtype.val eqn
      exact Subtype.ext (Subtype.ext same)
    have card : live.card≤«near».card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code injective
    exact card.trans localPrice
  · intro i
    exact ⟨smooth i,materialPhysicalBump_chart _ _ _ (buffer i.val)⟩
  · exact normalizedMaterialPartition_amplitude bump smooth nonneg covered


/-- Compact intersections of the original chart buffers pay the native
transition theorem. The common derivative price precedes both native
origins and the common terminal scale. -/
theorem compact_material_native_transition_price {L₀:Type*} [Fintype L₀]
    (charts:L₀→OpenPartialHomeomorph M Model)
    (maximal:∀ i,charts i∈IsManifold.maximalAtlas IM ∞ M)
    (cores:L₀→Set M) (compact:∀ i,IsCompact (cores i))
    (inside:∀ i,cores i⊆(charts i).source) (J:ℕ) :
    ∃ A:ℝ,1≤A ∧ ∀ i l (ci cl:Model) (scale:{s:ℝ // 0<s}),
      (scale:ℝ)≤1 → ∀ k,1≤k → k≤J → ∀ z:Model,
      z∈(nativeChart (charts l) cl scale).target →
      (nativeChart (charts l) cl scale).symm z∈cores i∩cores l →
      ‖iteratedFDeriv ℝ k ((nativeChart (charts i) ci scale) ∘
        (nativeChart (charts l) cl scale).symm) z‖≤A^k := by
  let windows:=fun i l=>(charts l) '' (cores i∩cores l)
  have compactWindows (i l:L₀) : IsCompact (windows i l) :=
    ((compact i).inter_right (compact l).isClosed).image_of_continuousOn
      ((charts l).continuousOn.mono (fun _ h=>inside l h.2))
  have domain (i l:L₀) : windows i l⊆
      (charts l).target∩(charts l).symm ⁻¹' (charts i).source := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(charts l).map_source (inside l hx.2),?_⟩
    change (charts l).symm (charts l x) ∈ (charts i).source
    rw [(charts l).left_inv (inside l hx.2)]
    exact inside i hx.1
  obtain ⟨A,one,paid⟩ := exists_finite_nativeTransition_power_bound
    charts maximal windows compactWindows domain J
  refine ⟨A,one,?_⟩
  intro i l ci cl scale small k positive enough z target inCores
  apply paid i l ci cl scale small k positive enough z
  have rawTarget : cl+(scale:ℝ) • z∈(charts l).target := target
  exact ⟨(nativeChart (charts l) cl scale).symm z,inCores,
    (charts l).right_inv rawTarget⟩

/-- The value of the rescaled transition is bounded only on the actual
bump support. Positive derivatives use the original transition price;
the late translation is absent from those orders. -/
theorem scaled_material_transition_host_price
    (transition:Model→Model) {Ω:Set Model} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ transition Ω) (center:Model)
    (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1) (J:ℕ) {A:ℝ} (one:1≤A)
    (z:Model) (hz:z∈Ω) (close:_root_.Dist.dist (transition z) center≤4*(scale:ℝ))
    (positive:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition z‖≤A^k) :
    WeightedJetBound J scale ({z}:Set Model)
      (fun y=>(scale:ℝ)⁻¹ • (transition y-center)) (max 4 (A^J)) := by
  refine ⟨(by norm_num : (0:ℝ)≤4).trans (le_max_left _ _),?_⟩
  intro k hk y hy
  have same : y=z := mem_singleton_iff.mp hy
  subst y
  rcases Nat.eq_zero_or_pos k with zero|pos
  · subst k
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos scale.property,←div_eq_inv_mul]
    exact ((div_le_iff₀ scale.property).2 (by simpa only [dist_eq_norm] using close)).trans
      (le_max_left _ _)
  · have regular : ContDiffAt ℝ k transition z :=
      (smooth.contDiffAt (opened.mem_nhds hz)).of_le (by simp)
    have subtract : ContDiffAt ℝ k (fun y=>transition y-center) z :=
      regular.sub contDiffAt_const
    rw [iteratedFDeriv_const_smul_apply' subtract,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos scale.property]
    have derivative : iteratedFDeriv ℝ k (fun y=>transition y-center) z=
        iteratedFDeriv ℝ k transition z := by
      rw [show (fun y=>transition y-center)=transition-(fun _=>center) from rfl,
        iteratedFDeriv_sub_apply regular contDiffAt_const,
        iteratedFDeriv_const_of_ne (Nat.ne_of_gt pos),Pi.zero_apply,sub_zero]
    rw [derivative]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have scaled : (scale:ℝ)^(q+1)*((scale:ℝ)⁻¹*‖iteratedFDeriv ℝ (q+1) transition z‖)=
        (scale:ℝ)^q*‖iteratedFDeriv ℝ (q+1) transition z‖ := by
      rw [pow_succ]
      field_simp [scale.property.ne']
    rw [scaled]
    calc
      (scale:ℝ)^q*‖iteratedFDeriv ℝ (q+1) transition z‖≤
          ‖iteratedFDeriv ℝ (q+1) transition z‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (pow_le_one₀ scale.property.le small (n:=q)) (norm_nonneg _)
      _≤A^(q+1) := positive _ (Nat.succ_le_iff.mpr (Nat.succ_pos q)) hk
      _≤A^J := pow_le_pow_right₀ one hk
      _≤max 4 (A^J) := le_max_right _ _

/-- On an observing chart, a support point comes from the same physical
closed support. Local vanishing is pulled back through the actual
inverse chart, including every derivative order. -/
theorem material_observer_tsupport (observer:OpenPartialHomeomorph M Model)
    (field:M→ℝ) {z:Model} (target:z∈observer.target)
    (live:z∈tsupport (field ∘ (observer.symm:Model→M))) :
    observer.symm z∈tsupport field := by
  by_contra off
  have zero := notMem_tsupport_iff_eventuallyEq.mp off
  have «near» : (field ∘ (observer.symm:Model→M))=ᶠ[𝓝 z] 0 := by
    have pulled := (observer.symm.continuousOn.continuousAt
      (observer.open_target.mem_nhds target)).tendsto.eventually zero
    simpa only [Function.comp_apply,Pi.zero_apply] using pulled
  exact (notMem_tsupport_iff_eventuallyEq.mpr «near») live

/-- The primitive bump price is uniform on every observing chart with
the paid positive-order transition bound. Its value is paid by actual
support membership, never by a bound on arbitrary native origins. -/
theorem materialPhysicalBump_observer_prices (J:ℕ) (A:ℝ) (one:1≤A) :
    ∃ B>0,∀ (chart observer:OpenPartialHomeomorph M Model),
      chart∈IsManifold.maximalAtlas IM ∞ M →
      observer∈IsManifold.maximalAtlas IM ∞ M →
      ∀ (center:Model) (scale:{s:ℝ // 0<s}),(scale:ℝ)≤1 →
      (Metric.closedBall center (4*(scale:ℝ))⊆chart.target) →
      ∀ Z:Set Model,Z⊆observer.target →
      (∀ z∈Z,observer.symm z∈tsupport (materialPhysicalBump chart center scale) →
        ∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k ((chart:M→Model) ∘ observer.symm) z‖≤A^k) →
      WeightedJetBound J scale Z
        ((materialPhysicalBump chart center scale) ∘ (observer.symm:Model→M)) B := by
  obtain ⟨profileFee,hfee,profilePrices⟩ := materialScaledBump_prices (n:=n) J
  have profileBound (z:Model) (k:ℕ) (hk:k≤J) :
      ‖iteratedFDeriv ℝ k (materialBumpProfile:Model→ℝ) z‖≤profileFee := by
    simpa only [materialScaledBump,inv_one,sub_zero,one_smul,one_pow,one_mul] using
      (profilePrices 0 ⟨1,one_pos⟩).2 k hk z (mem_univ z)
  let B := (J.factorial:ℝ)*profileFee*(1+((J:ℝ)+1)*max 4 (A^J))^J
  have positive : 0<B := by
    have four : (0:ℝ)<max 4 (A^J) := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
    dsimp only [B]
    positivity
  refine ⟨B,positive,?_⟩
  intro chart observer chartMax observerMax center scale small buffer Z inside transitionPrice
  let primitive:=materialPhysicalBump chart center scale
  let field:=primitive ∘ (observer.symm:Model→M)
  refine ⟨positive.le,?_⟩
  intro k hk z hz
  by_cases live:observer.symm z∈tsupport primitive
  · have own:observer.symm z∈chart.source :=
      (materialPhysicalBump_support_read chart center scale buffer live).1
    let Ω:=observer.target∩observer.symm ⁻¹' chart.source
    have opened:IsOpen Ω:=observer.isOpen_inter_preimage_symm chart.open_source
    have inDomain : z∈Ω :=⟨inside hz,own⟩
    let transition:Model→Model:=(chart:M→Model) ∘ observer.symm
    have smooth:ContDiffOn ℝ ∞ transition Ω:=maximalTransition_contDiffOn chartMax observerMax
    let host:=fun y:Model=>(scale:ℝ)⁻¹ • (transition y-center)
    have hostSmooth:ContDiffOn ℝ ∞ host Ω:=(smooth.sub contDiffOn_const).const_smul _
    have hostPrice:=scaled_material_transition_host_price transition opened smooth center scale
      small J one z inDomain (materialPhysicalBump_support_read chart center scale buffer live).2
      (transitionPrice z hz live)
    have same:field=ᶠ[𝓝 z] (materialBumpProfile ∘ host) := by
      filter_upwards [opened.mem_nhds inDomain] with y hy
      exact indicator_of_mem hy.2 _
    have jet:iteratedFDeriv ℝ k field z=
        iteratedFDeriv ℝ k (materialBumpProfile ∘ host) z :=
      (same.iteratedFDeriv ℝ k).eq_of_nhds
    rw [jet]
    exact weighted_spatial_operator_comp_price host (materialBumpProfile:Model→ℝ)
      opened isOpen_univ hostSmooth materialBumpProfile.contDiff.contDiffOn z inDomain
      (by simp) (mem_univ _) scale J (max 4 (A^J)) profileFee hostPrice
      (fun l hl=>profileBound _ l hl) k hk
  · have zero:=notMem_tsupport_iff_eventuallyEq.mp live
    have «near»:field=ᶠ[𝓝 z] 0 := by
      have pulled := (observer.symm.continuousOn.continuousAt
        (observer.open_target.mem_nhds (inside hz))).tendsto.eventually zero
      simpa only [Function.comp_apply,Pi.zero_apply] using pulled
    have jet:iteratedFDeriv ℝ k field z=0 := by
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        («near».iteratedFDeriv ℝ k).eq_of_nhds
    rw [jet,norm_zero,mul_zero]
    exact positive.le


/-- The actual normalised amplitudes inherit one early observing-chart
price. The input partition is the one constructed from these very
bumps; its pointwise identity is used as an equality of full functions. -/
theorem quantitative_material_amplitude_observer_prices (J K:ℕ) (A:ℝ) (one:1≤A) :
    ∃ C>0,∀ {κ:Type*} [Fintype κ]
      (charts:κ→OpenPartialHomeomorph M Model),
      (∀ i,charts i∈IsManifold.maximalAtlas IM ∞ M) →
      ∀ (centers:κ→Model) (scale:{s:ℝ // 0<s}),(scale:ℝ)≤1 →
      (∀ i,Metric.closedBall (centers i) (4*(scale:ℝ))⊆(charts i).target) →
      let bump:=fun i=>materialPhysicalBump (charts i) (centers i) scale
      (∀ p:M,∃ i,bump i p=1) →
      (∀ p:M,(Finset.univ.filter (fun i:κ=>p∈tsupport (bump i))).card≤K) →
      ∀ P:SmoothPartitionOfUnity κ IM M (univ:Set M),
      (∀ i p,materialSquareAmplitude P i p=bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹) →
      ∀ observer:OpenPartialHomeomorph M Model,
      observer∈IsManifold.maximalAtlas IM ∞ M →
      ∀ Z:Set Model,Z⊆observer.target →
      (∀ i z,z∈Z→observer.symm z∈tsupport (bump i)→∀ k,1≤k→k≤J→
        ‖iteratedFDeriv ℝ k ((charts i:M→Model) ∘ observer.symm) z‖≤A^k) →
      ∀ i,WeightedJetBound J scale Z
        ((materialSquareAmplitude P i) ∘ (observer.symm:Model→M)) C := by
  classical
  obtain ⟨bumpFee,hbump,bumpPrices⟩ := materialPhysicalBump_observer_prices (n:=n) (M:=M) J A one
  obtain ⟨C,hC,normalise⟩ := normalized_material_amplitude_price J K bumpFee hbump.le
  refine ⟨C,hC,?_⟩
  intro κ _ charts maximal centers scale small buffer bump covered overlap P same
    observer observerMax Z inside transition i
  let localBump:=fun j:κ=>(bump j) ∘ (observer.symm:Model→M)
  have smooth (j:κ) : ContDiffOn ℝ ∞ (localBump j) observer.target := by
    intro z hz
    have regular:=materialPhysicalBump_contMDiff (charts j) (maximal j) (centers j) scale (buffer j)
    exact ((regular (observer.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas observerMax hz)).contDiffAt.contDiffWithinAt
  have localOverlap (z:Model) (hz:z∈Z) :
      (Finset.univ.filter (fun j:κ=>z∈tsupport (localBump j))).card≤K := by
    have subset : Finset.univ.filter (fun j:κ=>z∈tsupport (localBump j))⊆
        Finset.univ.filter (fun j:κ=>observer.symm z∈tsupport (bump j)) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        material_observer_tsupport observer (bump j) (inside hz) (Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card subset).trans (overlap (observer.symm z))
  have each (j:κ) : WeightedJetBound J scale Z (localBump j) bumpFee :=
    bumpPrices (charts j) observer (maximal j) observerMax (centers j) scale small
      (buffer j) Z inside (fun z hz live k positive enough=>transition j z hz live k positive enough)
  have actual : ((materialSquareAmplitude P i) ∘ (observer.symm:Model→M))=
      (fun z=>localBump i z*(Real.sqrt (∑ j,(localBump j z)^2))⁻¹) := by
    funext z
    exact same i (observer.symm z)
  rw [actual]
  exact normalise localBump observer.target Z observer.open_target smooth inside
    (fun z _=>covered (observer.symm z))
    (fun j z _=>materialPhysicalBump_range (charts j) (centers j) scale (observer.symm z))
    localOverlap scale each i


end QuantitativePhysicalBumps




section OriginalAngularQuadrature

open MeasureTheory

/-- A finite collection of points of the original angular space. The
weights retain the total mass of the original measure exactly. Empty
angular spaces and zero measures produce an empty collection. -/
structure OriginalAngularAtoms {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) where
  count : ℕ
  point : Fin count → Θ
  weight : Fin count → ℝ
  positive : ∀ i, 0 < weight i
  mass : ∑ i, weight i = ν.real univ

def OriginalAngularAtoms.read {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H : Θ → V) : V :=
  ∑ i, Q.weight i • H (Q.point i)

theorem OriginalAngularAtoms.read_add {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H K : Θ → V) : Q.read (fun t => H t + K t) = Q.read H + Q.read K := by
  simp only [read, smul_add, Finset.sum_add_distrib]

theorem OriginalAngularAtoms.read_smul {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (a : ℝ) (H : Θ → V) : Q.read (fun t => a • H t) = a • Q.read H := by
  rw [read, read, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem OriginalAngularAtoms.read_const {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (v : V) : Q.read (fun _ => v) = ν.real univ • v := by
  rw [read, ← Finset.sum_smul, Q.mass]

theorem OriginalAngularAtoms.read_clm {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (H : Θ → V) : T (Q.read H) = Q.read (fun t => T (H t)) := by
  simp only [read, map_sum, map_smul]

theorem OriginalAngularAtoms.read_norm {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Θ → V) (C : ℝ) (price : ∀ i, ‖H (Q.point i)‖ ≤ C) :
    ‖Q.read H‖ ≤ ν.real univ * C := by
  calc
    _ ≤ ∑ i, ‖Q.weight i • H (Q.point i)‖ := norm_sum_le _ _
    _ = ∑ i, Q.weight i * ‖H (Q.point i)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Q.positive i)]
    _ ≤ ∑ i, Q.weight i * C := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (price i) (Q.positive i).le
    _ = (∑ i, Q.weight i) * C := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [Q.mass]

theorem OriginalAngularAtoms.sqrt_weight {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) :
    (∀ i, 0 < Real.sqrt (Q.weight i)) ∧
      (∀ i, (Real.sqrt (Q.weight i))^2 = Q.weight i) ∧
      ∑ i, (Real.sqrt (Q.weight i))^2 = ν.real univ := by
  refine ⟨fun i => Real.sqrt_pos.2 (Q.positive i),
    fun i => Real.sq_sqrt (Q.positive i).le, ?_⟩
  exact (Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (Q.positive i).le)).trans Q.mass


private theorem positive_angular_sum {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (H : Fin m → V) :
    (∑ i : (Finset.univ.filter (fun i => 0 < w i)), w i.val • H i.val) =
      ∑ i : Fin m, w i • H i := by
  classical
  rw [Finset.sum_coe_sort]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi absent
  have zero : w i = 0 := le_antisymm
    (le_of_not_gt (fun positive => absent (Finset.mem_filter.mpr ⟨hi, positive⟩))) (hw i)
  rw [zero, zero_smul]

/-- Delete only zero weights from a specified original finite selection.
The remaining labels point back to that same finite selection. -/
def OriginalAngularAtoms.ofWeights {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ) : OriginalAngularAtoms ν := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  refine
    { count := Fintype.card keep
      point := fun j => pick (enum.symm j).val
      weight := fun j => w (enum.symm j).val
      positive := fun j => (Finset.mem_filter.mp (enum.symm j).property).2
      mass := ?_ }
  have same : (∑ i : keep, w i.val) = ∑ i : Fin m, w i := by
    simpa only [smul_eq_mul, mul_one] using positive_angular_sum w hw (fun _ => (1:ℝ))
  exact (enum.symm.sum_comp (fun i : keep => w i.val)).trans (same.trans mass)

theorem OriginalAngularAtoms.ofWeights_original {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ)
    (j : Fin (OriginalAngularAtoms.ofWeights ν m pick w hw mass).count) :
    ∃ i : Fin m,
      (OriginalAngularAtoms.ofWeights ν m pick w hw mass).point j = pick i ∧
      (OriginalAngularAtoms.ofWeights ν m pick w hw mass).weight j = w i := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  exact ⟨(enum.symm j).val, rfl, rfl⟩

theorem OriginalAngularAtoms.ofWeights_read {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (m : ℕ) (pick : Fin m → Θ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = ν.real univ) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (H : Θ → V) :
    (OriginalAngularAtoms.ofWeights ν m pick w hw mass).read H =
      ∑ i : Fin m, w i • H (pick i) := by
  classical
  let keep := Finset.univ.filter (fun i => 0 < w i)
  let enum := Fintype.equivFin keep
  exact (enum.symm.sum_comp (fun i : keep => w i.val • H (pick i.val))).trans
    (positive_angular_sum w hw (fun i => H (pick i)))

/-- Use the already selected measurable angular cells and their original
masses. No new angular window, law or representative is chosen. -/
def OriginalAngularAtoms.ofCells {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) : OriginalAngularAtoms ν :=
  .ofWeights ν P.count pick (P.weight ν) (P.weight_nonneg ν) (P.sum_weights ν)

theorem OriginalAngularAtoms.ofCells_read {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (H : Θ → V) :
    (OriginalAngularAtoms.ofCells P ν pick).read H = P.sum ν pick H :=
  OriginalAngularAtoms.ofWeights_read ν P.count pick (P.weight ν)
    (P.weight_nonneg ν) (P.sum_weights ν) H

theorem OriginalAngularAtoms.ofCells_original {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    {r : ℝ} (P : Endpoint.MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) (j : Fin (OriginalAngularAtoms.ofCells P ν pick).count) :
    ∃ i : Fin P.count,
      (OriginalAngularAtoms.ofCells P ν pick).point j = pick i ∧
      (OriginalAngularAtoms.ofCells P ν pick).weight j = ν.real (P.cell i) :=
  OriginalAngularAtoms.ofWeights_original ν P.count pick (P.weight ν)
    (P.weight_nonneg ν) (P.sum_weights ν) j

section PhysicalAngularSampling

open Endpoint Convergence CriticalEmbedding.Phase1 Convergence.Smoothing Correction.Phase1

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}

/-- Positive scalar masses act on the actual two global positions by
constant square roots. Their derivatives keep every spatial cutoff term
that was already present in those positions. -/
def OriginalAngularAtoms.positions (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) : GlobalSamplingPrimary (Fin Q.count) n M :=
  (G.select Q.point).reweight Q.weight

def OriginalAngularAtoms.diagonal (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model) (z : Model) :
    ChartForm Model :=
  ∑ i, (Q.positions G).chartMean e i z

theorem OriginalAngularAtoms.diagonal_eq_read (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model) (z : Model) :
    Q.diagonal G e z = Q.read (fun θ => G.chartMean e θ z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact (G.select Q.point).chartMean_reweight Q.weight (fun j => (Q.positive j).le) e i z

theorem OriginalAngularAtoms.diagonal_smooth (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M Model)
    (maximal : e ∈ IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (Q.diagonal G e) e.target :=
  ContDiffOn.sum (fun i _ => (Q.positions G).chartMean_smooth e maximal i)

theorem OriginalAngularAtoms.ofCells_diagonal [MetricSpace Θ]
    {r : ℝ} (P : MeanSamplingCells Θ r) (ν : Measure Θ) [IsFiniteMeasure ν]
    (pick : Fin P.count → Θ) (G : GlobalSamplingPrimary Θ n M)
    (e : OpenPartialHomeomorph M Model) :
    (OriginalAngularAtoms.ofCells P ν pick).diagonal G e =
      fun z => ∑ i, (P.positions ν pick G).chartMean e i z := by
  funext z
  rw [OriginalAngularAtoms.diagonal_eq_read, OriginalAngularAtoms.ofCells_read]
  exact (P.sampled_diagonal ν pick G e z).symm

def OriginalAngularAtoms.weightField (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (wavelength : Fin Q.count → ℝ) : QuarticWeight n M :=
  let U := Q.positions G
  ⟨Q.count,0,U.realPosition,U.imagPosition,contMDiff_const,U.realSmooth,wavelength⟩

/-- The true Hermitian diagonal of the finite wave packet is precisely
the positive angular quadrature. All other Fourier interactions remain
in the original remainder. -/
theorem OriginalAngularAtoms.weighted_positions_Hermitian (Q : OriginalAngularAtoms ν)
    (G : GlobalSamplingPrimary Θ n M) (wavelength : Fin Q.count → ℝ)
    (carrier : WeightCarrierTable (Q.weightField G wavelength))
    (e : OpenPartialHomeomorph M Model) (z u v : Model) :
    let W := Q.weightField G wavelength
    (∑ i : Fin W.count, fourierHermitianPair
      (weightFourierVelocity W carrier.phase e (some i) z u)
      (weightFourierVelocity W carrier.phase e (some i) z v)) = Q.diagonal G e z u v := by
  intro W
  unfold OriginalAngularAtoms.diagonal
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hermitianPair_demodulated (carrier.phase i z) (carrier.unit i z)
    (weightChartVelocity e (W.realField i) z u) (weightChartVelocity e (W.imagField i) z u)
    (weightChartVelocity e (W.realField i) z v) (weightChartVelocity e (W.imagField i) z v)

variable {Γ κ : Type*} [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [Fintype κ] {m₀ : ℕ}

/-- The existing native sampler is retained, with only its zero-mass
cells removed. One actual finite family then controls all admitted
inputs, all original chart windows, and every smaller observation width. -/
theorem exists_positive_global_primary_sample
    (A : GlobalPrimaryObservations Γ κ Θ n M m₀)
    (ν : Measure Θ) [IsFiniteMeasure ν] (vmax ε : ℝ) (hvmax : 0 ≤ vmax) (he : 0 < ε) :
    ∃ Q : OriginalAngularAtoms ν,
      (∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax →
        v^k * ‖iteratedFDeriv ℝ k
          (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε) ∧
      ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax → ∀ u w : Model,
        Nonempty (QuarticComponentJet (fun y =>
          Q.diagonal (A.primary p) (A.chart b) y u w - A.continuum ν p b y u w)
          z k v (ε * (‖u‖ * ‖w‖))) := by
  classical
  obtain ⟨r,hr,P,paid⟩ := exists_simultaneous_mean_sample A.family ν vmax (ε/2)
    hvmax (half_pos he)
  let Q := OriginalAngularAtoms.ofCells P ν P.origin
  have admissible : ∀ i, _root_.Dist.dist (P.origin i) (P.origin i) < r := by
    intro i
    simpa using hr
  have same (p : Γ) (b : κ) :
      Q.diagonal (A.primary p) (A.chart b) = P.sampled ν P.origin (A.family.atInput p b) := by
    calc
      _ = A.finiteDiagonal P ν P.origin p b :=
        OriginalAngularAtoms.ofCells_diagonal P ν P.origin (A.primary p) (A.chart b)
      _ = _ := A.finiteDiagonal_eq P ν P.origin p b
  have bound (p : Γ) (b : κ) (z : Model) (hz : z ∈ A.window b)
      (k : ℕ) (hk : k ≤ m₀) (v : ℝ) (hv : 0 ≤ v) (hmax : v ≤ vmax) :
      v^k * ‖iteratedFDeriv ℝ k
        (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε := by
    rw [same]
    have upper := paid P.origin admissible p b z hz k hk
    calc
      _ ≤ vmax^k * ‖iteratedFDeriv ℝ k
          (P.sampled ν P.origin (A.family.atInput p b) - A.continuum ν p b) z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hmax k) (norm_nonneg _)
      _ ≤ ε/2 := upper
      _ < ε := by linarith
  refine ⟨Q,bound,?_⟩
  intro p b z hz k hk v hv hmax u w
  let obs := A.family.atInput p b
  have point : z ∈ (A.chart b).target := A.inside b hz
  have reg : ContDiffWithinAt ℝ k
      (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) (A.chart b).target z :=
    (((Q.diagonal_smooth (A.primary p) (A.chart b) (A.maximal b)).of_le (by simp)).sub
      ((obs.mean_regular ν).of_le (by exact_mod_cast hk))) z point
  exact quadrature_bilinear_jet (A.chart b).open_target point reg hv
    (bound p b z hz k hk v hv hmax).le u w

/-- A finite positive angular selection produces the same smooth
critical-dimensional global fields at every observer. Wavelengths and
unit carrier phases can still be supplied after that selection. -/
theorem exists_positive_global_primary_weight
    (A : GlobalPrimaryObservations Γ κ Θ n M m₀)
    (ν : Measure Θ) [IsFiniteMeasure ν] (vmax ε : ℝ) (hvmax : 0 ≤ vmax) (he : 0 < ε) :
    ∃ Q : OriginalAngularAtoms ν,
      (∀ i, 0 < Real.sqrt (Q.weight i)) ∧
      (∑ i, (Real.sqrt (Q.weight i))^2 = ν.real univ) ∧
      (∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m₀, ∀ v, 0 ≤ v → v ≤ vmax →
        v^k * ‖iteratedFDeriv ℝ k
          (Q.diagonal (A.primary p) (A.chart b) - A.continuum ν p b) z‖ < ε) ∧
      ∀ p (wavelength : Fin Q.count → ℝ)
        (carrier : WeightCarrierTable (Q.weightField (A.primary p) wavelength)),
        ∀ b z u w,
          (∑ i : Fin (Q.weightField (A.primary p) wavelength).count,
            fourierHermitianPair
              (weightFourierVelocity (Q.weightField (A.primary p) wavelength) carrier.phase
                (A.chart b) (some i) z u)
              (weightFourierVelocity (Q.weightField (A.primary p) wavelength) carrier.phase
                (A.chart b) (some i) z w)) =
            Q.diagonal (A.primary p) (A.chart b) z u w := by
  obtain ⟨Q,price,_⟩ := exists_positive_global_primary_sample A ν vmax ε hvmax he
  exact ⟨Q,Q.sqrt_weight.1,Q.sqrt_weight.2.2,price,
    fun p wavelength carrier b z u w =>
      Q.weighted_positions_Hermitian (A.primary p) wavelength carrier (A.chart b) z u w⟩

end PhysicalAngularSampling

#print axioms exists_positive_global_primary_sample
#print axioms exists_positive_global_primary_weight

end OriginalAngularQuadrature


section FrozenAffineFramePrice

open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FirstJetClass GlobalEmbedding.NormalPolar

/-- A fixed continuous linear read of a priced spatial field preserves
the original observation set and costs its operator norm. -/
theorem weighted_jet_linear_image {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (L₀ : Y₀ →L[ℝ] Z₀) (field : X₀ → Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ field Ω) (inside : B ⊆ Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R K : ℝ}
    (linearPrice : ‖L₀‖ ≤ K) (price : WeightedJetBound J v B field R) :
    WeightedJetBound J v B (L₀ ∘ field) (K*R) := by
  have hK : 0≤K := (norm_nonneg _).trans linearPrice
  refine ⟨mul_nonneg hK price.1,?_⟩
  intro k hk x hx
  have jet := L₀.norm_iteratedFDeriv_comp_left
    (smooth.contDiffAt (opened.mem_nhds (inside hx))) (by simp : (k:ℕ∞ω)≤∞)
  calc
    _ ≤ (v:ℝ)^k*(‖L₀‖*‖iteratedFDeriv ℝ k field x‖) :=
      mul_le_mul_of_nonneg_left jet (pow_nonneg v.property.le _)
    _ ≤ (v:ℝ)^k*(K*‖iteratedFDeriv ℝ k field x‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right linearPrice (norm_nonneg _)) (pow_nonneg v.property.le _)
    _ = K*((v:ℝ)^k*‖iteratedFDeriv ℝ k field x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price.2 k hk x hx) hK

/-- Taking the actual Hilbert adjoint costs no additional spatial fee,
including in zero-dimensional source or target spaces. -/
theorem weighted_jet_adjoint {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (field : X₀ → Y₀ →L[ℝ] Z₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ field Ω) (inside : B ⊆ Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R : ℝ}
    (price : WeightedJetBound J v B field R) :
    WeightedJetBound J v B (fun z => (field z).adjoint) R := by
  let adj : (Y₀→L[ℝ]Z₀)≃ₗᵢ[ℝ](Z₀→L[ℝ]Y₀) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have normRead : ‖read‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖adj T‖≤1*‖T‖
    simp only [LinearIsometryEquiv.norm_map,one_mul,le_refl]
  have paid := weighted_jet_linear_image read field opened smooth inside v J normRead price
  change WeightedJetBound J v B (read ∘ field) R
  simpa only [one_mul] using paid

/-- The adjoint of a first-order output calibration acts on the right of
the actual reference frame. Its spatial price is the same affine price
as the row calibration; no derivative of an unrelated moving frame is used. -/
theorem weighted_right_adjoint_affine_frame {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (ref : X₀ → Y₀ →L[ℝ] Z₀) (y : X₀) (L₀ : X₀ →L[ℝ] Y₀ →L[ℝ] Y₀)
    {Ω B : Set X₀} (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ ref Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B ref R) (slope : (v:ℝ)*‖L₀‖≤Λ) :
    WeightedJetBound J v B
      (fun z => (ref z).comp (ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)).adjoint)
      ((1+((J:ℝ)+1)*Λ)*R) := by
  let adj : (Y₀→L[ℝ]Z₀)≃ₗᵢ[ℝ](Z₀→L[ℝ]Y₀) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  let adjRef := fun z => (ref z).adjoint
  have smoothAdj : ContDiffOn ℝ ∞ adjRef Ω := read.contDiff.comp_contDiffOn smooth
  have paidAdj := weighted_jet_adjoint ref opened smooth inside v J price
  let affine := fun z : X₀ => ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)
  let output := fun z => (affine z).comp (adjRef z)
  have smoothAffine : ContDiff ℝ ∞ affine :=
    contDiff_const.add (L₀.contDiff.comp (contDiff_id.sub contDiff_const))
  have smoothOutput : ContDiffOn ℝ ∞ output Ω :=
    smoothAffine.contDiffOn.clm_comp smoothAdj
  have outputPrice := weighted_affine_output_row adjRef y L₀ opened smoothAdj v J
    inside ball paidAdj slope
  have final := weighted_jet_adjoint output opened smoothOutput inside v J outputPrice
  simpa only [output,affine,adjRef,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] using final

/-- Freeze only the purchased center frame. Projection and affine
calibration remain the actual spatial functions on the original domain. -/
theorem weighted_frozen_affine_normal_frame {n₁ p₁ q₁ : ℕ}
    (projector : CriticalEmbedding.E n₁ →
      CriticalEmbedding.E p₁ →L[ℝ] CriticalEmbedding.E p₁)
    (U : CriticalEmbedding.E q₁ →L[ℝ] CriticalEmbedding.E p₁)
    (y : CriticalEmbedding.E n₁)
    (L₀ : CriticalEmbedding.E n₁ →L[ℝ]
      CriticalEmbedding.E q₁ →L[ℝ] CriticalEmbedding.E q₁)
    {Ω B : Set (CriticalEmbedding.E n₁)} (opened : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ projector Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {C G Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B projector C)
    (framePrice : ‖U‖≤G) (slope : (v:ℝ)*‖L₀‖≤Λ) :
    WeightedJetBound J v B
      (fun z => ((projector z).comp U).comp
        (ContinuousLinearMap.id ℝ (CriticalEmbedding.E q₁)+L₀ (z-y)).adjoint)
      ((1+((J:ℝ)+1)*Λ)*(G*C)) := by
  let read : (CriticalEmbedding.E p₁→L[ℝ]CriticalEmbedding.E p₁)→L[ℝ]
      (CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁) :=
    (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q₁)
      (CriticalEmbedding.E p₁) (CriticalEmbedding.E p₁)).flip U
  have normRead : ‖read‖≤G := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans framePrice)
    intro P
    change ‖P.comp U‖≤G*‖P‖
    calc
      _≤‖P‖*‖U‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖P‖*G:=mul_le_mul_of_nonneg_left framePrice (norm_nonneg _)
      _=G*‖P‖:=mul_comm _ _
  have refPrice := weighted_jet_linear_image read projector opened smooth inside v J normRead price
  have refSmooth : ContDiffOn ℝ ∞ (fun z => (projector z).comp U) Ω :=
    smooth.clm_comp contDiffOn_const
  exact weighted_right_adjoint_affine_frame (fun z => (projector z).comp U)
    y L₀ opened refSmooth v J inside ball refPrice slope

/-- First-derivative coercivity buys the projector price before the
observation width, actual position, purchased center frame, and affine
calibration are supplied. The complete frame retains all native columns. -/
theorem exists_weighted_frozen_affine_frame_price (n₁ p₁ q₁ J : ℕ)
    (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (CriticalEmbedding.E n₁))
      (opened : IsOpen Ω) (inside : B⊆Ω) (F₀ : CriticalEmbedding.E n₁→CriticalEmbedding.E p₁),
      ContDiffOn ℝ ∞ F₀ Ω → (∀ z∈Ω,Injective (fderiv ℝ F₀ z)) →
      (∀ z∈B,∀ t:CriticalEmbedding.E n₁,a*‖t‖≤‖fderiv ℝ F₀ z t‖) →
      WeightedJetBound J v B (fderiv ℝ F₀) P →
      ∀ (U : CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁) (G : ℝ), ‖U‖≤G →
      ∀ (y : CriticalEmbedding.E n₁), B⊆Metric.closedBall y (v:ℝ) →
      ∀ (L₀ : CriticalEmbedding.E n₁→L[ℝ]
        CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁) (Λ : ℝ),
      (v:ℝ)*‖L₀‖≤Λ →
      WeightedJetBound J v B
        (fun z => ((firstJetNormal (fderiv ℝ F₀ z)).starProjection.comp U).comp
          (ContinuousLinearMap.id ℝ (CriticalEmbedding.E q₁)+L₀ (z-y)).adjoint)
        ((1+((J:ℝ)+1)*Λ)*(G*C)) := by
  obtain ⟨C,hC,buy⟩ := exists_weighted_frozen_projection_price n₁ p₁ J a P ha hP
  refine ⟨C,hC,?_⟩
  intro v Ω B opened inside F₀ smooth inject lower slopes U G framePrice y ball L₀ Λ slope
  have projectorPrice := buy v Ω B opened inside F₀ smooth inject lower slopes
  have smoothFirst := smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have smoothProjector := smooth_normed_frame_normal_projection
    (fderiv ℝ F₀) smoothFirst inject
  exact weighted_frozen_affine_normal_frame
    (fun z => (firstJetNormal (fderiv ℝ F₀ z)).starProjection) U y L₀ opened
    smoothProjector v J inside ball ⟨projectorPrice.2.1,projectorPrice.2.2⟩ framePrice slope

#print axioms weighted_jet_linear_image
#print axioms weighted_jet_adjoint
#print axioms weighted_right_adjoint_affine_frame
#print axioms weighted_frozen_affine_normal_frame
#print axioms exists_weighted_frozen_affine_frame_price


/-- The affine frame slope is paid from the same measured row jet and
the same metric right inverse used to calibrate the row. -/
theorem weighted_affine_slope_from_measured_jet {X₀ S₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
    (metric : S₀≃L[ℝ]StrongDual ℝ S₀) (ref measured : X₀→S₀→L[ℝ]Y₀)
    (y:X₀) (L₀:X₀→L[ℝ]Y₀→L[ℝ]Y₀)
    {Ω B:Set X₀} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ ref Ω)
    (v:{s:ℝ // 0<s}) (J:ℕ) {K R M₀:ℝ} (hy:y∈B)
    (inside:B⊆Ω) (ball:B⊆Metric.closedBall y (v:ℝ))
    (price:WeightedJetBound (max 1 J) v B ref R)
    (early:FullMetricRowJetPrice metric J K (ref y))
    (first:(v:ℝ)*‖fderiv ℝ measured y‖≤M₀)
    (jets:fderiv ℝ (fun z=>(ContinuousLinearMap.id ℝ Y₀+L₀ (z-y)).comp (ref z)) y=
      fderiv ℝ measured y) :
    (v:ℝ)*‖L₀‖≤(M₀+R)*K := by
  let inv:=metricRowRightInverse metric (ref y)
  let difference:=fderiv ℝ measured y-fderiv ℝ ref y
  have exactSlope:∀ ξ,L₀ ξ=(difference ξ).comp inv :=
    (weighted_calibrated_row_of_measured_jet metric ref measured y L₀ opened smooth
      v J hy inside ball price early first jets).1
  have normSlope:‖L₀‖≤‖difference‖*‖inv‖:=by
    apply L₀.opNorm_le_bound (by positivity)
    intro ξ
    calc
      ‖L₀ ξ‖=‖(difference ξ).comp inv‖:=congrArg norm (exactSlope ξ)
      _≤‖difference ξ‖*‖inv‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤(‖difference‖*‖ξ‖)*‖inv‖:=
        mul_le_mul_of_nonneg_right (difference.le_opNorm ξ) (norm_nonneg _)
      _=(‖difference‖*‖inv‖)*‖ξ‖:=by ring
  have refFirst:(v:ℝ)*‖fderiv ℝ ref y‖≤R:=by
    simpa only [pow_one,norm_iteratedFDeriv_one] using
      price.2 1 (le_max_left 1 J) y hy
  have diffPrice:(v:ℝ)*‖difference‖≤M₀+R:=by
    calc
      _≤(v:ℝ)*(‖fderiv ℝ measured y‖+‖fderiv ℝ ref y‖):=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) v.property.le
      _≤M₀+R:=by rw [mul_add]; exact add_le_add first refFirst
  calc
    (v:ℝ)*‖L₀‖≤(v:ℝ)*(‖difference‖*‖inv‖):=
      mul_le_mul_of_nonneg_left normSlope v.property.le
    _=((v:ℝ)*‖difference‖)*‖inv‖:=(mul_assoc _ _ _).symm
    _≤(M₀+R)*K:=mul_le_mul diffPrice early.2.2.1 (norm_nonneg _)
      ((mul_nonneg v.property.le (norm_nonneg _)).trans diffPrice)

#print axioms weighted_affine_slope_from_measured_jet

end FrozenAffineFramePrice


section QuantitativeMaskedMaterialSlots

open CriticalEmbedding.Convergence.Smoothing

/-- Multiply a spatial field by a fixed real scalar, keeping its exact
absolute-value cost and the same observation scale. -/
theorem weighted_jet_fixed_scalar {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ} (price:WeightedJetBound J scale B field R)
    (factor:ℝ) :
    WeightedJetBound J scale B (fun x=>factor • field x) (|factor| *R) := by
  refine ⟨mul_nonneg (abs_nonneg _) price.1,?_⟩
  intro k hk x hx
  have regular:ContDiffAt ℝ k field x :=
    (smooth.contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' regular,norm_smul,Real.norm_eq_abs]
  calc
    (scale:ℝ)^k*(|factor| *‖iteratedFDeriv ℝ k field x‖)=
        |factor| *((scale:ℝ)^k*‖iteratedFDeriv ℝ k field x‖) := by ring
    _≤|factor| *R := mul_le_mul_of_nonneg_left (price.2 k hk x hx) (abs_nonneg _)

/-- Paying one further derivative of the amplitude pays its full
differential multiplied by the actual source radius. -/
theorem weighted_jet_scaled_differential {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R) :
    WeightedJetBound J scale B (fun x=>(scale:ℝ) • fderiv ℝ amplitude x) R := by
  have derivativeSmooth:ContDiffOn ℝ ∞ (fderiv ℝ amplitude) Ω :=
    smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  refine ⟨price.1,?_⟩
  intro k hk x hx
  have regular:ContDiffAt ℝ k (fderiv ℝ amplitude) x :=
    (derivativeSmooth.contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' regular,norm_smul,Real.norm_eq_abs,
    abs_of_pos scale.property,norm_iteratedFDeriv_fderiv]
  calc
    (scale:ℝ)^k*((scale:ℝ)*‖iteratedFDeriv ℝ (k+1) amplitude x‖)=
        (scale:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) amplitude x‖ := by rw [pow_succ]; ring
    _≤R := price.2 (k+1) (add_le_add hk le_rfl) x hx

/-- Evaluation on a vector of norm at most one preserves the entire
jet budget of a differential field. -/
theorem weighted_jet_evaluate_unit {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:X₀→Y₀→L[ℝ]Z₀) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ} (price:WeightedJetBound J scale B field R)
    (direction:Y₀) (unit:‖direction‖≤1) :
    WeightedJetBound J scale B (fun x=>field x direction) R := by
  let evaluate:=ContinuousLinearMap.apply ℝ Z₀ direction
  have bound:‖evaluate‖≤1 := by
    apply evaluate.opNorm_le_bound zero_le_one
    intro L
    simpa only [ContinuousLinearMap.apply_apply,one_mul] using
      (L.le_opNorm direction).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left unit (norm_nonneg L))
  simpa only [one_mul] using weighted_jet_linear_image evaluate field
    opened smooth inside scale J bound price

/-- The four coefficients are exactly the physical square-amplitude
weights, with one source radius on the two cross terms and two source
radii on the final differential product. -/
def scaledMaterialMaskWeights {X₀:Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (u v:X₀) (x:X₀) : Fin 4→ℝ :=
  ![(amplitude x)^2,
    (1/2:ℝ)*amplitude x*(scale*fderiv ℝ amplitude x u),
    (1/2:ℝ)*amplitude x*(scale*fderiv ℝ amplitude x v),
    (scale*fderiv ℝ amplitude x u)*(scale*fderiv ℝ amplitude x v)]

/-- One amplitude budget pays the complete four-slot coefficient vector.
In particular no factor equal to the number of selected patches occurs. -/
theorem scaledMaterialMaskWeights_price {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1) :
    WeightedJetBound J scale B (scaledMaterialMaskWeights amplitude scale u v) (2^J*R*R) := by
  have hR:0≤R:=price.1
  let differential:=fun x=>(scale:ℝ) • fderiv ℝ amplitude x
  have derivativeSmooth:ContDiffOn ℝ ∞ differential Ω :=
    (smooth.fderiv_of_isOpen opened (m:=∞) (by simp)).const_smul _
  have derivativePrice:=weighted_jet_scaled_differential amplitude opened smooth inside scale J price
  let du:=fun x=>differential x u
  let dv:=fun x=>differential x v
  have su:ContDiffOn ℝ ∞ du Ω:=derivativeSmooth.clm_apply contDiffOn_const
  have sv:ContDiffOn ℝ ∞ dv Ω:=derivativeSmooth.clm_apply contDiffOn_const
  have pu:WeightedJetBound J scale B du R:=
    weighted_jet_evaluate_unit differential opened derivativeSmooth inside scale J derivativePrice u unitU
  have pv:WeightedJetBound J scale B dv R:=
    weighted_jet_evaluate_unit differential opened derivativeSmooth inside scale J derivativePrice v unitV
  have pa:WeightedJetBound J scale B amplitude R:=
    ⟨price.1,fun k hk x hx=>price.2 k (hk.trans (Nat.le_succ J)) x hx⟩
  have square:WeightedJetBound J scale B (fun x=>(amplitude x)^2) (2^J*R*R) := by
    simpa only [smul_eq_mul,pow_two] using
      weighted_jet_scalar_product amplitude amplitude opened smooth smooth inside scale J pa pa
  have cross (d:X₀→ℝ) (sd:ContDiffOn ℝ ∞ d Ω) (pd:WeightedJetBound J scale B d R) :
      WeightedJetBound J scale B (fun x=>(1/2:ℝ)*amplitude x*d x) (2^J*R*R) := by
    have product:=weighted_jet_scalar_product amplitude d opened smooth sd inside scale J pa pd
    have half:=weighted_jet_fixed_scalar (fun x=>amplitude x*d x) opened (smooth.mul sd)
      inside scale J product (1/2)
    refine ⟨product.1,?_⟩
    intro k hk x hx
    have estimate:=half.2 k hk x hx
    have positive:0≤2^J*R*R:=product.1
    simpa only [smul_eq_mul,mul_assoc] using estimate.trans
      (by norm_num; linarith : |(1/2:ℝ)| *(2^J*R*R)≤2^J*R*R)
  have final:WeightedJetBound J scale B (fun x=>du x*dv x) (2^J*R*R) := by
    simpa only [smul_eq_mul] using weighted_jet_scalar_product du dv opened su sv inside scale J pu pv
  have regular (j:Fin 4) :
      ContDiffOn ℝ ∞ (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) Ω := by
    fin_cases j
    · exact smooth.pow 2
    · simpa [scaledMaterialMaskWeights,du,differential] using (smooth.const_smul (1/2:ℝ)).mul su
    · simpa [scaledMaterialMaskWeights,dv,differential] using (smooth.const_smul (1/2:ℝ)).mul sv
    · simpa [scaledMaterialMaskWeights,du,dv,differential] using su.mul sv
  apply weighted_jet_finite_family
    (fun j x=>scaledMaterialMaskWeights amplitude scale u v x j)
    opened regular inside scale J (2^J*R*R) (by positivity)
  intro j
  fin_cases j
  · exact square
  · exact cross du su pu
  · exact cross dv sv pv
  · exact final

/-- All four weights and their derivatives vanish off the same original
closed amplitude support. This is the support counted in the global
packing estimate. -/
theorem scaledMaterialMaskWeights_tsupport {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (u v:X₀) :
    tsupport (scaledMaterialMaskWeights amplitude scale u v)⊆tsupport amplitude := by
  apply closure_minimal _ isClosed_tsupport
  intro x nonzero
  by_contra off
  have zero:=notMem_tsupport_iff_eventuallyEq.mp off
  have val:amplitude x=0:=zero.eq_of_nhds
  have der:fderiv ℝ amplitude x=0:=by rw [zero.fderiv_eq (𝕜:=ℝ)]; simp
  apply nonzero
  ext j
  fin_cases j <;> simp [scaledMaterialMaskWeights,val,der]

/-- Passing to a smaller material observation scale retains the exact
power of the ratio, separately in every derivative order. -/
theorem weighted_jet_at_smaller_scale {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B:Set X₀) (source observer:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound J source B field R) :
    ∀ k≤J,∀ x∈B,(observer:ℝ)^k*‖iteratedFDeriv ℝ k field x‖≤
      ((observer:ℝ)/(source:ℝ))^k*R := by
  intro k hk x hx
  have estimate:=mul_le_mul_of_nonneg_left (price.2 k hk x hx)
    (pow_nonneg (div_nonneg observer.property.le source.property.le) k)
  have cancel:((observer:ℝ)/(source:ℝ))^k*((source:ℝ)^k*‖iteratedFDeriv ℝ k field x‖)=
      (observer:ℝ)^k*‖iteratedFDeriv ℝ k field x‖ := by
    rw [div_pow]
    field_simp [source.property.ne']
  rwa [cancel] at estimate


/-- A fixed comparison of the observer and source radii changes the
full jet price by a fixed power only, before either radius is chosen. -/
theorem weighted_jet_scale_comparison {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B:Set X₀) (source observer:{s:ℝ // 0<s}) (J:ℕ) {R cap:ℝ}
    (price:WeightedJetBound J source B field R) (one:1≤cap)
    (width:(observer:ℝ)≤cap*(source:ℝ)) :
    WeightedJetBound J observer B field (cap^J*R) := by
  have positive:0≤cap:=zero_le_one.trans one
  have ratio:(observer:ℝ)/(source:ℝ)≤cap:=(div_le_iff₀ source.property).mpr width
  refine ⟨mul_nonneg (pow_nonneg positive _) price.1,?_⟩
  intro k hk x hx
  have smaller:=weighted_jet_at_smaller_scale field B source observer J price k hk x hx
  exact smaller.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (div_nonneg observer.property.le source.property.le) ratio k).trans
      (pow_le_pow_right₀ one hk)) price.1)

/-- The four selected rows are combined with the same physical
amplitude coefficients; numeric width factors are kept separately. -/
def scaledMaterialSlotSum {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) (x:X₀) : Y₀ :=
  ∑ j:Fin 4,(weights j*scaledMaterialMaskWeights amplitude scale u v x j) • rows j x

theorem scaledMaterialMaskWeights_smooth {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (scale:ℝ) (u v:X₀) (j:Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) Ω := by
  have derivative:=smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have du:ContDiffOn ℝ ∞ (fun x=>scale*fderiv ℝ amplitude x u) Ω :=
    (derivative.clm_apply contDiffOn_const).const_smul scale
  have dv:ContDiffOn ℝ ∞ (fun x=>scale*fderiv ℝ amplitude x v) Ω :=
    (derivative.clm_apply contDiffOn_const).const_smul scale
  fin_cases j
  · exact smooth.pow 2
  · exact (smooth.const_smul (1/2:ℝ)).mul du
  · exact (smooth.const_smul (1/2:ℝ)).mul dv
  · exact du.mul dv

/-- Each of the four actual scalar coefficients has the same price as
the complete coefficient vector. -/
theorem scaledMaterialMaskWeight_price {X₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1) (j:Fin 4) :
    WeightedJetBound J scale B
      (fun x=>scaledMaterialMaskWeights amplitude scale u v x j) (2^J*R*R) := by
  let projection:(Fin 4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  have bound:‖projection‖≤1:=by
    apply projection.opNorm_le_bound zero_le_one
    intro f
    change ‖f j‖≤1*‖f‖
    simpa only [one_mul] using norm_le_pi_norm f j
  have familySmooth:ContDiffOn ℝ ∞ (scaledMaterialMaskWeights amplitude scale u v) Ω :=
    contDiffOn_pi.mpr (fun i=>scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v i)
  have masks:=scaledMaterialMaskWeights_price amplitude opened smooth inside scale J price u v unitU unitV
  simpa only [one_mul] using weighted_jet_linear_image projection
    (scaledMaterialMaskWeights amplitude scale u v) opened familySmooth inside scale J bound masks

theorem scaledMaterialSlotSum_smooth {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω) :
    ContDiffOn ℝ ∞ (scaledMaterialSlotSum amplitude scale weights u v rows) Ω :=
  ContDiffOn.sum (s:=Finset.univ) (fun j _=>
    ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).const_smul (weights j)).smul
      (rowSmooth j))

theorem scaledMaterialSlotSum_tsupport {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (scale:ℝ) (weights:Fin 4→ℝ) (u v:X₀)
    (rows:Fin 4→X₀→Y₀) :
    tsupport (scaledMaterialSlotSum amplitude scale weights u v rows)⊆tsupport amplitude := by
  apply closure_minimal _ isClosed_tsupport
  intro x nonzero
  by_contra off
  have zero:scaledMaterialMaskWeights amplitude scale u v x=0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h=>off (scaledMaterialMaskWeights_tsupport amplitude scale u v h))
  apply nonzero
  simp only [scaledMaterialSlotSum,zero,Pi.zero_apply,mul_zero,zero_smul,Finset.sum_const_zero]

/-- The fee for the complete four-slot row is linear in the separately
kept numeric width gain. -/
theorem scaledMaterialSlotSum_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R S gain:ℝ}
    (price:WeightedJetBound (J+1) scale B amplitude R)
    (weights:Fin 4→ℝ) (gainNonneg:0≤gain) (weightPrice:∀ j,|weights j|≤gain)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J scale B (rows j) S) :
    WeightedJetBound J scale B (scaledMaterialSlotSum amplitude scale weights u v rows)
      (4*(gain*(2^J*(2^J*R*R)*S))) := by
  classical
  let coeff:=fun j:Fin 4=>fun x=>scaledMaterialMaskWeights amplitude scale u v x j
  have coefficient (j:Fin 4) : WeightedJetBound J scale B (coeff j) (2^J*R*R) :=
    scaledMaterialMaskWeight_price amplitude opened smooth inside scale J price u v unitU unitV j
  let field:=fun j:Fin 4=>fun x=>(weights j*coeff j x) • rows j x
  have regular (j:Fin 4) : ContDiffOn ℝ ∞ (field j) Ω :=
    ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).const_smul (weights j)).smul
      (rowSmooth j)
  have each (j:Fin 4) :
      WeightedJetBound J scale B (field j) (gain*(2^J*(2^J*R*R)*S)) := by
    have product:=weighted_jet_scalar_product (coeff j) (rows j) opened
      (scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j) (rowSmooth j)
      inside scale J (coefficient j) (rowPrice j)
    have fixed:=weighted_jet_fixed_scalar (fun x=>coeff j x • rows j x) opened
      ((scaledMaterialMaskWeights_smooth amplitude opened smooth scale u v j).smul (rowSmooth j))
      inside scale J product (weights j)
    refine ⟨mul_nonneg gainNonneg product.1,?_⟩
    intro k hk x hx
    have estimate:=fixed.2 k hk x hx
    simpa only [smul_smul] using estimate.trans
      (mul_le_mul_of_nonneg_right (weightPrice j) product.1)
  have result:=weighted_jet_sum_overlap field opened regular inside scale J 4 each
    (each 0).1 (by
      intro x _
      exact (Finset.card_filter_le _ _).trans (by simp))
  simpa only [Nat.cast_ofNat] using result

/-- Patch summation is charged only by the previously bought overlap
constant. The selected finite family may have arbitrarily many labels. -/
theorem finite_material_masked_rows_price {X₀ Y₀ κ:Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:κ→X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:∀ i,ContDiffOn ℝ ∞ (amplitude i) Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J K:ℕ) {R S gain:ℝ}
    (nonnegR:0≤R) (nonnegS:0≤S)
    (price:∀ i,WeightedJetBound (J+1) scale B (amplitude i) R)
    (overlap:∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (amplitude i))).card≤K)
    (weights:κ→Fin 4→ℝ) (gainNonneg:0≤gain) (weightPrice:∀ i j,|weights i j|≤gain)
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:κ→Fin 4→X₀→Y₀) (rowSmooth:∀ i j,ContDiffOn ℝ ∞ (rows i j) Ω)
    (rowPrice:∀ i j,WeightedJetBound J scale B (rows i j) S) :
    WeightedJetBound J scale B
      (fun x=>∑ i,scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i) x)
      ((K:ℝ)*(4*(gain*(2^J*(2^J*R*R)*S)))) := by
  classical
  apply weighted_jet_sum_overlap
    (fun i=>scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i))
    opened (fun i=>scaledMaterialSlotSum_smooth _ opened (smooth i) _ _ _ _ _ (rowSmooth i))
    inside scale J K
    (fun i=>scaledMaterialSlotSum_price _ opened (smooth i) inside scale J (price i)
      (weights i) gainNonneg (weightPrice i) u v unitU unitV (rows i) (rowSmooth i) (rowPrice i))
    (by positivity)
  intro x hx
  have subset : Finset.univ.filter (fun i:κ=>x∈tsupport
      (scaledMaterialSlotSum (amplitude i) scale (weights i) u v (rows i)))⊆
      Finset.univ.filter (fun i:κ=>x∈tsupport (amplitude i)) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      scaledMaterialSlotSum_tsupport _ _ _ _ _ _ (Finset.mem_filter.mp hi).2⟩
  exact (Finset.card_le_card subset).trans (overlap x hx)

/-- The physical cross terms carry one width-to-source ratio; the
quadratic differential term carries its square. Both are bounded by
the first ratio on the admitted width interval. -/
theorem material_tail_width_gains {source width:ℝ} (positive:0<source)
    (nonneg:0≤width) (small:width≤source) :
    let factors:Fin 4→ℝ:=![0,width/source,width/source,(width/source)^2]
    ∀ j:Fin 4,|factors j|≤width/source := by
  have low:0≤width/source:=div_nonneg nonneg positive.le
  have high:width/source≤1:=(div_le_one positive).2 small
  intro factors j
  fin_cases j
  · simpa [factors] using low
  · simpa [factors,abs_of_nonneg low]
  · simpa [factors,abs_of_nonneg low]
  · change |(width/source)^2|≤width/source
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith


/-- Apply the actual admitted width gain to the whole masked tail.
The estimate keeps one power of width/source outside its early price. -/
theorem material_masked_tail_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (source:{s:ℝ // 0<s}) (J:ℕ) {R S:ℝ}
    (price:WeightedJetBound (J+1) source B amplitude R)
    (width:ℝ) (widthNonneg:0≤width) (small:width≤(source:ℝ))
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J source B (rows j) S) :
    WeightedJetBound J source B
      (scaledMaterialSlotSum amplitude source
        ![0,width/(source:ℝ),width/(source:ℝ),(width/(source:ℝ))^2] u v rows)
      (4*((width/(source:ℝ))*(2^J*(2^J*R*R)*S))) :=
  scaledMaterialSlotSum_price amplitude opened smooth inside source J price _
    (div_nonneg widthNonneg source.property.le)
    (material_tail_width_gains source.property widthNonneg small)
    u v unitU unitV rows rowSmooth rowPrice

/-- Re-expanding the source-scaled weights recovers the two physical
cross terms and the physical quadratic differential term exactly. -/
theorem material_masked_tail_identity {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) (source width:ℝ) (sourceNonzero:source≠0)
    (u v:X₀) (rows:Fin 4→X₀→Y₀) (x:X₀) :
    width^2 • scaledMaterialSlotSum amplitude source
      ![0,width/source,width/source,(width/source)^2] u v rows x =
      (width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
      ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
      (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x) := by
  have cross (a d:ℝ) :
      width^2*((width/source)*((1/2:ℝ)*a*(source*d)))=
        width^3/2*a*d := by
    field_simp [sourceNonzero] <;> ring
  have last (du dv:ℝ) :
      width^2*((width/source)^2*((source*du)*(source*dv)))=
        width^4*(du*dv) := by
    field_simp [sourceNonzero]
    ring
  simp only [scaledMaterialSlotSum,Fin.sum_univ_succ,Fin.sum_univ_zero,
    scaledMaterialMaskWeights,Matrix.cons_val_zero,Matrix.cons_val_succ,
    mul_zero,zero_mul,zero_smul,zero_add,add_zero]
  simp only [smul_add,smul_smul,cross,last]

/-- The physical width factor is applied only after the radius-scaled
tail has been priced. The same field is therefore controlled with its
true cubic-over-source gain. -/
theorem material_masked_physical_tail_price {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (amplitude:X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ amplitude Ω) (inside:B⊆Ω)
    (source:{s:ℝ // 0<s}) (J:ℕ) {R S:ℝ}
    (price:WeightedJetBound (J+1) source B amplitude R)
    (width:ℝ) (widthNonneg:0≤width) (small:width≤(source:ℝ))
    (u v:X₀) (unitU:‖u‖≤1) (unitV:‖v‖≤1)
    (rows:Fin 4→X₀→Y₀) (rowSmooth:∀ j,ContDiffOn ℝ ∞ (rows j) Ω)
    (rowPrice:∀ j,WeightedJetBound J source B (rows j) S) :
    WeightedJetBound J source B
      (fun x=>(width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
        ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
        (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x))
      (width^2*(4*((width/(source:ℝ))*(2^J*(2^J*R*R)*S)))) := by
  let weights:Fin 4→ℝ:=![0,width/(source:ℝ),width/(source:ℝ),(width/(source:ℝ))^2]
  have paid:=material_masked_tail_price amplitude opened smooth inside source J price
    width widthNonneg small u v unitU unitV rows rowSmooth rowPrice
  have result:=weighted_jet_fixed_scalar
    (scaledMaterialSlotSum amplitude source weights u v rows) opened
    (scaledMaterialSlotSum_smooth _ opened smooth _ _ _ _ _ rowSmooth)
    inside source J paid (width^2)
  have identity:(fun x=>width^2 • scaledMaterialSlotSum amplitude source weights u v rows x)=
      (fun x=>(width^3/2*amplitude x*fderiv ℝ amplitude x u) • rows 1 x +
        ((width^3/2*amplitude x*fderiv ℝ amplitude x v) • rows 2 x +
        (width^4*(fderiv ℝ amplitude x u*fderiv ℝ amplitude x v)) • rows 3 x)) :=
    funext (fun x=>material_masked_tail_identity _ _ _ source.property.ne' _ _ _ x)
  rw [identity,abs_of_nonneg (sq_nonneg width)] at result
  exact result


end QuantitativeMaskedMaterialSlots


section QuantitativeMaterialTensorPullback

open CriticalEmbedding.Convergence.Smoothing

/-- The coordinate change is recentered at the actual observed point and
divided by the same material width on both sides. Its value at zero
therefore carries no chart-origin cost. -/
def centeredMaterialTransition {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0<s}) (z:X₀) : Y₀ :=
  (scale:ℝ)⁻¹ • (transition (x+(scale:ℝ) • z)-transition x)

theorem centeredMaterialTransition_zero {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0<s}) :
    centeredMaterialTransition transition x scale 0=0 := by
  simp [centeredMaterialTransition]

theorem centeredMaterialTransition_rescale {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0<s}) (z:X₀) :
    transition x+(scale:ℝ) • centeredMaterialTransition transition x scale z=
      transition (x+(scale:ℝ) • z) := by
  rw [centeredMaterialTransition,smul_smul,mul_inv_cancel₀ scale.property.ne',one_smul]
  abel

/-- Positive jets of the centered transition retain the already bought
power bound. The missing order-zero bound on the original chart
transition is not used. -/
theorem centeredMaterialTransition_positive_jets {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1)
    (J:ℕ) (A:ℝ) (regular:ContDiffAt ℝ ∞ transition x)
    (price:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    ∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k (centeredMaterialTransition transition x scale) 0‖≤A^k := by
  intro k positive bounded
  have smooth:ContDiffAt ℝ k transition x:=regular.of_le (by simp)
  have difference:iteratedFDeriv ℝ k (fun y=>transition y-transition x) x=
      iteratedFDeriv ℝ k transition x := by
    change iteratedFDeriv ℝ k (transition-fun _=>transition x) x=_
    rw [iteratedFDeriv_sub_apply smooth contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k≠0),Pi.zero_apply,sub_zero]
  have width:(scale:ℝ)^k*(scale:ℝ)⁻¹≤1 := by
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    calc
      (scale:ℝ)^(l+1)*(scale:ℝ)⁻¹=(scale:ℝ)^l := by
        rw [pow_succ,mul_assoc,mul_inv_cancel₀ scale.property.ne',mul_one]
      _≤1:=pow_le_one₀ scale.property.le small
  calc
    ‖iteratedFDeriv ℝ k (centeredMaterialTransition transition x scale) 0‖=
        (scale:ℝ)^k*((scale:ℝ)⁻¹*‖iteratedFDeriv ℝ k transition x‖) := by
      change ‖iteratedFDeriv ℝ k
        (fun z=>(fun y=>(scale:ℝ)⁻¹ • (transition y-transition x)) (x+(scale:ℝ) • z)) 0‖=_
      rw [norm_material_dilated_jet,
        iteratedFDeriv_const_smul_apply' (smooth.sub contDiffAt_const),
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr scale.property),difference]
    _=((scale:ℝ)^k*(scale:ℝ)⁻¹)*‖iteratedFDeriv ℝ k transition x‖:=by ring
    _≤1*‖iteratedFDeriv ℝ k transition x‖:=
      mul_le_mul_of_nonneg_right width (norm_nonneg _)
    _≤A^k:=by simpa only [one_mul] using price k positive bounded

/-- Composition with a genuine coordinate transition preserves a weighted
jet budget up to J! A^J. Only positive transition derivatives are paid.
The source coefficient may have an arbitrary value at the chart origin. -/
theorem weighted_jet_coordinate_composition_at {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Z₀) {Ω:Set X₀} {U:Set Y₀}
    (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ}
    (one:1≤A) (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x} (field ∘ transition) (((J.factorial:ℝ)*A^J)*S) := by
  let left:=fun z:X₀=>x+(scale:ℝ) • z
  let right:=fun z:Y₀=>transition x+(scale:ℝ) • z
  let native:=centeredMaterialTransition transition x scale
  let V:=Ω∩transition ⁻¹' U
  have openV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.inter_mem (openΩ.mem_nhds hy.1)
      (((smoothTransition.continuousOn y hy.1).continuousAt
        (openΩ.mem_nhds hy.1)).eventually (openU.mem_nhds hy.2))
  have leftSmooth:ContDiff ℝ ∞ left:=contDiff_const.add (contDiff_id.const_smul _)
  have rightSmooth:ContDiff ℝ ∞ right:=contDiff_const.add (contDiff_id.const_smul _)
  have sourceOpen:IsOpen (left ⁻¹' V):=openV.preimage leftSmooth.continuous
  have targetOpen:IsOpen (right ⁻¹' U):=openU.preimage rightSmooth.continuous
  have sourceZero:(0:X₀)∈left ⁻¹' V:=by
    change left 0∈V
    simpa only [left,smul_zero,add_zero] using And.intro inDomain inTarget
  have nativeZero:native 0=0:=centeredMaterialTransition_zero transition x scale
  have rightNative:∀ z,right (native z)=transition (left z):=
    centeredMaterialTransition_rescale transition x scale
  have targetZero:(0:Y₀)∈right ⁻¹' U:=by simpa [right] using inTarget
  have sourceInside:left ⁻¹' V⊆left ⁻¹' Ω:=fun _ h=>h.1
  have transitionScaled:ContDiffOn ℝ ∞ (transition ∘ left) (left ⁻¹' V):=
    (smoothTransition.comp leftSmooth.contDiffOn (fun _ h=>h)).mono sourceInside
  have nativeSmooth:ContDiffOn ℝ ∞ native (left ⁻¹' V):=
    (transitionScaled.sub contDiffOn_const).const_smul _
  have fieldScaled:ContDiffOn ℝ ∞ (field ∘ right) (right ⁻¹' U):=
    smoothField.comp rightSmooth.contDiffOn (fun _ h=>h)
  have maps:MapsTo native (left ⁻¹' V) (right ⁻¹' U):=by
    intro z hz
    change right (native z)∈U
    rw [rightNative]
    exact hz.2
  have positiveJets:=centeredMaterialTransition_positive_jets transition x scale small J A
    (smoothTransition.contDiffAt (openΩ.mem_nhds inDomain)) transitionPrice
  have equality:((field ∘ right) ∘ native)=fun z=>field (transition (left z)):=by
    funext z
    simp only [comp_apply,rightNative]
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans one) _)) price.1,?_⟩
  intro k hk y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  have outer (l:ℕ) (hl:l≤k) :
      ‖iteratedFDerivWithin ℝ l (field ∘ right) (right ⁻¹' U) (native 0)‖≤S := by
    rw [nativeZero,iteratedFDerivWithin_of_isOpen l targetOpen targetZero]
    change ‖iteratedFDeriv ℝ l (fun z=>field (transition x+(scale:ℝ) • z)) 0‖≤S
    rw [norm_material_dilated_jet]
    exact price.2 l (hl.trans hk) (transition x) (mem_singleton _)
  have inner (l:ℕ) (positive:1≤l) (hl:l≤k) :
      ‖iteratedFDerivWithin ℝ l native (left ⁻¹' V) 0‖≤A^l := by
    rw [iteratedFDerivWithin_of_isOpen l sourceOpen sourceZero]
    exact positiveJets l positive (hl.trans hk)
  have paid:=norm_iteratedFDerivWithin_comp_le fieldScaled nativeSmooth
    (by simp : (k:ℕ∞ω)≤∞) targetOpen.uniqueDiffOn sourceOpen.uniqueDiffOn
    maps sourceZero outer inner
  rw [iteratedFDerivWithin_of_isOpen k sourceOpen sourceZero,equality] at paid
  change ‖iteratedFDeriv ℝ k
    (fun z:X₀=>(field ∘ transition) (x+(scale:ℝ) • z)) 0‖≤(k.factorial:ℝ)*S*A^k at paid
  rw [norm_material_dilated_jet] at paid
  have original:(scale:ℝ)^k*‖iteratedFDeriv ℝ k (field ∘ transition) x‖≤
      (k.factorial:ℝ)*S*A^k:=paid
  have factorial:(k.factorial:ℝ)≤(J.factorial:ℝ):=by exact_mod_cast Nat.factorial_le hk
  calc
    (scale:ℝ)^k*‖iteratedFDeriv ℝ k (field ∘ transition) x‖≤(k.factorial:ℝ)*S*A^k:=original
    _≤(J.factorial:ℝ)*S*A^J:=
      mul_le_mul (mul_le_mul_of_nonneg_right factorial price.1) (pow_le_pow_right₀ one hk)
        (pow_nonneg (zero_le_one.trans one) _) (mul_nonneg (Nat.cast_nonneg _) price.1)
    _=((J.factorial:ℝ)*A^J)*S:=by ring

/-- The bilinear composition law on continuous linear maps has operator
norm at most one. Each use therefore costs only the product-rule factor. -/
theorem weighted_jet_clm_composition {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (operator:W₀→Y₀→L[ℝ]Z₀) (input:W₀→X₀→L[ℝ]Y₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smoothOperator:ContDiffOn ℝ ∞ operator Ω)
    (smoothInput:ContDiffOn ℝ ∞ input Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {R S:ℝ}
    (operatorPrice:WeightedJetBound J scale B operator R)
    (inputPrice:WeightedJetBound J scale B input S) :
    WeightedJetBound J scale B (fun x=>(operator x).comp (input x)) (2^J*R*S) := by
  have first:JetBudget J scale Ω B operator R:=
    ⟨smoothOperator.of_le (by simp),operatorPrice.1,operatorPrice.2⟩
  have second:JetBudget J scale Ω B input S:=
    ⟨smoothInput.of_le (by simp),inputPrice.1,inputPrice.2⟩
  have paid:=JetBudget.bilinear opened inside (ContinuousLinearMap.compL ℝ X₀ Y₀ Z₀)
    (ContinuousLinearMap.norm_compL_le ℝ X₀ Y₀ Z₀) first second
  exact ⟨paid.2.1,paid.2.2⟩

/-- Swapping the two slots is a linear isometry, also in a zero-dimensional
space, so it does not change any weighted derivative price. -/
theorem weighted_jet_bilinear_flip {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:W₀→X₀→L[ℝ]Y₀→L[ℝ]Z₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ field Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {S:ℝ} (price:WeightedJetBound J scale B field S) :
    WeightedJetBound J scale B (fun x=>(field x).flip) S := by
  let swap:=ContinuousLinearMap.flipₗᵢ ℝ X₀ Y₀ Z₀
  let linear:=swap.toContinuousLinearEquiv.toContinuousLinearMap
  have bounded:‖linear‖≤1:=by
    apply linear.opNorm_le_bound zero_le_one
    intro L
    change ‖swap L‖≤1*‖L‖
    simp only [LinearIsometryEquiv.norm_map,one_mul,le_refl]
  have paid:=weighted_jet_linear_image linear field opened smooth inside scale J bounded price
  simpa only [one_mul] using paid

/-- Both moving tangent slots are charged. This is the full tensor
pullback, including derivatives falling on either Jacobian. -/
theorem weighted_jet_bilinear_pullback {W₀ X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (field:W₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    (left right:W₀→X₀→L[ℝ]Y₀) {Ω B:Set W₀}
    (opened:IsOpen Ω) (smoothField:ContDiffOn ℝ ∞ field Ω)
    (smoothLeft:ContDiffOn ℝ ∞ left Ω) (smoothRight:ContDiffOn ℝ ∞ right Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J:ℕ) {S L R:ℝ}
    (fieldPrice:WeightedJetBound J scale B field S)
    (leftPrice:WeightedJetBound J scale B left L)
    (rightPrice:WeightedJetBound J scale B right R) :
    WeightedJetBound J scale B
      (fun x=>(field x).bilinearComp (left x) (right x)) (2^J*(2^J*S*L)*R) := by
  let first:=fun x=>(field x).comp (left x)
  have firstSmooth:ContDiffOn ℝ ∞ first Ω:=smoothField.clm_comp smoothLeft
  have firstPrice:=weighted_jet_clm_composition field left opened smoothField smoothLeft
    inside scale J fieldPrice leftPrice
  let swapFirst:=ContinuousLinearMap.flipₗᵢ ℝ X₀ Y₀ Z₀
  let swapped:=fun x=>(first x).flip
  have swappedSmooth:ContDiffOn ℝ ∞ swapped Ω:=swapFirst.contDiff.comp_contDiffOn firstSmooth
  have swappedPrice:=weighted_jet_bilinear_flip first opened firstSmooth inside scale J firstPrice
  let second:=fun x=>(swapped x).comp (right x)
  have secondSmooth:ContDiffOn ℝ ∞ second Ω:=swappedSmooth.clm_comp smoothRight
  have secondPrice:=weighted_jet_clm_composition swapped right opened swappedSmooth smoothRight
    inside scale J swappedPrice rightPrice
  exact weighted_jet_bilinear_flip second opened secondSmooth inside scale J secondPrice

/-- The derivative field of the transition uses one extra positive jet.
The observation width is not inverted. -/
theorem weighted_jet_transition_differential_at {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (transition:X₀→Y₀) (x:X₀) (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1)
    (J:ℕ) {A:ℝ} (one:1≤A)
    (price:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x} (fderiv ℝ transition) (A^(J+1)) := by
  refine ⟨pow_nonneg (zero_le_one.trans one) _,?_⟩
  intro k hk y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  rw [norm_iteratedFDeriv_fderiv]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ scale.property.le small)).trans
    (price (k+1) (by omega) (by omega))).trans (pow_le_pow_right₀ one (by omega))

/-- A scalar constant chosen solely from the derivative order and the
original chart-transition budget. It is independent of material
width, chart origins, coefficient tensors and selected patch counts. -/
def materialTensorPullbackPrice (J:ℕ) (A:ℝ) : ℝ :=
  2^J*(2^J*((J.factorial:ℝ)*A^J)*A^(J+1))*A^(J+1)

theorem materialTensorPullbackPrice_pos (J:ℕ) {A:ℝ} (one:1≤A) :
    0<materialTensorPullbackPrice J A := by
  have positive:0<A:=lt_of_lt_of_le zero_lt_one one
  dsimp only [materialTensorPullbackPrice]
  positivity

/-- All weighted jets of the actual two-slot coordinate pullback at a
point are bounded by the previously fixed price. -/
theorem material_tensor_pullback_point_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    {Ω:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale {x}
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))
      (materialTensorPullbackPrice J A*S) := by
  let V:=Ω∩transition ⁻¹' U
  have openV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.inter_mem (openΩ.mem_nhds hy.1)
      (((smoothTransition.continuousOn y hy.1).continuousAt
        (openΩ.mem_nhds hy.1)).eventually (openU.mem_nhds hy.2))
  have sub:V⊆Ω:=fun _ h=>h.1
  have inside:({x}:Set X₀)⊆V:=by
    intro y hy
    have yx:y=x:=mem_singleton_iff.mp hy
    subst y
    exact ⟨inDomain,inTarget⟩
  have compSmooth:ContDiffOn ℝ ∞ (field ∘ transition) V:=
    smoothField.comp (smoothTransition.mono sub) (fun _ h=>h.2)
  have derivativeSmooth:ContDiffOn ℝ ∞ (fderiv ℝ transition) V:=
    (smoothTransition.fderiv_of_isOpen openΩ (m:=∞) (by simp)).mono sub
  have compPrice:=weighted_jet_coordinate_composition_at transition field openΩ openU
    smoothTransition smoothField x inDomain inTarget scale small J one price
    (fun k positive bounded=>transitionPrice k positive (bounded.trans (Nat.le_succ J)))
  have derivativePrice:=weighted_jet_transition_differential_at transition x scale small J one transitionPrice
  have paid:=weighted_jet_bilinear_pullback (field ∘ transition)
    (fderiv ℝ transition) (fderiv ℝ transition) openV compSmooth derivativeSmooth derivativeSmooth
    inside scale J compPrice derivativePrice derivativePrice
  have fee:2^J*(2^J*(((J.factorial:ℝ)*A^J)*S)*A^(J+1))*A^(J+1)=
      materialTensorPullbackPrice J A*S:=by
    dsimp only [materialTensorPullbackPrice]
    ring
  rwa [fee] at paid

/-- The pointwise pullback estimate on a full observation set. Source
jets are required only at its actual image in the owning chart. -/
theorem material_tensor_pullback_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    {Ω B:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (inside:B⊆Ω) (maps:MapsTo transition B U)
    (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale (transition '' B) field S)
    (transitionPrice:∀ x∈B,∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k) :
    WeightedJetBound J scale B
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))
      (materialTensorPullbackPrice J A*S) := by
  refine ⟨mul_nonneg (materialTensorPullbackPrice_pos J one).le price.1,?_⟩
  intro k hk x hx
  have atPoint:WeightedJetBound J scale {transition x} field S:=by
    refine ⟨price.1,?_⟩
    intro l hl y hy
    have yx:y=transition x:=mem_singleton_iff.mp hy
    subst y
    exact price.2 l hl (transition x) ⟨x,hx,rfl⟩
  exact (material_tensor_pullback_point_price transition field openΩ openU
    smoothTransition smoothField x (inside hx) (maps hx) scale small J one atPoint
    (transitionPrice x hx)).2 k hk x (mem_singleton _)

/-- A genuine neighborhood identity transfers every derivative price;
agreement at the observed point alone is not used for higher jets. -/
theorem weighted_jet_of_germs {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field actual:X₀→Y₀) (B:Set X₀) (scale:{s:ℝ // 0<s}) (J:ℕ) {S:ℝ}
    (price:WeightedJetBound J scale B field S)
    (same:∀ x∈B,actual=ᶠ[𝓝 x]field) :
    WeightedJetBound J scale B actual S := by
  refine ⟨price.1,?_⟩
  intro k hk x hx
  rw [((same x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact price.2 k hk x hx

/-- The actual observed tensor can be identified on its chart overlap.
Its price is obtained from that same local pullback, with no replacement
of the tensor by a second selected coefficient. -/
theorem material_tensor_pullback_germ_price {X₀ Y₀ Z₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (transition:X₀→Y₀) (field:Y₀→Y₀→L[ℝ]Y₀→L[ℝ]Z₀)
    (actual:X₀→X₀→L[ℝ]X₀→L[ℝ]Z₀)
    {Ω:Set X₀} {U:Set Y₀} (openΩ:IsOpen Ω) (openU:IsOpen U)
    (smoothTransition:ContDiffOn ℝ ∞ transition Ω) (smoothField:ContDiffOn ℝ ∞ field U)
    (x:X₀) (inDomain:x∈Ω) (inTarget:transition x∈U)
    (scale:{s:ℝ // 0<s}) (small:(scale:ℝ)≤1) (J:ℕ) {A S:ℝ} (one:1≤A)
    (price:WeightedJetBound J scale {transition x} field S)
    (transitionPrice:∀ k,1≤k→k≤J+1→‖iteratedFDeriv ℝ k transition x‖≤A^k)
    (same:actual=ᶠ[𝓝 x]
      (fun y=>(field (transition y)).bilinearComp (fderiv ℝ transition y) (fderiv ℝ transition y))) :
    WeightedJetBound J scale {x} actual (materialTensorPullbackPrice J A*S) := by
  have pulled:=material_tensor_pullback_point_price transition field openΩ openU
    smoothTransition smoothField x inDomain inTarget scale small J one price transitionPrice
  apply weighted_jet_of_germs _ actual {x} scale J pulled
  intro y hy
  have yx:y=x:=mem_singleton_iff.mp hy
  subst y
  exact same

/-- Prices only have to be proved on the actual closed support. Every
derivative vanishes elsewhere, independently of any chart extension. -/
theorem weighted_jet_from_supported_points {X₀ Y₀:Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:X₀→Y₀) (B K:Set X₀) (scale:{s:ℝ // 0<s}) (J:ℕ) {S:ℝ}
    (nonneg:0≤S) (supported:tsupport field⊆K)
    (price:∀ x∈B,x∈K→WeightedJetBound J scale {x} field S) :
    WeightedJetBound J scale B field S := by
  refine ⟨nonneg,?_⟩
  intro k hk x hx
  by_cases hit:x∈tsupport field
  · exact (price x hx (supported hit)).2 k hk x (mem_singleton _)
  · have zero:iteratedFDeriv ℝ k field x=0:=
      image_eq_zero_of_notMem_tsupport
        (fun member=>hit ((tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=field) k) member))
    simpa only [zero,norm_zero,mul_zero] using nonneg

/-- The global sum of observed material patches uses the physical
overlap count after both tangent slots have been transported. -/
theorem finite_material_fields_from_supported_prices {X₀ Y₀ κ:Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field:κ→X₀→Y₀) (support:κ→Set X₀) {Ω B:Set X₀}
    (opened:IsOpen Ω) (smooth:∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside:B⊆Ω)
    (scale:{s:ℝ // 0<s}) (J K:ℕ) {S:ℝ} (nonneg:0≤S)
    (supported:∀ i,tsupport (field i)⊆support i)
    (price:∀ i x,x∈B→x∈support i→WeightedJetBound J scale {x} (field i) S)
    (overlap:∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈support i)).card≤K) :
    WeightedJetBound J scale B (fun x=>∑ i,field i x) ((K:ℝ)*S) := by
  classical
  apply weighted_jet_sum_overlap field opened smooth inside scale J K
    (fun i=>weighted_jet_from_supported_points (field i) B (support i) scale J nonneg
      (supported i) (price i)) nonneg
  intro x hx
  apply (Finset.card_le_card (show
    Finset.univ.filter (fun i:κ=>x∈tsupport (field i))⊆
      Finset.univ.filter (fun i:κ=>x∈support i) from ?_)).trans (overlap x hx)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,supported i (Finset.mem_filter.mp hi).2⟩

end QuantitativeMaterialTensorPullback


section OriginalPhysicalLatticeMass

open MeasureTheory CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open scoped SchwartzMap

private abbrev originalIntegerLattice (n₁:ℕ) : Submodule ℤ (CriticalEmbedding.E n₁) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n₁) ℝ).toBasis)

private def originalIntegerLatticeEquiv (n₁:ℕ) :
    (Fin n₁→ℤ) ≃ originalIntegerLattice n₁ := by
  classical
  let basis₁:=(EuclideanSpace.basisFun (Fin n₁) ℝ).toBasis
  let put: (Fin n₁→ℤ)→originalIntegerLattice n₁ := fun m₁=>⟨nativeIntegerPoint m₁,by
    apply (basis₁.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨m₁ i,by simp [basis₁,nativeIntegerPoint]⟩⟩
  apply Equiv.ofBijective put
  constructor
  · intro a₁ b₁ same
    funext i
    have h:(a₁ i:ℝ)=(b₁ i:ℝ):=
      congrArg (fun v:originalIntegerLattice n₁=>(v:CriticalEmbedding.E n₁) i) same
    exact_mod_cast h
  · intro v
    have integer (i:Fin n₁):∃m₁:ℤ,(m₁:ℝ)=(v:CriticalEmbedding.E n₁) i:=by
      have value:=(basis₁.mem_span_iff_repr_mem ℤ (v:CriticalEmbedding.E n₁)).mp v.property i
      simpa [basis₁] using value
    choose m₁ hm₁ using integer
    refine ⟨m₁,Subtype.ext ?_⟩
    apply (EuclideanSpace.equiv (Fin n₁) ℝ).injective
    funext i
    exact hm₁ i

private theorem originalIntegerLatticeEquiv_coe (n₁:ℕ) (m₁:Fin n₁→ℤ) :
    ((originalIntegerLatticeEquiv n₁ m₁:originalIntegerLattice n₁):CriticalEmbedding.E n₁)=
      nativeIntegerPoint m₁ := rfl

/-- Summability is for the original integer grid after the actual dilation
and translation. No compact truncation is used to obtain convergence. -/
private theorem original_translated_grid_summable (n₁:ℕ)
    (f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ) (mesh:ℝ)
    (shift:CriticalEmbedding.E n₁) (positive:0<mesh) :
    Summable (fun m₁:Fin n₁→ℤ=>f₁ (shift+mesh • nativeIntegerPoint m₁)) := by
  classical
  let dilation:CriticalEmbedding.E n₁≃L[ℝ]CriticalEmbedding.E n₁:=
    (LinearEquiv.smulOfNeZero ℝ (CriticalEmbedding.E n₁) mesh positive.ne').toContinuousLinearEquiv
  let pulled:SchwartzMap (CriticalEmbedding.E n₁) ℝ:=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ dilation f₁
  let center:=mesh⁻¹ • shift
  letI:DiscreteTopology (originalIntegerLattice n₁):=by
    unfold originalIntegerLattice
    infer_instance
  obtain ⟨majorant,summable,dominates⟩:=schwartz_lattice_jet_majorant
    (originalIntegerLattice n₁) pulled 0 (R:=‖center‖) (norm_nonneg center)
  have lattice:Summable (fun v:originalIntegerLattice n₁=>
      ‖pulled (center+(v:CriticalEmbedding.E n₁))‖):=by
    refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ summable
    intro v
    simpa only [norm_iteratedFDeriv_zero] using dominates v center le_rfl
  have indexed:=((originalIntegerLatticeEquiv n₁).summable_iff).2 lattice
  change Summable (fun m₁:Fin n₁→ℤ=>
    ‖pulled (center+((originalIntegerLatticeEquiv n₁ m₁:
      originalIntegerLattice n₁):CriticalEmbedding.E n₁))‖) at indexed
  have values (m₁:Fin n₁→ℤ):
      pulled (center+nativeIntegerPoint m₁)=f₁ (shift+mesh • nativeIntegerPoint m₁):=by
    change f₁ (mesh • (mesh⁻¹ • shift+nativeIntegerPoint m₁))=_
    rw [smul_add,smul_smul,mul_inv_cancel₀ positive.ne',one_smul]
  have norms:Summable (fun m₁:Fin n₁→ℤ=>‖f₁ (shift+mesh • nativeIntegerPoint m₁)‖):=by
    simpa only [originalIntegerLatticeEquiv_coe,values] using indexed
  exact norms.of_norm

/-- The zeroth quadrature price gives a uniform mass bound for every
finite part of the same nonnegative Schwartz grid, independently of its
translation and of its mesh in the unit interval. -/
private theorem exists_original_translated_schwartz_mass (n₁:ℕ)
    (f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ) (nonnegative:∀x,0≤f₁ x) :
    ∃ ceiling>0,∀mesh:ℝ,0<mesh→mesh≤1→∀shift:CriticalEmbedding.E n₁,
      ∀sites:Finset (Fin n₁→ℤ),
        mesh^n₁*(∑m₁∈sites,f₁ (shift+mesh • nativeIntegerPoint m₁))≤ceiling := by
  classical
  obtain ⟨constant,pos,quadrature⟩:=exists_translated_lattice_quadrature_bound_banach n₁ 0
  let jets:ℝ:=∑j∈Finset.range (n₁+1+1),
    ∫x:CriticalEmbedding.E n₁,‖iteratedFDeriv ℝ j (f₁:CriticalEmbedding.E n₁→ℝ) x‖
  have jetsNonnegative:0≤jets:=by
    exact Finset.sum_nonneg (fun j _=>integral_nonneg (fun _=>norm_nonneg _))
  refine ⟨|∫x:CriticalEmbedding.E n₁,f₁ x| + constant*jets+1,by positivity,?_⟩
  intro mesh positive small shift sites
  have summable:=original_translated_grid_summable n₁ f₁ mesh shift positive
  have partialBound : (∑m₁∈sites,f₁ (shift+mesh • nativeIntegerPoint m₁))≤
      ∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁):=
    Summable.sum_le_tsum sites (fun _ _=>nonnegative _) summable
  have «near»:
      |mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))-
        ∫x:CriticalEmbedding.E n₁,f₁ x|≤constant*jets:=by
    simpa only [jets,nativeIntegerPoint,Real.norm_eq_abs,smul_eq_mul,pow_zero,mul_one,Nat.zero_add]
      using quadrature ℝ f₁ mesh shift positive small
  have above:mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))≤
      constant*jets+|∫x:CriticalEmbedding.E n₁,f₁ x|:=by
    have error:=(le_abs_self (mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁))-
      ∫x:CriticalEmbedding.E n₁,f₁ x)).trans «near»
    have integralBound:=le_abs_self (∫x:CriticalEmbedding.E n₁,f₁ x)
    linarith only [error,integralBound]
  calc
    _≤mesh^n₁*(∑'m₁:Fin n₁→ℤ,f₁ (shift+mesh • nativeIntegerPoint m₁)):=
      mul_le_mul_of_nonneg_left partialBound (pow_nonneg positive.le n₁)
    _≤constant*jets+|∫x:CriticalEmbedding.E n₁,f₁ x|:=above
    _≤|∫x:CriticalEmbedding.E n₁,f₁ x| + constant*jets+1:=by linarith


/-- The same early Gaussian price controls the full original lattice and
every finite subset, for every physical translation and permitted mesh. -/
theorem exists_original_gaussian_grid_mass (n₁:ℕ) (rate:ℝ) (positive:0<rate) :
    ∃ ceiling>0,∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→
      let value:=fun m₁:Fin n₁→ℤ=>
        Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)
      Summable value ∧ ((r₁:ℝ)/width)^n₁*(∑'m₁,value m₁)≤ceiling ∧
        ∀sites:Finset (Fin n₁→ℤ),((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling := by
  classical
  let f₁:SchwartzMap (CriticalEmbedding.E n₁) ℝ:=
    polynomialGaussian (fun _:CriticalEmbedding.E n₁=>(1:ℝ)) (fun y=>rate*‖y‖^2)
      (by fun_prop) (by fun_prop) positive (fun _=>le_rfl)
  have values (y:CriticalEmbedding.E n₁):f₁ y=Real.exp (-rate*‖y‖^2):=by
    change (1:ℝ)*Real.exp (-(rate*‖y‖^2))=_
    rw [one_mul,neg_mul]
  obtain ⟨ceiling,paid,mass⟩:=exists_original_translated_schwartz_mass n₁ f₁
    (fun y=>by rw [values]; exact (Real.exp_pos _).le)
  refine ⟨ceiling,paid,?_⟩
  intro r₁ width x positiveWidth small value
  have summable:Summable value:=by
    simpa only [value,values,siteOffset_grid] using
      original_translated_grid_summable n₁ f₁ ((r₁:ℝ)/width) (width⁻¹ • x)
        (div_pos r₁.property positiveWidth)
  have finite (sites:Finset (Fin n₁→ℤ)):
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling:=by
    simpa only [value,values,siteOffset_grid] using mass ((r₁:ℝ)/width)
      (div_pos r₁.property positiveWidth) ((div_le_one positiveWidth).2 small) (width⁻¹ • x) sites
  have factor:0<((r₁:ℝ)/width)^n₁:=pow_pos (div_pos r₁.property positiveWidth) n₁
  have infinite:(∑'m₁,value m₁)≤ceiling/((r₁:ℝ)/width)^n₁:=
    summable.tsum_le_of_sum_le (fun sites=>(le_div_iff₀ factor).2 (by
      simpa only [mul_comm] using finite sites))
  refine ⟨summable,?_,finite⟩
  simpa only [mul_comm] using (le_div_iff₀ factor).1 infinite

/-- One Gaussian lattice mass is bought before the physical support,
spacing, width and observation. The original sites and their exact
offsets are retained, including in dimension zero and for empty support. -/
theorem exists_original_physical_gaussian_lattice_mass (n₁:ℕ) (rate:ℝ) (positive:0<rate) :
    ∃ ceiling>0,∀(K:Set (CriticalEmbedding.E n₁)) (compact:IsCompact K)
      (r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→
      ((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤ceiling := by
  obtain ⟨ceiling,paid,mass⟩:=exists_original_gaussian_grid_mass n₁ rate positive
  refine ⟨ceiling,paid,?_⟩
  intro K compact r₁ width x positiveWidth small
  exact (mass r₁ width x positiveWidth small).2.2 (physicalLatticeSites K compact r₁)

/-- A Gaussian mass bound pays the actual finite vector sum. This form
applies directly to fixed-center multilinear jets and keeps the physical
factor (r/d)^n outside the sum. -/
theorem original_physical_lattice_gaussian_sum_price {n₁:ℕ} {Y₁:Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (rate ceiling fee:ℝ) (feeNonnegative:0≤fee)
    (K:Set (CriticalEmbedding.E n₁)) (compact:IsCompact K)
    (r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁) (positiveWidth:0<width)
    (mass:((r₁:ℝ)/width)^n₁*
      (∑m₁∈physicalLatticeSites K compact r₁,
        Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤ceiling)
    (field:(Fin n₁→ℤ)→Y₁)
    (price:∀m₁∈physicalLatticeSites K compact r₁,
      ‖field m₁‖≤fee*Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)) :
    ‖(((r₁:ℝ)/width)^n₁) • (∑m₁∈physicalLatticeSites K compact r₁,field m₁)‖≤fee*ceiling := by
  classical
  have factor:0≤((r₁:ℝ)/width)^n₁:=pow_nonneg (div_nonneg r₁.property.le positiveWidth.le) n₁
  calc
    _=((r₁:ℝ)/width)^n₁*‖∑m₁∈physicalLatticeSites K compact r₁,field m₁‖:=by
      rw [norm_smul,Real.norm_of_nonneg factor]
    _≤((r₁:ℝ)/width)^n₁*(∑m₁∈physicalLatticeSites K compact r₁,‖field m₁‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) factor
    _≤((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          fee*Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum price) factor
    _=fee*(((r₁:ℝ)/width)^n₁*
        (∑m₁∈physicalLatticeSites K compact r₁,
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))):=by
      rw [←Finset.mul_sum]
      ring
    _≤fee*ceiling:=mul_le_mul_of_nonneg_left mass feeNonnegative


/-- Outside a growing offset ball, any requested power is paid by the
same Gaussian with half its damping. Only offset decay is used. -/
theorem original_gaussian_exterior_moment {X₁:Type*} [NormedAddCommGroup X₁]
    (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) (h₁ ν:ℝ) (height:0<h₁)
    (y:X₁) (outside:1≤h₁^ν*‖y‖) :
    (1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)≤
      h₁^(ν*(N₁:ℝ))*(((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate)))*
        Real.exp (-(rate/2)*‖y‖^2) := by
  have multiplier:1≤h₁^ν*(1+‖y‖):=outside.trans
    (mul_le_mul_of_nonneg_left (by linarith:‖y‖≤1+‖y‖) (Real.rpow_nonneg height.le _))
  have raised:1≤(h₁^ν*(1+‖y‖))^N₁:=by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) multiplier N₁
  have lift:=mul_le_mul_of_nonneg_right raised
    (show 0≤(1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2) by positivity)
  calc
    _≤(h₁^ν*(1+‖y‖))^N₁*((1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)):=by
      simpa only [one_mul] using lift
    _=(h₁^ν)^N₁*((1+‖y‖)^(N₁+q₁)*Real.exp (-rate*‖y‖^2)):=by
      rw [mul_pow,pow_add]
      ring
    _≤(h₁^ν)^N₁*
        ((((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate)))*Real.exp (-(rate/2)*‖y‖^2)):=
      mul_le_mul_of_nonneg_left (absorb_gaussian_power (N₁+q₁) positive ‖y‖ (norm_nonneg _))
        (pow_nonneg (Real.rpow_nonneg height.le _) N₁)
    _=_:=by
      rw [Real.rpow_mul_natCast height.le]
      ring

/-- The discarded part of an arbitrary original finite lattice has every
fixed decay order, with a price chosen before the height, spacing, support
or observation. Polynomial frozen Taylor coefficients are included. -/
theorem exists_original_gaussian_lattice_tail_price (n₁:ℕ) (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→∀sites:Finset (Fin n₁→ℤ),
      (∀m₁∈sites,1≤h₁^ν*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)→
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,
        (1+‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)^q₁*
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))≤
        ceiling*h₁^(ν*(N₁:ℝ)) := by
  classical
  obtain ⟨mass,massPositive,grid⟩:=exists_original_gaussian_grid_mass n₁ (rate/2) (half_pos positive)
  let price:=((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate))
  have pricePositive:0<price:=by dsimp only [price]; positivity
  refine ⟨price*mass,mul_pos pricePositive massPositive,?_⟩
  intro h₁ ν height r₁ width x positiveWidth small sites outside
  have bound:=(grid r₁ width x positiveWidth small).2.2 sites
  have factor:0≤((r₁:ℝ)/width)^n₁:=pow_nonneg (div_nonneg r₁.property.le positiveWidth.le) n₁
  calc
    _≤((r₁:ℝ)/width)^n₁*(∑m₁∈sites,
        h₁^(ν*(N₁:ℝ))*price*
          Real.exp (-(rate/2)*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2)):=by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) factor
      intro m₁ hm₁
      exact original_gaussian_exterior_moment rate positive N₁ q₁ h₁ ν height _ (outside m₁ hm₁)
    _=(h₁^(ν*(N₁:ℝ))*price)*(((r₁:ℝ)/width)^n₁*
        (∑m₁∈sites,Real.exp (-(rate/2)*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))):=by
      rw [←Finset.mul_sum]
      ring
    _≤(h₁^(ν*(N₁:ℝ))*price)*mass:=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (Real.rpow_nonneg height.le _) pricePositive.le)
    _=(price*mass)*h₁^(ν*(N₁:ℝ)):=by ring


/-- The exterior estimate also holds for the entire discarded lattice,
with absolute convergence proved from its finite partial sums. -/
theorem exists_original_gaussian_lattice_tail_series_price (n₁:ℕ) (rate:ℝ)
    (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→∀(r₁:{s₁:ℝ//0<s₁}) (width:ℝ) (x:CriticalEmbedding.E n₁),
      0<width→(r₁:ℝ)≤width→∀discarded:Set (Fin n₁→ℤ),
      (∀m₁∈discarded,1≤h₁^ν*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)→
      let value:=discarded.indicator (fun m₁:Fin n₁→ℤ=>
        (1+‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖)^q₁*
          Real.exp (-rate*‖siteOffset width x (physicalLatticeSite (r₁:ℝ) m₁)‖^2))
      Summable value ∧ ((r₁:ℝ)/width)^n₁*(∑'m₁,value m₁)≤ceiling*h₁^(ν*(N₁:ℝ)) := by
  classical
  obtain ⟨ceiling,paid,finite⟩:=exists_original_gaussian_lattice_tail_price n₁ rate positive N₁ q₁
  refine ⟨ceiling,paid,?_⟩
  intro h₁ ν height r₁ width x positiveWidth small discarded outside value
  have nonnegative (m₁:Fin n₁→ℤ):0≤value m₁:=by
    by_cases hit:m₁∈discarded
    · simp only [value,Set.indicator_of_mem hit]
      positivity
    · simp only [value,Set.indicator_of_notMem hit,le_refl]
  have partialBound (sites:Finset (Fin n₁→ℤ)):
      ((r₁:ℝ)/width)^n₁*(∑m₁∈sites,value m₁)≤ceiling*h₁^(ν*(N₁:ℝ)):=by
    have bound:=finite h₁ ν height r₁ width x positiveWidth small
      (sites.filter (fun m₁=>m₁∈discarded))
      (fun m₁ hm₁=>outside m₁ (Finset.mem_filter.mp hm₁).2)
    simpa only [Finset.sum_filter,value,Set.indicator] using bound
  have factor:0<((r₁:ℝ)/width)^n₁:=pow_pos (div_pos r₁.property positiveWidth) n₁
  have bounded (sites:Finset (Fin n₁→ℤ)):
      (∑m₁∈sites,value m₁)≤(ceiling*h₁^(ν*(N₁:ℝ)))/((r₁:ℝ)/width)^n₁:=
    (le_div_iff₀ factor).2 (by simpa only [mul_comm] using partialBound sites)
  have summable:Summable value:=summable_of_sum_le nonnegative bounded
  refine ⟨summable,?_⟩
  simpa only [mul_comm] using (le_div_iff₀ factor).1 (summable.tsum_le_of_sum_le bounded)

/-- The continuum has the identical exterior decay order. No derivative
of the material coefficients is required for this Gaussian tail. -/
theorem exists_original_gaussian_integral_tail_price (n₁:ℕ) (rate:ℝ) (positive:0<rate) (N₁ q₁:ℕ) :
    ∃ ceiling>0,∀(h₁ ν:ℝ),0<h₁→
      (∫y:CriticalEmbedding.E n₁ in {y|1≤h₁^ν*‖y‖},
        (1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2))≤ceiling*h₁^(ν*(N₁:ℝ)) := by
  let gauss:=fun y:CriticalEmbedding.E n₁=>Real.exp (-(rate/2)*‖y‖^2)
  let moment:=fun y:CriticalEmbedding.E n₁=>(1+‖y‖)^q₁*Real.exp (-rate*‖y‖^2)
  let price:=((N₁+q₁).factorial:ℝ)*Real.exp (1+1/(2*rate))
  have pricePositive:0<price:=by dsimp only [price]; positivity
  have integrableGauss:Integrable gauss:=integrable_floor_gaussian n₁ (half_pos positive)
  have massPositive:0<(∫y:CriticalEmbedding.E n₁,gauss y):=by
    dsimp only [gauss]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos positive)]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (half_pos positive)) _
  have integrableMoment:Integrable moment:=by
    apply (integrableGauss.const_mul
      ((q₁.factorial:ℝ)*Real.exp (1+1/(2*rate)))).mono'
    · exact (show Continuous moment by dsimp only [moment]; fun_prop).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (show 0≤moment y by dsimp only [moment]; positivity)]
      exact absorb_gaussian_power q₁ positive ‖y‖ (norm_nonneg y)
  refine ⟨price*(∫y:CriticalEmbedding.E n₁,gauss y),mul_pos pricePositive massPositive,?_⟩
  intro h₁ ν height
  let body:Set (CriticalEmbedding.E n₁):={y|1≤h₁^ν*‖y‖}
  let scale:=h₁^(ν*(N₁:ℝ))*price
  have scaleNonnegative:0≤scale:=mul_nonneg (Real.rpow_nonneg height.le _) pricePositive.le
  have measurable:MeasurableSet body:=
    (isClosed_le continuous_const (continuous_const.mul continuous_norm)).measurableSet
  have onBody:(∫y in body,moment y)≤∫y in body,scale*gauss y:=by
    apply setIntegral_mono_on integrableMoment.restrict (integrableGauss.const_mul scale).restrict measurable
    intro y hy
    exact original_gaussian_exterior_moment rate positive N₁ q₁ h₁ ν height y hy
  calc
    _≤∫y in body,scale*gauss y:=onBody
    _≤∫y:CriticalEmbedding.E n₁,scale*gauss y:=
      setIntegral_le_integral (integrableGauss.const_mul scale)
        (ae_of_all _ fun y=>mul_nonneg scaleNonnegative (Real.exp_pos _).le)
    _=scale*(∫y:CriticalEmbedding.E n₁,gauss y):=integral_const_mul scale gauss
    _=(price*(∫y:CriticalEmbedding.E n₁,gauss y))*h₁^(ν*(N₁:ℝ)):=by
      dsimp only [scale]
      ring

/-- A center outside the original closed ball is separated from every
observation in its half ball by at least half the original radius. -/
theorem original_half_ball_offset_escape {n₁:ℕ} (center x site:CriticalEmbedding.E n₁)
    (radius width:ℝ) (positiveWidth:0<width)
    (inside:x∈Metric.closedBall center (radius/2)) (outside:site∉Metric.closedBall center radius) :
    radius/2<width*‖siteOffset width x site‖ := by
  have «near»:_root_.Dist.dist x center≤radius/2:=Metric.mem_closedBall.mp inside
  have far:radius<_root_.Dist.dist site center:=lt_of_not_ge (fun h=>outside (Metric.mem_closedBall.mpr h))
  have triangle:=_root_.dist_triangle site x center
  have offset:width*‖siteOffset width x site‖=_root_.Dist.dist site x:=by
    rw [siteOffset,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr positiveWidth.le)]
    rw [←mul_assoc,mul_inv_cancel₀ positiveWidth.ne',one_mul]
    rw [dist_eq_norm,norm_sub_rev]
  rw [offset]
  linarith only [«near»,far,triangle]

/-- The true half-ball geometry gives the growing-offset condition for
the same excluded physical centers, with their original width. -/
theorem original_half_ball_offset_tail_gate {n₁:ℕ} (center x site:CriticalEmbedding.E n₁)
    (radius width h₁ ν:ℝ) (positiveWidth:0<width) (height:0<h₁)
    (inside:x∈Metric.closedBall center (radius/2)) (outside:site∉Metric.closedBall center radius)
    (buffer:width*h₁^(-ν)≤radius/2) :
    1<h₁^ν*‖siteOffset width x site‖ := by
  have escape:=original_half_ball_offset_escape center x site radius width positiveWidth inside outside
  have inverse:h₁^ν*h₁^(-ν)=1:=by
    rw [←Real.rpow_add height]
    simp
  have buffer':width≤h₁^ν*(radius/2):=by
    calc
      width=width*(h₁^ν*h₁^(-ν)):=by rw [inverse,mul_one]
      _=h₁^ν*(width*h₁^(-ν)):=by ring
      _≤h₁^ν*(radius/2):=mul_le_mul_of_nonneg_left buffer (Real.rpow_nonneg height.le _)
  have large:width<width*(h₁^ν*‖siteOffset width x site‖):=by
    calc
      width≤h₁^ν*(radius/2):=buffer'
      _<h₁^ν*(width*‖siteOffset width x site‖):=
        mul_lt_mul_of_pos_left escape (Real.rpow_pos_of_pos height _)
      _=width*(h₁^ν*‖siteOffset width x site‖):=by ring
  exact (mul_lt_mul_left positiveWidth).mp (by simpa only [mul_one] using large)


end OriginalPhysicalLatticeMass


section OriginalFixedMomentParameterOrder

open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1
open scoped NNReal

variable {Key₁ Atlas₁ Index₁ Stress₁ Normal₁ Manifold₁ : Type*} {dim₁ codim₁ : ℕ}
  [DecidableEq Key₁] [Fintype Atlas₁] [Fintype Index₁] [DecidableEq Index₁]
  [NormedAddCommGroup Stress₁] [InnerProductSpace ℝ Stress₁] [FiniteDimensional ℝ Stress₁]
  [NormedAddCommGroup Normal₁] [NormedSpace ℝ Normal₁]
  [TopologicalSpace Manifold₁] [ChartedSpace (E dim₁) Manifold₁]
  [IsManifold 𝓘(ℝ,E dim₁) ∞ Manifold₁] [T2Space Manifold₁]

variable (stress₁ : Stress₁ ≃ₗ[ℝ] SymmetricSquare (E dim₁))
  (dual₁ : Module.Basis Index₁ ℝ (StrongDual ℝ (E dim₁)))
  (normal₁ : Module.Basis Index₁ ℝ Normal₁)

/-- The actual three-stage source and velocity books read only the
losses of their four primitive rate fields. The returned word has the
same proved loss at each fixed grade, even when its determinant price,
unit inverse, chart tariff and all finite coefficients change. -/
theorem original_prepaid_grid_book_losses
    (m depth : ℕ) (rates rates' : Fin 3 → MixedInverseRates)
    (costs costs' : NativeGridSeedCosts) (count count' : ℝ≥0)
    (masks : ∀ i, (costs.mask i).loss = (costs'.mask i).loss)
    (primary : costs.primary.loss = costs'.primary.loss)
    (letters : costs.primaryCount.loss = costs'.primaryCount.loss)
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss) :
    let left := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ m depth rates costs count
    let right := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ m depth rates' costs' count'
    ∀ i : Fin 3, (left.1 i).loss = (right.1 i).loss ∧
      (left.2 i).loss = (right.2 i).loss := by
  classical
  have word (i : Fin 3) :
      (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates i) (quarticFeedbackBase m depth i)
          depth (costs.det i)).2.loss =
      (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates' i) (quarticFeedbackBase m depth i)
          depth (costs'.det i)).2.loss := by
    exact (prepaidGridReturn_spec (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ (rates i) (quarticFeedbackBase m depth i)
        depth (costs.det i)).2.trans
      (prepaidGridReturn_spec (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ (rates' i) (quarticFeedbackBase m depth i)
          depth (costs'.det i)).2.symm
  intro left right i
  fin_cases i <;> constructor <;>
    simp [left,right,prepaidGridBook,quarticSuccessiveSeedRates,
      foldedPhysicalSeedRate,quarticGramSeedRate,seedGramRate,mixedActiveSeedRate,
      ForcingSeedRate.fixed,ForcingSeedRate.times,ForcingSeedRate.plus,
      ForcingSeedRate.positiveRate,masks,primary,letters,means,word]

/-- Equality of the primitive loss inventory gives equality of the
actual selected beta and eta, not merely the same inequalities.
All numerical coefficients are allowed to differ. -/
theorem original_native_grid_parameters_of_losses
    (r m : ℕ) (rates rates' : Fin 3 → MixedInverseRates)
    (costs costs' : NativeGridSeedCosts) (count count' : ℝ≥0)
    (masks : ∀ i, (costs.mask i).loss = (costs'.mask i).loss)
    (primary : costs.primary.loss = costs'.primary.loss)
    (letters : costs.primaryCount.loss = costs'.primaryCount.loss)
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss) :
    nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates costs count =
    nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates' costs' count' := by
  have book := original_prepaid_grid_book_losses (Key₁:=Key₁) (Atlas₁:=Atlas₁)
    (codim₁:=codim₁) (Manifold₁:=Manifold₁) stress₁ dual₁ normal₁ m
      (nativeGridFeedbackDepth dim₁ r) rates rates' costs costs' count count'
      masks primary letters means
  have same :
      nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ r m rates costs count =
      nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ r m rates' costs' count' := by
    funext i
    simp only [nativeGridParameterLoss,letters,(book i).1]
  simp only [nativeGridFeedbackParameters,same]

/-- A fixed positive moment rule changes the original finite
coefficients, but its cardinality, cutoff price, shape price and
frequency do not change the original grid feedback parameters.
Both sides include the actual determinant buffer, observation masks
and returned-chart purchase. -/
theorem original_fixed_moment_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (nodes nodes' : ℕ) (cut shape frequency cut' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m nodes cut shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m nodes' cut' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- Select the angular polynomial degree from the actual feedback
parameters before buying its fixed positive number of nodes and
finite Gaussian prices. The same parameters are retained by every
later fixed moment purchase, so no reciprocal-exponent/count cycle
enters the first amplitude choice. -/
theorem original_fixed_moment_degree_before_count
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (costs.withFixedMomentGaussian atlas windows r m 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (nodes : ℕ) (cut shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (costs.withFixedMomentGaussian atlas windows r m nodes cut shape frequency) = early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro nodes cut shape frequency
    exact original_fixed_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates costs nodes 1 cut shape frequency 1 1 1


/-- The full spatial primary inventory includes the real lattice loss.
Only its finite coefficient depends on the number of angular nodes. -/
def spatialMomentGaussianSeedCosts
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let actual := {costs with
    primaryCount := primaryGridCountRate dim₁ (multiplicity*nodes) 2 2}
  actual.withSampledPrimary atlas windows.window windows.closed windows.inside
    r m mass intensity shape frequency

theorem spatialMomentGaussianSeedCosts_losses
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (mass intensity shape frequency : ℝ≥0) :
    let actual := spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      mass intensity shape frequency
    actual.primaryCount.loss = (dim₁:ℝ≥0)*2 ∧
      actual.primary.loss = (dim₁:ℝ≥0)*2+
        quarticFeedbackOrder m (nativeGridFeedbackDepth dim₁ r) := by
  constructor <;> rfl

/-- The real spatial count and primary velocity losses are fixed before
the angular cardinality or any numerical profile price is chosen.
The equality includes the original atlas and all returned word prices. -/
theorem original_spatial_moment_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes multiplicity' nodes' : ℕ)
    (mass intensity shape frequency mass' intensity' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes mass intensity shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity' nodes' mass' intensity' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- Buy the angular degree from the parameters containing the true
spatial count loss. All later finite moment layouts and profile prices
retain these exact parameters, before the first amplitude is chosen. -/
theorem original_spatial_moment_degree_before_count
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (spatialMomentGaussianSeedCosts costs atlas windows r m 1 1 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (multiplicity nodes : ℕ) (mass intensity shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (spatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes mass intensity shape frequency) =
            early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro multiplicity nodes mass intensity shape frequency
    exact original_spatial_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates costs multiplicity nodes 1 1
        mass intensity shape frequency 1 1 1 1

/-- Buy the three finite prices of the original first mean before its
amplitude is selected. The exponent of every primitive rate is retained.
In particular this purchase cannot silently replace a nonzero mean loss
by the fixed-price exponent. -/
def originalFirstMeanSeedCosts (costs : NativeGridSeedCosts) (grade : ℕ)
    (source position velocity : ℝ≥0) : NativeGridSeedCosts :=
  let amount := max (costs.mean 0).coefficient (max source (max position velocity))
  {costs with
    mean := fun i => {costs.mean i with
      coefficient := if i = 0 then amount else (costs.mean i).coefficient}
    meanMovement := fun i => if i = 0 then
      max (costs.meanMovement i) (((grade+3:ℕ):ℝ≥0)*amount) else costs.meanMovement i}

theorem originalFirstMeanSeedCosts_paid (costs : NativeGridSeedCosts) (grade : ℕ)
    (source position velocity : ℝ≥0) :
    let paid := originalFirstMeanSeedCosts costs grade source position velocity
    source ≤ (paid.mean 0).coefficient ∧ position ≤ (paid.mean 0).coefficient ∧
      velocity ≤ (paid.mean 0).coefficient ∧
      (((grade+3:ℕ):ℝ≥0)*(paid.mean 0).coefficient ≤ paid.meanMovement 0) ∧
      (∀ i, (costs.mean i).coefficient ≤ (paid.mean i).coefficient) ∧
      (∀ i, costs.meanMovement i ≤ paid.meanMovement i) ∧
      (∀ i, (paid.mean i).loss = (costs.mean i).loss) ∧ paid.meanError = costs.meanError := by
  classical
  intro paid
  have s : source ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have p : position ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have v : velocity ≤ max (costs.mean 0).coefficient (max source (max position velocity)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ => rfl,rfl⟩
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using s
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using p
  · simpa only [paid,originalFirstMeanSeedCosts,ite_true] using v
  · simp only [paid,originalFirstMeanSeedCosts,ite_true]
    exact le_max_right _ _
  · intro i
    by_cases zero : i = 0
    · subst i
      simp only [paid,originalFirstMeanSeedCosts,ite_true]
      exact le_max_left _ _
    · simp only [paid,originalFirstMeanSeedCosts,zero,ite_false,le_refl]
  · intro i
    by_cases zero : i = 0
    · subst i
      simp only [paid,originalFirstMeanSeedCosts,ite_true]
      exact le_max_left _ _
    · simp only [paid,originalFirstMeanSeedCosts,zero,ite_false,le_refl]

/-- Paying the actual first mean does not move either selected exponent.
The changed movement coefficient is read later by the same amplitude cap. -/
theorem original_first_mean_grid_parameters
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (grade : ℕ) (source position velocity : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (originalFirstMeanSeedCosts costs grade source position velocity) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates costs := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- The original sampled-primary constructor, with both the physical
lattice loss and the finite spectral calibration bought before beta
and eta. The mass roots, actual profile, and material frequency are
still those used by `withSampledPrimary`. -/
def calibratedSpatialMomentGaussianSeedCosts {Test : Type*} [Fintype Test]
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let actual := {costs with
    primaryCount := samplingGridCountRate dim₁ (multiplicity*nodes) 2 dimension exponent}
  actual.withSampledPrimary atlas windows.window windows.closed windows.inside
    r m mass intensity shape frequency

theorem calibratedSpatialMomentGaussianSeedCosts_losses {Test : Type*} [Fintype Test]
    (costs : NativeGridSeedCosts) (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m multiplicity nodes : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    actual.primaryCount.loss = (dim₁:ℝ≥0)*2 + finiteSpectralCalibration dim₁ dimension exponent ∧
      actual.primary.loss = ((dim₁:ℝ≥0)*2 + finiteSpectralCalibration dim₁ dimension exponent) +
        quarticFeedbackOrder m (nativeGridFeedbackDepth dim₁ r) ∧
      (∀ i, (actual.mean i).loss = (costs.mean i).loss) := by
  exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Once the genuine sublevel dimensions and exponents have been fixed,
the actual parameter selector is independent of all finite node counts,
Gaussian prices and first-mean coefficients. Only the preselected mean
losses are required to agree. -/
theorem original_calibrated_spatial_moment_grid_parameters {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs costs' : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (means : ∀ i, (costs.mean i).loss = (costs'.mean i).loss)
    (multiplicity nodes multiplicity' nodes' : ℕ)
    (mass intensity shape frequency mass' intensity' shape' frequency' : ℝ≥0) :
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
        dimension exponent mass intensity shape frequency) =
    pricedGridParameters (κ:=Key₁) (q:=codim₁) stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs' atlas windows r m multiplicity' nodes'
        dimension exponent mass' intensity' shape' frequency') := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key₁) (Atlas₁:=Atlas₁) (codim₁:=codim₁) (Manifold₁:=Manifold₁)
      stress₁ dual₁ normal₁ r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    exact means i

/-- The same P pays the spatial count, both Gaussian radii, and the
strict spectral gap needed by the actual joint dependency graph. -/
theorem original_calibrated_spatial_moment_window {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    P.β < P.η ∧ spatialPrimaryLoss dim₁ P.β P.β ≤ 1/40 ∧
      P.β+P.β ≤ 2*(P.β+P.η) ∧
      P.detLoss < physicalFeedbackMargin r-P.β-P.β ∧
      ∀ i, 12*(dim₁:ℝ)*(P.β+P.β+P.β) <
        min (P.η-P.β) ((exponent i:ℝ)*P.η-2*(dimension i:ℝ)*P.β) := by
  intro actual P
  apply nativeGridFeedbackParameters_sampling_window
    (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ r m (fun i => (rates i).buffered)
    (actual.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m)
    (nativeGridCountRate Atlas₁ dim₁) dimension exponent
  · exact samplingGridCountRate_spatial dim₁ (multiplicity*nodes) 2 dimension exponent
  · exact samplingGridCountRate_spectral dim₁ (multiplicity*nodes) 2 dimension exponent

/-- Reserve a prescribed loss before choosing the feedback exponents.
The spectral test keeps its true dimension d. Only the count used for
pricing is enlarged. Each of the two Gaussian returns can spend its
full count allowance on the moment and spectral factors simultaneously. -/
theorem original_calibrated_gaussian_moment_reserve
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ) (costs : NativeGridSeedCosts)
    (multiplicity nodes d : ℕ) (power : {s : ℝ // 0 < s}) (budget : ℝ≥0)
    (mass intensity shape frequency : ℝ≥0) :
    let paid := d + ⌈(budget:ℝ)*(power:ℝ)/2⌉₊
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      (fun _ : Unit => paid) (fun _ : Unit => power) mass intensity shape frequency
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*actual.primaryCount.loss
    (∀ i, budget ≤ growth i) ∧
    ∀ h β η : ℝ, 0 < h → h ≤ 1 → 0 ≤ β → 0 ≤ η →
      h^((power:ℝ)*η-2*(d:ℝ)*β) ≤ h^((power:ℝ)*η-2*(paid:ℝ)*β) ∧
      ∀ i, ∀ a b : ℝ, a ≤ (budget:ℝ) → b ≤ (budget:ℝ) →
        h^(-a*β)*h^(-b*η) ≤ h^(-(growth i:ℝ)*(β+η)) := by
  intro paid actual growth
  have raised : (d:ℝ) ≤ (paid:ℝ) := by
    exact_mod_cast (show d ≤ paid from Nat.le_add_right _ _)
  have spectral : spectralCalibration dim₁ paid power ≤ actual.primaryCount.loss :=
    samplingGridCountRate_spectral dim₁ (multiplicity*nodes) 2
      (fun _ : Unit => paid) (fun _ : Unit => power) ()
  have funds : budget ≤ actual.primaryCount.loss := by
    refine le_trans ?_ spectral
    change (budget:ℝ) ≤ (spectralCalibration dim₁ paid power:ℝ)
    rw [spectralCalibration_spec]
    apply (le_div_iff₀ power.property).2
    have rounded : (budget:ℝ)*(power:ℝ)/2 ≤
        (⌈(budget:ℝ)*(power:ℝ)/2⌉₊:ℝ) := Nat.le_ceil _
    dsimp only [paid]
    rw [Nat.cast_add]
    linarith only [rounded,show (0:ℝ) ≤ (dim₁:ℝ) from Nat.cast_nonneg _,
      show (0:ℝ) ≤ (d:ℝ) from Nat.cast_nonneg _]
  have cover (i : Fin 2) : budget ≤ growth i := by
    have one : (1:ℝ≥0) ≤ ((i.val+1:ℕ):ℝ≥0) := by
      exact_mod_cast (show 1 ≤ i.val+1 from Nat.succ_pos _)
    exact funds.trans (le_mul_of_one_le_left (by positivity) one)
  refine ⟨cover,?_⟩
  intro h β η hp small bp ep
  constructor
  · apply Real.rpow_le_rpow_of_exponent_ge hp small
    linarith only [mul_le_mul_of_nonneg_right raised bp]
  · intro i a b ha hb
    have room : (budget:ℝ) ≤ (growth i:ℝ) := cover i
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    linarith only [mul_le_mul_of_nonneg_right (ha.trans room) bp,
      mul_le_mul_of_nonneg_right (hb.trans room) ep]

#print axioms original_calibrated_gaussian_moment_reserve

/-- The second mean is a summand of the third velocity. Its entire
loss reaches the third folded source through the ordered primary/third
Gram term. This uses the selector of the actual book, including when
the numerical coefficient of that mean vanishes. -/
theorem original_prepaid_second_mean_loss
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
      stress₁ dual₁ normal₁ r m rates costs count
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss
    ((costs.mean 1).loss:ℝ)*P.β < P.η ∧
    ∀ (L : ℕ) (rect : Fin (L+1) → Finset (ℕ × ℕ)),
      let degree := fun j => (rect j).sup Prod.fst
      let K := ∑ j, degree j
      (K:ℝ) ≤ ((costs.mean 1).loss:ℝ) →
      ∀ h R H : ℝ, 0 < h → h ≤ 1 → 0 ≤ H →
        (∀ k : ℕ, R^k ≤ H^k*h^(-((k:ℝ)*P.β))) →
        ∀ s : ℕ, (∏ j, R^(degree j))*(h^(-P.η))^s ≤
          H^K*h^(-(((s+1:ℕ):ℝ)*P.η)) ∧
        ∀ i, ((s+1:ℕ):ℝ) ≤ (growth i:ℝ) →
          (∏ j, R^(degree j))*(h^(-P.η))^s ≤ H^K*h^(-(growth i:ℝ)*(P.β+P.η)) := by
  intro P growth
  let depth := nativeGridFeedbackDepth dim₁ r
  let book := prepaidGridBook (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ m depth rates costs count
  let fees := nativeGridParameterLoss (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ r m rates costs count
  have folded (N : ℕ) (mask U V W : ForcingSeedRate) :
      W.loss ≤ (foldedPhysicalSeedRate stress₁ N 1 mask U V W 2).loss := by
    let Q := quarticGramSeedRate N U V W 2
    have gram : W.loss ≤ (seedGramRate N U W).loss :=
      le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0)+U.loss from bot_le)
    have inGram : W.loss ≤ Q.loss := by
      change W.loss ≤ max (max (seedGramRate N U W).loss (seedGramRate N W U).loss)
        (seedGramRate N V V).loss
      exact gram.trans ((le_max_left _ _).trans (le_max_left _ _))
    change W.loss ≤ (0 + mask.loss) + max Q.loss Q.loss
    rw [zero_add,max_self]
    exact inGram.trans (le_add_of_nonneg_left bot_le)
  let word₁ := (prepaidGridReturn (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
    stress₁ dual₁ normal₁ (rates 1) (quarticFeedbackBase m depth 1) depth (costs.det 1)).2
  let rest₁ := mixedActiveSeedRate 3 costs.primaryCount (ForcingSeedRate.fixed count)
    ((ForcingSeedRate.fixed (costs.chart 1)).times ((book.1 1).positiveRate.times word₁))
  have third : book.2 2 = (costs.mean 1).plus rest₁ := rfl
  have carried : (costs.mean 1).loss ≤ (book.2 2).loss := by
    rw [third]
    change (costs.mean 1).loss ≤ max (costs.mean 1).loss rest₁.loss
    exact le_max_left _ _
  have source : (costs.mean 1).loss ≤ (book.1 2).loss := by
    have stage : book.1 2 = foldedPhysicalSeedRate stress₁
        (quarticFeedbackSourceOrder m depth 2) 1 (costs.mask 2)
        (book.2 0) (book.2 1) (book.2 2) 2 :=
      prepaidGridBook_stage (κ:=Key₁) («ι»:=Atlas₁) (q:=codim₁) (M:=Manifold₁)
        stress₁ dual₁ normal₁ m depth rates costs count 2
    rw [stage]
    exact carried.trans (folded (quarticFeedbackSourceOrder m depth 2) (costs.mask 2)
      (book.2 0) (book.2 1) (book.2 2))
  have priced : ((costs.mean 1).loss:ℝ) ≤ fees 2 := by
    change ((costs.mean 1).loss:ℝ) ≤ (((2:Fin 3).val+2:ℕ):ℝ)*(costs.primaryCount.loss:ℝ) +
      ((book.1 2).loss:ℝ)
    exact (NNReal.coe_le_coe.mpr source).trans (le_add_of_nonneg_left (by positivity))
  have budget := priced.trans (feedbackLossTotal_term Finset.univ fees (Finset.mem_univ 2))
  have pos := feedbackLossTotal_nonneg Finset.univ fees
  have balance : P.η = feedbackSamplingDenominator dim₁ (feedbackLossTotal Finset.univ fees)*P.β :=
    physicalSamplingParameters_balance dim₁ r _ pos
  have strict : ((costs.mean 1).loss:ℝ)*P.β < P.η := by
    rw [balance]
    exact mul_lt_mul_of_pos_right (budget.trans_lt
      (feedbackSamplingDenominator_bounds dim₁ pos).2.2) P.beta_pos
  refine ⟨strict,?_⟩
  intro L rect degree K covered h R H hp small posH moments s
  have pre : (K:ℝ)*P.β < P.η :=
    (mul_le_mul_of_nonneg_right covered P.beta_pos.le).trans_lt strict
  have chain (t : Finset (Fin (L+1))) :
      (∏ j ∈ t, R^(degree j)) = R^(∑ j ∈ t, degree j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add,ih]
  have combined : (∏ j, R^(degree j))*(h^(-P.η))^s ≤
      H^K*h^(-(((s+1:ℕ):ℝ)*P.η)) := by
    rw [chain]
    refine (mul_le_mul_of_nonneg_right (moments K)
      (pow_nonneg (Real.rpow_nonneg hp.le _) _)).trans ?_
    rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg posH _)
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [pre]
  refine ⟨combined,?_⟩
  intro i room
  apply combined.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg posH _)
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  have avail : 0 ≤ (growth i:ℝ) := (growth i).property
  linarith only [mul_le_mul_of_nonneg_right room P.eta_pos.le,
    mul_nonneg avail P.beta_pos.le]

#print axioms original_prepaid_second_mean_loss

/-- Each active partition function lies on the plateau of a compactly
supported chart cutoff. The finitely many inverse images cover the source. -/
private theorem calibratedAtlasCompact
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁) : CompactSpace Manifold₁ := by
  let K := fun i => (atlas.chart i).symm '' tsupport (atlas.cutoff i)
  have compact (i : Atlas₁) : IsCompact (K i) :=
    (atlas.compactCutoff i).isCompact.image_of_continuousOn
      ((atlas.chart i).continuousOn_symm.mono (atlas.supportCutoff i))
  have cover : (⋃ i, K i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := atlas.part.exists_pos_of_mem (Set.mem_univ x)
    have active : x ∈ tsupport (atlas.part i) := subset_tsupport _ hi.ne'
    have one : atlas.cutoff i (atlas.chart i x) = 1 :=
      atlas.plateau i x active (Metric.mem_ball_self atlas.radius_pos)
    exact Set.mem_iUnion.mpr ⟨i,atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),
      (atlas.chart i).left_inv (atlas.subordinate i active)⟩
  exact ⟨cover ▸ isCompact_iUnion compact⟩

/-- The first amplitude cap includes the actual enlarged source book,
all returned unit inverses, and the simultaneous original bad-event
prices. It is chosen before the physical grid and its random labels. -/
theorem original_calibrated_spatial_moment_cap {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0)
    (fraction : {s : ℝ // 0 < s}) (ordinary angular dependence : Test → ℝ≥0) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      cap ≤ pricedGridAmplitudeCap (κ:=Key₁) (q:=codim₁)
        stress₁ dual₁ normal₁ atlas windows r m rates actual fraction ∧
      ∀ h : ℝ, 0 < h → h ≤ cap → ∀ i,
        ((ordinary i:ℝ)*h^(P.η-P.β) +
          (angular i:ℝ)*h^((exponent i:ℝ)*P.η-2*(dimension i:ℝ)*P.β)) *
            (1+(dependence i:ℝ)*h^(-(12*(dim₁:ℝ)*(P.β+P.β+P.β)))) ≤ 1/4 := by
  intro actual P
  have elected := original_calibrated_spatial_moment_window (Key₁:=Key₁) (codim₁:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates costs multiplicity nodes
      dimension exponent mass intensity shape frequency
  obtain ⟨cap,positive,small,paid⟩ := exists_finite_sampling_power_cap P
    (fun i => (exponent i:ℝ)) dimension elected.2.2.2.2 ordinary angular dependence
  let entry := pricedGridAmplitudeCap (κ:=Key₁) (q:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates actual fraction
  letI : CompactSpace Manifold₁ := calibratedAtlasCompact atlas
  have early := pricedGridAmplitudeCap_spec (κ:=Key₁) (q:=codim₁)
    stress₁ dual₁ normal₁ atlas windows r m rates actual fraction
  refine ⟨min entry cap,lt_min early.1 positive,
    (min_le_right _ _).trans_lt small,min_le_left _ _,?_⟩
  intro h hh hc i
  exact paid h hh (hc.trans (min_le_right _ _)) i

/-- Choose the moment degree from the truly calibrated P, then buy the
finite rule, profiles and first mean without changing that P. This is
the order required before the first physical amplitude can be chosen. -/
theorem original_calibrated_moment_degree_before_count {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s}) (required : ℝ) :
    let early := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m 1 1
        dimension exponent 1 1 1 1)
    ∃ degree : ℕ, 0 < degree ∧ required < ((degree+1:ℕ):ℝ)*early.β ∧
      ∀ (grade multiplicity nodes : ℕ) (source position velocity mass intensity shape frequency : ℝ≥0),
        pricedGridParameters (κ:=Key₁) (q:=codim₁)
          stress₁ dual₁ normal₁ atlas windows r m rates
          (calibratedSpatialMomentGaussianSeedCosts
            (originalFirstMeanSeedCosts costs grade source position velocity)
            atlas windows r m multiplicity nodes dimension exponent mass intensity shape frequency) = early := by
  intro early
  obtain ⟨degree,large⟩ := exists_nat_gt (max 0 (required/early.β))
  have positive : (0:ℝ) < degree := (le_max_left _ _).trans_lt large
  have divided : required/early.β < degree := (le_max_right _ _).trans_lt large
  have paid : required < (degree:ℝ)*early.β := (div_lt_iff₀ early.beta_pos).mp divided
  refine ⟨degree,by exact_mod_cast positive,?_,?_⟩
  · push_cast
    nlinarith only [paid,early.beta_pos]
  · intro grade multiplicity nodes source position velocity mass intensity shape frequency
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=Key₁) (codim₁:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates
      (originalFirstMeanSeedCosts costs grade source position velocity) costs dimension exponent
      (fun _ => rfl) multiplicity nodes 1 1 mass intensity shape frequency 1 1 1 1

/-- The calibrated count pays the original finite physical cells. Its
spectral reserve is an early enlargement of the same valid count bound. -/
theorem original_calibrated_spatial_count {Test Cell : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas Atlas₁ dim₁ Manifold₁)
    (windows : MixedPriceGeometry atlas) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (multiplicity nodes : ℕ) (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (mass intensity shape frequency : ℝ≥0) (cells : Finset Cell) :
    let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas windows r m multiplicity nodes
      dimension exponent mass intensity shape frequency
    let P := pricedGridParameters (κ:=Key₁) (q:=codim₁)
      stress₁ dual₁ normal₁ atlas windows r m rates actual
    ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 ≤ δ →
      (cells.card:ℝ) ≤ (multiplicity*nodes:ℕ)*(2*(2*h^(-(P.β+P.β)))+5)^dim₁ →
      actual.primaryCount.Pays h δ (P.β+P.η) 0 (cells.card:ℝ) := by
  intro actual P h δ hh small hδ count
  exact samplingGridCountRate_original_count P (multiplicity*nodes) 2 dimension exponent cells
    hh small hδ count

end OriginalFixedMomentParameterOrder


section OriginalMixedDerivativeToolbox

open Endpoint MeasureTheory Metric

theorem ground_composite_jet_on {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    {O:Set Y} {U:Set X} (openO:IsOpen O) (openU:IsOpen U) (hx:x∈U)
    (maps:MapsTo g U O) (sf:ContDiffOn ℝ ∞ f O) (sg:ContDiffOn ℝ ∞ g U) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N := by
  have hA:0≤A:=(norm_nonneg _).trans (outer 0 (Nat.zero_le _))
  have o (j:ℕ) (hj:j≤k):‖iteratedFDerivWithin ℝ j f O (g x)‖≤A:=by
    simpa only [iteratedFDerivWithin_of_isOpen j openO (maps hx)] using outer j hj
  have innerCost (j:ℕ) (first:1≤j) (hj:j≤k):
      ‖iteratedFDerivWithin ℝ j g U x‖≤(L/v)^j:=by
    rw [iteratedFDerivWithin_of_isOpen j openU hx,div_pow]
    apply (le_div_iff₀ (pow_pos hv _)).mpr
    rw [mul_comm]
    exact (innerB j first hj).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL first)
  have chain:=norm_iteratedFDerivWithin_comp_le sf sg (n:=k) (by simp)
    openO.uniqueDiffOn openU.uniqueDiffOn maps hx o innerCost
  rw [iteratedFDerivWithin_of_isOpen k openU hx] at chain
  calc
    _ ≤ v^k*((k.factorial:ℝ)*A*(L/v)^k):=
      mul_le_mul_of_nonneg_left chain (pow_nonneg hv.le _)
    _ = (k.factorial:ℝ)*A*L^k:=by rw [div_pow]; field_simp [hv.ne'] <;> ring
    _ ≤ _:=mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
      (pow_le_pow_right₀ hL hk) (pow_nonneg (zero_le_one.trans hL) _)
      (mul_nonneg (Nat.cast_nonneg _) hA)

theorem ground_composite_jet {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    (sf:ContDiff ℝ ∞ f) (sg:ContDiff ℝ ∞ g) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N :=
  ground_composite_jet_on f g x N k hk isOpen_univ isOpen_univ (mem_univ x)
    (fun _ _=>mem_univ _) sf.contDiffOn sg.contDiffOn hv hL outer innerB

theorem spatial_nested_derivative_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:X→Y) (x:X) (k r:ℕ) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ r f) x‖=‖iteratedFDeriv ℝ (r+k) f x‖ := by
  induction k generalizing r with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k ih =>
    rw [←norm_iteratedFDeriv_fderiv,fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show r+1+k=r+(k+1) by omega]

theorem material_mixed_slices {Z B:Type*} {U W:Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O:Set Z} (op:IsOpen O) (f:Z→B) (sf:ContDiffOn ℝ ∞ f O) {p:Z} (hp:p∈O)
    (u:U→L[ℝ] Z) (v:W→L[ℝ] Z) (j k:ℕ) (w:Fin j→U) :
    iteratedFDeriv ℝ j (fun a:U=>iteratedFDeriv ℝ k (fun b:W=>f (p+u a+v b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b:W=>iteratedFDeriv ℝ j (fun a:U=>f (p+v b+u a)) 0 w) 0 := by
  let Dv (v : Z) (g : Z → B) (p : Z) : B := fderiv ℝ g p v
  have swapD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v w : Z) :
      Set.EqOn (Dv v (Dv w g)) (Dv w (Dv v g)) O := by
    intro p hp
    have hg : ContDiffAt ℝ ∞ g p := sg.contDiffAt (op.mem_nhds hp)
    have dg : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have read (a b : Z) : Dv a (Dv b g) p = fderiv ℝ (fderiv ℝ g) p a b := by
      let ev := ContinuousLinearMap.apply ℝ B b
      change fderiv ℝ (ev ∘ fderiv ℝ g) p a = _
      rw [fderiv_comp p ev.differentiableAt dg, ev.fderiv] <;> rfl
    rw [read v w, read w v]
    exact (hg.isSymmSndFDerivAt (by simp)) v w
  have sD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v : Z) :
      ContDiffOn ℝ ∞ (Dv v g) O :=
    (sg.fderiv_of_isOpen op (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sameD {g h : Z → B} (eq : Set.EqOn g h O) (v : Z) :
      Set.EqOn (Dv v g) (Dv v h) O := by
    intro p hp
    have «near» : g =ᶠ[𝓝 p] h := (op.mem_nhds hp).mono fun _ hu ↦ eq hu
    exact congrArg (fun A : Z →L[ℝ] B ↦ A v) («near».fderiv_eq (𝕜 := ℝ))
  have smoothWord (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) (l : List Z) :
      ContDiffOn ℝ ∞ (l.foldr Dv g) O := by
    induction l with
    | nil => exact sg
    | cons v l ih => exact sD ih v
  have reorder {l m : List Z} (h : l.Perm m) :
      Set.EqOn (l.foldr Dv f) (m.foldr Dv f) O := by
    induction h with
    | nil => intro p hp; rfl
    | cons v _ ih => exact sameD ih v
    | swap a b l => exact swapD (smoothWord f sf l) b a
    | trans _ _ ih₁ ih₂ => intro p hp; exact (ih₁ hp).trans (ih₂ hp)
  have swapBlocks (ws vs : List Z) : Set.EqOn
      (ws.foldr Dv (vs.foldr Dv f)) (vs.foldr Dv (ws.foldr Dv f)) O := by
    simpa only [List.foldr_append] using
      (reorder (List.perm_append_comm : (ws ++ vs).Perm (vs ++ ws)))
  have unpack (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) :
      ∀ (l : ℕ) (w : Fin l → Z), Set.EqOn
      (fun p ↦ iteratedFDeriv ℝ l g p w) ((List.ofFn w).foldr Dv g) O := by
    intro l
    induction l with
    | zero => intro w p hp; simp only [List.ofFn_zero, List.foldr_nil, iteratedFDeriv_zero_apply]
    | succ l ih =>
      intro w p hp
      have h : DifferentiableAt ℝ (iteratedFDeriv ℝ l g) p :=
        (sg.contDiffAt (op.mem_nhds hp)).differentiableAt_iteratedFDeriv (by simp)
      simpa only [List.ofFn_succ, List.foldr_cons] using
        (h.iteratedFDeriv_succ_apply_left' (m := w)).trans (sameD (ih (Fin.tail w)) (w 0) hp)

  have readSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        iteratedFDeriv ℝ l g (b + L x) (fun a ↦ L (w a)) := by
    let shift : Z → Z := fun z ↦ b + z
    let S₁ := shift ⁻¹' O
    let S₂ := L ⁻¹' S₁
    have reg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
    have h₁ : IsOpen S₁ := op.preimage reg.continuous
    have h₂ : IsOpen S₂ := h₁.preimage L.continuous
    have in₁ : L x ∈ S₁ := hx
    have in₂ : x ∈ S₂ := hx
    have gs : ContDiffOn ℝ ∞ (g ∘ shift) S₁ := sg.comp reg.contDiffOn (fun _ hy ↦ hy)
    have jet := L.iteratedFDerivWithin_comp_right gs h₁.uniqueDiffOn h₂.uniqueDiffOn in₁ (i := l) (by simp)
    rw [iteratedFDerivWithin_of_isOpen l h₂ in₂, iteratedFDerivWithin_of_isOpen l h₁ in₁] at jet
    calc
      _ = iteratedFDeriv ℝ l (fun z ↦ g (b + z)) (L x) (fun a ↦ L (w a)) :=
        congrArg (fun T : V [×l]→L[ℝ] B ↦ T w) jet
      _ = _ := congrArg (fun T : Z [×l]→L[ℝ] B ↦ T (fun a ↦ L (w a)))
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) l b (L x))
  have wordSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        (List.ofFn (fun a ↦ L (w a))).foldr Dv g (b + L x) :=
    (readSlice L b g sg x hx l w).trans (unpack g sg l (fun a ↦ L (w a)) hx)

  have nested {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
        (List.ofFn (fun j ↦ I (w j))).foldr Dv
          ((List.ofFn (fun j ↦ J (v j))).foldr Dv f) p := by
    let tail := (List.ofFn (fun j ↦ J (v j))).foldr Dv f
    have st : ContDiffOn ℝ ∞ tail O := smoothWord f sf _
    have cp : Continuous (fun a : A ↦ p + I a) := continuous_const.add I.continuous
    have good : ∀ᶠ a : A in 𝓝 0, p + I a ∈ O :=
      cp.continuousAt.preimage_mem_nhds (op.mem_nhds (by simpa only [map_zero, add_zero] using hp))
    have «near» : (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) =ᶠ[𝓝 0]
        (fun a : A ↦ tail (p + I a)) := by
      filter_upwards [good] with a ha
      simpa only [map_zero, add_zero] using
        wordSlice J (p + I a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    calc
      _ = iteratedFDeriv ℝ h (fun a : A ↦ tail (p + I a)) 0 w :=
        congrArg (fun T : A [×h]→L[ℝ] B ↦ T w) ((«near».iteratedFDeriv ℝ h).eq_of_nhds)
      _ = _ := by simpa only [map_zero, add_zero] using
                    wordSlice I p tail st 0 (by simpa only [map_zero, add_zero] using hp) h w
  have mixedRead {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h (fun a : A ↦ f (p + J b + I a)) 0 w) 0 v :=
    (nested I J h k w v).trans ((swapBlocks _ _ hp).trans (nested J I k h v w).symm)
  have mixedJet {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h
        (fun a : A ↦ f (p + J b + I a)) 0 w) 0 := by
    let M := fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0
    let P := fun a : A ↦ p + I a
    let cut : (Z [×k]→L[ℝ] B) →L[ℝ] (V [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (F := B) (fun _ : Fin k ↦ J)
    have sP : ContDiff ℝ ∞ P := contDiff_const.add I.contDiff
    have hp₀ : P 0 ∈ O := by simpa only [P, map_zero, add_zero] using hp
    have good : ∀ᶠ a in 𝓝 (0 : A), P a ∈ O :=
      sP.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds hp₀)
    have germ : M =ᶠ[𝓝 (0 : A)] cut ∘ iteratedFDeriv ℝ k f ∘ P := by
      filter_upwards [good] with a ha
      apply ContinuousMultilinearMap.ext
      intro v
      simpa only [map_zero, add_zero] using
        readSlice J (P a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    have reg : ContDiffAt ℝ ∞ M 0 :=
      (cut.contDiff.contDiffAt.comp 0 (((sf.contDiffAt (op.mem_nhds hp₀)).iteratedFDeriv_right
        (m := ∞) (i := k) (by simp)).comp 0 sP.contDiffAt)).congr_of_eventuallyEq germ
    apply ContinuousMultilinearMap.ext
    intro v
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) B v
    have read := ev.iteratedFDeriv_comp_left reg (i := h) (by simp)
    exact (congrArg (fun Q : A [×h]→L[ℝ] B ↦ Q w) read).symm.trans
      (mixedRead I J h k w v)

  exact mixedJet u v j k w

def originalOffsetDifferential {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (k:ℕ) (p:H×X) : X [×k]→L[ℝ] B :=
  iteratedFDeriv ℝ k (fun y=>f (p.1,y)) p.2

theorem originalOffsetDifferential_formula {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k:ℕ) :
    let L:=ContinuousLinearMap.inr ℝ H X
    let project:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=B) (fun _:Fin k=>L)
    ‖project‖≤1 ∧ originalOffsetDifferential f k=project∘iteratedFDeriv ℝ k f := by
  intro L project
  constructor
  · have nL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    apply (T.norm_compContinuousLinearMap_le (fun _:Fin k=>L)).trans
    simp only [one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  · funext p
    have add (y:X):(p.1,(0:X))+L y=(p.1,y):=by simp [L]
    simpa only [originalOffsetDifferential,add,Function.comp_apply] using
      material_affine_slice_jet f sf (p.1,0) L p.2 k

theorem originalOffsetDifferential_regular {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k:ℕ) :
    ContDiff ℝ ∞ (originalOffsetDifferential f k) := by
  rw [(originalOffsetDifferential_formula f sf k).2]
  exact (ContinuousLinearMap.contDiff _).comp (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp))

theorem originalOffsetDifferential_bound {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k l:ℕ) (p:H×X) :
    ‖iteratedFDeriv ℝ l (originalOffsetDifferential f k) p‖≤‖iteratedFDeriv ℝ (k+l) f p‖ := by
  let L:=ContinuousLinearMap.inr ℝ H X
  let projection:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=B) (fun _:Fin k=>L)
  have iden:=originalOffsetDifferential_formula f sf k
  rw [iden.2,projection.iteratedFDeriv_comp_left
    (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).contDiffAt (by simp : (l:ℕ∞ω)≤∞)]
  apply (projection.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) iden.1

/-- Commuting independent material and offset directions does not
differentiate the material parameter in an offset slot. -/
theorem frozen_material_offset_exchange {Z X:Type} {B:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:Z×X→B) (reg:ContDiff ℝ ∞ f)
    (p:Z) (y:X) (q k:ℕ) (v:Fin q→Z) :
    iteratedFDeriv ℝ k (fun t:X=>iteratedFDeriv ℝ q (fun a:Z=>f (a,t)) p v) y=
      iteratedFDeriv ℝ q (fun a:Z=>originalOffsetDifferential f k (a,y)) p v := by
  let I:=ContinuousLinearMap.inl ℝ Z X
  let J:=ContinuousLinearMap.inr ℝ Z X
  let P:Z×X:=(p,y)
  have left (a:Z) (b:X):P+I a+J b=(p+a,y+b):=by ext <;> simp [P,I,J]
  have right (a:Z) (b:X):P+J b+I a=(p+a,y+b):=by ext <;> simp [P,I,J]
  have eqn:=material_mixed_slices isOpen_univ f reg.contDiffOn (p:=P) (mem_univ _) I J q k v
  let G := fun a : Z => originalOffsetDifferential f k (a,y)
  let H := fun b : X => iteratedFDeriv ℝ q (fun a : Z => f (a,b)) p v
  have lf : (fun a : Z => iteratedFDeriv ℝ k (fun b : X => f (P+I a+J b)) 0) =
      (fun a => G (p+a)) := by
    funext a
    simp only [left]
    simpa only [add_zero] using
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun b : X => f (p+a,b)) k y 0)
  have rf : (fun b : X => iteratedFDeriv ℝ q (fun a : Z => f (P+J b+I a)) 0 v) =
      (fun b => H (y+b)) := by
    funext b
    simp only [right]
    simpa only [add_zero] using congrArg (fun T : Z [×q]→L[ℝ] B => T v)
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun a : Z => f (a,y+b)) q p 0)
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) q p 0,
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) k y 0,add_zero p,add_zero y] at eqn
  exact eqn.symm

end OriginalMixedDerivativeToolbox

section OriginalAngularMaterialPrices

open Endpoint MeasureTheory Metric

variable {Space Angle : Type} {Host Output : Type*}
  [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Angle] [NormedSpace ℝ Angle]
  [NormedAddCommGroup Host] [NormedSpace ℝ Host]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

/-- The outer raw family pays the angular order. The material map is
differentiated only through the stated observer order. -/
theorem original_frozen_angular_composite_price
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : Angle) (angularOrder materialOrder : ℕ)
    {scale fee hostFee : ℝ} (positive : 0<scale) (one : 1≤hostFee)
    (outer : ∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (angularOrder+l) raw (host z,a)‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    scale^materialOrder * ‖iteratedFDeriv ℝ materialOrder
      (fun x => originalOffsetDifferential raw angularOrder (host x,a)) z‖ ≤
        (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder := by
  let differentiated := originalOffsetDifferential raw angularOrder
  let section₁ := fun p : Host => differentiated (p,a)
  have smoothDifferentiated : ContDiff ℝ ∞ differentiated :=
    originalOffsetDifferential_regular raw regular angularOrder
  have smoothSection : ContDiff ℝ ∞ section₁ :=
    smoothDifferentiated.comp (contDiff_id.prodMk contDiff_const)
  have sectionPrice (l : ℕ) (hl : l≤materialOrder) :
      ‖iteratedFDeriv ℝ l section₁ (host z)‖≤fee := by
    let inclusion := ContinuousLinearMap.inl ℝ Host Angle
    have normInclusion : ‖inclusion‖≤1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simp [inclusion])
    have affine (p : Host) : ((0:Host),a)+inclusion p=(p,a) := by simp [inclusion]
    have identity := material_affine_slice_jet differentiated smoothDifferentiated
      ((0:Host),a) inclusion (host z) l
    simp only [affine] at identity
    change ‖iteratedFDeriv ℝ l (fun p => differentiated (p,a)) (host z)‖≤fee
    rw [identity]
    have restrict := (iteratedFDeriv ℝ l differentiated (host z,a)).norm_compContinuousLinearMap_le
      (fun _ : Fin l => inclusion)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at restrict
    exact (restrict.trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) normInclusion))).trans
        ((originalOffsetDifferential_bound raw regular angularOrder l (host z,a)).trans (outer l hl))
  exact ground_composite_jet section₁ host z materialOrder materialOrder le_rfl
    smoothSection smooth positive one sectionPrice inner

/-- The original material observer jet as a function of the independent
angular variable. No angle or positive moment weight is differentiated
in the material variable. -/
def originalMaterialAngularJet (raw : Host×Angle → Output) (host : Space → Host)
    (z : Space) (order : ℕ) (a : Angle) : Space [×order]→L[ℝ] Output :=
  iteratedFDeriv ℝ order (fun x => raw (host x,a)) z

theorem originalMaterialAngularJet_smooth
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host) (z : Space) (order : ℕ) :
    ContDiff ℝ ∞ (originalMaterialAngularJet raw host z order) := by
  let swapped : Angle×Space → Output := fun p => raw (host p.2,p.1)
  have reg : ContDiff ℝ ∞ swapped :=
    regular.comp ((smooth.comp contDiff_snd).prodMk contDiff_fst)
  exact (originalOffsetDifferential_regular swapped reg order).comp
    (contDiff_id.prodMk contDiff_const)


/-- Angular differentiation and the material observer jet commute with
their full operator norms. Only the outer family sees the sum of orders;
the host is charged through materialOrder alone. -/
theorem original_mixed_angular_material_jet_price
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : Angle) (angularOrder materialOrder : ℕ)
    {scale fee hostFee : ℝ} (positive : 0<scale) (one : 1≤hostFee)
    (outer : ∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (angularOrder+l) raw (host z,a)‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    scale^materialOrder * ‖iteratedFDeriv ℝ angularOrder
      (originalMaterialAngularJet raw host z materialOrder) a‖ ≤
        (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder := by
  let section₁ : Space → Angle [×angularOrder]→L[ℝ] Output :=
    fun x => originalOffsetDifferential raw angularOrder (host x,a)
  have regSection : ContDiff ℝ ∞ section₁ :=
    (originalOffsetDifferential_regular raw regular angularOrder).comp
      (smooth.prodMk contDiff_const)
  let swapped : Angle×Space → Output := fun p => raw (host p.2,p.1)
  have regSwapped : ContDiff ℝ ∞ swapped :=
    regular.comp ((smooth.comp contDiff_snd).prodMk contDiff_fst)
  have exchange (directions : Fin angularOrder → Angle) :
      iteratedFDeriv ℝ angularOrder (originalMaterialAngularJet raw host z materialOrder) a directions =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin angularOrder => Angle) Output directions).
          compContinuousMultilinearMap (iteratedFDeriv ℝ materialOrder section₁ z) := by
    have commute := (frozen_material_offset_exchange swapped regSwapped
      a z angularOrder materialOrder directions).symm
    let evaluation := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin angularOrder => Angle) Output directions
    change iteratedFDeriv ℝ angularOrder (originalMaterialAngularJet raw host z materialOrder) a directions =
      iteratedFDeriv ℝ materialOrder (evaluation ∘ section₁) z at commute
    exact commute.trans (evaluation.iteratedFDeriv_comp_left regSection.contDiffAt
      (i:=materialOrder) (by simp))
  have feeNonnegative : 0≤fee := (norm_nonneg _).trans (outer 0 (Nat.zero_le _))
  have hostNonnegative : 0≤hostFee := zero_le_one.trans one
  have scaleNonnegative : 0≤scale^materialOrder := pow_nonneg positive.le _
  have paid := original_frozen_angular_composite_price raw regular host smooth z a
    angularOrder materialOrder positive one outer inner
  have scaleNorm :
      scale^materialOrder * ‖iteratedFDeriv ℝ angularOrder
        (originalMaterialAngularJet raw host z materialOrder) a‖ =
      ‖scale^materialOrder • iteratedFDeriv ℝ angularOrder
        (originalMaterialAngularJet raw host z materialOrder) a‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg scaleNonnegative]
  rw [scaleNorm]
  apply ContinuousMultilinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) feeNonnegative) (pow_nonneg hostNonnegative _))
  intro directions
  rw [ContinuousMultilinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg scaleNonnegative,exchange]
  let evaluation := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin angularOrder => Angle) Output directions
  have evalNorm : ‖evaluation‖≤∏i,‖directions i‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg (fun _ _=>norm_nonneg _))
    intro T
    change ‖T directions‖≤(∏i,‖directions i‖)*‖T‖
    simpa only [mul_comm] using T.le_opNorm directions
  have read := (evaluation.norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ materialOrder section₁ z)).trans
      (mul_le_mul_of_nonneg_right evalNorm (norm_nonneg _))
  calc
    _ ≤ scale^materialOrder*((∏i,‖directions i‖)*‖iteratedFDeriv ℝ materialOrder section₁ z‖) :=
      mul_le_mul_of_nonneg_left read scaleNonnegative
    _ = (scale^materialOrder*‖iteratedFDeriv ℝ materialOrder section₁ z‖)*(∏i,‖directions i‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Finset.prod_nonneg (fun _ _=>norm_nonneg _))

end OriginalAngularMaterialPrices


section OriginalFixedMomentAngularRemainder

open Endpoint MeasureTheory Metric

variable {Space Index : Type} {Host Output Θ : Type*}
  [NormedAddCommGroup Space] [NormedSpace ℝ Space] [Fintype Index]
  [NormedAddCommGroup Host] [NormedSpace ℝ Host]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output] [CompleteSpace Output]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [CompactSpace Θ]
  {μ : Measure Θ} [IsProbabilityMeasure μ]

/-- The actual positive moment rule controls the complete material
observer tensor. Its high angular precision uses derivatives of the
outer raw family; the host retains its original material-order budget.
The price is independent of the number and positions of the nodes. -/
theorem original_fixed_moment_angular_remainder
    {degree nodes : ℕ} {coordinates : Θ → Index → ℝ}
    (rule : PositiveMomentRule μ
      (polynomialMoments (polynomialMomentExponent (σ:=Index) degree) coordinates) nodes)
    (continuousCoordinates : Continuous coordinates)
    (raw : Host×EuclideanSpace ℝ Index → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : EuclideanSpace ℝ Index) (materialOrder : ℕ)
    {scale fee hostFee radius size : ℝ} (positive : 0<scale) (one : 1≤hostFee)
    (nonnegative : 0≤fee) (radiusNonnegative : 0≤radius)
    (sizeBound : ∀ θ,‖angularVector coordinates θ‖≤size)
    (outer : ∀ θ,∀ t∈Icc (0:ℝ) 1,∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (degree+1+l) raw
        (host z,a+t • (radius • angularVector coordinates θ))‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    let key := fun θ => a+radius • angularVector coordinates θ
    scale^materialOrder *
      ‖(∑ i,rule.weight i • originalMaterialAngularJet raw host z materialOrder (key (rule.node i)))-
        ∫ θ,originalMaterialAngularJet raw host z materialOrder (key θ) ∂μ‖ ≤
      (2*(materialOrder.factorial:ℝ)*fee*hostFee^materialOrder*size^(degree+1)/(degree.factorial:ℝ))*
        radius^(degree+1) := by
  intro key
  let jet := originalMaterialAngularJet raw host z materialOrder
  let field := fun p : EuclideanSpace ℝ Index => scale^materialOrder • jet p
  let price := (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder
  have jetSmooth : ContDiff ℝ ∞ jet :=
    originalMaterialAngularJet_smooth raw regular host smooth z materialOrder
  have fieldSmooth : ContDiff ℝ ∞ field := jetSmooth.const_smul _
  have hostNonnegative : 0≤hostFee := zero_le_one.trans one
  have priceNonnegative : 0≤price := by dsimp only [price]; positivity
  have scaleNonnegative : 0≤scale^materialOrder := pow_nonneg positive.le _
  have derivative (θ : Θ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (degree+1) field
        (a+t • (radius • angularVector coordinates θ))‖≤price := by
    rw [iteratedFDeriv_const_smul_apply' (jetSmooth.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg scaleNonnegative]
    exact original_mixed_angular_material_jet_price raw regular host smooth z
      (a+t • (radius • angularVector coordinates θ)) (degree+1) materialOrder
      positive one (outer θ t ht) inner
  have finite : (∑ i,rule.weight i • field (key (rule.node i))) =
      scale^materialOrder • ∑ i,rule.weight i • jet (key (rule.node i)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  have integral : (∫ θ,field (key θ) ∂μ) =
      scale^materialOrder • ∫ θ,jet (key θ) ∂μ := integral_smul _ _
  have result := rule.angular_taylor_error continuousCoordinates field
    (fieldSmooth.of_le (by simp)) a radius size price radiusNonnegative priceNonnegative sizeBound derivative
  rw [finite,integral,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg scaleNonnegative] at result
  exact result.trans_eq (by dsimp only [price]; rw [mul_pow]; ring)

end OriginalFixedMomentAngularRemainder


#print axioms elect_original_measured_shape_history_observed_for
#print axioms elect_original_measured_shape_history_observed
#print axioms elect_original_measured_shape_history
#print axioms BufferedGaussianProgram.to_measured_pencil_for
#print axioms BufferedGaussianProgram.to_measured_pencil
#print axioms NamedBufferedGaussianGraphFiber.elect_measured_pencil
#print axioms measured_terminal_grouped_mark
#print axioms NamedBufferedGaussianGraphFiber.elect_grouped_measured_pencil_with_data_for
#print axioms purchased_polar_grouped_value
#print axioms elect_full_quartic_measured_terminal
#print axioms FundedGroupedPencilFiber.preferred_gaussian_fiber
#print axioms FundedPreferredGaussianFiber.registered_candidate
#print axioms original_body_mass
#print axioms measurable_physical_sheet
#print axioms uniform_material_packing_price
#print axioms exists_quantitative_material_partition

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


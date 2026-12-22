import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeChargedPrimaryReceivers
import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters
import CriticalEmbedding.Coefficients.NativeElectionScalarEntries
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativePhysicalHermiteOperators
import CriticalEmbedding.Coefficients.NativePureOrdinaryRows
import CriticalEmbedding.Coefficients.NativePureOrdinarySchwartzPrice
import CriticalEmbedding.Coefficients.NativeMovingTaylorCore
import CriticalEmbedding.Coefficients.NativeFullOffsetRemainder
import CriticalEmbedding.Coefficients.NativeBandGaussianPlans
import CriticalEmbedding.Coefficients.NativeSpatialJetReading
import CriticalEmbedding.Coefficients.NativeIntegratedObservationRemainder
import CriticalEmbedding.Coefficients.NativeIntegratedGramReadings
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Convergence.PhysicalChargedDouble
import CriticalEmbedding.Feedback.GroundParameterMenu
import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Coefficients.NativeSpatialAmplitudeMoments
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening
import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks
import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import CriticalEmbedding.NewBatch07.Sublevel.AffineDensity
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-! Modular slice `NativeElectionSignedHistory` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 鈩?V] [FiniteDimensional 鈩?V] :
    IsClosed (symmetricSquareRelations V : Set (V 鈯梉鈩漖 V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 鈩?V] [FiniteDimensional 鈩?V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := 鉄╩ul_pos (by norm_num) Real.pi_pos鉄?
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : 鈩? : ChartedSpace (Fin p 鈫?EuclideanSpace 鈩?(Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace 鈩?(Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : 鈩晑 {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 饾摌(鈩? CriticalEmbedding.E n) 鈭?M] [BoundarylessManifold 饾摌(鈩? CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace 鈩?(VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace 鈩?(SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional 鈩?(VectorBundleCore.Fiber (stressBundleCore 饾摌(鈩? CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional 鈩?(SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) 鈩?(CriticalEmbedding.E n)) (芦D禄 : NativeInventory 饾摌(鈩? CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 鈫?鈩晑 (raw : 芦D禄.Inputs 鈫?M 鈫?鈩? (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (蟻 sf : OldLine n 鈫?M 鈫?鈩? (胃 : Fin 2 鈫?M 鈫?鈩?
  (d ds : RetainedSite n (芦D禄.beforePulse + 1) 鈫?M 鈫?鈩? (蔚 未 : 鈩?
  (C : Matrix (Fin (count n)) (Fin (colors n)) 鈩? (code : Fin ((芦D禄.beforePulse + 1) * colors n) 鈫?鈩?
  {lo hi : 鈩潁 {f : M 鈫?ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 饾摌(鈩? CriticalEmbedding.E n) 鈭?(CriticalEmbedding.E n)
    (TangentSpace 饾摌(鈩? CriticalEmbedding.E n) : M 鈫?Type _))

variable (g鈧€ : Reference.Draft.Metric n M) (h鈧?: 7 鈮?n)
  (height : M 鈫?CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : 鈩? (dist : M 鈫?M 鈫?鈩? (cb db : 鈩?
  (lim : M 鈫?ReferenceAmbient n) (蠂 : RetainedSite n (芦D禄.beforePulse + 1) 鈫?M 鈫?鈩?
  (weight : Fin 4 鈫?M 鈫?鈩? (weak : Fin 4 鈫?M 鈫?ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 饾摌(鈩? CriticalEmbedding.E n) 饾摌(鈩? CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) 鈭?height)
  (ratios : Fin 芦D禄.beforePulse 鈫?鈩? (rp rt strength A price 畏 渭 : 鈩?
  (B : M 脳 鈩?鈫?FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M 脳 鈩? => (1 : 鈩?) B)
  (q : Fin (Module.finrank 鈩?(Fin (4 * n) 鈫?FourEnergy 鈫扡[鈩漖 ReferenceAmbient n)) 鈫?鈩?
  (u : M 鈫?ReferenceAmbient n)

variable {b 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields}
variable {hh ratios rp rt strength A price 畏 渭 B spray q u}
variable (place : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f
  ((electedInnerDebit 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code 蠂 weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price 畏 u)

variable (width : Fin 芦D禄.beforePulse 鈫?Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : 鈭€ j 鈮?芦D禄.beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight)
    (actualGraphColumns (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight) f u (inventoryHeight 芦D禄 height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight 芦D禄 height) s) width
    (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight)
    (actualGraphColumns (innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight) f u (inventoryHeight 芦D禄 height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight 芦D禄 height) s) width
    (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : 鈭€ i, ContMDiff 饾摌(鈩? CriticalEmbedding.E n) 饾摌(鈩? 鈩? 鈭?(raw i))
  (core : RetainedSite n (芦D禄.beforePulse + 1) 鈫?Set M)
  (copies : ClosedCopyPrograms 芦D禄.name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {芦喂禄 : Type*} [Fintype 芦喂禄] (atlas : BufferedScalarAtlas 芦喂禄 n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : 鈩?鈫?鈩? (h伪 : 鈭€ j, 0 < analytic j)
  (guard : 鈩? (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas 芦D禄.beforePulse)
variable {qFrame : 鈩晑 (names : Fin qFrame 鈮?Fin 芦D禄.beforePulse 鈯?(Unit 鈯?Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace 鈩?Str] [FiniteDimensional 鈩?Str]
  (material : Str 鈮冣倵[鈩漖 SymmetricSquare (CriticalEmbedding.E n))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 饾摌(鈩? Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank 鈩?(Fin (4 * n) 鈫?FourEnergy 鈫扡[鈩漖 Amb)) 鈫?鈩?
local notation "lower鈧? => materialPulseLower 4
local notation "upper鈧? => materialPulseUpper 4
local notation "order鈧? => (materialPulseInterval 4).2.1.le
local notation "radius鈧? => (fun (_ : OldLine n) (_ : M 脳 鈩? => (1 : 鈩?)
local notation "PhysicalSlow" => (M 脳 Icc lower鈧?upper鈧?
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius鈧?B (materialRawDecode q) y i
local notation "Site" => RetainedSite n (芦D禄.beforePulse + 1)
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit 芦D禄 raw z m 蟻 sf 胃 d ds e 未 C code
  蠂 weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight
local notation "member鈧? => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight 芦D禄 height
local notation "伪t" => (A * rt)
local notation "bCount" => 芦D禄.beforePulse
local notation "蠄" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit 蔚 ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit 蔚 ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) 芦D禄 (Hdebit 蔚 ratios rp rt strength) z m raw rawSmooth 蔚 蠄
      (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
                place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
          place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
          width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
      (paidHistoryStrength 芦D禄 蠂 strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns 芦D禄 h鈧?
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?)
      (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s) width
      (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1))
    terminalWidth 伪t strength
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow
    (terminalFourierChartData
      (electedFourierTable 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code seed order鈧?radius鈧?B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
              place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
              (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
                place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      ((atlas.chart i).symm : Model 鈫?M))
    (terminalDebitChartData (Hdebit 蔚 ratios rp rt strength) ((atlas.chart i).symm : Model 鈫?M))
    (fun y => (inventoryGraphCoordinates 芦D禄 h鈧?.toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
        place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) doors ((atlas.chart i).symm y)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j 鈭?((atlas.chart i).symm : Model 鈫?M))
    (fun j => paidHistoryStrength 芦D禄 蠂 strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
          place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?
          (referenceGraph u physicalHeight s) width (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth 芦D禄 hh)
            place.immersive place.door weak member鈧?(fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j 鈭?((atlas.chart i).symm : Model 鈫?M))
    (historyMap (n := n) innerData
      (criticalHistoryColumns 芦D禄 h鈧?
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member鈧?)
      (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s) width
      (fun i : Fin 芦D禄.beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1) 鈭?((atlas.chart i).symm : Model 鈫?M))
    (withRegisteredNativeInvoice (N := criticalDim n) 芦D禄 (Hdebit 蔚 ratios rp rt strength) z m raw 蔚 蠄
      ((atlas.chart i).symm : Model 鈫?M) win fund rad))
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" 蟿:arg t:arg => totalRatio 蟿 t
local notation "debit" held:arg 蟿:arg t:arg => Hdebit 蔚 (ord t) (pulseR t) (termR 蟿 t) held
local notation "recipe" held:arg => innerPulseRecipe 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member鈧?
local notation "criticalF" u:arg => (criticalGraphCoordinates n h鈧?鈭?referenceGraph u height s)
local notation "桅" => solvedScalarFamily (nativeMeasuring 芦D禄) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m 芦D禄.name 蟻 胃 raw i x) 蔚
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 held weight weak fields u height s h鈧?
    (pl).smooth hh (pl).immersive (pl).door rooms names


/-- Keep the extreme widths and funded centers together with the
first-table estimate and the joint demand/shape state at every block. -/
def OriginalSmoothedShapeHistory (radius L鈧€ 伪鈧€ : 鈩? (shapeOrder G : 鈩? (charge fund bill : 鈩?
    (hist : 芦喂禄 鈫?HistoryPrices) (fees : 芦喂禄 鈫?FundedShapeCaps) (held 蟿 : 鈩? (t : Fin (bCount+1) 鈫?鈩? (A fee 畏 : 鈩? (u : M 鈫?Amb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u) : Prop :=
  鈭?seeds : seedBank held u pl,鈭€ bound>(0:鈩?,鈭?base : Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮ound 鈭?(base:鈩?鈮? 鈭?
    RawHorizontalNativeTables atlas g鈧€ ((debit held 蟿 t).family A) u (A*(termR 蟿 t)) (installedQuarticAmplitude atlas blocks analytic guard hg) (blocks.block 0).grade base 鈭?
    鈭?(width : Fin bCount 鈫?Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
      let paid := criticalHistoryColumns 芦D禄 h鈧?(col held u pl)
      let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
        (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
      NativePrefixPayment U (recipe held) paid (criticalF u) (blocks.block 0).grade t 蟿 (installedQuarticAmplitude atlas blocks analytic guard hg / 4) A base width p e 鈭?
      鈭?doors : 鈭€ j鈮Count,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR 蟿 t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
          (analytic:=analytic) (h伪:=h伪) (guard:=guard) (hg:=hg) 鈭?
        OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=ord t) (rp:=pulseR t) (rt:=termR 蟿 t) (strength:=held)
          (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) 鈭?
        OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR 蟿 t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks analytic guard hg) 鈭?
        鈭?cap : 鈩?cap鈮は刕2*(installedQuarticAmplitude atlas blocks analytic guard hg / 4)/((bCount:鈩?+2) 鈭?
          鈭?starts : 芦喂禄 鈫?Model 鈫?Window (Register n) (physicalTerminalLabels (debit held 蟿 t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),(鈭€ i center,
            FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR 蟿 t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (蟿:=蟿)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) 鈭?
            OriginalRefinedShapeStates (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=termR 蟿 t) (strength:=held) (seeds:=seeds)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
              material blocks analytic guard hg starts L鈧€ 伪鈧€ radius

theorem OriginalMeasuredShapeHistory.smoothed
    (radius L鈧€ 伪鈧€ ax R : 鈩? (shapeOrder G : 鈩? (charge fund B鈧€ low P column bill : 鈩?
    (hist : 芦喂禄鈫扝istoryPrices) (fees : 芦喂禄鈫扚undedShapeCaps)
    (held 蟿 : 鈩? (t : Fin (bCount+1)鈫掆劃) (A fee 畏 : 鈩? (u : M鈫扐mb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u)
    (渭pos : 0<A*totalRatio 蟿 t) (渭one : A*totalRatio 蟿 t鈮?) (cap鈧?: 鈩? (priced : guard鈮ap鈧?
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap鈧?
    (source : OriginalMeasuredShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L鈧€ 伪鈧€ ax R shapeOrder G charge fund B鈧€ low P column bill hist fees held 蟿 t A fee 畏 u pl) :
    OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (rooms:=rooms) (names:=names)
      material radius L鈧€ 伪鈧€ shapeOrder G charge fund bill hist fees held 蟿 t A fee 畏 u pl := by
  obtain 鉄╯eeds,bases鉄?:= source
  refine 鉄╯eeds,?_鉄?
  intro bound positive
  obtain 鉄╞ase,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,analyticAt,
    axisAt,err,init,fixed,oldCap,oldBound,reads,starts,receipts,shape鉄?:= bases bound positive
  refine 鉄╞ase,limited,unit,rawTables,width,p,e,payment,doors,entrance,heightOk,first,
    oldCap,oldBound,starts,receipts,?_鉄?
  exact original_refined_shape_states (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (cap:=oldCap) (fund:=fund)
    (蟿:=蟿) (terminalWidth:=e) material blocks analytic h伪 guard hg starts L鈧€ 伪鈧€ radius cap鈧?
    渭pos 渭one priced early heightOk entrance first analyticAt shape

/-- A single early tolerance controls the smoothed native stress jet
of every state entered by the original quartic schedule. -/
theorem elect_original_smoothed_shape_history (tolerance : 鈩? (hTolerance : 0<tolerance)
    (shapeOrder : 鈩? (hShape : 1鈮hapeOrder)
    (unitCutoff : 鈭€ i y,|atlas.cutoff i y|鈮?)
    (refSmooth : ContMDiff IM 饾摌(鈩?Amb) 鈭?f) (refImm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (regular : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(蠂 i)) (ranged : 鈭€ i,range (蠂 i)鈯咺cc 0 1)
    (hsf : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf i)) (hds : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds i))
    (hd : 鈭€ i,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d i)) (outer : 鈭€ i,tsupport (d i)鈯唅nterior {x | ds i x=1})
    (layer : 鈭€ j,tsupport (d j)鈯唅nterior {x | 蠂 j x=1} 鈭?tsupport (蠂 j)鈯唅nterior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} 芦D禄 z m raw sf d ds C code 蠄 蔚 桅)
    (hn : 100鈮) (hz : z.normalized (fundedTorusAxis n)鈭坰eparatedPublicNumbers hn)
    (solved : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (prices : GraphDebitPrices 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code g g鈧€ h鈧?height s dist cb db lim 蠂 weight weak fields)
    : 鈭?cap鈧?(0:鈩?,cap鈧傗墹1 鈭?OriginalTwoColumnSmoothing (q:=qFrame) g atlas material tolerance cap鈧?鈭?
      鈭?L 伪 radius : 鈩?0<L 鈭?0<伪 鈭?0<radius 鈭?radius鈮? 鈭?radius鈮ap鈧?鈭?
      鈭€ room : 鈩?鈭€ positive : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩?鈫?鈩濃墺0,
      鈭?chosen : PhysicalTransferBlocks atlas,QuarticBlockPrices chosen comparison velocity 鈭?
      鈭?mc : 鈩?鈭?mcPos : 0<mc,WeightMetricAllowance g atlas mc 鈭?鈭€ request : 鈩?鈫?鈩?鈭€ req : 鈭€ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        鈭?collar : PrefixChartCollars atlas bCount,
        鈭?rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),鈭?charge>(0:鈩?,鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
          鈭?fund>(0:鈩?,鈭?hist : 芦喂禄 鈫?HistoryPrices,
          鈭?fees : 芦喂禄 鈫?FundedShapeCaps,鈭?bill : 鈩?0鈮ill 鈭?
          鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?
          鈭?t : Fin (bCount+1) 鈫?鈩?(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?
          鈭?fee>0,鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M 鈫?Amb,
            鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
            OriginalSmoothedShapeHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (h伪:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              material tolerance L 伪 shapeOrder G charge fund bill hist fees held 蟿 t A fee 畏 u pl := by
  classical
  obtain 鉄╟ap鈧?pos鈧?one鈧?smoothTwo,L,伪,r,hL,h伪,hr,unit,guarded,elect鉄?:=
    elect_original_measured_shape_history (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      material tolerance hTolerance shapeOrder hShape unitCutoff refSmooth refImm regular ranged
      hsf hds hd outer layer firsts hn hz solved prices
  refine 鉄╟ap鈧?pos鈧?one鈧?smoothTwo,L,伪,r,hL,h伪,hr,unit,guarded,?_鉄?
  intro room positive cap compare velocity
  obtain 鉄╟hosen,quartic,mc,mcPos,metric,atRequest鉄?:= elect room positive cap compare velocity
  refine 鉄╟hosen,quartic,mc,mcPos,metric,?_鉄?
  intro request req initial hp G
  obtain 鉄║,rooms,charge,hcharge,minimum,hmin,atHeld鉄?:= atRequest request req
  refine 鉄║,rooms,charge,hcharge,minimum,hmin,?_鉄?
  intro held large
  obtain 鉄╝x,hx,R,hR,B鈧€,low,hl,P,hP,column,hc,fund,hf,hist,fees,bill,hb,pick鉄?:= atHeld held large
  refine 鉄╢und,hf,hist,fees,bill,hb,?_鉄?
  intro tcap htcap acap hacap
  obtain 鉄ㄏ?h蟿,below,t,ht,maxA,maxPos,within,fee,hfee,atA鉄?:= pick tcap htcap (min acap 1) (lt_min hacap zero_lt_one)
  refine 鉄ㄏ?h蟿,below,t,ht,maxA,maxPos,within.trans (min_le_left _ _),fee,hfee,?_鉄?
  intro A hA
  obtain 鉄ㄎ?h畏,u,pl,stored鉄?:= atA A hA
  have pos渭 : 0<A*totalRatio 蟿 t := mul_pos hA.1 (mul_pos h蟿.1 (Finset.prod_pos fun j _ => (ht j).1))
  have unitRate : totalRatio 蟿 t鈮? :=
    (mul_le_of_le_one_right h蟿.1.le (Finset.prod_le_one鈧€ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans h蟿.2
  have unit渭 := (mul_le_of_le_one_right hA.1.le unitRate).trans ((hA.2.le.trans within).trans (min_le_right _ _))
  refine 鉄ㄎ?h畏,u,pl,?_鉄?
  exact OriginalMeasuredShapeHistory.smoothed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
    (h伪:=hp) (guard:=room) (hg:=positive) (U:=U) (rooms:=rooms) (names:=names)
    material tolerance L 伪 ax R shapeOrder G charge fund B鈧€ low P column bill hist fees held 蟿 t A fee 畏 u pl
    pos渭 unit渭 cap鈧?(cap.trans guarded) smoothTwo stored


/-- The actual last map of the selected history, in the literal critical
Euclidean target. This definition retains the same pulse and terminal
widths and the same projection doors as its correction certificates. -/
def originalMeasuredTerminalMap : M 鈫?Target := Fout

section SignedMetricHistory

open Module CriticalEmbedding.SignedPencils.P04

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace 鈩?Fibre]
  [FiniteDimensional 鈩?Fibre] (tensor : Fibre鈮冣倵[鈩漖 SymmetricSquare (CriticalEmbedding.E n))

local notation "signedShell" basis鈧€:arg chart:arg i:arg =>
  nominalUnitChartCore basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i)


section NormalMeanConsumer

local notation "State鈧? => PhysicalIterationState (n:=n) (M:=M)

variable (seeds : OriginalPolarSeeds 芦D禄 raw z m 蟻 胃 ds 蠂 蔚 strength weight weak fields u height s h鈧?
  place.smooth hh place.immersive place.door rooms names)
variable (fund cap 蟿 : 鈩?

local notation "measuredRow" a鈧€:arg c鈧€:arg w鈧€:arg small鈧€:arg j鈧€:arg p鈧€:arg =>
  originalSmoothedPolarOperator (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
    (terminalWidth:=terminalWidth) tensor blocks a鈧€ c鈧€ w鈧€ small鈧€ j鈧€ p鈧€

/-- One physical comparison state has a normal-mean chart with the actual
row, its complete first derivative, and the original smoothed tensor.
Its local payment covers every true unit kernel stress in a closed ball. -/
def OriginalNormalMeanState
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model) (chart : 芦喂禄鈫扢)
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r : 鈩? (a : M) (centers : 芦喂禄鈫扢odel) (start : Local) (small : (terminalWidth:鈩?鈮?)
    (stage : 鈩? (state : State鈧? (x : M)
    (hx : x鈭?extChartAt IM (chart (rooms.chart a))).source) (y : Model) : Prop :=
  let i := rooms.chart a
  let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let e := native.chart i
  let 尾 := state.width*state.amplitude^(blocks.block stage).蔚
  let 蟽 := (terminalWidth:鈩?*伪t
  let current := installedPosition Fout state.position 蟽
  let demand := originalTransferDemand g current 蟽 state.amplitude
  let pair := smoothedCorrectionPair (blocks.block stage).grade 尾 native.part native.chart
    native.cutoff state.position demand
  let comparison := installedPosition Fout pair.1 蟽
  let row := measuredRow a centers start small stage state
  let forcing := integerFeedbackStressRead tensor 鈭?chartTensorField e pair.2.val
  鈭?N : NormalMeanChart Fibre qFrame comparison e 蟽,
    e.symm y=x 鈭?y鈭圢.domain 鈭?N.stress=tensor 鈭?N.metric=(fun _=>metric) 鈭?
    N.row y=row y 鈭?fderiv 鈩?N.row y=fderiv 鈩?row y 鈭?N.forcing=岫燵饾摑 y] forcing 鈭?
    OriginalNormalMeanRooms (names:=names) (place:=place) (doors:=doors) (hh:=hh)
      (width:=width) (pulseWidth:=pulseWidth) (g:=g) (atlas:=atlas)
      (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
      tensor basis鈧€ metric coords chart law support r i x hx N y 鈭?
    FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis鈧€ metric coords chart law support r i N y
      (fun z鈧€ => centers i+(terminalWidth:鈩? 鈥?z鈧€) forcing

/-- The slot, budget, terminal map and native charts are those of one
signed iteration. The normal chart and its finite local payments are
constructed after reaching a state, without changing its earlier prices. -/
def OriginalNormalMeanIteration
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model) (chart : 芦喂禄鈫扢)
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r : 鈩? (request : 鈩曗啋鈩? (room : 鈩? (roomPos : 0<room)
    (starts : 芦喂禄鈫扢odel鈫扡ocal) (L鈧€ 伪鈧€ : 鈩? : Prop :=
  鈭?slot : M鈫扢,(鈭€ x,slot x鈭坮ooms.centers) 鈭?
  鈭€ centers : 芦喂禄鈫扢odel,鈭?small : (terminalWidth:鈩?鈮?,鈭?budget : 鈩曗啋鈩?
    (鈭€ j,0<budget j 鈭?budget j鈮equest j) 鈭?budget 0=request 0 鈭?
    installedQuarticAmplitude atlas blocks budget room roomPos=
      installedQuarticAmplitude atlas blocks request room roomPos 鈭?
    EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room roomPos 鈭?
    鈭€ x : M,鈭?y : Model,
      let a := slot x
      let i := rooms.chart a
      centers i+(terminalWidth:鈩? 鈥?y=atlas.chart i x 鈭?
      鈭?hx : x鈭?extChartAt IM (chart i)).source,鈭€ stage (state : State鈧?,
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:鈩?*伪t) stage state 鈫?
        state.amplitude鈮?installedQuarticAmplitude atlas blocks request room roomPos 鈫?
        state.amplitude鈮initeExitCap atlas blocks budget room roomPos stage 鈫?
        鈥杝tate.low atlas centers terminalWidth鈥栤墹room 鈫?
        PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout 伪t L鈧€ 伪鈧€ room stage state 鈭?
        OriginalNormalMeanState (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
          (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
          (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
          (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
          tensor basis鈧€ metric coords chart law support r a centers (starts i (centers i))
          small stage state x hx y

include hh in
/-- Convert the entire full-rank iteration, rather than an independently
chosen pointwise geometry. Both hypotheses on the amplitude, the low
bound and the standard-class certificate stay exactly those of the source. -/
theorem OriginalSignedIteration.normal_mean_iteration
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (positive : 鈭€ v:Fibre,v鈮?鈫?<metric v v) (coords : Basis (Fin n) 鈩?Model)
    (chart : 芦喂禄鈫扢) (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r : 鈩? (request : 鈩曗啋鈩? (room : 鈩? (roomPos : 0<room)
    (starts : 芦喂禄鈫扢odel鈫扡ocal) (L鈧€ 伪鈧€ : 鈩?
    (smooth : ContMDiff IM 饾摌(鈩?Target) 鈭?Fout)
    (source : OriginalSignedIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis鈧€ metric coords chart law support r request room roomPos starts L鈧€ 伪鈧€ true) :
    OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (seeds:=seeds) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿)
      (terminalWidth:=terminalWidth) (blocks:=blocks) (names:=names) (rooms:=rooms)
      tensor basis鈧€ metric coords chart law support r request room roomPos starts L鈧€ 伪鈧€ := by
  obtain 鉄╯lot,member,states鉄?:= source
  refine 鉄╯lot,member,?_鉄?
  intro centers
  obtain 鉄╯mall,budget,bounds,zero,same,reference,atPoint鉄?:= states centers
  refine 鉄╯mall,budget,bounds,zero,same,reference,?_鉄?
  intro x
  obtain 鉄▂,coordinates,hx,atState鉄?:= atPoint x
  refine 鉄▂,coordinates,hx,?_鉄?
  intro stage state standard amplitude entered low
  obtain 鉄╝nalyticHere,ranked鉄?:= atState stage state standard amplitude entered low
  refine 鉄╝nalyticHere,?_鉄?
  exact reached_finite_normal_mean_prices_all (names:=names) (rooms:=rooms)
    (width:=width) (pulseWidth:=pulseWidth) (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (蟿:=蟿) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) basis鈧€ metric positive coords chart preferred
    law support r (slot x) centers (starts (rooms.chart (slot x)) (centers (rooms.chart (slot x))))
    small stage state L鈧€ 伪鈧€ room smooth analyticHere x hx y coordinates ranked.1 ranked.2

end NormalMeanConsumer

/-- The metric start and every signed comparison state share one literal
terminal map. The fixed seed and last-width ceiling precede all requests
for a smaller base width. -/
def OriginalSignedMetricHistory
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model) (chart : 芦喂禄鈫扢)
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r L鈧€ 伪鈧€ : 鈩? (shapeOrder G : 鈩? (charge fund bill : 鈩?
    (hist : 芦喂禄鈫扝istoryPrices) (fees : 芦喂禄鈫扚undedShapeCaps)
    (held 蟿 : 鈩? (t : Fin (bCount+1)鈫掆劃) (A fee 畏 : 鈩? (u : M鈫扐mb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u)
    (requireRank : Bool := false) : Prop :=
  0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?
  鈭?seeds : seedBank held u pl,鈭?last>(0:鈩?,鈭€ bound>(0:鈩?,
    鈭?base : Installation.FiniteInstallationFamily.Scale,(base:鈩?鈮ound 鈭?(base:鈩?鈮? 鈭?(base:鈩?鈮ast/2 鈭?
      RawHorizontalNativeTables atlas g鈧€ ((debit held 蟿 t).family A) u
        (A*totalRatio 蟿 t) (installedQuarticAmplitude atlas blocks analytic guard hg) (blocks.block 0).grade base 鈭?
      鈭?(width : Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(鈭€ k,(width k:鈩?鈮ase) 鈭?
        (p:鈩?鈮ase 鈭?(e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h鈧?=h鈧? (blocks:=blocks) (analytic:=analytic) (h伪:=h伪)
            (guard:=guard) (hg:=hg) (fun x => s 鈥?height x) cb db F e (A*totalRatio 蟿 t) 鈭?
          OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (blocks.block 1).grade (blocks.block 0).蔚 (installedQuarticAmplitude atlas blocks analytic guard hg) 鈭?
          鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks analytic guard hg / 4)/((bCount:鈩?+2) 鈭?
          鈭?starts : 芦喂禄鈫扢odel鈫扺indow (Register n) (physicalTerminalLabels (debit held 蟿 t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (鈭€ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) 鈭?
            OriginalSignedIteration (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (蟿:=蟿) (blocks:=blocks)
              tensor basis鈧€ metric coords chart law support r analytic guard hg starts L鈧€ 伪鈧€ requireRank


include hh in
/-- Every smaller-width request keeps the same purchased seed and one
terminal map. Its embedded metric entrance and actual normal-mean
iteration are obtained from that map, with its original funded windows. -/
theorem OriginalSignedMetricHistory.normal_mean_starts
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (positive : 鈭€ v:Fibre,v鈮?鈫?<metric v v) (coords : Basis (Fin n) 鈩?Model)
    (chart : 芦喂禄鈫扢) (preferred : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r L鈧€ 伪鈧€ : 鈩? (shapeOrder G : 鈩? (charge fund bill : 鈩?
    (hist : 芦喂禄鈫扝istoryPrices) (fees : 芦喂禄鈫扚undedShapeCaps)
    (held 蟿 : 鈩? (t : Fin (bCount+1)鈫掆劃) (A fee 畏 : 鈩? (u : M鈫扐mb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u)
    (source : OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis鈧€ metric coords chart law support r L鈧€ 伪鈧€ shapeOrder G charge fund bill
      hist fees held 蟿 t A fee 畏 u pl true) :
    0<A*totalRatio 蟿 t 鈭?A*totalRatio 蟿 t鈮? 鈭?
    鈭?seeds : seedBank held u pl,鈭?last>(0:鈩?,鈭€ bound>(0:鈩?,
      鈭?(width : Fin bCount鈫扞nstallation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),(鈭€ k,(width k:鈩?鈮ound) 鈭?
        (p:鈩?鈮ound 鈭?(e:鈩?鈮 鈭?(e:鈩?/(p:鈩?=蟿 鈭?(e:鈩?<last 鈭?
        let trajectory := realize (n:=n) (recipe held) (col held u pl)
          (referenceGraph u physicalHeight s) width (fun k => A*prefixRatio t k.castSucc) p (A*(pulseR t))
        鈭?runDoors : 鈭€ k鈮Count,ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
          let F := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed)
            (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t)
            (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          EmbeddedMetricStart (g:=g) (h鈧?=h鈧? (blocks:=blocks) (analytic:=analytic) (h伪:=h伪)
            (guard:=guard) (hg:=hg) (fun x => s 鈥?height x) cb db F e (A*totalRatio 蟿 t) 鈭?
          鈭?savedCap : 鈩?savedCap鈮は刕2*(installedQuarticAmplitude atlas blocks analytic guard hg / 4)/((bCount:鈩?+2) 鈭?
          鈭?starts : 芦喂禄鈫扢odel鈫扺indow (Register n) (physicalTerminalLabels (debit held 蟿 t))
            (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),
            (鈭€ i center,FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t)
              (strength:=held) (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=savedCap) (蟿:=蟿)
              i center (starts i center) shapeOrder (hist i) (fees i) bill) 鈭?
            OriginalNormalMeanIteration (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
              (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t) (strength:=held)
              (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=savedCap) (蟿:=蟿) (blocks:=blocks) (names:=names) (rooms:=rooms)
              tensor basis鈧€ metric coords chart law support r analytic guard hg starts L鈧€ 伪鈧€ := by
  obtain 鉄ㄎ紁os,渭one,seeds,last,lastPos,buy鉄?:= source
  refine 鉄ㄎ紁os,渭one,seeds,last,lastPos,?_鉄?
  intro bound boundPos
  obtain 鉄╞ase,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,installed,first,savedCap,savedBound,starts,windows,nodes鉄?:= buy bound boundPos
  refine 鉄╳idth,p,e,(fun k => (widthBound k).trans within),pulseBound.trans within,
    terminalBound,ratio,terminalLast,runDoors,installed,savedCap,savedBound,starts,windows,?_鉄?
  exact OriginalSignedIteration.normal_mean_iteration
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (蟿:=蟿) (blocks:=blocks) (names:=names) (rooms:=rooms)
    tensor basis鈧€ metric positive coords chart preferred law support r analytic guard hg starts
    L鈧€ 伪鈧€ installed.1 nodes


include hh in
/-- Spend the already selected absolute width once. The correction
entrance, retained height, reference windows and signed iteration all
come from the projection doors and starts of this same terminal run. -/
theorem PricedMeasuredTerminalHistory.signed_metric_history
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (smooth : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (chart : 芦喂禄鈫扢) (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r tol : 鈩? (fits : tol鈮)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart r tol)
    (supports : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M 鈫?Type _) := 鉄╣.toRiemannianMetric鉄?
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L鈧€ 伪鈧€ cap鈧?axisPrice initialPrice : 鈩? (shapeOrder G : 鈩?
    (charge fund upper lower stages column bill : 鈩? (hist : 芦喂禄鈫扝istoryPrices) (fees : 芦喂禄鈫扚undedShapeCaps)
    (held 蟿 : 鈩? (t : Fin (bCount+1)鈫掆劃) (A fee 畏 : 鈩? (u : M鈫扐mb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u)
    (heldLarge : 1鈮eld) (渭pos : 0<A*totalRatio 蟿 t) (渭one : A*totalRatio 蟿 t鈮?)
    (guarded : guard鈮ap鈧? (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap鈧?
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis鈧€ href imm solve hd hflag hsite smooth chart charts tol
      tol L鈧€ 伪鈧€ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held 蟿 t A fee 畏 u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis鈧€ metric coords chart law support r L鈧€ 伪鈧€ shapeOrder G charge fund bill
      hist fees held 蟿 t A fee 畏 u pl := by
  obtain 鉄╯eeds,last,lastPos,buy鉄?:= source
  refine 鉄ㄎ紁os,渭one,seeds,last,lastPos,?_鉄?
  intro bound positive
  obtain 鉄╞ase,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run鉄?:= buy bound positive
  obtain 鉄╮unDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes鉄?:=
    MeasuredTerminalRun.signed_iteration_with_height
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (畏:=畏) (u:=u) (蟿:=蟿)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis鈧€ metric coords href solve heldLarge range蠂 marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance supports mass analytic h伪 guard hg
      L鈧€ 伪鈧€ cap鈧?axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base 渭pos 渭one guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (h伪:=h伪) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine 鉄╞ase,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes鉄?
  simpa only [originalMeasuredTerminalMap] using installed

include hh in
/-- The same terminal map carries its embedded metric start and full
physical row rank at every protected smoothed iteration state. The rank
allowance is paid before the common width; no frame or map is reselected. -/
theorem PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (smooth : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (chart : 芦喂禄鈫扢) (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r tol : 鈩? (fits : tol鈮)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis鈧€ chart tol)
    (supports : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M 鈫?Type _) := 鉄╣.toRiemannianMetric鉄?
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (L鈧€ 伪鈧€ cap鈧?axisPrice initialPrice : 鈩? (shapeOrder G : 鈩?
    (charge fund upper lower stages column bill : 鈩? (hist : 芦喂禄鈫扝istoryPrices) (fees : 芦喂禄鈫扚undedShapeCaps)
    (held 蟿 : 鈩? (t : Fin (bCount+1)鈫掆劃) (A fee 畏 : 鈩? (u : M鈫扐mb)
    (pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u)
    (heldLarge : 1鈮eld) (渭pos : 0<A*totalRatio 蟿 t) (渭one : A*totalRatio 蟿 t鈮?)
    (guarded : guard鈮ap鈧? (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap鈧?
    (source : PricedMeasuredTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis鈧€ href imm solve hd hflag hsite smooth chart charts tol
      tol L鈧€ 伪鈧€ axisPrice initialPrice shapeOrder G charge fund upper lower stages column bill
      hist fees held 蟿 t A fee 畏 u pl) :
    OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (h伪:=h伪) (guard:=guard) (hg:=hg) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis鈧€ metric coords chart law support r L鈧€ 伪鈧€ shapeOrder G charge fund bill
      hist fees held 蟿 t A fee 畏 u pl true := by
  obtain 鉄╯eeds,last,lastPos,buy鉄?:= source
  refine 鉄ㄎ紁os,渭one,seeds,last,lastPos,?_鉄?
  intro bound positive
  obtain 鉄╞ase,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,allFees,run鉄?:= buy bound positive
  obtain 鉄╮unDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,nodes鉄?:=
    MeasuredTerminalRun.full_rank_signed_iteration
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms)
      (schedule:=t) (pl:=pl) (chosenSeeds:=seeds) (tensor:=tensor)
      (strength:=held) (A:=A) (price:=fee) (畏:=畏) (u:=u) (蟿:=蟿)
      (charge:=charge) (fund:=fund) (width:=width) (pulseWidth:=p) (terminalWidth:=e)
      basis鈧€ metric coords href solve heldLarge range蠂 marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass analytic h伪 guard hg
      L鈧€ 伪鈧€ cap鈧?axisPrice initialPrice shapeOrder G upper lower stages column bill hist fees
      base 渭pos 渭one guarded early run allFees
  have installed := OriginalInstalledHeight.measured_embedded_start
    (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ord t) (rp:=pulseR t) (rt:=totalRatio 蟿 t) (strength:=held)
    (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=runDoors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (h伪:=h伪) (guard:=guard) (hg:=hg)
    entrance heightOk hdist
  refine 鉄╞ase,within,one,halfLast,tables,width,p,e,widthBound,pulseBound,terminalBound,
    ratio,terminalLast,runDoors,?_,first,savedCap,savedBound,starts,windows,nodes鉄?
  simpa only [originalMeasuredTerminalMap] using installed


/-- A single paid program yields arbitrary smaller terminal widths, while
the final map supplies the metric entrance and the full signed row geometry
for every protected correction state. All choices precede the amplitudes. -/
def OriginalFullRankMetricProgram
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model) (chart : 芦喂禄鈫扢)
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r : 鈩? (shapeOrder : 鈩? : Prop :=
  鈭?L鈧€ 伪鈧€ radius : 鈩?0<L鈧€ 鈭?0<伪鈧€ 鈭?0<radius 鈭?radius鈮? 鈭?
    鈭€ room : 鈩?鈭€ roomPos : 0<room,room鈮adius 鈫?鈭€ comparison velocity : 鈩曗啋鈩濃墺0,
    鈭?chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity 鈭?
    鈭?mc : 鈩?鈭?mcPos : 0<mc,WeightMetricAllowance g atlas mc 鈭?
    鈭€ request : 鈩曗啋鈩?鈭€ req : 鈭€ j,0<request j,
      let initial := weightInitialAllowance request mc
      let hp := weightInitialAllowance_pos req mcPos
      let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
      鈭?collar : PrefixChartCollars atlas bCount,
      鈭?regions : FundedPolarChartCover atlas collar (referencePolarPatch f),
      鈭?charge>(0:鈩?,鈭?minimum鈮?1:鈩?,鈭€ held鈮inimum,
      鈭?fund>(0:鈩?,鈭?hist : 芦喂禄鈫扝istoryPrices,鈭?fees : 芦喂禄鈫扚undedShapeCaps,鈭?bill鈮?0:鈩?,
      鈭€ ratioCap>(0:鈩?,鈭€ amplitudeCap>(0:鈩?,
      鈭?蟿鈭圛oc (0:鈩? 1,蟿鈮atioCap 鈭?鈭?t : Fin (bCount+1)鈫掆劃,(鈭€ i,t i鈭圛oc (0:鈩? 1) 鈭?
      鈭?maxA>(0:鈩?,maxA鈮mplitudeCap 鈭?maxA鈮? 鈭?鈭?fee>(0:鈩?,
      鈭€ A鈭圛oo (0:鈩? maxA,鈭?畏鈭圛oc (0:鈩? (1/4),鈭?u : M鈫扐mb,
      鈭?pl : OriginalGraphAt g鈧€ g h鈧?height s dist cb db lim f ((debit held 蟿 t).family A) A fee 畏 u,
        OriginalSignedMetricHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
          (h伪:=hp) (guard:=room) (hg:=roomPos) (U:=collar) (names:=names) (rooms:=regions)
          tensor basis鈧€ metric coords chart law support r L鈧€ 伪鈧€ shapeOrder G charge fund bill
          hist fees held 蟿 t A fee 畏 u pl true

include hh in
/-- Consume the actual purchased width histories. The upper amplitude is
capped before selecting its value, so the same terminal amplitude is positive
and at most one without choosing a different graph or installation. -/
theorem MeasuredShapePurchase.full_rank_signed_metric_program
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (coords : Basis (Fin n) 鈩?Model)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (rot : OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B imm q)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (smooth : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(weight h))
    (chart : 芦喂禄鈫扢) (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Measure (NativeMarkSource 96 k))
    (support : (i : 芦喂禄) 鈫?(signedShell basis鈧€ chart i) 鈫?鈭€ k,Set (NativeMarkSource 96 k))
    (r tol : 鈩? (tolPos : 0<tol) (fits : tol鈮)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis鈧€ chart r tol)
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (g:=g)
      (fields:=fields) tensor basis鈧€ chart tol)
    (supports : 鈭€ i w k,IsCompact (support i w k))
    (mass : 鈭€ i w k,0<law i w k (support i w k))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M 鈫?Type _) := 鉄╣.toRiemannianMetric鉄?
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (shapeOrder : 鈩?
    (purchase : MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor tol shapeOrder) :
    OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis鈧€ metric coords chart law support r shapeOrder := by
  obtain 鉄╛,cap鈧?pos鈧?one鈧?early,L鈧€,伪鈧€,radius,hL,h伪,hr,unit,guarded,elect鉄?:=
    MeasuredShapePurchase.purchase_terminal_widths_observed (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor basis鈧€ href imm solve hd hflag hsite smooth chart charts tol tolPos tol shapeOrder purchase
  refine 鉄↙鈧€,伪鈧€,radius,hL,h伪,hr,unit,?_鉄?
  intro room roomPos cap comparison velocity
  obtain 鉄╟hosen,quartic,mc,mcPos,metricPaid,atRequest鉄?:= elect room roomPos cap comparison velocity
  refine 鉄╟hosen,quartic,mc,mcPos,metricPaid,?_鉄?
  intro request req
  let initial := weightInitialAllowance request mc
  let hp := weightInitialAllowance_pos req mcPos
  let G := max (shapeOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  obtain 鉄╟ollar,regions,charge,hcharge,minimum,hmin,atHeld鉄?:= atRequest request req
  refine 鉄╟ollar,regions,charge,hcharge,minimum,hmin,?_鉄?
  intro held large
  obtain 鉄╝xis,haxis,initialPrice,hfirst,upper,lower,hl,stages,hstages,column,hcolumn,
    fund,hfund,hist,fees,bill,hbill,pick鉄?:= atHeld held large
  refine 鉄╢und,hfund,hist,fees,bill,hbill,?_鉄?
  intro ratioCap hRatio amplitudeCap hAmplitude
  obtain 鉄ㄏ?h蟿,below,_,t,ht,maxA,hmax,within,fee,hfee,atA鉄?:=
    pick ratioCap hRatio (min amplitudeCap 1) (lt_min hAmplitude zero_lt_one)
  have maxOne : maxA鈮? := within.trans (min_le_right _ _)
  refine 鉄ㄏ?h蟿,below,t,ht,maxA,hmax,within.trans (min_le_left _ _),maxOne,fee,hfee,?_鉄?
  intro A hA
  obtain 鉄ㄎ?h畏,u,pl,paid鉄?:= atA A hA
  have positiveRatio : 0<totalRatio 蟿 t := by
    change 0<蟿*(鈭?i,t i)
    exact mul_pos h蟿.1 (Finset.prod_pos fun i _ => (ht i).1)
  have unitRatio : totalRatio 蟿 t鈮? := by
    change 蟿*(鈭?i,t i)鈮?
    exact (mul_le_of_le_one_right h蟿.1.le
      (Finset.prod_le_one鈧€ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans h蟿.2
  have 渭pos : 0<A*totalRatio 蟿 t := mul_pos hA.1 positiveRatio
  have 渭one : A*totalRatio 蟿 t鈮? :=
    (mul_le_of_le_one_right hA.1.le unitRatio).trans (hA.2.le.trans maxOne)
  refine 鉄ㄎ?h畏,u,pl,?_鉄?
  exact PricedMeasuredTerminalHistory.full_rank_signed_metric_history
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=chosen) (analytic:=initial) (h伪:=hp) (guard:=room) (hg:=roomPos)
    (U:=collar) (names:=names) (rooms:=regions) tensor basis鈧€ metric coords href imm solve range蠂
    marked rad geom rot hd hflag hsite smooth chart charts law support r tol fits book allowance
    rankBought supports mass hdist L鈧€ 伪鈧€ cap鈧?axis initialPrice shapeOrder G charge fund upper lower
    stages column bill hist fees held 蟿 t A fee 畏 u pl (hmin.trans large) 渭pos 渭one (cap.trans guarded) early paid


open scoped Matrix.Norms.Elementwise

include hh in
/-- The original preferred Gaussian election supplies the orbit book, the
kernel recovery and full row rank at one common positive tolerance. Haar
measure and the compact unit sampling balls are fixed here, before any
terminal width or amplitude. No late normal frame is an extra input. -/
theorem PreferredMeasuredGaussianProgram.full_rank_metric_program
    (basis鈧€ : Basis (Fin n) 鈩?Model) (metric : Fibre鈮僉[鈩漖 StrongDual 鈩?Fibre)
    (positive : 鈭€ v : Fibre,v鈮?鈫?<metric v v) (coords : Basis (Fin n) 鈩?Model)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (chart : 芦喂禄鈫扢) (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M 鈫?Type _) := 鉄╣.toRiemannianMetric鉄?
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis鈧€) (芦D禄:=芦D禄)
      (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃) (d:=d) (ds:=ds) (蔚:=蔚) (未:=未)
      (C:=C) (code:=code) (g:=g) (g鈧€:=g鈧€) (h鈧?=h鈧? (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (蠂:=蠂) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      tensor chart charts imm) :
    鈭?B' : M脳鈩濃啋Arr,
    鈭?live : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f:=f) order鈧?radius鈧?B',
    鈭?p鈭圡etric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code order鈧?radius鈧?B' imm p 鈭?
      OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      (鈭€ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) 鈭?
      OriginalGaussianReads (芦D禄:=芦D禄) (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃)
        (d:=d) (ds:=ds) (蔚:=蔚) (未:=未) (C:=C) (code:=code) (seed:=seed) (蠂:=蠂)
        (weight:=weight) (weak:=weak) (fields:=fields) live p 鈭?
      MaterialPairRegular z (f:=f) order鈧?radius鈧?B' p 鈭?
      OriginalSignedComplexCharts basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      鈭?r>(0:鈩?,鈭€ shapeOrder : 鈩?1鈮hapeOrder 鈫?
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
          tensor basis鈧€ metric coords chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  obtain 鉄‥,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus鉄?:= program
  obtain 鉄╮awRadius,魏,jets,total,geometry,hr,h魏,hjets,htotal,hgeometry,chartRooms,purchase鉄?:= menus 1
  obtain 鉄╮,rPos,tol,tolPos,fits,book,allowance,rankBought鉄?:=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=live) (q:=p) (seed:=seed) (fields:=fields)
      basis鈧€ href imm old regular 1 rawRadius 魏 jets total geometry hr.le h魏.le chart charts
      chartRooms geom fields.1 rawSmooth hd hflag hsite solve.2.1 metric positive coords
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ _ => inferInstance)
      (fun _ _ k => nativeSamplingUnitBall k) (fun _ _ k => nativeSamplingUnitBall_compact k)
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,?_鉄?
  intro shapeOrder high
  exact MeasuredShapePurchase.full_rank_signed_metric_program
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names)
    tensor basis鈧€ metric coords href imm solve range蠂 marked rad geom rotation hd hflag hsite fields.1
    chart charts (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k => nativeSamplingUnitBall k) r tol tolPos fits book allowance rankBought
    (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume) hdist shapeOrder (purchase tol tolPos shapeOrder high)


include hh in
/-- The critical register fixes the material tensor, output names and
positive coordinate metric. The complete original matrix rows and the
signed metric histories are properties of the same returned rotation. -/
theorem RegisteredPreferredGaussianProgram.full_rank_metric_program
    (basis鈧€ : Basis (Fin n) 鈩?Model)
    (href : ContMDiff IM 饾摌(鈩?Amb) 鈭?f)
    (imm : 鈭€ x,Injective (mfderiv IM 饾摌(鈩?Amb) f x))
    (solve : SignedSolvedAt 芦D禄 raw z m 蟻 胃 d ds 未 C code 蔚)
    (range蠂 : 鈭€ h,Set.range (蠂 h)鈯咺cc 0 1)
    (marked : 鈭€ h,tsupport (d h)鈯唅nterior {x | 蠂 h x=1})
    (rad : 鈩? (geom : ElectedPulseGeometry 芦D禄 raw z seed m 蟻 sf 胃 d ds 蔚 未 C code basis鈧€ g weight rad)
    (hd : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(d h))
    (hflag : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(sf h))
    (hsite : 鈭€ h,ContMDiff IM 饾摌(鈩?鈩? 鈭?(ds h))
    (chart : 芦喂禄鈫扢) (charts : 鈭€ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hdist : letI : RiemannianBundle (TangentSpace IM : M 鈫?Type _) := 鉄╣.toRiemannianMetric鉄?
      dist=(fun x y : M => (riemannianEDist IM x y).toReal))
    (program : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis鈧€) (芦D禄:=芦D禄)
      (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃) (d:=d) (ds:=ds) (蔚:=蔚) (未:=未)
      (C:=C) (code:=code) (g:=g) (g鈧€:=g鈧€) (h鈧?=h鈧? (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (蠂:=蠂) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) chart charts imm) :
    鈭?B' : M脳鈩濃啋Arr,
    鈭?live : NativePhysicalSprayAt 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code (f:=f) order鈧?radius鈧?B',
    鈭?p鈭圡etric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 蔚 未 C code order鈧?radius鈧?B' imm p 鈭?
      OriginalFourRotation basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      (鈭€ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) 鈭?
      OriginalGaussianReads (芦D禄:=芦D禄) (raw:=raw) (z:=z) (m:=m) (蟻:=蟻) (sf:=sf) (胃:=胃)
        (d:=d) (ds:=ds) (蔚:=蔚) (未:=未) (C:=C) (code:=code) (seed:=seed) (蠂:=蠂)
        (weight:=weight) (weak:=weak) (fields:=fields) live p 鈭?
      MaterialPairRegular z (f:=f) order鈧?radius鈧?B' p 鈭?
      OriginalSignedComplexCharts basis鈧€ 芦D禄 raw z m 蟻 sf 胃 d ds 未 C code 蔚 order鈧?radius鈧?B' imm p 鈭?
      (鈭€ (pulse : M鈫扞cc lower鈧?upper鈧? (x : M) (angle : Angles)
        (frame : CriticalEmbedding.E ((2*n-1)-n)鈮冣倵岬鈩漖Nrm x) (c : M)
        (src : x鈭?extChartAt IM c).source),
        OriginalCriticalPacketRows (b:=basis鈧€) (芦D禄:=芦D禄) (raw:=raw) (z:=z) (m:=m) (蟻:=蟻)
          (sf:=sf) (胃:=胃) (d:=d) (ds:=ds) (蔚:=蔚) (未:=未) (C:=C) (code:=code)
          (B:=B') (q:=p) (spray:=live) pulse x angle frame src) 鈭?
      鈭?r>(0:鈩?,鈭€ shapeOrder : 鈩?1鈮hapeOrder 鈫?
        OriginalFullRankMetricProgram (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
          (names:=inventoryMeasuredRowNames 芦D禄) (registeredMaterialTensor n) basis鈧€
          (registeredStressCoordinateMetric n) basis鈧€ chart
          (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (fun _ _ k => nativeSamplingUnitBall k) r shapeOrder := by
  have preferred := RegisteredPreferredGaussianProgram.to_preferred
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) chart charts imm program
  obtain 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,r,rPos,menus鉄?:=
    PreferredMeasuredGaussianProgram.full_rank_metric_program
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames 芦D禄) (registeredMaterialTensor n)
      basis鈧€ (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      basis鈧€ href imm solve range蠂 marked rad geom hd hflag hsite chart charts hdist preferred
  refine 鉄˙',live,p,hp,regular,rotation,unit,reads,pair,complex,?_,r,rPos,menus鉄?
  intro pulse x angle frame center src
  exact ElectedPulseGeometry.complete_registered_rows (spray:=live) imm rad geom rotation
    pulse x angle frame src

end SignedMetricHistory



/-- The endpoint reserve is chosen before the physical blocks. The caller
then supplies the exact observed family already used by the installation;
the endpoint does not elect a second family with merely equal prices. -/
def ObservedFixedQuarticEndpoint (metric auxiliary : Reference.Draft.Metric n M)
    (A鈧€ : BufferedScalarAtlas 芦喂禄 n M) (price鈧€ : 鈩? : Prop :=
  鈭€ {a : 鈩晑 (P : Target鈫扡[鈩漖 CriticalEmbedding.E a) {cb鈧€ db鈧€ : 鈩潁,0<cb鈧€ 鈫?0<db鈧€ 鈫?
    鈭?reserve : 鈩?0<reserve 鈭?(鈥朠鈥?price鈧€)*reserve<cb鈧€ 鈭?
      2*((鈥朠鈥?price鈧€)*reserve)<db鈧€ 鈭?
      鈭€ comparison velocity : 鈩曗啋鈩濃墺0,鈭€ chosen : PhysicalTransferBlocks A鈧€,
        ObservedQuarticBlockPrices chosen comparison velocity 鈫?
        鈭€ (room : 鈩? (roomPos : 0<room),room鈮eserve 鈫?
        鈭€ (budget 尾 : 鈩曗啋鈩?,(鈭€ j,0<budget j) 鈫?(鈭€ j,0鈮の?j) 鈫?
          (鈭€ j,2*尾 j鈮lockExponent j/4096) 鈫?
        鈭€ (F : M鈫扵arget),ContMDiff IM 饾摌(鈩?Target) 鈭?F 鈫?
        鈭€ (centers : 芦喂禄鈫扢odel) (scale : Installation.FiniteInstallationFamily.Scale) (small : (scale:鈩?鈮?)
          (amplitude : 鈩?,0<amplitude 鈫?amplitude鈮? 鈫?
        鈭€ (initial : 鈩? (positive : 0< initial) (unit : initial<1),
          let 蟽 := (scale:鈩?*amplitude
          let cap := finiteExitCap A鈧€ chosen budget room roomPos
          let first := PhysicalIterationState.first (n:=n) (M:=M) initial positive unit
          PhysicalIterationStandard A鈧€ centers scale small chosen.block metric F 蟽 0 first 鈫?
          initial鈮ap 0 鈫?
          QuarticReturnAvailable A鈧€ centers scale small chosen.block metric F 蟽 尾 cap room 鈫?
          letI : RiemannianBundle (TangentSpace IM : M鈫扵ype _) := 鉄╝uxiliary.toRiemannianMetric鉄?
          Reference.Draft.heightMargins (P 鈭?F)
            (fun x y : M => (riemannianEDist IM x y).toReal) cb鈧€ db鈧€ 鈫?
          FixedScaleQuarticResult A鈧€ chosen.block metric F centers scale small amplitude
            尾 cap room initial positive unit

/-- The local physical series theorem applies to the observed family that
was retained by the width purchase. Its finite producer and displayed
limit use exactly that family and the installed starting map. -/
theorem exists_observed_fixed_quartic_endpoint
    (metric auxiliary : Reference.Draft.Metric n M) (A鈧€ : BufferedScalarAtlas 芦喂禄 n M)
    (cutoff : 鈭€ i y,|A鈧€.cutoff i y|鈮?) :
    鈭?price鈧€ : 鈩?0<price鈧€ 鈭?ObservedFixedQuarticEndpoint metric auxiliary A鈧€ price鈧€ := by
  obtain 鉄╬rice鈧€,positive鈧€,uniform鉄?:=
    exists_uniform_local_physical_pair_series metric auxiliary A鈧€
  refine 鉄╬rice鈧€,positive鈧€,?_鉄?
  intro a P cb鈧€ db鈧€ positiveCb positiveDb
  obtain 鉄╮eserve,reservePos,chord,value,use鉄?:= uniform P positiveCb positiveDb
  refine 鉄╮eserve,reservePos,chord,value,?_鉄?
  intro comparison velocity chosen observed
  have grades := fun j => (observed.prices j).1
  have eps := fun j => (observed.prices j).2.1
  intro room roomPos inReserve budget 尾 budgetPos betaPos betaSmall F smooth centers scale small
    amplitude amplitudePos amplitudeOne initial positive unit 蟽 cap first standard entered producer
  letI : RiemannianBundle (TangentSpace IM : M鈫扵ype _) := 鉄╝uxiliary.toRiemannianMetric鉄?
  intro height
  let system := finiteExitSystem A鈧€ centers scale small chosen.block metric F 蟽 尾 cap room
  let adjusted := physicalUniformThreshold A鈧€ chosen.block budget room roomPos
  have continuation := finiteExitContinuation_of_quartic A鈧€ cutoff chosen grades eps
    centers scale small (observed.observe centers scale small) metric F smooth 蟽
    (mul_pos scale.property amplitudePos).ne' budget 尾 budgetPos betaPos betaSmall room roomPos producer
  have edges (j : 鈩? (p q : PhysicalIterationState (n:=n) (M:=M)) (op : system.raw j p q) :
      Nonempty (LocalPhysicalPairEdge A鈧€ (chosen.block j) metric F ((scale:鈩? 鈥?p.position)
        ((scale:鈩? 鈥?q.position) ((scale:鈩? 鈥?p.move q) j centers scale small amplitude
        p.amplitude (chosen.block j).velocityPrice (尾 j)) := by
    have increasing : (chosen.block j).grade鈮?chosen.block (j+1)).grade := by
      rw [grades j,grades (j+1)]
      exact physicalOutputGrade_mono j
    have paid := physicalPairBounds_of_finite_step A鈧€ metric centers scale small chosen.block F smooth
      amplitude amplitudePos 尾 cap room j p q increasing op
    exact 鉄╬hysicalPairEdge_of_finite_return op grades (eps j) (betaPos j) (betaSmall j) paid.1 paid.2鉄?
  have zero : system.position first=system.reference :=
    PhysicalIterationState.first_low A鈧€ centers scale initial positive unit
  have smoothZero : ContMDiff IM 饾摌(鈩?Target) 鈭?((scale:鈩? 鈥?first.position) := by
    change ContMDiff IM 饾摌(鈩?Target) 鈭?((scale:鈩? 鈥?(0:M鈫扵arget))
    rw [smul_zero]
    exact contMDiff_const
  have height鈧€ : Reference.Draft.heightMargins
      (fun x => P (installedPosition F ((scale:鈩? 鈥?first.position) amplitude x))
      (fun x y : M => (riemannianEDist IM x y).toReal) cb鈧€ db鈧€ := by
    have projected : (fun x : M => P (installedPosition F ((scale:鈩? 鈥?first.position) amplitude x)) =
        (P:Target鈫扖riticalEmbedding.E a) 鈭?F := by
      funext x
      simp only [first,PhysicalIterationState.first,Pi.smul_apply,Pi.zero_apply,
        smul_zero,installedPosition,add_zero,Function.comp_apply]
    rw [projected]
    exact height
  obtain 鉄╮un,limit鉄?:= use chosen (PhysicalIterationState (n:=n) (M:=M))
    (A鈧€.JetSpace centers scale 0 3 Target) room roomPos inReserve system adjusted 尾
    (fun j => (physicalUniformThreshold_spec A鈧€ chosen.block budget room roomPos budgetPos j).1)
    betaPos betaSmall centers scale small amplitude amplitudePos amplitudeOne first standard positive unit
    entered zero continuation F (fun p => (scale:鈩? 鈥?p.position) (fun _ p q => (scale:鈩? 鈥?p.move q)
    smooth smoothZero edges height鈧€
  refine 鉄╮un,?_鉄?
  rwa [physicalSeries_first_eq_installedQuarticSeries run F scale amplitude] at limit



/-- The installed metric entrance may be reused after the analytic tail
has been reduced. Equality at grade zero preserves the original initial
amplitude, while the endpoint receives the exact observed block family. -/
theorem ObservedFixedQuarticEndpoint.embedded_starts
    {price鈧€ : 鈩潁 (endpoint : ObservedFixedQuarticEndpoint g g atlas price鈧€)
    (height鈧€ : M鈫扖riticalEmbedding.E ((n - 2) * (n - 1) / 2)) (cb鈧€ db鈧€ : 鈩? (positiveCb : 0<cb鈧€) (positiveDb : 0<db鈧€) :
    鈭?reserve : 鈩?0<reserve 鈭?(鈥朿riticalHeightReadout n h鈧団€?price鈧€)*reserve<cb鈧€/2 鈭?
      2*((鈥朿riticalHeightReadout n h鈧団€?price鈧€)*reserve)<db鈧€/2 鈭?
      鈭€ comparison velocity : 鈩曗啋鈩濃墺0,鈭€ chosen : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices chosen comparison velocity 鈫?
        鈭€ (room : 鈩? (roomPos : 0<room),room鈮eserve 鈫?
        鈭€ (initial : 鈩曗啋鈩? (initialPos : 鈭€ j,0< initial j) (尾 : 鈩曗啋鈩?,
          (鈭€ j,0鈮の?j) 鈫?(鈭€ j,2*尾 j鈮lockExponent j/4096) 鈫?
        鈭€ (F : M鈫扵arget) (scale : Installation.FiniteInstallationFamily.Scale) (amplitude : 鈩?,0<amplitude 鈫?amplitude鈮? 鈫?
          EmbeddedMetricStart (g:=g) (h鈧?=h鈧? (blocks:=chosen) (analytic:=initial) (h伪:=initialPos)
            (guard:=room) (hg:=roomPos) height鈧€ cb鈧€ db鈧€ F scale amplitude 鈫?
        鈭€ (centers : 芦喂禄鈫扢odel) (small : (scale:鈩?鈮?) (budget : 鈩曗啋鈩?,
          (鈭€ j,0<budget j) 鈫?budget 0=initial 0 鈫?
          let h := installedQuarticAmplitude atlas chosen initial room roomPos
          let seed鈧€ := installedQuarticAmplitude_spec atlas chosen initial initialPos room roomPos
          let cap鈧€ := finiteExitCap atlas chosen budget room roomPos
          QuarticReturnAvailable atlas centers scale small chosen.block g F
            ((scale:鈩?*amplitude) 尾 cap鈧€ room 鈫?
          FixedScaleQuarticResult atlas chosen.block g F centers scale small amplitude 尾 cap鈧€
            room h seed鈧€.1 seed鈧€.2.1 := by
  obtain 鉄╮eserve,positive,chord,value,use鉄?:=
    endpoint (criticalHeightReadout n h鈧? (half_pos positiveCb) (half_pos positiveDb)
  refine 鉄╮eserve,positive,chord,value,?_鉄?
  intro comparison velocity chosen observed room roomPos fits initial initialPos 尾 betaPos betaSmall
    F scale amplitude amplitudePos amplitudeOne installed centers small budget budgetPos sameZero h seed鈧€ cap鈧€ producer
  obtain 鉄╯mooth,closed,height,finite,entrances鉄?:= installed
  obtain 鉄╫ldSmall,table,entered,elliptic,zero,low鉄?:= entrances centers
  have standard : PhysicalIterationStandard atlas centers scale small chosen.block g F
      ((scale:鈩?*amplitude) 0 (PhysicalIterationState.first h seed鈧€.1 seed鈧€.2.1) := entered.1
  have paid : h鈮ap鈧€ 0 := by
    change h鈮initeExitCap atlas chosen budget room roomPos 0
    rw [finiteExitCap_congr_at atlas chosen budget initial room roomPos 0 sameZero]
    exact entered.2.2.2.1
  exact use comparison velocity chosen observed room roomPos fits budget 尾 budgetPos betaPos betaSmall
    F smooth centers scale small amplitude amplitudePos amplitudeOne h seed鈧€.1 seed鈧€.2.1
    standard paid producer height


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

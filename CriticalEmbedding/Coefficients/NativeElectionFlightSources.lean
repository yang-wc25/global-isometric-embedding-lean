import CriticalEmbedding.Coefficients.NativeElectionSignedHistory
import CriticalEmbedding.Coefficients.NativeMeasuredSmoothedShape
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

/-! Modular slice `NativeElectionFlightSources` extracted from `NativeSmoothedShapeElection.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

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
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n / 20)
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Site" => RetainedSite n («D».beforePulse + 1)
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit ε ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
          width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
      (paidHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength
local notation "workAt" i:arg win:arg fund:arg rad:arg => withNativeTangentLift
  (carriedTerminalWindow
    (terminalFourierChartData
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      ((atlas.chart i).symm : Model → M))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) ((atlas.chart i).symm : Model → M))
    (fun y => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors ((atlas.chart i).symm y)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j ∘ ((atlas.chart i).symm : Model → M))
    (fun j => paidHistoryStrength «D» χ strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j ∘ ((atlas.chart i).symm : Model → M))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1) ∘ ((atlas.chart i).symm : Model → M))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      ((atlas.chart i).symm : Model → M) win fund rad))
local notation "ord" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φ" => solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names


section ActualMixedSource
open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace ℝ Sg] [FiniteDimensional ℝ Sg]
  (jt : Sg≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (base : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (metric : Sg≃L[ℝ] StrongDual ℝ Sg) (xy : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M)
variable (law : (i : «ι») → (nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (i : «ι») → (nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Sg qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (hits : OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) jt base metric xy chart law support r i x hx N y) :
    x∈originalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain ⟨_,v,ker,unit⟩ := actual_full_row_unit_stress base «D» jt g x hx names (N.row y) (N.onto y hy)
  obtain ⟨old,_,_,_,signs⟩ := hits v ker unit
  obtain ⟨R,wR,_⟩ := signs 1 (Or.inl rfl)
  obtain ⟨p,_,_,foot,a,t,_,_,_,_,eq⟩ := R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj=extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same ▸ foot

variable (fund cap τ : ℝ)
local notation "obsState" r:arg a:arg centers:arg start:arg small:arg stage:arg state:arg x:arg hx:arg y:arg =>
  OriginalNormalMeanState (hh:=hh) (seed:=seed) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.PreparedSpatialTables (site:=site) (i:=i) := by
  intro i site forcing
  obtain ⟨N,mat,hy,stress,met,_,_,_,hits,pay⟩ := reached
  have old := original_normal_mean_core_member (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
    (fields:=fields) (spray:=spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y∈CenteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm ▸ buys i old)
  have coord : centers i+(terminalWidth:ℝ) • y=extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain ⟨P,atRadius,same,sign⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i+(terminalWidth:ℝ) • t)
    forcing x hx coord pay
  refine ⟨N,mat,hy,stress,met,useSite,P,atRadius,same,sign,?_⟩
  exact P.prepare_spatial_tables (site:=site) (i:=i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,source⟩ :=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,?_⟩
  exact P.tables_of_prepared (site:=_) (i:=rooms.chart a) _ _ source


/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,_,same,sign,source⟩ :=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,same,sign,source⟩

/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v:Sg,v≠0→0<metric v v) (haar : ∀ i w k,(law i w k).IsAddHaarMeasure)
    (compact : ∀ i w k,IsCompact (support i w k)) (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (posRoom : 0<room) (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (iteration : OriginalNormalMeanIteration (hh:=hh) (seed:=seed) (place:=place) (doors:=doors)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      jt base metric xy chart law support r request room posRoom starts L₀ α₀) :
    ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧ ∀ centers : «ι»→Model,
    ∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤request k) ∧ budget 0=request 0 ∧
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom ∧
      ∀ stage (state:Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks request room posRoom →
        state.amplitude≤finiteExitCap atlas blocks budget room posRoom stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        ∀ (fine:ℝ) (hn:0≤fine) (hf:2*fine≤blockExponent stage/4096)
          (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
        (∀ _ : M,PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state) ∧
        Nonempty (∀ x : M,OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  classical
  obtain ⟨slot,retained,each⟩ := iteration
  refine ⟨slot,retained,?_⟩
  intro centers
  obtain ⟨small,budget,positive,zero,amplitude,reference,read⟩ := each centers
  refine ⟨small,budget,positive,zero,amplitude,reference,?_⟩
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
      Nonempty (OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain ⟨y,atPoint,hx,test⟩ := read x
    obtain ⟨analytic,reached⟩ := test stage state standard admitted entry low
    obtain ⟨N,mat,hy,tensor,met,_,P,sample,demand,_,a,ha,sub,signed,source,⟨W⟩⟩ :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
        (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    exact ⟨analytic,⟨{center:=y,normal:=N,material:=mat,inside:=hy,tensor_eq:=tensor,metric_eq:=met,
      packet:=P,sample_eq:=sample,forcing:=demand,radius:=a,positive:=ha,subset:=sub,signed:=signed,
      source:=source,haar:=fun j=>haar i (P.sheet j) (P.arity j),
      compact:=fun j=>compact i (P.sheet j) (P.arity j),ground:=W}⟩⟩
  exact ⟨fun x=>(localRooms x).1,⟨fun x=>(localRooms x).2.some⟩⟩

end ActualMixedSource







section PurchasedFlightSource
open scoped NNReal
open CriticalEmbedding.NewBatch09 _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Upgrade
  Convergence Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation "preparedᶠ" i:arg y:arg start:arg => alignNativeWindow ({start with t:=τ,eOld:=cap}:Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "fundedᶠ" i:arg y:arg start:arg => workAt i (preparedᶠ i y start) (fun _=>fund) (fun _=>pulseWidth)
local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "frameᶠ" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a ((atlas.chart i).symm : Model → M) (w).point
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
local notation "stampᶠ" c:arg e:arg x:arg => ((extChartAt IM c) x,centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x,
  nominalPulseRepresentative ((pulseWidth:ℝ)⁻¹*innerData.pulsePhase x))
local notation "kernelᶠ" e:arg x:arg => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
    incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
      (referenceGraph u physicalHeight s)
      (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
      (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
      (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)


/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i:«ι»} (key:anchors.Label i true) : ℝ :=
  let adr:=anchors.frozen key
  let sheet:=adr.haarSheet (registry:=book)
  let arity:=adr.haarArity (registry:=book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹

def OriginalTerminalTemplates.Anchors.productMassFee : ℝ :=
  anchors.productMassBase^(∑i:«ι»,Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1≤anchors.productMassBase ∧ ∀i,∀l:anchors.Label i true,
      anchors.anchorSheetMass l≤anchors.productMassBase ∧ (anchors.anchorSheetMass l)⁻¹≤anchors.productMassBase := by
  classical
  let weight:=fun (i:«ι») (l:anchors.Label i true)=>max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹
  have nn (i:«ι») (l:anchors.Label i true) : 0≤weight i l :=
    (ENNReal.toReal_nonneg : 0≤anchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i:«ι») : 0≤∑l,weight i l := Finset.sum_nonneg (fun l _=>nn i l)
  have total:0≤∑i:«ι»,∑l,weight i l:=Finset.sum_nonneg (fun i _=>each i)
  have cap:anchors.productMassBase=1+∑i:«ι»,∑l,weight i l:=rfl
  rw [cap]
  refine ⟨by linarith,?_⟩
  intro i l
  have one:=Finset.single_le_sum (f:=weight i) (fun l _=>nn i l) (Finset.mem_univ l)
  have two:=Finset.single_le_sum (f:=fun i=>∑l,weight i l) (fun i _=>each i) (Finset.mem_univ i)
  have bd:weight i l≤1+∑i:«ι»,∑l,weight i l:=by linarith
  exact ⟨(le_max_left _ _).trans bd,(le_max_right _ _).trans bd⟩

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1≤anchors.productMassFee :=
  one_le_pow₀ anchors.productMassBase_spec.1

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source)
    (stamp:HeldChartMark Model (n/20)) (ker:Set (Old x))
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {y:Model}
    {N:NormalMeanChart Vg qFrame F e σ} {packet:MaterialHaarRoom (laws i) (bodies i) N y}
    {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp ker frame packet angularScale)
    (haar:∀j,(laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ≤anchors.productMassFee ∧
      ∀j,(packet.density j:ℝ)≤anchors.productMassFee := by
  classical
  let mass:=fun j:Fin packet.count=>(laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j:Fin packet.count) : mass j=anchors.anchorSheetMass (menu.index j).val:=by
    dsimp only [mass,OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j,menu.arity_eq j]
  let base:=anchors.productMassBase
  have cap:=anchors.productMassBase_spec
  have bf (s:Finset (Fin packet.count)) (f:Fin packet.count→ℝ) (pos:∀j,0≤f j) (bd:∀j,f j≤base) :
      ∏j∈s,f j≤anchors.productMassFee:=by
    calc
      _ ≤ ∏_j∈s,base := Finset.prod_le_prod (fun j _=>pos j) (fun j _=>bd j)
      _ = base^s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using menu.count_uniform anchors hx stamp ker frame))
  obtain ⟨whole,scales⟩:=packet.product_masses haar compact
  refine ⟨whole.le.trans (bf Finset.univ mass (fun _=>ENNReal.toReal_nonneg) (fun j=>?_)),?_⟩
  · exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  · intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k=>(mass k)⁻¹)
      (fun _=>inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k=>?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

include hh rawSmooth in
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:stateᶠ) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m₁ returns) state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := fundedᶠ i (centers i) start
      let V := w₀.point ⁻¹' roomBaseᶠ a
      let w := workingShapeWindow w₀ V V
      let frame := frameᶠ a i w
      let f₀ := nativePosition (Fout ∘ ((atlas.chart i).symm : Model → M)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model → M)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
      let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) r xm,
        R.center=y ∧ R.radius=t/4 ∧ R.packet.window=Metric.ball y t ∧
        R.normal.row y=field y ∧ fderiv ℝ R.normal.row y=fderiv ℝ field y ∧
        Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site i ∧
        (∀ (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          8*state.amplitude^(x/2-par.β)≤R.radius) ∧
        ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
          (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
          ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
            (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
          W.domain=R.packet.window ∧ (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
          R.packet.PolynomialGaussianBounds r rate gaussianValue ∧
          (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
              (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀l,(R.packet.density l:ℝ)≤anchors.productMassFee) ∧
          R.active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              scalar (unit:ℝ) (keepFloor:=keepFloor)) ∧ R.ground.cut=physicalGroundCutoff n := by
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,chooseRaw⟩:=anchors.first_gaussian_material_and_coefficient_prices (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,hpJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,use⟩:=
    chooseRaw stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought
  have thresh:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) par.eta_pos hb
  refine ⟨pJ,hpJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold 32 par.η b),lt_min he thresh.1,?_⟩
  intro a ha centers start small state low standard highOrder exp paid i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» phase wavelength site t source
  have budget:=le_min_iff.mp paid
  let coarse:=blockExponent stage
  obtain ⟨ht,N,aff,stress,metN,val,der,P,window,original,graph,menu,receipt,W,observed,same,sign,rawJet,damping,joint,pricePlan⟩:=
    use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
      xm hx atChart atPoint nodes «near» par coarse par.η (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have size:(1+b)*Real.sqrt (state.amplitude^(coarse-2*par.β-2*par.η))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  rw [size] at ht window observed rawJet joint
  have chartBack:(site.chart i).symm y=xm:=by
    change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y)=xm
    exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y)) (charts i)).trans atPoint
  have sourceBall:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
    observed_flight_ball_source site chart charts buy i ht observed
  let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
    menu.radius original (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window sourceBall
    (fun z hz=>sign z (by rwa [same]))
  have cash:state.amplitude^par.η*32≤b:=by
    simpa only [one_mul,pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x:ℝ) (band:x=coarse ∨ x=coarse+2*par.β):8*state.amplitude^(x/2-par.β)≤t/4:=by
    have cmp:coarse≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]
    have smaller:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show coarse/2-par.β≤x/2-par.β by linarith)
    have prod:state.amplitude^(coarse/2-par.β-par.η)*state.amplitude^par.η=state.amplitude^(coarse/2-par.β):=by
      rw [←Real.rpow_add state.positive]
      congr 1
      ring
    have scaled:=mul_le_mul_of_nonneg_left cash
      (Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η))
    rw [←mul_assoc,prod] at scaled
    change 8*state.amplitude^(x/2-par.β)≤(1+b)*state.amplitude^(coarse/2-par.β-par.η)/4
    nlinarith only [scaled,smaller,Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η)]
  have collar:Metric.closedBall y (2*(t/4))⊆CenteredGaussianMenu.sourceInterior site i:=by
    rwa [show 2*(t/4)=t/2 by ring]
  have activeObs:room.active⊆site.obs i:=by
    intro z hz
    have inside:z∈Metric.closedBall y (2*t):=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius=>P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact ⟨room,rfl,rfl,window,val,der,collar,prices,menu,receipt,W,same,rawJet,earlyAt,joint,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact,activeObs,
    pricePlan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wavelength,rfl⟩

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧
          (∀J₀ o,∃positive:0<t/128,∀i:↥E₀.labels,
            WeightedJetBound J₀ (⟨t/128,positive⟩:{s:ℝ//0<s}) (site.obs o)
              ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
              (materialNativeAmplitudePrice atlas geometry J₀)) ∧
          (∀ (H₁:ReachedGaussianTarget R E₀) (order k:ℕ) (scalar₀:ℝ) (i:↥E₀.labels)
              (v:{s:ℝ//0<s}),(v:ℝ)≤2*t → ∀Z⊆(E₀.equation R i).domain,∀ targetFee:ℝ,
              WeightedJetBound J v Z (H₁.chartRead i) targetFee → ∀l:Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H₁.densityRead R E₀ order k scalar₀ i l)
                (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ Vg) n
                   (∑j:«ι»,Fintype.card (anchors.Label j true))
                   (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1)
                   (γ/2) (half_pos hγ) J*slow^J)*max ‖if k=0 then scalar₀ else 0‖ targetFee)) ∧
          (∀ xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4 ∧ (R xm).packet.window=Metric.ball (centersOn xm) t ∧
              (R xm).ground.cut=physicalGroundCutoff n) ∧
          (∀(order:ℕ) (x:ℝ),(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            Real.sqrt (state.amplitude^x)≤1 ∧ ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          (((blocks.block stage).grade=Checks.outputGrade (blockExponent stage)) →
            ∀ (order:ℕ) (i:↥E₀.labels),let N:=E₀.equation R i;let A:=E₀.cover R i;let G:=E₀.gaussian R order i
              let v:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              ForcingJet J v N.domain (N.domain∩site.obs (own i.val))
                (N.materialMeanDifference A (E₀.table R order i) site.demand scalar 0) (unit:ℝ) ∧
              ∀ (a:Fin (R i.val).packet.count) (z:N.domain),
                0<(E₀.sharedTargets R order scalar 0).intensities R E₀ 0 scalar i z
                  (G.labels z a).1 (G.labels z a).2) ∧
          ∀xm:M,let a:=slot xm;let i:=own xm;let y:=centersOn xm
            let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names)
              (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a (centers i) y
            let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
            ∃ hx:xm∈(extChartAt IM (chart i)).source,
              ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
                (kernelᶠ terminalWidth xm:Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j₀ ∘ chartTensorField (site.chart i) site.demand.val)) ∧
                ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                W.domain=(R xm).packet.window ∧ (∀ bslow:{u:ℝ//0<u},(bslow:ℝ)≤2*t →
                  ∀ Z⊆W.domain,WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue ∧
                (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
                  ∀l,((R xm).packet.density l:ℝ)≤anchors.productMassFee) ∧
                (R xm).active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    scalar (unit:ℝ) (keepFloor:=keepFloor)) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,chooseFirst⟩:=anchors.first_spatial_flight_program (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    chooseFirst stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  let exponent:=blockExponent stage/2-par.β-par.η
  have exponentPos:0<exponent:=by
    have coarse:=gaussian_flight_exponent par (x:=blockExponent stage) (loss:=par.η) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.η≤2*par.η)
    dsimp [exponent]
    linarith only [coarse,blockExponent_pos stage]
  have guardFee:=fixedSourceThreshold_spec (by positivity : 0≤1+b) exponentPos (by norm_num:0<(128:ℝ))
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold (1+b) exponent 128),lt_min he guardFee.1,?_⟩
  intro starts request guard hg initials signed
  obtain ⟨slot,hslot,states⟩:=signed
  refine ⟨slot,fun xm=>(hslot xm).1,?_⟩
  intro centers
  obtain ⟨small,caps,capsPos,capsZero,firstBudget,reference,points⟩:=states centers
  refine ⟨small,caps,capsPos,capsZero,firstBudget,reference,?_⟩
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under:state.amplitude≤entry:=paid.trans (min_le_left _ _)
  have tpos:0<t:=mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le:t≤128:=by
    have limit:=guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1+b) (by positivity) le_rfl
    change (1+b)*state.amplitude^exponent≤128
    simpa only [pow_one,one_mul,mul_one,mul_comm] using limit
  choose y coord hx reached using points
  let get (xm:M) :=
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(hslot xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by
      rw [coord xm]
      exact (hslot xm).2
    have info:=reached xm stage state standard amplitude withinBudget low
    have cols:=initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R:=fun xm:M=>(get xm).choose
  have report (xm:M):=(get xm).choose_spec
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R (t/128)
    (by positivity) (by linarith only [t_le]) (fun x=>by rw [(report x).2.1]; ring)
  refine ⟨y,R,E₀,kept,bumps,?_,?_,?_,?_,?_,?_⟩
  · intro J₀ o
    exact E₀.physical_amplitude_observer R (t/128) bumps small J₀ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  · intro H₁ order k scalar₀ i v fits Z inRoom targetFee target
    obtain ⟨_,_,_,_,_,_,_,menu,_,W,equals,rawPrice,_,_,_,_,_,_⟩:=report i.val
    let slots:=menu.slots anchors (hx i.val) _ _ _
    have legal:(E₀.equation R i).domain⊆W.domain:=by rw [equals]; exact (R i.val).subset
    have count: Fintype.card menu.active≤∑j:«ι»,Fintype.card (anchors.Label j true):=by
      have eqn:Fintype.card (Fin (Fintype.card ↥menu.active))=Fintype.card (Fin (R i.val).packet.count):=
        Fintype.card_congr slots
      simp only [Fintype.card_fin] at eqn
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H₁.densityRead_paid R E₀ order k scalar₀ i slots _ count _ (γ/2) (half_pos hγ) J v Z
      inRoom slow targetFee oneSlow (fun z hz=>W.cost z (legal hz))
      (fun z hz a u hu=>W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  · intro xm
    obtain ⟨center,rad,win,_,_,_,_,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨center,rad,win,cut⟩
  · intro order x band
    have lower:0<x:=by rcases band with h|h <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    have done:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    refine ⟨done,?_⟩
    intro i a
    have full:∀j:↥E₀.labels,Metric.closedBall (R j.val).center (2*(R j.val).radius)⊆
        CenteredGaussianMenu.sourceInterior site (own j.val):=fun j=>(report j.val).2.2.2.2.2.1
    obtain ⟨capEq,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept full i a
    have price:=((report i.val).2.2.2.2.2.2.1) x band
    have dLe:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      apply Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      linarith only [par.beta_pos]
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨done,dLe.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro grade order i N A G v
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report i.val
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have strictPrice:(R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit:ℝ):=by
      have bought:=pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        obtain ⟨f,c,fee'⟩:=bought h N' eqN subset labels obs A' G' pol' matched
        exact ⟨f,fun z hz a hs=>zero_lt_one.trans_le (c z hz a hs),fee'⟩
    have actual:=(R i.val).divided_material_price part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit:ℝ) strictPrice
    refine ⟨actual.1,?_⟩
    intro a z
    change 0<(A z).selected 0 scalar (N.readGlobalMeanTensor (E₀.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  · intro xm a i yy old fast
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨hx xm,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan⟩

include hh rawSmooth in
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (ratePos:0<rate) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      let count:=∑j:«ι»,Fintype.card (anchors.Label j true)
      let bound:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
      let joint:=(J.factorial:ℝ)*jointFee*(1+((J:ℝ)+1)*
        max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J
      ∃ tensorPrice≥0,
      let fee:=physicalSolvedSourcePrices atlas geometry j₀ J count
        (‖integerFeedbackStressRead j₀‖*tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (γ/2) slow scalar ratePos (half_pos hγ)
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
          (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧ (∀xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4) ∧
          (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          ∃ wpos:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,wpos⟩
          ∀order:ℕ,let targets:=E₀.sharedTargets R order scalar
          let G:=E₀.gaussian R order
          (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
            WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (targets k).chartRead i z) (fee k).1 ∧
            ∀a,WeightedJetBound (J-k) w O
              (fun z=>(w:ℝ)^k • (targets k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
          ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
            (1/2:ℝ)≤∑k:Fin(p+1),d^k.val*(targets k.val).intensities R E₀ k.val scalar i z
              ((G i).labels z a).1 ((G i).labels z a).2) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,program⟩:=
    anchors.first_spatial_partition (keepFloor:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
      hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
      hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
      geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    program stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow count bound joint
  obtain ⟨tensorPrice,tp,tensorLaw⟩:=exists_physicalMixedSite_demand_forcingJet_bound
    (κ:=ℕ⊕ℕ) atlas (blocks.block stage).grade J
  refine ⟨tensorPrice,tp,?_⟩
  intro fee
  have finances:=physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde:=physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine ⟨min entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1,?_⟩
  intro starts request guard hg initial run
  obtain ⟨slot,member,centersLaw⟩:=each starts request guard hg initial run
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,amount,reference,states⟩:=centersLaw centers
  refine ⟨small,caps,cp,cz,amount,reference,?_⟩
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry:=inEntry.trans (min_le_left _ _)
  have inPDE:state.amplitude≤physicalSharedDensityEntry par b atlas.radius fee J:=inEntry.trans (min_le_right _ _)
  have obsEntry:=(pde.2 _ state.positive inPDE).1
  have tailEntry:=inPDE.trans (min_le_right _ _)
  obtain ⟨y,R,E₀,kept,bumps,amplitude,sheets,geometry₀,bandAdmitted,strict,phys⟩:=
    states state standard amp exit low high exp oldEntry phase wavelength
  refine ⟨y,R,E₀,kept,bumps,fun xm=>⟨(geometry₀ xm).1,(geometry₀ xm).2.1⟩,
    fun order x band=>(bandAdmitted order x band).2,bumps.choose,?_⟩
  intro w order stages G
  let hx:=fun xm:M=>(phys xm).choose
  let menu:=fun xm:M=>(phys xm).choose_spec.choose
  let W:=fun xm:M=>(phys xm).choose_spec.choose_spec.2.choose
  have wr (xm:M):=(phys xm).choose_spec.choose_spec.2.choose_spec
  let slots:=fun i:↥E₀.labels=>(menu i.val).slots anchors (hx i.val) _ _ _
  let mN:=fun i:↥E₀.labels=>Fintype.card ↥((menu i.val).active)
  let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
  have within:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [bumps.choose]
  have wOne:(w:ℝ)≤1:=bumps.choose_spec.1
  have inWindow (i:↥E₀.labels):O i⊆(R i.val).packet.window:=(R i.val).subset
  have legal (i:↥E₀.labels):O i⊆(W i.val).domain:=by rw [(wr i.val).1]; exact inWindow i
  have nBound (i:↥E₀.labels):mN i≤count:=by
    have c:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at c
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i:↥E₀.labels):=(wr i.val).2
  have arms:=finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have source:∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice:=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i:↥E₀.labels):O i⊆site.obs (own i.val):=(report i).2.2.2.2.1
  have leading:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead j₀‖*tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (γ/2) slow
    ratePos anchors.productMassFee_one (half_pos hγ) oneSlow mN slots nBound
    (fun i=>(geometry₀ i.val).2.2.2) (fun i=>(report i).2.1)
    (fun i=>(report i).2.2.2.1.1) (fun i=>(report i).2.2.2.1.2)
    (fun i z hz=>(W i.val).cost z (legal i hz))
    (fun i z hz a u hu=>(W i.val).margin z (legal i hz) a u hu)
    (fun i=>(report i).1 w within (O i) (legal i))
    (fun i Z subset=>(report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid:∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (stages k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i) (fun z=>(w:ℝ)^k •
        (stages k).densityRead R E₀ order k scalar i a z) (fee k).2:=computed
  refine ⟨paid,?_⟩
  intro grade p plen
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(stages 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J _ scalar (unit:ℝ) ((report i).2.2.2.2.2 grade)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource






end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

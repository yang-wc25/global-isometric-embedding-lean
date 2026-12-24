import CriticalEmbedding.Coefficients.NativeMeasuredQuadraticInventory
import CriticalEmbedding.Coefficients.NativeMeasuredHessianTransport
import CriticalEmbedding.Coefficients.NativeElectionSmoothedHistory
import CriticalEmbedding.Coefficients.NativeElectionNormalMeanHistory
import CriticalEmbedding.Coefficients.NativeElectionQuarticEndpoint
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeMeasuredTerminalRun
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuotePrograms
import CriticalEmbedding.Coefficients.NativeMeasuredNormalCover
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

/-! Anchor masses, quoted fees and registered sheets can be fixed before the quartic iteration. -/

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

end PurchasedFlightSource

section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {A₀:book.Anchors δ₁ δpos δsmall}

/-- The slow material price paid at stage zero by the initial quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)

/-- The stage-zero joint coefficient price is selected by the initial material quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  (J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) : ℕ→ℝ×ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  let count:=∑j:«ι»,Fintype.card (A₀.Label j true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas 0 J) A₀.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- The two prices of the actual radial Gaussian parameters. The parameter
derivatives are taken on the original compact tuple domain before any room is selected. -/
def radialMaterialValueFee (n:ℕ) (r value:ℝ) : ℝ :=
  ((1+r)+(1+r)^n)*value

def radialMaterialJointFee (n J:ℕ) (r value joint:ℝ) : ℝ :=
  (J.factorial:ℝ)*(radial_gaussian_joint_price_before_rooms n J r value).choose*
    (1+((J:ℝ)+1)*max (1+r) joint)^J

/-- The density recursion on the first elected radial room. The positive
damping, sheet masses, linear template, convex margin and selected scalar
come from the same quote as the angular source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (A₀.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) A₀.productMassFee
    (radialMaterialJointFee n J r quote.gaussianValue joint) quote.λ
    (radialMaterialValueFee n r quote.gaussianValue) bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  physicalSharedDensityEntry par 32 atlas.radius
    (quote.radialStageSourceFees geometry 0 J quote.initialSlowFee quote.initialJointFee) J

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) :
    0<quote.initialRadialDensityEntry geometry par :=
  (physicalSharedDensityEntry_spec par 32 atlas.radius _ _ (by norm_num) atlas.radius_pos).1

/-- Stage-zero continuum Taylor fee from the very same selected scalar
and Gaussian quote. All inputs precede the analytic request. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) (p N:ℕ) : ℝ :=
  physicalPositivePrimaryPairFee atlas geometry p N (∑i:«ι»,Fintype.card (A₀.Label i true)) par
    A₀.productMassFee quote.initialJointFee quote.λ quote.gaussianValue
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ)
    (fun j=>(quote.solvedSourceFees geometry j).2)

/-- Keep the Hessian witnesses of the same finite book through the first
choice of correction prices and through the terminal window purchase. -/
def OriginalTerminalTemplates.Anchors.sampledBookPrices
    (A:book.Anchors δ₁ δpos δsmall) (quadratic:Bool) : Prop :=
  match quadratic with
  | false => A.PrepaidGaussianBounds 3
  | true => A.PrepaidGaussianBounds 3 ∧ ∀i side room,(book.template i side room).QuadraticWindows

theorem OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian {quadratic:Bool}
    (paid:A₀.sampledBookPrices quadratic) : A₀.PrepaidGaussianBounds 3 := by
  cases quadratic with
  | false => exact paid
  | true => exact paid.1

def OriginalMaterialQuoteSamplingAt (sampleAll:Bool) (radius tolerance:ℝ) (quadratic:Bool:=false) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.sampledBookPrices quadratic ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,∀ m₁:ℕ,
        ∃ quote:A.WeakMaterialQuote tolerance physical γ scalar m₁,quote.AngularStageLaw (anchors:=A) sampleAll

theorem OriginalAllStageQuotedGaussianSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) false r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same⟩:=buy m₁
  refine ⟨quote,?_⟩
  change A.AllStageMaterialLaw _ (γ/2) scalar
  rw [same]
  exact law

theorem OriginalFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) true r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

/-- The scalar and every angular quote belong to the same book that paid
the quadratic sublevel estimates, before any installed amplitude is requested. -/
theorem OriginalQuadraticFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) true r tol true := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,
    quotes,quadratics⟩:=sample
  obtain ⟨M,hM,law,buy⟩:=quotes
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,⟨cash,quadratics⟩,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

end InitialDensityPurchase

section FirstReachedDensity

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline _root_.CriticalEmbedding.Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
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
local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) anchors.productMassFee joint
    quote.λ quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,hλ,_⟩:=quote.numbers; exact hλ) (half_pos quote.margin_pos)

/-- Compute the price which must precede the initial or successor
amplitude. All derivative data in it belongs to the original quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let pos:0<quote.λ:=quote.numbers.2.2.2.2.2.2.2.2.1
  let mass:=anchors.productMassFee
  physicalPositivePrimaryPairFee atlas geometry p N count par mass joint quote.λ quote.gaussianValue
      pos (fun j=>(prices j).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      mass joint quote.λ quote.gaussianValue pos (fun j=>(prices j).2)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N:ℕ) (joint:ℝ) (prices:ℕ→ℝ×ℝ) : 1≤quote.spatialSourcePrice geometry par p N joint prices := by
  unfold OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
  dsimp only
  exact (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))

/-- Purchase a common two-band positive-width remainder threshold at a
fixed stage. Both the price and the physical chart scale are explicit. -/
theorem exists_fixed_positive_primary_entry (n stage:ℕ) (par:PhysicalFeedbackParameters n stage)
    (K tolerance:ℝ) (one:1≤K) (ht:0<tolerance) :
    let p:=nativeGridFeedbackDepth n stage-520
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→∀x:ℝ,
      (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      let d:=Real.sqrt (h^x)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      K*(d/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧ d≤w := by
  intro p
  let depth:=nativeGridFeedbackDepth n stage
  have returns:4<((depth:ℝ)+1)*(32*blockExponent stage/10000):=by
    have bought:=(nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin,Nat.cast_add,Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨entry,hEntry,entryOne,price⟩:=exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    (blockExponent_le stage) depth returns K (128/33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine ⟨entry,hEntry,entryOne,?_⟩
  intro h hh used x band d w
  have small:=used.trans entryOne
  have lower:blockExponent stage≤x:=by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw:0<w:=by dsimp only [w]; positivity
  have dn:0≤d:=Real.sqrt_nonneg _
  have base:d/w≤(128/33:ℝ)*h^(blockExponent stage/640):=by
    have hz:d=h^(x/2):=by
      rw [show d=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio:=(fixed_flight_scale_ratios (β:=par.β) hh small lower).1
    rw [show (blockExponent stage-2*(blockExponent stage/640))/2=
      blockExponent stage/2-blockExponent stage/640 by ring] at ratio
    rw [hz]
    calc
      h^(x/2)/w=(128/33:ℝ)*(h^(x/2)/h^(blockExponent stage/2-blockExponent stage/640)):=by
        dsimp only [w]
        field_simp [(Real.rpow_pos_of_pos hh (blockExponent stage/2-blockExponent stage/640)).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn:=div_nonneg dn hw.le
  have spent:=price h hh used (d/w) nn base
  have short:(d/w)^(p+1)≤1:=calc
    _≤K*(d/w)^(p+1):=le_mul_of_one_le_left (pow_nonneg nn _) one
    _≤min tolerance 1*h^(9/8:ℝ):=spent
    _≤1:=by
      have low:=mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9/8:ℝ))
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio:d/w≤1:=by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
  exact ⟨spent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio⟩

section RegisteredAddressPairs

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation "registeredValues" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation "registeredDerivatives" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)

/-- The angular covector of the actual addressed native sheet, before
multiplication by its independently sampled radial coordinate. -/
def OriginalTerminalTemplates.Address.directionAt {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (radius:ℝ) (u:NativeMarkSource 96 (a.haarArity (registry:=book))) :
    StrongDual ℝ Model :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  (T.source a.center.val).chart (1,cell.angle (rawAt,cell.sectionPoint rawAt+radius • u))

/-- Reindex the actual radial sheet into the live cell that controls the
complete material row on the entire selected window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.registered_radial_sheet
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius)
    (registered:menu.RegisteredRawWindow anchors hx stamp kernel frames) (j:Fin P.count) :
    let l:anchors.Label i true:=(menu.index j).val
    let fz:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions RegisteredOutput,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
      let live:=anchors.matched l observer member
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
          (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈P.window,let rawAt:=frozen_mean_jet N₁ (fz.mark,fz.action) z
          Surjective rawAt.2.1 ∧ _root_.Dist.dist rawAt ((live.mark,live.action),live.nominalJetPair book)<r ∧
          ∀t,let draw:=nativeRadialSourceSplit _ (read t).val
            draw.2=(nativeRadialSourceSplit _ t.val).2 ∧
            live.directionAt (book:=book) rawAt P.samplingRadius draw.1=
              fz.directionAt (book:=book) rawAt P.samplingRadius
                (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val) := by
  intro l fz
  obtain ⟨observer,member,close⟩:=registered j
  obtain ⟨read,law,split⟩:=menu.radial_source_angle anchors hx stamp kernel frames j
  refine ⟨observer,member,read,law,?_⟩
  intro z hz rawAt
  refine ⟨N₁.onto z (P.inDomain hz),close z hz,?_⟩
  intro t draw
  exact ⟨congrArg Prod.snd (split t),congrArg (fz.directionAt (book:=book) rawAt P.samplingRadius)
    (congrArg Prod.fst (split t))⟩


private theorem registered_address_membership {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r) :
    let T:=book.template i side a.room
    rawAt∈nativeRawCoverBody (outputOrbitShape (a.room.val.shape (registeredValues i)))
      (outputOrbitJet (a.room.val.jet (registeredDerivatives i))) (T.window a.center) r := by
  intro T
  let o:a.room.val.core ×ˢ orthogonalOutputActions RegisteredOutput:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨stem,operators⟩:=max_lt_iff.mp close
  obtain ⟨row,deriv⟩:=max_lt_iff.mp operators
  exact ⟨o,a.selected,stem.le,by simpa only [dist_eq_norm] using row.le,
    by simpa only [dist_eq_norm] using deriv.le⟩

theorem registered_address_continuous {i:«ι»} {side:Bool} (a:book.Address i side)
    (rawAt:RegisteredJet) (row:Surjective rawAt.2.1)
    (close:_root_.Dist.dist rawAt ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (scale:radius∈Icc 0 r):
    ContinuousOn (a.directionAt (book:=book) rawAt radius)
      (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))) := by
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let take:=fun u:NativeMarkSource 96 (a.haarArity (registry:=book))=>
    (rawAt,cell.sectionPoint rawAt+radius • u)
  have cont:Continuous take:=continuous_const.prodMk (continuous_const.add (continuous_id.const_smul radius))
  obtain ⟨_,_,regular,_,fits⟩:=a.gaussian_guard_domain book
  have active:=fits rawAt ⟨row,close⟩ radius scale
  exact (T.source a.center.val).chart.continuous.comp_continuousOn
    (continuousOn_const.prodMk (regular.2.2.2.continuousOn.comp cont.continuousOn active))

/-- On two addressed cells the second quadratic test is pulled back
through its actual cotangent chart change. The Hessian floor is for the
same changed chart and the first cell's moving kernel basis. -/
theorem OriginalTerminalTemplates.addressed_radial_pair_price
    {i₁ i₂:«ι»} {s₁ s₂:Bool} (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
    (jet₁ jet₂:RegisteredJet) (sur₁:Surjective jet₁.2.1) (sur₂:Surjective jet₂.2.1)
    (close₁:_root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r)
    (close₂:_root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r)
    (β₀:Basis (Fin n) ℝ (StrongDual ℝ Model))
    (βrow:Basis (Fin n) ℝ ((book.template i₁ s₁ a.room).nominatedShape a.center).ker)
    (transport:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model)
    {κ coeffC smallTest:ℝ} {power:ℕ} (hκ:0<κ)
    (hessian:(book.template i₁ s₁ a.room).RegisteredHessianPrice a.center β₀ βrow
      (((book.template i₂ s₂ b.room).source b.center.val).chart.trans transport) κ)
    (quadratic:(book.template i₂ s₂ b.room).QuadraticCellPrice b.center coeffC smallTest power)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (dim:2≤n) (shift:StrongDual ℝ Model) (c₁ c₂:ℝ) {h₀ η ρ₀ radius gain:ℝ}
    (hp:0<h₀) (rp:0<ρ₀) (positive:0<radius) (small:radius≤r) (nn:0≤gain)
    (ha:ρ₀≤|c₁|) (hb:ρ₀≤|c₂|) (tested:h₀^(η/2)<smallTest) :
    let t₁:=book.template i₁ s₁ a.room
    let t₂:=book.template i₂ s₂ b.room
    let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
    let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
    let rows:=fun l=>rankQKernelGraph (t₁.nominatedShape a.center) jet₁.2.1 (βrow l)
    let detAt:=fun ξ=>(nativeRegisteredPencilMatrix j₀ β₀ rows ξ).det
    let α:=fun t:ℝ=>1+radius*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
    let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₂ |
      let x:=nativeRadialSourceSplit _ z.1.val
      let y:=nativeRadialSourceSplit _ z.2.val
      |detAt (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
        (α y.2*c₂) • transport (b.directionAt (book:=book) jet₂ radius y.1))|≤gain*ρ₀^n*h₀^η} ≤
      μ K*(ENNReal.ofReal ((radius^finrank ℝ (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*
        ENNReal.ofReal (coeffC*(h₀^(η/2))^((power:ℝ)⁻¹)))+
      (μ K*ν L₂)*ENNReal.ofReal (radius⁻¹^2*(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h₀^(η/(4*(n:ℝ)))) := by
  intro t₁ t₂ K L₂ μ ν rows detAt α law₁ law₂ rem
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have kc:IsCompact K:=compact _ _ _
  have lc:IsCompact L₂:=compact _ _ _
  let dir₁:=a.directionAt (book:=book) jet₁ radius
  let dir₂:=fun y=>transport (b.directionAt (book:=book) jet₂ radius y)
  have meas₁:Measurable (fun x:K=>dir₁ x.val):=(continuousOn_iff_continuous_restrict.mp
    (registered_address_continuous a jet₁ sur₁ close₁ radius ⟨positive.le,small⟩)).measurable
  have meas₂:Measurable (fun y:L₂=>dir₂ y.val):=transport.continuous.measurable.comp
    (continuousOn_iff_continuous_restrict.mp
      (registered_address_continuous b jet₂ sur₂ close₂ radius ⟨positive.le,small⟩)).measurable
  obtain ⟨u,hu,ru⟩:=(MeasurableEmbedding.subtype_coe kc.measurableSet).exists_measurable_extend
    meas₁ (fun _=>inferInstance)
  obtain ⟨v,hv,rv⟩:=(MeasurableEmbedding.subtype_coe lc.measurableSet).exists_measurable_extend
    meas₂ (fun _=>inferInstance)
  have one (x) (hx:x∈K):u x=dir₁ x:=congrFun ru ⟨x,hx⟩
  have two (x) (hx:x∈L₂):v x=dir₂ x:=congrFun rv ⟨x,hx⟩
  have input₁:=registered_address_membership a jet₁ close₁
  have input₂:=registered_address_membership b jet₂ close₂
  let chart₂:=((t₂.source b.center.val).chart.trans transport)
  have signed:=hessian jet₁ input₁
  have charge:=native_registered_mixed_sheet_price μ ν K L₂ kc lc j₀ β₀ rows
    (by simpa only [Fintype.card_fin] using dim) u v hu hv chart₂ shift c₁ c₂ hp rp positive
    small hκ nn ha hb tested
  have quadraticCharge (Q:QuadraticForm ℝ (StrongDual ℝ Model))
      (normed:homogeneousCoefficientNorm (Q.comp chart₂.toLinearMap)=1) (t:ℝ) (ht:0<t) (ht':t<smallTest) :
      ν {y∈L₂ | |Q (v y)|≤t}≤ENNReal.ofReal ((radius^finrank ℝ
        (NativeMarkSource 96 (b.haarArity (registry:=book))))⁻¹)*ENNReal.ofReal (coeffC*t^((power:ℝ)⁻¹)) := by
    have actual:{y∈L₂ | |Q (v y)|≤t}={y∈L₂ | |(Q.comp transport.toLinearMap)
        (b.directionAt (book:=book) jet₂ radius y)|≤t} := by
      ext y
      constructor <;> rintro ⟨inside,h⟩ <;> refine ⟨inside,?_⟩
      · simpa only [two y inside] using h
      · simpa only [two y inside] using h
    rw [actual]
    exact quadratic jet₂ input₂ radius positive small (Q.comp transport.toLinearMap) normed t ht ht'
  have lower(x)(hx:x∈K):
      2*κ≤homogeneousCoefficientNorm ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ detAt) (u x)).toLinearMap₁₂).comp
        chart₂.toLinearMap):=by rw [one x hx];exact signed.2 radius positive.le small x hx
  have bound:=charge quadraticCharge lower
  simp only [Fintype.card_fin] at bound
  apply le_trans (le_of_eq _) bound
  congr 1
  ext z
  change |detAt _|≤_ ↔ |detAt _|≤_
  rw [one _ z.1.property.1,two _ z.2.property.1]

/-- The ordinary failure estimate is read from the very sheet used in
the positive moment rule. The new radial coordinate disappears under
the original angular marginal, while the other sheets keep their mass. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.registered_ordinary_price
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(a:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm a)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁}
    {y:Model} {radius:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N₁ y}
    (menu:anchors.HaarMenu hx stamp kernel frames P radius) {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (haar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z₀:Model) (hz:z₀∈P.window) (atMetric:N₁.metric z₀=met)
    (j:Fin P.count) {k:ℕ} (arity:Fin k→ℕ) (l:Fin k)
    (read:nativeRadialBody (nativeSamplingUnitBall (arity l))→bodies i (P.sheet j) (P.arity j))
    (projected:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity l)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l))))) (P.sheetLaw j))
    (rate:radialMomentBody arity→ℝ)
    (same:∀θ,rate θ=P.fieldRatio j z₀ (read (radialMomentSheet arity l θ)))
    (ε₀:ℝ) (positive:0≤ε₀) (unit:ε₀≤1) :
    (radialMomentHaar arity).real (spectralFailure rate ε₀)≤
      (radialOtherSheetMass arity l).toReal*(anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure (P.sheetLaw j):=(compactMaterialHaar_spec _ _ (compact _ _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure anchors hx stamp kernel frames menu receipt haar compact
    z₀ hz j ε₀ positive unit
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z₀ atMetric] at original
  let B:=spectralFailure (P.fieldRatio j z₀) ε₀
  have source:(P.sheetLaw j).real B≤anchors.ordinaryRatioBudget*ε₀/P.samplingRadius:=by
    have price:=ENNReal.toReal_mono ENNReal.ofReal_ne_top original
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (zero_le_one.trans
      anchors.ordinaryRatioBudget_spec.1) positive) P.radius_pos.le)] at price
    exact price
  have pull:spectralFailure rate ε₀=(read ∘ radialMomentSheet arity l) ⁻¹' B:=by
    rw [funext same]
    rfl
  rw [pull]
  exact (radialMomentSheet_event_price arity l (P.sheetLaw j) read projected B).trans
    (mul_le_mul_of_nonneg_left source ENNReal.toReal_nonneg)





/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤ inverseBound→0≤gain→∃ fee>0,
      ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
        (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤ inverseBound→
      ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
        _root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
        _root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
        let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
        let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
        let radius:=r*h^par.β
        let α:=fun t:ℝ=>1+radius*(t+1/2)
        (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
             (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨C,ε₀,m,dᵥ,hC,hε,_,hm,hd,qbound⟩:=book.quadratic_sublevel_inventory haar windows
  obtain ⟨β,rowBasis,hessian⟩:=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine ⟨ε₀,hε,m,dᵥ,hm,hd,?_⟩
  intro exponent
  refine ⟨lt_min (by positivity) (by positivity),β,rowBasis,?_⟩
  intro inverseBound gain hInv hGain
  obtain ⟨κ,hκ,pairs⟩:=hessian inverseBound hInv
  let dimension (u:Idx):ℕ:=finrank ℝ (NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):ℝ:=(laws u.1 ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩ ((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0≤factor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let cost (uv:Idx×Idx):ℝ:=(r^dimension uv.2)⁻¹*(mass uv.1*C)+r⁻¹^2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx×Idx):0≤cost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+∑uv:Idx×Idx,cost uv
  refine ⟨fee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  let other:Idx:=⟨i₂,s₂,b.room,b.center⟩
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have mf:μ K≠∞:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:ν L₂≠∞:=(show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius≤r:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i₂ s₂ b.room b.center
  have dimBound:dimension other≤dᵥ:=by have hdim:=quad.1;change dimension other+1≤dᵥ at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs idx other L hL) quad.2 haar compact spatial
    shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have A:0≤mass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0≤mass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite₁:μ K*(ENNReal.ofReal ((radius^dimension other)⁻¹)*
      ENNReal.ofReal (C*(h^(par.η/2))^((m:ℝ)⁻¹)))≠∞:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite₂:μ K*ν L₂*ENNReal.ofReal (radius⁻¹^2*factor*h^(par.η/(4*(n:ℝ))))≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite₁,finite₂⟩) raw
  rw [ENNReal.toReal_add finite₁ finite₂] at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)≤fee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

end FirstReachedDensity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

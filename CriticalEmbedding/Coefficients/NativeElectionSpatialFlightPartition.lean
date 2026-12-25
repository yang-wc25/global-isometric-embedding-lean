import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredMomentBounds
import CriticalEmbedding.Coefficients.NativeElectionProductMass
import CriticalEmbedding.Coefficients.NativeElectionActualMixedSource
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization
import CriticalEmbedding.Coefficients.NativeReachedTargetJets
import CriticalEmbedding.Coefficients.NativePlacedFiniteMaterialTables
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Coefficients.NativeElectionSpatialFlightCore

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation SliceCoordinates
open scoped AtlasParameterInstances NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance chartFormDualNorm {d : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (_root_.CriticalEmbedding.Convergence.Smoothing.ChartForm (CriticalEmbedding.E d) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers SignedPencils.P04
open GaussianPrimary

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
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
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
      (fun i : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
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
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase k) j ∘ ((atlas.chart i).symm : Model → M))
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

section PurchasedFlightSource

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg}
  {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M} {r : ℝ}
  {laws : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Set (NativeMarkSource 96 k)}
  {book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r}
  {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
  (anchors : book.Anchors δ₁ δpos δsmall)
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ : ℝ)

local notation "preparedᶠ" i:arg y:arg start:arg => alignNativeWindow ({start with t := τ, eOld := cap} : Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "fundedᶠ" i:arg y:arg start:arg => workAt i (preparedᶠ i y start) (fun _ => fund) (fun _ => pulseWidth)
local notation "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "frameᶠ" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a ((atlas.chart i).symm : Model → M) (w).point
local notation "stateᶠ" => PhysicalIterationState (n := n) (M := M)
local notation "stampᶠ" c:arg e:arg x:arg => ((extChartAt IM c) x, centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e : ℝ) x,
  nominalPulseRepresentative ((pulseWidth : ℝ)⁻¹ * (innerData).pulsePhase x))
local notation "kernelᶠ" e:arg x:arg => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius₁ B (materialRawDecode q)
  (x, physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
    incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
      (referenceGraph u physicalHeight s)
      (realize (n := n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
      (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
      (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1 ≤ strength) (rangeχ : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x = 1})
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d h)) (hsf : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sf h))
    (hds : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ds h)) (hw : ∀ h, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (weight h))
    (L α₀ : ℝ) (hα : 0 < α₀) (smoothFout : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout)
    (positive : ∀ Q : Vg, Q ≠ 0 → 0 < met Q Q)
    (isHaar : ∀ i l k, (laws i l k).IsAddHaarMeasure)
    (compact : ∀ i l k, IsCompact (bodies i l k)) (mass : ∀ i l k, 0 < laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁ : ℝ) (hγ : 0 < γ) (hM : 0 ≤ M₀) (hK : 0 ≤ K₁) (hp : 0 ≤ price)
    (floor : book.WholeHaarFloor δ₁ strength 3 physical) (value : book.WholeHaarPrice δ₁ 3 0 M₀)
    (one : book.WholeHaarPrice δ₁ 3 1 price) (coordinate : anchors.CoordinateMargin physical γ)
    (zeroJet : ∀ i, NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet : ∀ i, NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders : ∀ J : ℕ, ∃ fee > (0 : ℝ), book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue : ℝ) (gaussian : book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices : ∀ J : ℕ, ∃ fee > (0 : ℝ), book.GaussianJets δ₁ 3 J fee)
    (geometry : MixedPriceGeometry atlas) (buy : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (slopePos : 0 < αt) (slopeOne : αt ≤ 1) (keepFloor : Bool := false) :
    ∃ scalar > (0 : ℝ), ∃ angularCap > (0 : ℝ), ∃ osc > (0 : ℝ), (‖met.symm.toContinuousLinearMap‖ * K₁) * (price + M₀) * osc < γ / 2 ∧
    ∃ Kfast > (0 : ℝ), ∀ (stage m₁ : ℕ) (par : PhysicalFeedbackParameters n stage) (K δread tol η b : ℝ), 0 < η → η ≤ osc → 0 < b → η + tol ≤ δread → δread ≤ δ₁ / 2 → δread ≤ ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0 : Fin 2).castSucc + 3
      (∀ i, NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _ => 1) B spray q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J + 513) δread K) →
      ∃ pJ > (0 : ℝ), book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee > (0 : ℝ), book.GaussianJets δ₁ 3 J jointFee ∧
      let H := max 1 (tol + Kfast + η)
      let host := max (max anchors.stemBudget (max H H)) 2
      let columnFee := (J.factorial : ℝ) * pJ * (1 + ((J : ℝ) + 1) * host) ^ J
      let readerFee := ‖met.symm.toContinuousLinearMap‖ * ((J.factorial : ℝ) * K * (1 + ((J : ℝ) + 1) * H) ^ J)
      let slow := max columnFee (max readerFee 1)
      1 ≤ slow ∧ ∃ unit : ℝ≥0,
      ∃ entry > (0 : ℝ), ∀ (starts : «ι» → Model → Local) (request : ℕ → ℝ) (guard : ℝ) (hg : 0 < guard),
      (∀ a ∈ rooms.centers, ∀ center : Model, let i := rooms.chart a
        OriginalPolarInitialNormalsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
          (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U) (fund := fund)
          (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
          (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U) (fund := fund)
          (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
        (seed := seed) (hh := hh) (place := place) (doors := doors) (spray := spray) (q := q)
        (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
        (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧ ∀ centers : «ι» → Model,
      ∃ small : (terminalWidth : ℝ) ≤ 1, ∃ caps : ℕ → ℝ,
      (∀ k, 0 < caps k ∧ caps k ≤ request k) ∧ caps 0 = request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg = installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state : stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth : ℝ) * αt) stage state →
        state.amplitude ≤ installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude ≤ finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖ ≤ guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε = blockExponent stage / 2048 → state.amplitude ≤ entry →
        ∀ (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t := (1 + b) * state.amplitude ^ (blockExponent stage / 2 - par.β - par.η)
        let own := fun xm : M => rooms.chart (slot xm)
        ∃ centersOn : M → Model, ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀ : ReachedGaussianPartition R, E₀.width = (fun xm => (R xm).radius / 2) ∧
          E₀.PhysicalBumps R (t / 128) ∧
          (∀ J₀ o, ∃ positive : 0 < t / 128, ∀ i : ↥E₀.labels,
            WeightedJetBound J₀ (⟨t / 128, positive⟩ : {s : ℝ // 0 < s}) (site.obs o)
              ((E₀.amplitude R i) ∘ ((site.chart o).symm : Model → M))
              (materialNativeAmplitudePrice atlas geometry J₀)) ∧
          (∀ (H₁ : ReachedGaussianTarget R E₀) (order k : ℕ) (scalar₀ : ℝ) (i : ↥E₀.labels)
              (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 2 * t → ∀ Z ⊆ (E₀.equation R i).domain, ∀ targetFee : ℝ,
              WeightedJetBound J v Z (H₁.chartRead i) targetFee → ∀ l : Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H₁.densityRead R E₀ order k scalar₀ i l)
                (2 ^ J * ((J.factorial : ℝ) * materialSheetPrice (StrongDual ℝ Vg) n
                   (∑ j : «ι», Fintype.card (anchors.Label j true))
                   (max M₀ (max (‖met.symm.toContinuousLinearMap‖ * K₀) 1) + 1)
                   (γ / 2) (half_pos hγ) J * slow ^ J) * max ‖if k = 0 then scalar₀ else 0‖ targetFee)) ∧
          (∀ xm, (R xm).center = centersOn xm ∧ (R xm).radius = t / 4 ∧ (R xm).packet.window = Metric.ball (centersOn xm) t ∧
              (R xm).ground.cut = physicalGroundCutoff n) ∧
          (∀ (order : ℕ) (x : ℝ), (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
            Real.sqrt (state.amplitude ^ x) ≤ 1 ∧ ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
          (((blocks.block stage).grade = Checks.outputGrade (blockExponent stage)) →
            SpatialFlightZeroDensitySpec R E₀ stage J scalar (unit : ℝ) state.amplitude state.positive) ∧
          ∀ xm : M, let a := slot xm; let i := own xm; let y := centersOn xm
            let old := originalPolarTerminalModel (width := width) (pulseWidth := pulseWidth) (names := names)
              (rooms := rooms) (U := U) (seed := seed) (hh := hh) (place := place) (doors := doors) (spray := spray)
              (q := q) (seeds := seeds) (terminalWidth := terminalWidth) j₀ i a (centers i) y
            let fast := originalPolarFastOperator (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
              (U := U) (hh := hh) (place := place) (doors := doors) (spray := spray)
              (q := q) (seeds := seeds) (terminalWidth := terminalWidth) j₀ basis₀ (chart i) a (centers i) y
            ∃ hx : xm ∈ (extChartAt IM (chart i)).source,
              ∃ menu : anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
                (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j₀ ∘ chartTensorField (site.chart i) site.demand.val)) ∧
                ∃ W : menu.TemplateWindow anchors hx _ _ _ (old, fast) 3
                  (max M₀ (max (‖met.symm.toContinuousLinearMap‖ * K₀) 1) + 1) (γ / 2),
                W.domain = (R xm).packet.window ∧ (∀ bslow : {u : ℝ // 0 < u}, (bslow : ℝ) ≤ 2 * t →
                  ∀ Z ⊆ W.domain, WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue ∧
                (∀ (bslow : {u : ℝ // 0 < u}), (bslow : ℝ) ≤ 2 * t → (bslow : ℝ) ≤ 1 → ∀ Z ⊆ W.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial : ℝ) * jointFee *
                    (1 + ((J : ℝ) + 1) * max (r * max angularCap 1) (max (max anchors.stemBudget (max H H)) 2)) ^ J)) ∧
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ ≤ anchors.productMassFee ∧
                  ∀ l, ((R xm).packet.density l : ℝ) ≤ anchors.productMassFee) ∧
                (R xm).active ⊆ site.obs i ∧ ((blocks.block stage).grade = Checks.outputGrade (blockExponent stage) →
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    ⟨Real.sqrt (state.amplitude ^ blockExponent stage), Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    scalar (unit : ℝ) (keepFloor := keepFloor)) := by
  have hFP := anchors.first_spatial_flight_program (keepFloor := keepFloor)
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U) (hh := hh)
    (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (blocks := blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  let scalar := hFP.choose
  have hscalar := hFP.choose_spec.1
  let angularCap := hFP.choose_spec.2.choose
  have capPos := hFP.choose_spec.2.choose_spec.1
  let osc := hFP.choose_spec.2.choose_spec.2.choose
  have ho := hFP.choose_spec.2.choose_spec.2.choose_spec.1
  have motion := hFP.choose_spec.2.choose_spec.2.choose_spec.2.1
  let Kfast := hFP.choose_spec.2.choose_spec.2.choose_spec.2.2.choose
  have hfast := hFP.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.1
  have chooseFirst := hFP.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.2
  refine ⟨scalar, hscalar, angularCap, capPos, osc, ho, motion, Kfast, hfast, ?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  have hCF := chooseFirst stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  let pJ := hCF.choose
  have posJ := hCF.choose_spec.1
  have all := hCF.choose_spec.2.1
  let jointFee := hCF.choose_spec.2.2.choose
  have jfp := hCF.choose_spec.2.2.choose_spec.1
  have gJets := hCF.choose_spec.2.2.choose_spec.2.1
  have oneSlow := hCF.choose_spec.2.2.choose_spec.2.2.1
  let unit := hCF.choose_spec.2.2.choose_spec.2.2.2.choose
  let entry := hCF.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose
  have he := hCF.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.1
  have each := hCF.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.2
  refine ⟨pJ, posJ, all, jointFee, jfp, gJets, ?_⟩
  intro H host columnFee readerFee slow
  let exponent := blockExponent stage / 2 - par.β - par.η
  have exponentPos : 0 < exponent := by
    have coarse := gaussian_flight_exponent par (x := blockExponent stage) (loss := par.η) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.η ≤ 2 * par.η)
    dsimp [exponent]
    linarith only [coarse, blockExponent_pos stage]
  have guardFee := fixedSourceThreshold_spec (by positivity : 0 ≤ 1 + b) exponentPos (by norm_num : 0 < (128 : ℝ))
  refine ⟨oneSlow, unit, min entry (fixedSourceThreshold (1 + b) exponent 128), lt_min he guardFee.1, ?_⟩
  intro starts request guard hg initials signed
  let slot := signed.choose
  have hslot := signed.choose_spec.1
  have states := signed.choose_spec.2
  refine ⟨slot, fun xm => (hslot xm).1, ?_⟩
  intro centers
  let hSC := states centers
  have small := hSC.choose
  let caps := hSC.choose_spec.choose
  have hSCs := hSC.choose_spec.choose_spec
  have capsPos := hSCs.1
  have capsZero := hSCs.2.1
  have firstBudget := hSCs.2.2.1
  have reference := hSCs.2.2.2.1
  have points := hSCs.2.2.2.2
  refine ⟨small, caps, capsPos, capsZero, firstBudget, reference, ?_⟩
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under : state.amplitude ≤ entry := paid.trans (min_le_left _ _)
  have tpos : 0 < t := mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le : t ≤ 128 := by
    have limit := guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1 + b) (by positivity) le_rfl
    change (1 + b) * state.amplitude ^ exponent ≤ 128
    simpa only [pow_one, one_mul, mul_one, mul_comm] using limit
  choose y coord hx reached using points
  let get (xm : M) :=
    let a := slot xm
    let i := own xm
    have member : a ∈ rooms.centers := (hslot xm).1
    have hChartEq : (atlas.chart i) xm = (extChartAt IM (chart i)) xm :=
      congrArg (fun e : PartialEquiv M Model => e xm) (charts i)
    have target : centers i + (terminalWidth : ℝ) • y xm ∈ (extChartAt IM (chart i)).target := by
      rw [coord xm]
      change (atlas.chart i) xm ∈ (extChartAt IM (chart i)).target
      rw [hChartEq]
      exact (extChartAt IM (chart i)).map_source (hx xm)
    have back : (extChartAt IM (chart i)).symm (centers i + (terminalWidth : ℝ) • y xm) = xm := by
      rw [coord xm]
      change (extChartAt IM (chart i)).symm ((atlas.chart i) xm) = xm
      rw [hChartEq]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner : centers i + (terminalWidth : ℝ) • y xm ∈ roomBaseᶠ a := by
      rw [coord xm]
      exact (hslot xm).2
    have info := reached xm stage state standard amplitude withinBudget low
    have cols := initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R := fun xm : M => (get xm).choose
  have report (xm : M) := (get xm).choose_spec
  have hPart := exists_reached_gaussian_partition_on_flight R (t / 128)
    (by positivity) (by linarith only [t_le]) (fun x => by rw [(report x).2.1]; ring)
  let E₀ := hPart.choose
  have kept := hPart.choose_spec.1
  have bumps := hPart.choose_spec.2
  refine ⟨y, R, E₀, kept, bumps, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J₀ o
    exact E₀.physical_amplitude_observer R (t / 128) bumps small J₀ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  · intro H₁ order k scalar₀ i v fits Z inRoom targetFee target
    let hM := (report i.val).2.2.2.2.2.2.2
    let menu := hM.choose
    let W := hM.choose_spec.2.choose
    have hWs := hM.choose_spec.2.choose_spec
    have equals := hWs.1
    have rawPrice := hWs.2.1
    let slots := menu.slots anchors (hx i.val) _ _ _
    have legal : (E₀.equation R i).domain ⊆ W.domain := by rw [equals]; exact (R i.val).subset
    have count : Fintype.card menu.active ≤ ∑ j : «ι», Fintype.card (anchors.Label j true) := by
      have eqn : Fintype.card menu.active = (R i.val).packet.count :=
        flight_slot_card menu.index
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H₁.densityRead_paid R E₀ order k scalar₀ i slots _ count _ (γ / 2) (half_pos hγ) J v Z
      inRoom slow targetFee oneSlow (fun z hz => W.cost z (legal hz))
      (fun z hz a u hu => W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  · intro xm
    have r := report xm
    exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2.2.2.2.choose_spec.2.choose_spec.2.2.2.2.2.2.2⟩
  · intro order x band
    have lower : 0 < x := by
      rcases band with h | h <;> rw [h] <;> linarith only [blockExponent_pos stage, par.beta_pos]
    have full : ∀ j : ↥E₀.labels, Metric.closedBall (R j.val).center (2 * (R j.val).radius) ⊆
        CenteredGaussianMenu.sourceInterior site (own j.val) := fun j => (report j.val).2.2.2.2.2.1
    exact E₀.admitsBand_of_flight_radius R order par lower.le state.positive state.small.le kept full
      (fun j => ((report j.val).2.2.2.2.2.2.1) x band)
  · intro grade order i
    let N := E₀.equation R i; let A := E₀.cover R i; let G := E₀.gaussian R order i
    let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
    let hM := (report i.val).2.2.2.2.2.2.2
    let menu := hM.choose
    have hWs := hM.choose_spec.2.choose_spec
    have obs := hWs.2.2.2.2.2.1
    have pricePlan := hWs.2.2.2.2.2.2.1
    let part := materialChartPart (site.chart (own i.val)) (E₀.part i)
    have strictPrice : (R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit : ℝ) := by
      have bought := pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        have hB := bought h N' eqN subset labels obs A' G' pol' matched
        exact ⟨hB.1, fun z hz a hs => zero_lt_one.trans_le (hB.2.1 z hz a hs), hB.2.2⟩
    have actual := (R i.val).divided_material_price part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit : ℝ) strictPrice
    refine ⟨actual.1, ?_⟩
    intro a z
    change 0 < (A z).selected 0 scalar (N.readGlobalMeanTensor (E₀.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  · intro xm a i yy old fast
    let hM := (report xm).2.2.2.2.2.2.2
    let menu := hM.choose
    have receipt := hM.choose_spec.1
    let W := hM.choose_spec.2.choose
    have hWs := hM.choose_spec.2.choose_spec
    exact ⟨hx xm, menu, receipt, W, hWs.1, hWs.2.1, hWs.2.2.1, hWs.2.2.2.1,
      hWs.2.2.2.2.1, hWs.2.2.2.2.2.1, hWs.2.2.2.2.2.2.1⟩

end PurchasedFlightSource

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

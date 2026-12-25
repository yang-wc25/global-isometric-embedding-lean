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
import CriticalEmbedding.Coefficients.NativeElectionSpatialFlightPartition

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
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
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
    (slopePos : 0 < αt) (slopeOne : αt ≤ 1) (ratePos : 0 < rate) :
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
      let count := ∑ j : «ι», Fintype.card (anchors.Label j true)
      let bound := max M₀ (max (‖met.symm.toContinuousLinearMap‖ * K₀) 1) + 1
      let joint := (J.factorial : ℝ) * jointFee * (1 + ((J : ℝ) + 1) *
        max (r * max angularCap 1) (max (max anchors.stemBudget (max H H)) 2)) ^ J
      ∃ tensorPrice ≥ (0 : ℝ),
      let fee := physicalSolvedSourcePrices atlas geometry j₀ J count
        (‖integerFeedbackStressRead j₀‖ * tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (γ / 2) slow scalar ratePos (half_pos hγ)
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
        ∃ centersOn : M → Model, ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := qFrame) site (own xm) j₀ met
          (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀ : ReachedGaussianPartition R, E₀.width = (fun xm => (R xm).radius / 2) ∧
          E₀.PhysicalBumps R (t / 128) ∧ (∀ xm, (R xm).center = centersOn xm ∧ (R xm).radius = t / 4) ∧
          (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
            ∀ i a, E₀.admitsBand R order par x state.amplitude i a) ∧
          ∃ wpos : 0 < t / 128, let w : {s : ℝ // 0 < s} := ⟨t / 128, wpos⟩
          SpatialFlightStageTargetSpec R E₀ stage J par state.amplitude scalar w fee
            ((blocks.block stage).grade = Checks.outputGrade (blockExponent stage)) := by
  have hPart0 := anchors.first_spatial_partition (keepFloor := true)
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U) (hh := hh)
    (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (blocks := blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
    geometry buy slopePos slopeOne
  let scalar := hPart0.choose
  have hscalar := hPart0.choose_spec.1
  let angularCap := hPart0.choose_spec.2.choose
  have capPos := hPart0.choose_spec.2.choose_spec.1
  let osc := hPart0.choose_spec.2.choose_spec.2.choose
  have ho := hPart0.choose_spec.2.choose_spec.2.choose_spec.1
  have motion := hPart0.choose_spec.2.choose_spec.2.choose_spec.2.1
  let Kfast := hPart0.choose_spec.2.choose_spec.2.choose_spec.2.2.choose
  have hfast := hPart0.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.1
  have program := hPart0.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.2
  refine ⟨scalar, hscalar, angularCap, capPos, osc, ho, motion, Kfast, hfast, ?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  have hPr := program stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  let pJ := hPr.choose
  have posJ := hPr.choose_spec.1
  have all := hPr.choose_spec.2.1
  let jointFee := hPr.choose_spec.2.2.choose
  have jfp := hPr.choose_spec.2.2.choose_spec.1
  have gJets := hPr.choose_spec.2.2.choose_spec.2.1
  have oneSlow := hPr.choose_spec.2.2.choose_spec.2.2.1
  let unit := hPr.choose_spec.2.2.choose_spec.2.2.2.choose
  let entry := hPr.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose
  have he := hPr.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.1
  have each := hPr.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.2
  refine ⟨pJ, posJ, all, jointFee, jfp, gJets, ?_⟩
  intro H host columnFee readerFee slow count bound joint
  have hTP := exists_physicalMixedSite_demand_forcingJet_bound
    (κ := ℕ ⊕ ℕ) atlas (blocks.block stage).grade J
  let tensorPrice := hTP.choose
  have tp := hTP.choose_spec.1
  have tensorLaw := hTP.choose_spec.2
  refine ⟨tensorPrice, tp, ?_⟩
  intro fee
  have finances := physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde := physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine ⟨min entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1, ?_⟩
  intro starts request guard hg initial run
  have hEach := each starts request guard hg initial run
  let slot := hEach.choose
  have member := hEach.choose_spec.1
  have centersLaw := hEach.choose_spec.2
  refine ⟨slot, member, ?_⟩
  intro centers
  have hCL := centersLaw centers
  have small := hCL.choose
  let caps := hCL.choose_spec.choose
  have hCLs := hCL.choose_spec.choose_spec
  have cp := hCLs.1
  have cz := hCLs.2.1
  have amount := hCLs.2.2.1
  have reference := hCLs.2.2.2.1
  have states := hCLs.2.2.2.2
  refine ⟨small, caps, cp, cz, amount, reference, ?_⟩
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry := inEntry.trans (min_le_left _ _)
  have inPDE : state.amplitude ≤ physicalSharedDensityEntry par b atlas.radius fee J := inEntry.trans (min_le_right _ _)
  have obsEntry := (pde.2 _ state.positive inPDE).1
  have tailEntry := inPDE.trans (min_le_right _ _)
  have hSt := states state standard amp exit low high exp oldEntry phase wavelength
  let y := hSt.choose
  let R := hSt.choose_spec.choose
  let E₀ := hSt.choose_spec.choose_spec.choose
  have hE₀s := hSt.choose_spec.choose_spec.choose_spec
  have kept := hE₀s.1
  have bumps := hE₀s.2.1
  have geometry₀ := hE₀s.2.2.2.2.1
  have bandAdmitted := hE₀s.2.2.2.2.2.1
  have phys := hE₀s.2.2.2.2.2.2.2
  refine ⟨y, R, E₀, kept, bumps, fun xm => ⟨(geometry₀ xm).1, (geometry₀ xm).2.1⟩,
    fun order x band => (bandAdmitted order x band).2, bumps.choose, ?_⟩
  intro w order
  let stages := E₀.sharedTargets R order scalar
  let G := E₀.gaussian R order
  let hx := fun xm : M => (phys xm).choose
  let menu := fun xm : M => (phys xm).choose_spec.choose
  let W := fun xm : M => (phys xm).choose_spec.choose_spec.2.choose
  have wr (xm : M) := (phys xm).choose_spec.choose_spec.2.choose_spec
  let slots := fun i : ↥E₀.labels => (menu i.val).slots anchors (hx i.val) _ _ _
  let mN := fun i : ↥E₀.labels => Fintype.card ↥((menu i.val).active)
  let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
  have within : (w : ℝ) ≤ 2 * t := by change t / 128 ≤ 2 * t; linarith only [bumps.choose]
  have wOne : (w : ℝ) ≤ 1 := bumps.choose_spec.1
  have inWindow (i : ↥E₀.labels) : O i ⊆ (R i.val).packet.window := (R i.val).subset
  have legal (i : ↥E₀.labels) : O i ⊆ (W i.val).domain := by rw [(wr i.val).1]; exact inWindow i
  have nBound (i : ↥E₀.labels) : mN i ≤ count := by
    have c : mN i = (R i.val).packet.count :=
      flight_slot_card (menu i.val).index
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i : ↥E₀.labels) := (wr i.val).2
  have arms := finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have source : ∀ o, ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice :=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i : ↥E₀.labels) : O i ⊆ site.obs (own i.val) := (report i).2.2.2.2.1
  have leading := E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed := E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead j₀‖ * tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (γ / 2) slow
    ratePos anchors.productMassFee_one (half_pos hγ) oneSlow mN slots nBound
    (fun i => (geometry₀ i.val).2.2.2) (fun i => (report i).2.1)
    (fun i => (report i).2.2.2.1.1) (fun i => (report i).2.2.2.1.2)
    (fun i z hz => (W i.val).cost z (legal i hz))
    (fun i z hz a u hu => (W i.val).margin z (legal i hz) a u hu)
    (fun i => (report i).1 w within (O i) (legal i))
    (fun i Z subset => (report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid : ∀ k ≤ J, ∀ i : ↥E₀.labels, WeightedJetBound (J - k) w (O i)
        (fun z => (w : ℝ) ^ k • (stages k).chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J - k) w (O i) (fun z => (w : ℝ) ^ k •
        (stages k).densityRead R E₀ order k scalar i a z) (fee k).2 := computed
  refine ⟨paid, ?_⟩
  intro grade p plen
  have floorOne (i : ↥E₀.labels) a (z : (E₀.equation R i).domain) :
      1 ≤ (stages 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2 := by
    let part := materialChartPart (site.chart (own i.val)) (E₀.part i)
    have primitive := (R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J _ scalar (unit : ℝ) ((report i).2.2.2.2.2 grade)
    let N := E₀.equation R i
    let A := E₀.cover R i
    change 1 ≤ (A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s => J - (s.val + 1)) (fun s => (fee (s.val + 1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a => (paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

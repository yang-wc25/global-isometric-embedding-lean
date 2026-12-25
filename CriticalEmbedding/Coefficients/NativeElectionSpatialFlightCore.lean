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
import CriticalEmbedding.Coefficients.NativeFlightCoreRows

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
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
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
      ∃ entry > (0 : ℝ), ∀ (a : M), a ∈ rooms.centers → ∀ (centers : «ι» → Model) (start : Local)
        (small : (terminalWidth : ℝ) ≤ 1) (state : stateᶠ) (low : ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth : ℝ) * αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m₁ returns) state →
      (blocks.block stage).ε = blockExponent stage / 2048 →
      state.amplitude ≤ entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width * state.amplitude ^ (blocks.block stage).ε
      let σ := (terminalWidth : ℝ) * αt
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
      let field := originalSmoothedPolarOperator (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
        (seed := seed) (hh := hh) (place := place) (doors := doors) (spray := spray) (q := q)
        (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
        (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
        (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
        (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U) (fund := fund)
        (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
        (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
        (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U) (fund := fund)
        (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
      ∀ y : Model, y ∈ V → ∀ xm : M, ∀ hx : xm ∈ (extChartAt IM (chart i)).source,
      centers i + (terminalWidth : ℝ) • y ∈ (extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i + (terminalWidth : ℝ) • y) = xm →
      OriginalTrueKernelNodes (width := width) (pulseWidth := pulseWidth) (names := names) (place := place)
        (doors := doors) (hh := hh) (g := g) (atlas := atlas) (terminalWidth := terminalWidth)
        (fields := fields) (spray := spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old := originalPolarTerminalModel (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U)
        (seed := seed) (hh := hh) (place := place) (doors := doors) (spray := spray) (q := q) (seeds := seeds)
        (terminalWidth := terminalWidth) j₀ i a (centers i) y
      let fast := originalPolarFastOperator (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U)
        (hh := hh) (place := place) (doors := doors) (spray := spray) (q := q) (seeds := seeds)
        (terminalWidth := terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old, fast) < tol →
      ∀ (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
      let site := physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
      let t := (1 + b) * state.amplitude ^ (blockExponent stage / 2 - par.β - par.η)
      let source := integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
      ∃ R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met (laws i) (bodies i) r xm,
        R.center = y ∧ R.radius = t / 4 ∧ R.packet.window = Metric.ball y t ∧
        R.normal.row y = field y ∧ fderiv ℝ R.normal.row y = fderiv ℝ field y ∧
        Metric.closedBall R.center (2 * R.radius) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
        (∀ (x : ℝ), (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
          8 * state.amplitude ^ (x / 2 - par.β) ≤ R.radius) ∧
        ∃ menu : anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
          (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
          ∃ W : menu.TemplateWindow anchors hx _ _ _ (old, fast) 3
            (max M₀ (max (‖met.symm.toContinuousLinearMap‖ * K₀) 1) + 1) (γ / 2),
          W.domain = R.packet.window ∧ (∀ (bslow : {t : ℝ // 0 < t}), (bslow : ℝ) ≤ 2 * t → ∀ Z ⊆ W.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
          R.packet.PolynomialGaussianBounds r rate gaussianValue ∧
          (∀ (bslow : {u : ℝ // 0 < u}), (bslow : ℝ) ≤ 2 * t → (bslow : ℝ) ≤ 1 → ∀ Z ⊆ W.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial : ℝ) * jointFee *
              (1 + ((J : ℝ) + 1) * max (r * max angularCap 1) (max (max anchors.stemBudget (max H H)) 2)) ^ J)) ∧
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ ≤ anchors.productMassFee ∧
            ∀ l, (R.packet.density l : ℝ) ≤ anchors.productMassFee) ∧
          R.active ⊆ site.obs i ∧ ((blocks.block stage).grade = Checks.outputGrade (blockExponent stage) →
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              ⟨Real.sqrt (state.amplitude ^ blockExponent stage), Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              scalar (unit : ℝ) (keepFloor := keepFloor)) ∧ R.ground.cut = physicalGroundCutoff n := by
  have hRaw := anchors.first_gaussian_material_and_coefficient_prices (keepFloor := keepFloor)
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (U := U) (hh := hh)
    (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors)
    (rawSmooth := rawSmooth) (core := core) (copies := copies) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (blocks := blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  let scalar := hRaw.choose
  have hscalar := hRaw.choose_spec.1
  let angularCap := hRaw.choose_spec.2.choose
  have capPos := hRaw.choose_spec.2.choose_spec.1
  let osc := hRaw.choose_spec.2.choose_spec.2.choose
  have ho := hRaw.choose_spec.2.choose_spec.2.choose_spec.1
  have change := hRaw.choose_spec.2.choose_spec.2.choose_spec.2.1
  let Kfast := hRaw.choose_spec.2.choose_spec.2.choose_spec.2.2.choose
  have hfast := hRaw.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.1
  have chooseRaw := hRaw.choose_spec.2.choose_spec.2.choose_spec.2.2.choose_spec.2
  refine ⟨scalar, hscalar, angularCap, capPos, osc, ho, change, Kfast, hfast, ?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  have hP := chooseRaw stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought
  let pJ := hP.choose
  have hpJ := hP.choose_spec.1
  have all := hP.choose_spec.2.1
  let jointFee := hP.choose_spec.2.2.choose
  have jfp := hP.choose_spec.2.2.choose_spec.1
  have gJets := hP.choose_spec.2.2.choose_spec.2.1
  have oneSlow := hP.choose_spec.2.2.choose_spec.2.2.1
  let unit := hP.choose_spec.2.2.choose_spec.2.2.2.choose
  let entry := hP.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose
  have he := hP.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.1
  have use := hP.choose_spec.2.2.choose_spec.2.2.2.choose_spec.choose_spec.2
  have thresh := fixedSourceThreshold_spec (by norm_num : 0 ≤ (32 : ℝ)) par.eta_pos hb
  refine ⟨pJ, hpJ, all, jointFee, jfp, gJets, ?_⟩
  intro H host columnFee readerFee slow
  refine ⟨oneSlow, unit, min entry (fixedSourceThreshold 32 par.η b), lt_min he thresh.1, ?_⟩
  intro a ha centers start small state low standard highOrder exp paid i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» phase wavelength site t source
  have budget := le_min_iff.mp paid
  let coarse := blockExponent stage
  have hUse := use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
    xm hx atChart atPoint nodes «near» par coarse par.η (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have ht0 := hUse.choose
  let N := hUse.choose_spec.choose
  have hNs := hUse.choose_spec.choose_spec
  have stress := hNs.2.1
  have metN := hNs.2.2.1
  have val := hNs.2.2.2.1
  have der := hNs.2.2.2.2.1
  let P := hNs.2.2.2.2.2.choose
  have hPs := hNs.2.2.2.2.2.choose_spec
  have window0 := hPs.1
  have original := hPs.2.1
  let menu := hPs.2.2.2.choose
  have receipt := hPs.2.2.2.choose_spec.1
  let W := hPs.2.2.2.choose_spec.2.choose
  have hWs := hPs.2.2.2.choose_spec.2.choose_spec
  have observed0 := hWs.1
  have same := hWs.2.1
  have sign := hWs.2.2.1
  have rawJet := hWs.2.2.2.1
  have damping := hWs.2.2.2.2.1
  have joint := hWs.2.2.2.2.2.1
  have pricePlan := hWs.2.2.2.2.2.2
  have size : (1 + b) * Real.sqrt (state.amplitude ^ (coarse - 2 * par.β - 2 * par.η)) = t := by
    rw [gaussian_flight_wavelength state.positive]
  have ht : 0 < t := size ▸ ht0
  have window : P.window = Metric.ball y t := size ▸ window0
  have observed : Metric.closedBall y (2 * t) ⊆ atlas.observationSet centers terminalWidth i ∩ N.domain :=
    size ▸ observed0
  have chartBack : (site.chart i).symm y = xm := by
    change (atlas.chart i).symm (centers i + (terminalWidth : ℝ) • y) = xm
    exact (congrArg (fun e : PartialEquiv M Model => e.symm (centers i + (terminalWidth : ℝ) • y)) (charts i)).trans atPoint
  have sourceBall : Metric.closedBall y (t / 2) ⊆ CenteredGaussianMenu.sourceInterior site i :=
    observed_flight_ball_source site chart charts buy i ht observed
  let room := OriginalSpatialSiteRoom.ofFirstBall (site := site) (i := i) N P chartBack stress metN
    menu.radius original (fun j => isHaar i _ _) (fun j => compact i _ _) t ht window sourceBall
    (fun z hz => sign z (by rwa [same]))
  have cash : state.amplitude ^ par.η * 32 ≤ b := by
    simpa only [one_mul, pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x : ℝ) (band : x = coarse ∨ x = coarse + 2 * par.β) :
      8 * state.amplitude ^ (x / 2 - par.β) ≤ t / 4 := by
    have cmp : coarse ≤ x := by
      rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos]
    exact paid_flight_radius (β := par.β) state.positive state.small.le cmp cash
  have collar : Metric.closedBall y (2 * (t / 4)) ⊆ CenteredGaussianMenu.sourceInterior site i := by
    rwa [show 2 * (t / 4) = t / 2 by ring]
  have activeObs : room.active ⊆ site.obs i := by
    intro z hz
    have inside : z ∈ Metric.closedBall y (2 * t) :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht] : t / 4 ≤ 2 * t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius => P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact ⟨room, rfl, rfl, window, val, der, collar, prices, menu, receipt, W, same,
    fun bslow hbs Z hZ => rawJet bslow (by rw [size]; exact hbs) Z hZ, earlyAt,
    fun bslow hbs h1 Z hZ => joint bslow (by rw [size]; exact hbs) h1 Z hZ,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact, activeObs,
    pricePlan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wavelength, rfl⟩

end PurchasedFlightSource

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

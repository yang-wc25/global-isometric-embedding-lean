import CriticalEmbedding.Coefficients.NativeRadialFieldRoom
import CriticalEmbedding.Coefficients.NativeAngularMomentLayouts
import CriticalEmbedding.Coefficients.NativePlacedSpatialTables
import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Coefficients.NativeRealizedRowPart
import CriticalEmbedding.Feedback.MeanStressExt
import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralRoom
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Modular slice `NativeMeasuredFrozenTemplates` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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
open SignedPencils.P04 Installation.TerminalShapeBudget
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
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable (blocks : PhysicalTransferBlocks atlas)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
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
local notation "Rnormal" => Fin ((2 * n - 1) - n)
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇ place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a (pull i) (w).point
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
      (paidHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength
local notation "funded" i:arg y:arg start:arg => withNativeTangentLift
  (carriedTerminalWindow
    (terminalFourierChartData
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (pull i))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) (pull i))
    (fun y₀ => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j ∘ (pull i))
    (fun j => paidHistoryStrength «D» χ strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j ∘ (pull i))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1) ∘ (pull i))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      (pull i) (alignNativeWindow ({start with t := τ, eOld := cap} : Local) y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))) (fun _ => fund) (fun _ => pulseWidth)))


/-- The actual smoothed pair is formed with the native transfer atlas
of this same chart center and absolute terminal scale. -/
def OriginalSmoothedShapeAt (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) (radius : ℝ) : Prop :=
  let i := rooms.chart a
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let D₀ := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let pair := smoothedCorrectionPair (blocks.block stage).grade β nativeAtlas.part nativeAtlas.chart nativeAtlas.cutoff state.position D₀
  let Fbar := installedPosition Fout pair.1 σ
  let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  let fbar := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let moved := carrierTransportedFrame f₀ fbar (terminalCarrierFrame w frame)
  let shape := physicalMaterialShapeRow material w.μ fbar moved (terminalHeldStrength frame w.C)
  let model := terminalModelShape material w frame
  ∀ y∈V,∀ target : (Str →L[ℝ] CriticalEmbedding.E qFrame) × (Model →L[ℝ] (Str →L[ℝ] CriticalEmbedding.E qFrame)),
    _root_.Dist.dist (physicalShapeJetAt model y) target≤radius/4 →
    _root_.Dist.dist (physicalShapeJetAt shape y) target<radius

/-- On a true preselected polar room every native point in the working
set belongs to the observation set used to buy the reference jet. -/
theorem polar_native_room_observed (a : M) (centers : «ι»→Model) (e : Scale) :
    let i := rooms.chart a
    (fun y : Model => centers i+(e:ℝ) • y) ⁻¹' roomBase a ⊆ atlas.observationSet centers e i := by
  intro i y hy
  have hr := rooms.positive a
  have room : centers i+(e:ℝ) • y∈Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius a/8≤rooms.radius a by linarith) hy)
  have cutoff := (rooms.supported a _ room).2.1
  change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) e)
  rw [nativeOuterCutoff_tsupport]
  exact subset_tsupport _ (cutoff.trans_ne one_ne_zero)

include hh in
/-- The low state norm and the entered amplitude pay the actual
smoothing kernel. The physical and native versions of the pair agree
before either its tensor or its map is used. -/
theorem funded_smoothed_shape_on_state (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (μpos : 0<αt) (μone : αt≤1)
    (radius cap₂ guard : ℝ) (pos : 0<guard) (guarded : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (metric : CurrentPhysicalEllipticity g Fout)
    (reference : NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout)
    (stage : ℕ) (state : State) (budget : ℕ→ℝ)
    (entered : state.amplitude≤finiteExitCap atlas blocks budget guard pos stage)
    (low : ‖state.low atlas centers terminalWidth‖≤guard) :
    let i := rooms.chart a
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
    OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material i a (centers i) start radius →
    OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material blocks a centers start small stage state radius := by
  intro i columnsAt jetAt
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  have paid := physicalUniformThreshold_buffer atlas blocks.block budget guard pos stage state.positive
    (entered.trans (finiteExitCap_le_uniform atlas blocks budget guard pos stage)) state.width_pos state.width_le_one
  have nativeEq := smoothedCorrectionPair_eq_physical atlas centers terminalWidth (blocks.block stage).grade
    (show 0<β from paid.1) state.position demand
  have obs : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  have op : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_id.const_smul _))
  let native := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  have baseJets (y : Model) (hy : y∈V) :
      ‖iteratedFDeriv ℝ 2 native y‖≤2 ∧ ‖iteratedFDeriv ℝ 3 native y‖≤2 := by
    obtain ⟨two,three⟩ := reference i y (obs hy)
    exact ⟨two.trans (by norm_num),three.trans (by norm_num)⟩
  have useRoom := early centers terminalWidth small αt μpos μone Fout state.position smooth state.smooth
    metric.relative (low.trans guarded) (blocks.block stage).grade β paid.1 paid.2.2 demand i V op obs
    baseJets (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C) columnsAt
  intro _ w₁ V₁ working localFrame width' nativeSlope demand' G' pair Fbar f₀ fbar moved shape model y hy target inside
  have reached := jetAt y hy
  have claim := useRoom y hy reached.1 target (reached.2.2.2 target inside).le
  dsimp only [shape,moved,fbar,Fbar,pair,G',demand',width',nativeSlope]
  rw [nativeEq]
  exact claim


/-- The analytic budget refined at a fixed center works for every
state there. It simultaneously controls the demand tables and all the
smoothed normal rows on the polar cover of the same installed map. -/
def OriginalRefinedShapeStates
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard)
    (starts : «ι»→Model→Local) (L α₀ radius : ℝ) : Prop :=
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,
    ∃ budget : ℕ→ℝ,(∀ j,0<budget j ∧ budget j≤requestCaps j) ∧ budget 0=requestCaps 0 ∧
    installedQuarticAmplitude atlas blocks budget guard positive=
      installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
    EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
    ∀ j (state : State),PhysicalIterationStandard atlas centers terminalWidth small blocks.block g
      Fout ((terminalWidth:ℝ)*αt) j state →
      state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
      state.amplitude≤finiteExitCap atlas blocks budget guard positive j →
      ‖state.low atlas centers terminalWidth‖≤guard →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard j state ∧
      ∀ a∈rooms.centers,
        OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
          (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
          material blocks a centers (starts (rooms.chart a) (centers (rooms.chart a))) small j state radius

include hh in
theorem original_refined_shape_states
    (requestCaps : ℕ→ℝ) (fundedInitial : ∀ j,0<requestCaps j) (guard : ℝ) (positive : 0<guard)
    (starts : «ι»→Model→Local) (L α₀ radius cap₂ : ℝ)
    (μpos : 0<αt) (μone : αt≤1) (guarded : guard≤cap₂)
    (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas material radius cap₂)
    (heightOk : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies))
    (entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=blocks) (analytic:=requestCaps) (hα:=fundedInitial) (guard:=guard) (hg:=positive))
    (first : OriginalInstalledFirstTable (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
      (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive))
    (analyticAt : OriginalMeasuredAnalyticAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (guard:=guard) (hg:=positive) L α₀)
    (allRooms : ∀ a∈rooms.centers,∀ center : Model,
      let i := rooms.chart a
      let win := starts i center
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center win ∧
      OriginalPolarShapeJetAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
        material i a center win radius) :
    OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      material blocks requestCaps guard positive starts L α₀ radius := by
  intro centers
  obtain ⟨small,budget,paid,atZero,same,refTables,buy⟩ := analyticAt centers
  obtain ⟨_,_,_,elliptic,_,_⟩ := entrance centers
  refine ⟨small,budget,paid,atZero,same,refTables,?_⟩
  intro j state standard requestCaps₀ entered low
  refine ⟨buy j state standard requestCaps₀ entered low,?_⟩
  intro a ha
  let i := rooms.chart a
  obtain ⟨cols,jet⟩ := allRooms a ha (centers i)
  exact funded_smoothed_shape_on_state (place:=place) (hh:=hh) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors) (seed:=seed) (spray:=spray)
    (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (cap:=cap) (fund:=fund) (τ:=τ) (terminalWidth:=terminalWidth)
    material blocks a centers (starts i (centers i)) small μpos μone radius cap₂ guard positive
    guarded early heightOk.1 elliptic (first centers).1 j state budget entered low cols jet


section OriginalFrozenTarget

/-- The comparison operator uses the same smoothed pair as the physical
iteration, with the carried frame transported from its installed map. -/
def originalSmoothedPolarOperator (a : M) (centers : «ι»→Model) (start : Local)
    (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) : Model → (Str →L[ℝ] CriticalEmbedding.E qFrame) :=
  let i := rooms.chart a
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let β := state.width*state.amplitude^(blocks.block stage).ε
  let σ := (terminalWidth:ℝ)*αt
  let demand := originalTransferDemand g (installedPosition Fout state.position σ) σ state.amplitude
  let nativeAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
  let pair := smoothedCorrectionPair (blocks.block stage).grade β nativeAtlas.part
    nativeAtlas.chart nativeAtlas.cutoff state.position demand
  let Fbar := installedPosition Fout pair.1 σ
  let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  let fbar := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let moved := carrierTransportedFrame f₀ fbar (terminalCarrierFrame w frame)
  physicalMaterialShapeRow material w.μ fbar moved (terminalHeldStrength frame w.C)

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "originalModel₀" e:arg i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor i a center
local notation "originalFast₀" e:arg basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor basis₀ c a center y
local notation "smoothed₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg =>
  originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state
local notation "shapeAt₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg radius:arg =>
  OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state radius

include hh in
/-- The complete jet estimate is evaluated at the exact physical point
and consumed by the already purchased smoothing comparison. -/
theorem funded_polar_smoothed_target
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (x : M) :
    ∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (chart i)
      let validCutoff : tsupport (atlas.cutoff i)⊆e.target := by
        simpa only [←charts i] using atlas.supportCutoff i
      let rates := fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor
        smoothWeight rawSmooth hd hflag hsite solve.2.1 (originalCutoffBody atlas chart i)
        (originalCutoffBody_compact atlas chart i validCutoff)
        (originalCutoffBody_source atlas chart i validCutoff)
      let fee := completePacketOutputBound bCount ((2*n-1)-n) *
        (rates.1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
          (terminalWidth:ℝ)*(seeds.framePrice href immRef chart charts a)*rates.2)
      ∃ hy : centers i+(terminalWidth:ℝ) • y∈e.target,
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧ e.symm (centers i+(terminalWidth:ℝ) • y)=x ∧
        atlas.chart i x∈roomBase a ∧
        ∀ (start : Local) (small : (terminalWidth:ℝ)≤1) (stage : ℕ) (state : State) (radius : ℝ),
          shapeAt₀ terminalWidth a centers start small stage state radius →
          fee≤radius/4 →
          _root_.Dist.dist (physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y)
            (originalModel₀ terminalWidth i a (centers i) y,
              originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<radius := by
  obtain ⟨a,member,supply⟩ := funded_polar_complete_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,physical,inside,serve⟩ := supply centers
  refine ⟨y,hy,value,physical,inside,?_⟩
  intro start small stage state radius actual paid
  have native_inside :
      y∈(funded (rooms.chart a) (centers (rooms.chart a)) start).point ⁻¹' roomBase a := by
    change centers (rooms.chart a)+(terminalWidth:ℝ) • y∈roomBase a
    rw [value]
    exact inside
  exact actual y native_inside _ (((serve start).1).trans paid)

/-- Pay the complete output error at one fixed ratio. Its definition uses only the original cutoff atlas, before the
polar frame derivative price contributes to the absolute width bound. -/
theorem original_smoothed_target_width
    (basis₀ : Module.Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (immRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B immRef q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (radius : ℝ) (positive : 0<radius) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
      (fun h x => (fields.2.1 h x).2) smoothWeight rawSmooth hd hflag hsite solve.2.1 validCutoff
      outputPrice (radius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
    0<early.choose ∧ ∃ last>0,∀ e : Scale,(e:ℝ)/(pulseWidth:ℝ)<early.choose → (e:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        centers i+(e:ℝ) • y=atlas.chart i x ∧
          (extChartAt IM (chart i)).symm (centers i+(e:ℝ) • y)=x ∧
          ∀ (start : Local) (small : (e:ℝ)≤1) (stage : ℕ) (state : State),
            shapeAt₀ e a centers start small stage state radius →
            _root_.Dist.dist (physicalShapeJetAt (smoothed₀ e a centers start small stage state) y)
              (originalModel₀ e i a (centers i) y,
                originalFast₀ e basis₀ (chart i) a (centers i) y)<radius := by
  intro validCutoff outputPrice early
  obtain ⟨ratioPositive,last,lastPositive,pay⟩ := seeds.original_terminal_width
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href immRef rawSmooth hd hflag hsite solve.2.1 smoothWeight chart charts
    outputPrice (radius/4) (completePacketOutputBound_pos _ _).le (div_pos positive (by norm_num))
  refine ⟨ratioPositive,last,lastPositive,?_⟩
  intro e ratio narrow x
  obtain ⟨a,member,supply⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked immRef rad geom rot hd hflag hsite
    smoothWeight chart charts x
  refine ⟨a,member,?_⟩
  intro centers
  obtain ⟨y,hy,value,physical,inside,serve⟩ := supply centers
  refine ⟨y,value,physical,?_⟩
  intro start small stage state actual
  exact serve start small stage state radius actual (pay e pulseWidth ratio narrow a member).le


section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsHost" => HeldChartMark Model (n/20) × Fibre
local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "unitShell" b₀:arg c:arg k:arg =>
  nominalUnitChartCore b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

theorem native_output_count (n m h : ℕ) (pos : 0<n)
    (count_eq : m+1=(n-1).choose 2) (rowCount : h=m+(1+((2*n-1)-n))) :
    (n+1).choose 2=h+n := by
  have step (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  cases n with
  | zero => omega
  | succ k =>
    have one := step k
    have two := step (k+1)
    simp only [Nat.succ_sub_one] at count_eq
    omega

include tensor in
theorem original_output_dimension (x : M) (basis₀ : Basis (Fin n) ℝ Model)
    (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal)) :
    finrank ℝ Fibre=finrank ℝ ObsOut+finrank ℝ Model := by
  let hx := mem_extChartAt_source (I:=IM) x
  let eqv : Fibre ≃ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ) :=
    (originalChartTensorEquiv tensor hx).symm.trans (originalStressCoordinates basis₀ hx)
  have rank : finrank ℝ Fibre=(n+1).choose 2 :=
    eqv.finrank_eq.trans (by simp)
  have rowCount := Fintype.card_congr names
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rowCount
  simpa only [finrank_euclideanSpace_fin] using rank.trans (native_output_count n bCount qFrame pos «D».heldCount rowCount)

/-- The original marked unit stresses and both signed Gaussian menus buy
one tolerance for all chart cores and every late normal frame.  The
material metric, base spray and Fourier coefficients are fixed before
the polar frame and the two terminal widths enter. -/
theorem FiniteGaussianChartRooms.original_signed_sampling_radius
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (cores : «ι»→Set M)
    (compact : ∀ i,IsCompact (cores i)) (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart cores inside
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (unitShell basis₀ (chart i) (cores i)) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (unitShell basis₀ (chart i) (cores i)) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    let shell := fun i => unitShell basis₀ (chart i) (cores i)
    let base := fun (i : «ι») (w : ObsHost) => (extChartAt IM (chart i)).symm w.1.1
    let value := fun (i : «ι») (w : ObsHost) => nominalShape basis₀ (chart i) w.1
    let jet := fun (i : «ι») (w : ObsHost) => nominalJet basis₀ (chart i) w.1
    ∃ R>0,∀ i (sg : ℝ),sg=1 ∨ sg= -1 →
      ∃ rooms : Finset (ReferenceOutputRoom f (shell i) (base i) names),
        (∀ w∈shell i,∃ room∈rooms,w∈room.core) ∧ ∀ r,0<r → r≤R → ∀ room∈rooms,
          r≤room.margin ∧ room.sampled tensor metric coords (value i) (jet i) Prod.snd (fun _ => sg)
            (law i) (support i) r := by
  intro shell base value jet
  classical
  cases isEmpty_or_nonempty M with
  | inl empty =>
    exact ⟨1,zero_lt_one,fun i => (empty.false (chart i)).elim⟩
  | inr nonempty =>
    have data (i : «ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
      (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
      (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
      (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ jets total
      geometry hr hk chart cores compact inside menus i geom smooth hf hd hsf hds solved names metric positive coords
    apply finite_original_signed_reference_sampling href imm chart (fun _ (w : ObsHost) => w.1.1)
      (fun _ => contDiff_fst.comp contDiff_fst) shell (fun i => (data i).1) (fun i => (data i).2.1)
      names tensor metric positive coords (original_output_dimension («D»:=«D») tensor nonempty.some basis₀ names)
      value jet (fun _ => Prod.snd) (fun i => (data i).2.2.1) (fun i => (data i).2.2.2.1)
      (fun _ => continuous_snd.continuousOn) _ g law haar support supports
    intro i w hw sg hs
    let x := base i w
    obtain ⟨frame,_,_,_⟩ := (exists_registered_local_weak_frame f href imm x).2.2
    exact ⟨frame x,(data i).2.2.2.2 sg hs w hw (frame x)⟩


local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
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

include hh rawSmooth in
/-- Evaluate an already elected chart-and-sign book at the actual last
polar point.  The closed pulse representative is used for the book while
the equality of full operators uses the reached, unreduced pulse phase. -/
theorem original_reference_terminal_pair
    (basis₀ : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    : let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
      let x₁ := (extChartAt IM c).symm w.1.1
      let carrier := completeObservationMap names (Nrm x₁) (seeds.basis a x₁)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
        (carrier.comp (nominalShape basis₀ c w.1),
          ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) carrier).comp (nominalJet basis₀ c w.1)) := by

  intro w x₁ fr
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  let canonical := ((extChartAt IM c) x,angleMark terminalWidth x,realPhase x)
  have same : (packet w.1,angular w.1)=(packet canonical,angular canonical) :=
    nominalPacket_on_closed_representative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray q (fun h x => (fields.2.1 h x).2) c tensor
      ((extChartAt IM c) x) (angleMark terminalWidth x) (realPhase x)
  have atBase : base w=x := (extChartAt IM c).left_inv (inside mx)
  let carrier := fun u₀ : M => completeObservationMap names (Nrm u₀) (seeds.basis a u₀)
  have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have pair : (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
      ((carrier (base w)).comp (packet w.1),
        ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier (base w))).comp (angular w.1)) := by
    have valueEq : packet w.1=packet canonical := congrArg Prod.fst same
    have jetEq : angular w.1=angular canonical := congrArg Prod.snd same
    rw [atBase,valueEq,jetEq]
    let fixedAt (v : M) := (((carrier v).comp (packet ((extChartAt IM c) v,angleMark terminalWidth v,realPhase v))),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier v)).comp
        (angular ((extChartAt IM c) v,angleMark terminalWidth v,realPhase v)))
    exact (Prod.ext frozen.1 frozen.2).trans (congrArg fixedAt actual)
  exact pair

include hh rawSmooth in
/-- Spend an already chosen early operator price on the actual seed frame and the
same reached pulse. The chosen number is explicit across families of late seeds. -/
theorem original_complete_first_pair_price_at (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (K₁:ℝ)
    (bought : ∀ (trm:Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
      ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
        let w := ((extChartAt IM (chart i)) x,angleMark trm x,t)
        let T := completeObservationMap names (Nrm x) frame
        ‖T.comp (nominalShape basis₀ (chart i) w)‖≤K₁ ∧
        ‖((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) T).comp (nominalJet basis₀ (chart i) w)‖≤K₁) :
    ∀ (trm:Scale) (a:M),let i:=rooms.chart a
      ∀ (center y:Model),let point:=center+(trm:ℝ) • y
      point∈roomBase a →
      ‖originalModel₀ trm i a center y‖≤K₁ ∧ ‖originalFast₀ trm basis₀ (chart i) a center y‖≤K₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let body := originalCutoffBody atlas chart
  have inside (i:«ι») : body i⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (cut i)
  intro trm a i center y point inner
  let c:=chart i
  let x:=(extChartAt IM c).symm point
  have big : point∈Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rooms.positive a]) inner)
  have atCut : point∈tsupport (atlas.cutoff i) := subset_tsupport _ ((rooms.supported a _ big).2.1.trans_ne one_ne_zero)
  have hy : point∈(extChartAt IM c).target := cut i atCut
  have mx : x∈body i := ⟨point,atCut,rfl⟩
  let p := ((extChartAt IM c) x,angleMark trm x,nominalPulseRepresentative (realPhase x))
  let carrier := fun o:M => completeObservationMap names (Nrm o) (seeds.basis a o)
  have both := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=trm)
    tensor basis₀ i c a (charts i) (body i) (inside i) center y hy solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw x rfl mx (0:Old x)
  change (originalModel₀ trm i a center y,originalFast₀ trm basis₀ c a center y)=
    ((carrier ((extChartAt IM c).symm ((extChartAt IM c) x))).comp (nominalShape basis₀ c p),
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) (carrier ((extChartAt IM c).symm ((extChartAt IM c) x)))).comp
        (nominalJet basis₀ c p)) at both
  rw [(extChartAt IM c).left_inv (inside i mx)] at both
  have costs := bought trm i x mx (nominalPulseRepresentative (realPhase x)) (seeds.basis a x)
  exact ⟨(congrArg (fun v : (Fibre→L[ℝ]ObsOut)×(Model→L[ℝ]Fibre→L[ℝ]ObsOut) => ‖v.1‖) both).le.trans costs.1,
    (congrArg (fun v : (Fibre→L[ℝ]ObsOut)×(Model→L[ℝ]Fibre→L[ℝ]ObsOut) => ‖v.2‖) both).le.trans costs.2⟩

include hh rawSmooth in
/-- The original complete operator pair at the reached point has one price across the
preferred chart cores. The new terminal scale, observing center and seed frame are
used only when this price is spent. -/
theorem original_complete_first_pair_price (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h)) :
    ∃ K₁>0,∀ (trm:Scale) (a:M),let i:=rooms.chart a
      ∀ (center y:Model),let point:=center+(trm:ℝ) • y
      point∈roomBase a →
      ‖originalModel₀ trm i a center y‖≤K₁ ∧ ‖originalFast₀ trm basis₀ (chart i) a center y‖≤K₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  let body := originalCutoffBody atlas chart
  have inside (i:«ι») : body i⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (cut i)
  obtain ⟨K₁,positive,buy⟩ := nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) tensor chart body
    (fun i=>originalCutoffBody_compact atlas chart i (cut i)) inside hw rawSmooth hd hsf hds solve.2.1
  refine ⟨K₁,positive,?_⟩
  exact original_complete_first_pair_price_at (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw K₁
    (fun trm i x hx t frame => buy trm i x hx t names frame)

include hh rawSmooth in
theorem original_reference_cell_on_terminal_jet
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    (r sg : ℝ) (law : (unitShell basis₀ c materialCore) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (unitShell basis₀ c materialCore) → ∀ d,Set (NativeMarkSource 96 d))
    (room : ReferenceOutputRoom f (unitShell basis₀ c materialCore)
      (fun w : ObsHost => (extChartAt IM c).symm w.1.1) names)
    (hit : ((terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested):ObsHost)∈room.core)
    (paidRoom : room.sampled tensor metric coords (fun w => nominalShape basis₀ c w.1)
      (fun w => nominalJet basis₀ c w.1) Prod.snd (fun _ => sg) law support r)
    (shape : Fibre →L[ℝ] ObsOut) (deriv : Model →L[ℝ] Fibre →L[ℝ] ObsOut)
    («near» : _root_.Dist.dist (shape,deriv) (originalModel₀ terminalWidth i a center y,
      originalFast₀ terminalWidth basis₀ c a center y)≤r) :
    let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
    room.serves tensor metric coords
      (fun v => nominalShape basis₀ c v.1) (fun v => nominalJet basis₀ c v.1)
      Prod.snd (fun _ => sg) law support r w shape deriv := by
  intro w
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  have pair := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite
    smooth x actual mx tested
  change (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
    ((completeObservationMap names (Nrm (base w)) (seeds.basis a (base w))).comp (packet w.1),
     ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut)
       (completeObservationMap names (Nrm (base w)) (seeds.basis a (base w)))).comp (angular w.1)) at pair
  apply room.serves_late_jet tensor metric coords (fun z => packet z.1) (fun z => angular z.1)
    Prod.snd (fun _ => sg) law support r paidRoom w hit names (seeds.basis a (base w)) shape deriv
  rw [←pair]
  exact «near»

include hh rawSmooth in
theorem original_reference_cell_on_terminal_jet_near
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (i : «ι») (c a : M) (chart : (atlas.chart i).toPartialEquiv=extChartAt IM c)
    (materialCore : Set M) (inside : materialCore⊆(extChartAt IM c).source)
    (center y : Model) (hy : center+(terminalWidth:ℝ) • y∈(extChartAt IM c).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x : M) (actual : (extChartAt IM c).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx : x∈materialCore) (tested : Old x)
    (r sg : ℝ) (law : (unitShell basis₀ c materialCore) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (unitShell basis₀ c materialCore) → ∀ d,Set (NativeMarkSource 96 d))
    (room : ReferenceOutputRoom f (unitShell basis₀ c materialCore)
      (fun w : ObsHost => (extChartAt IM c).symm w.1.1) names)
    (hit : ((terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested):ObsHost)∈room.core)
    (paidRoom : room.sampled tensor metric coords (fun w => nominalShape basis₀ c w.1)
      (fun w => nominalJet basis₀ c w.1) Prod.snd (fun _ => sg) law support r)
    (shape : Fibre →L[ℝ] ObsOut) (deriv : Model →L[ℝ] Fibre →L[ℝ] ObsOut)
    (v : Fibre) (stressNear : ‖v-originalChartTensorEquiv tensor (inside mx) tested‖<r)
    («near» : _root_.Dist.dist (shape,deriv) (originalModel₀ terminalWidth i a center y,
      originalFast₀ terminalWidth basis₀ c a center y)<r) :
    let w : ObsHost := (terminalMark c terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
    room.servesNear tensor metric coords
      (fun v => nominalShape basis₀ c v.1) (fun v => nominalJet basis₀ c v.1)
      Prod.snd (fun _ => sg) law support r w shape deriv v := by
  intro w
  let base := fun v : ObsHost => (extChartAt IM c).symm v.1.1
  let packet := nominalShape basis₀ c
  let angular := nominalJet basis₀ c
  have pair := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i c a chart materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite
    smooth x actual mx tested
  change (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ c a center y)=
    ((completeObservationMap names (Nrm (base w)) (seeds.basis a (base w))).comp (packet w.1),
     ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut)
       (completeObservationMap names (Nrm (base w)) (seeds.basis a (base w)))).comp (angular w.1)) at pair
  apply room.servesNear_late_jet tensor metric coords (fun z => packet z.1) (fun z => angular z.1)
    Prod.snd (fun _ => sg) law support r paidRoom w hit names (seeds.basis a (base w)) shape deriv v stressNear
  rw [←pair]
  exact «near»

local notation "materialBody" chart:arg i:arg => originalCutoffBody atlas chart i
local notation "roomShell" basis₀:arg chart:arg i:arg => unitShell basis₀ (chart i) (materialBody chart i)
local notation "outputRoom" basis₀:arg chart:arg i:arg =>
  ReferenceOutputRoom f (roomShell basis₀ chart i) (fun w : ObsHost => (extChartAt IM (chart i)).symm w.1.1) names

/-- The cell book fixes the original Haar laws and compact sampling supports
for both signs.  The same book is used at all reached solution states. -/
def originalTerminalOrbitBook (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ) : Prop :=
  ∀ i (sg : ℝ),sg=1 ∨ sg= -1 → ∃ J : Finset (outputRoom basis₀ chart i),
    (∀ w∈roomShell basis₀ chart i,∃ room∈J,w∈room.core) ∧ ∀ room∈J,r≤room.margin ∧
      room.sampled tensor metric coords (fun w => nominalShape basis₀ (chart i) w.1)
        (fun w => nominalJet basis₀ (chart i) w.1) Prod.snd (fun _ => sg) (law i) (support i) r

/-- The original chart and the two signs each have a finite set of rooms.
The source, Haar law, angular arity and perturbation window of every
center in a room are chosen before a terminal frame is supplied. -/
structure OriginalTerminalTemplates (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)) (r:ℝ) where
  rooms : (i:«ι»)→Bool→Finset (outputRoom basis₀ chart i)
  cover : ∀ i s w,w∈roomShell basis₀ chart i → ∃ R∈rooms i s,w∈R.core
  margin : ∀ i s (R:rooms i s),r≤R.val.margin
  template : ∀ i s (R:rooms i s),ReferenceOutputRoom.SamplingTemplate R.val tensor metric coords
    (fun w => nominalShape basis₀ (chart i) w.1) (fun w => nominalJet basis₀ (chart i) w.1)
    Prod.snd (fun _ => if s then (1:ℝ) else -1) (law i) (support i) r

/-- Forget the extra tests while retaining the precise sources, centers, signed
cells, laws and compact supports in this menu. -/
theorem OriginalTerminalTemplates.orbitBook
    {basis₀:Basis (Fin n) ℝ Model} {chart:«ι»→M}
    {metric:Fibre≃L[ℝ]StrongDual ℝ Fibre} {coords:Basis (Fin n) ℝ Model}
    {law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d)}
    {support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)} {r:ℝ}
    (book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r := by
  have signed (i:«ι») (side:Bool) :
      ∃ J:Finset (outputRoom basis₀ chart i),
        (∀ w∈roomShell basis₀ chart i,∃ room∈J,w∈room.core) ∧
        ∀ room∈J,r≤room.margin ∧ room.sampled tensor metric coords
          (fun w=>nominalShape basis₀ (chart i) w.1) (fun w=>nominalJet basis₀ (chart i) w.1)
          Prod.snd (fun _=>if side then (1:ℝ) else -1) (law i) (support i) r := by
    refine ⟨book.rooms i side,book.cover i side,?_⟩
    intro room hr
    let R:book.rooms i side:=⟨room,hr⟩
    let T:=book.template i side R
    exact ⟨book.margin i side R,T.null,T.covector,T.source,T.specified,T.centers,T.cell,T.window,
      T.positive,T.cover,T.paid⟩
  intro i sg hs
  rcases hs with rfl | rfl
  · simpa using signed i true
  · simpa using signed i false

theorem originalTerminalOrbitBook.templates (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (law : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support : (i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d)) (r:ℝ)
    (bought : originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    Nonempty (OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) tensor basis₀ chart metric coords law support r) := by
  classical
  let sign (s:Bool) : ℝ := if s then 1 else -1
  have hsign (s:Bool) : sign s=1 ∨ sign s= -1 := by cases s <;> simp [sign]
  choose rooms cover paid using fun (i:«ι») (s:Bool) => bought i (sign s) (hsign s)
  refine ⟨⟨rooms,cover,fun i s R => (paid i s R.val R.property).1,?_⟩⟩
  intro i s R
  exact Classical.choice (R.val.sampling_template tensor metric coords
    (fun w => nominalShape basis₀ (chart i) w.1) (fun w => nominalJet basis₀ (chart i) w.1)
    Prod.snd (fun _ => sign s) (law i) (support i) r (paid i s R.val R.property).2)

section IndexedTerminalCells

variable {atlas names tensor}

variable {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι»→M}
  {metric : Fibre≃L[ℝ] StrongDual ℝ Fibre} {coords : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {laws : (i:«ι»)→(nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i))→∀ d,Measure (NativeMarkSource 96 d)}
  {bodies : (i:«ι»)→(nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) tensor g (originalCutoffBody atlas chart i))→∀ d,Set (NativeMarkSource 96 d)} {r:ℝ}
  (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) tensor basis₀ chart metric coords laws bodies r)

local notation "shapeₗ" i:arg => (fun w : ObsHost => nominalShape basis₀ (chart i) w.1)
local notation "jetₗ" i:arg => (fun w : ObsHost => nominalJet basis₀ (chart i) w.1)
local notation "signₗ" s:arg => (if s then (1:ℝ) else -1)

/-- A finite template index together with the actual late material mark and
actual orthogonal action. The latter two determine the stem fed to the cell. -/
structure OriginalTerminalTemplates.Address (i:«ι») (side:Bool) where
  room : book.rooms i side
  center : (book.template i side room).centers
  mark : ObsHost
  inCore : mark∈room.val.core
  action : ObsOut→L[ℝ]ObsOut
  orthogonal : action∈orthogonalOutputActions ObsOut
  selected : (⟨(mark,action),inCore,orthogonal⟩ : room.val.core ×ˢ orthogonalOutputActions ObsOut)∈
    (book.template i side room).window center

variable {i:«ι»} {side:Bool}
local notation "tmpl" a:arg => book.template i side (OriginalTerminalTemplates.Address.room a)
local notation "sourceₗ" a:arg => (tmpl a).source (OriginalTerminalTemplates.Address.center a).val
local notation "cellₗ" a:arg => (tmpl a).cell (OriginalTerminalTemplates.Address.center a)
local notation "sheetₗ" a:arg =>
  (⟨(OriginalTerminalTemplates.Address.center a).val.val.1,
     (OriginalTerminalTemplates.Address.room a).val.subset (OriginalTerminalTemplates.Address.center a).val.property.1⟩ :
    roomShell basis₀ chart i)
local notation "stemₗ" a:arg => (OriginalTerminalTemplates.Address.mark a,OriginalTerminalTemplates.Address.action a)

theorem OriginalTerminalTemplates.address_at (i:«ι») (side:Bool) (w:ObsHost)
    (inside:w∈roomShell basis₀ chart i)
    (frame:CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm ((extChartAt IM (chart i)).symm w.1.1)) :
    let fr := completeObservationMap names (Nrm ((extChartAt IM (chart i)).symm w.1.1)) frame
    ∃ a : book.Address i side,a.mark=w ∧
      outputOrbitShape (a.room.val.shape (shapeₗ i)) (a.mark,a.action)=fr.comp ((shapeₗ i) w) ∧
      outputOrbitJet (a.room.val.jet (jetₗ i)) (a.mark,a.action)=
        ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) w) := by
  intro fr
  obtain ⟨R,hR,hit⟩ := book.cover i side w inside
  let room : book.rooms i side := ⟨R,hR⟩
  obtain ⟨O,orth,k,selected,hC,hD⟩ := (book.template i side room).select_late_pair w hit names frame
  exact ⟨⟨room,k,w,hit,O,orth,selected⟩,rfl,hC,hD⟩


/-- The action of this selected stem gives the whole output and its angular
jet in the prescribed frame at the same physical base point. -/
def OriginalTerminalTemplates.Address.readsFrame (a:book.Address i side)
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) : Prop :=
  let x₀ := (extChartAt IM (chart i)).symm a.mark.1.1
  let fr := completeObservationMap names (Nrm x₀) (frame x₀)
  outputOrbitShape (a.room.val.shape (shapeₗ i)) (stemₗ a)=fr.comp ((shapeₗ i) a.mark) ∧
    outputOrbitJet (a.room.val.jet (jetₗ i)) (stemₗ a)=
      ((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) a.mark)

/-- The source stored by the template at the identity action already supplies
surjectivity of this reference row. The late action is therefore determined by
the entire shape, even in the presence of repeated singular values. -/
theorem OriginalTerminalTemplates.Address.reference_onto (a:book.Address i side) :
    Surjective (a.room.val.shape (shapeₗ i) a.mark) := by
  let idMap:=ContinuousLinearMap.id ℝ ObsOut
  let basePoint:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=
    ⟨(a.mark,idMap),a.inCore,fun _=>rfl⟩
  have onto:=((book.template i side a.room).source basePoint).onto
  change Surjective (idMap.comp (a.room.val.shape (shapeₗ i) a.mark)) at onto
  simpa only [idMap,ContinuousLinearMap.id_comp] using onto

/-- Express the registered action using the two actual normal frames at the
same material point, in the original output ordering. -/
def OriginalTerminalTemplates.Address.registeredAction (a:book.Address i side)
    (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) : ObsOut≃ₗᵢ[ℝ]ObsOut :=
  let R:=a.room.val
  let p:=R.base a.mark
  completeObservationOutputEquiv names names (Nrm p) (R.frame p) (frames p)

theorem OriginalTerminalTemplates.Address.action_eq_registered (a:book.Address i side)
    (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    (reads:a.readsFrame book frames) :
    a.action=(a.registeredAction book frames).toContinuousLinearEquiv.toContinuousLinearMap := by
  let R:=a.room.val
  let p:=R.base a.mark
  let x:=(extChartAt IM (chart i)).symm a.mark.1.1
  have material:p=x:=R.same a.mark a.inCore a.mark (by simpa only [dist_self] using R.positive.le)
  have row:a.action.comp (R.shape (shapeₗ i) a.mark)=
      (completeObservationMap names (Nrm x) (frames x)).comp ((shapeₗ i) a.mark):=reads.1
  rw [←material] at row
  have moved:=(completeObservation_output_pair names names (Nrm p) (R.frame p) (frames p)
    ((shapeₗ i) a.mark) ((jetₗ i) a.mark)).1
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨q,rfl⟩:=a.reference_onto book v
  exact congrArg (fun T:Fibre→L[ℝ]ObsOut=>T q) (row.trans moved.symm)

/-- The weak read of the nominated covector at the live action is bounded
by its physical image. Only the registered spare coordinates of the old
frame are used, so the estimate is independent of the ordinary gains. -/
theorem OriginalTerminalTemplates.Address.weak_read_at_registered
    (a:book.Address i side) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    (reads:a.readsFrame book frames) {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (F₁:ObsOut→L[ℝ]Target) (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖F₁ v‖)
    (cov:StrongDual ℝ ObsOut) :
    ‖nativeWeakOutputRead names (cov.comp a.action)‖≤‖F₁ ((InnerProductSpace.toDual ℝ ObsOut).symm cov)‖ := by
  let v:ObsOut:=(InnerProductSpace.toDual ℝ ObsOut).symm cov
  let z:=terminalNonordinaryProjection F₀ v
  have agrees (k:Rnormal):z (names.symm (.inr (.inr k)))=v (names.symm (.inr (.inr k))):=by
    let slot:=names.symm (.inr (.inr k))
    have read:=terminalNonordinaryProjection_coordinate F₀ v slot
    rw [if_neg (spare k),mul_one] at read
    simpa only [z,EuclideanSpace.basisFun_inner] using read
  let p:=a.room.val.base a.mark
  have weak:=completeObservationOutputEquiv_weak_read_bound names names (Nrm p) (a.room.val.frame p)
    (frames p) cov z agrees
  rw [a.action_eq_registered book frames reads]
  exact weak.trans (phys v)


def OriginalTerminalTemplates.Address.physicalAt (a:book.Address i side) (x:M)
    (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) (v:Fibre) : Prop :=
  a.readsFrame book frame ∧ ∃ old:Old x,stressMetricForm g x old old=1 ∧ old∈kernel ∧
    a.mark=(stamp,originalChartTensorEquiv tensor hx old) ∧
    ‖v-originalChartTensorEquiv tensor hx old‖<r

/-- Local perturbations keep the selected center and the literal stem.
All members of the stress ball use the same law and the same full measured jet. -/
def OriginalTerminalTemplates.Address.Box (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (v:Fibre) (d:ℝ) : Prop :=
  0<d ∧ Metric.ball y d⊆N.domain ∧
  ∀ z∈Metric.ball y d,let sample := (stemₗ a,(N.row z,fderiv ℝ N.row z))
    (cellₗ a).works tensor metric coords (sourceₗ a) (laws i (sheetₗ a) (cellₗ a).d)
      (bodies i (sheetₗ a) (cellₗ a).d) sample ∧
    ∀ v'∈Metric.ball v d,∀ scale:ℝ,0≤scale → scale≤r →
      ∀ t∈bodies i (sheetₗ a) (cellₗ a).d,
        r<(cellₗ a).sampledStress tensor (sourceₗ a).chart sample v' (signₗ side) scale t

theorem OriginalTerminalTemplates.Address.open_box (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (inside:y∈N.domain)
    (v:Fibre) (nearStress:‖v-a.mark.2‖<r)
    (nearJet : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (outputOrbitShape (a.room.val.shape (shapeₗ i)) (stemₗ a),
       outputOrbitJet (a.room.val.jet (jetₗ i)) (stemₗ a))<r) :
    ∃ d:ℝ,a.Box book N y v d := by
  let T := tmpl a
  let z₀ : a.room.val.core ×ˢ orthogonalOutputActions ObsOut := ⟨stemₗ a,a.inCore,a.orthogonal⟩
  let nominal := (outputOrbitShape (a.room.val.shape (shapeₗ i)) z₀,
    outputOrbitJet (a.room.val.jet (jetₗ i)) z₀)
  let jet := fun z : Model => (N.row z,fderiv ℝ N.row z)
  have smooth := N.rowSmooth.contDiffAt (N.openDomain.mem_nhds inside)
  have first := (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds inside)
  have «near» : ∀ᶠ z in 𝓝 y,z∈N.domain ∧ jet z∈Metric.ball nominal r :=
    (N.openDomain.mem_nhds inside).inter ((smooth.continuousAt.prodMk first.continuousAt)
      (Metric.isOpen_ball.mem_nhds nearJet))
  obtain ⟨b₁,bpos,sub⟩ := Metric.mem_nhds_iff.mp «near»
  let d := min b₁ (r-‖v-a.mark.2‖)
  have hd : 0<d := lt_min bpos (sub_pos.mpr nearStress)
  have paid := (T.paid a.center).2.2.2.2.2.2 z₀ a.selected (stemₗ a)
    (by simpa using T.positive.le)
  have within : Metric.ball y d⊆Metric.ball y b₁ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨d,hd,fun _ hz=>(sub (within hz)).1,?_⟩
  intro z hz sample
  have clos := max_lt_iff.mp (show max (_root_.Dist.dist (N.row z) nominal.1)
    (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)<r from (sub (within hz)).2)
  have test := paid (N.row z) (by simpa only [dist_eq_norm] using clos.1.le)
    (fderiv ℝ N.row z) (by simpa only [dist_eq_norm] using clos.2.le)
  have applyTest (q:Fibre) (hq:‖q-a.mark.2‖≤r) :=
    test q (by
      change ‖q-(a.room.val.stress (shapeₗ i) Prod.snd T.null a.mark:Fibre)‖≤r
      rwa [a.room.val.stress_eq _ _ T.null _ a.inCore])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(applyTest a.mark.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  have step : _root_.Dist.dist q v<r-‖v-a.mark.2‖ :=
    (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  have close : _root_.Dist.dist q a.mark.2<r := by
    have tri := dist_triangle q v a.mark.2
    rw [dist_eq_norm v a.mark.2] at tri
    linarith
  exact (applyTest q (by simpa only [dist_eq_norm] using close.le)).2

include hh rawSmooth in
/-- The chart is evaluated in its actual terminal frame. A closed pulse
representative supplies the original mark, and the unchanged complete model pair
puts this reached chart inside the chosen indexed perturbation box. -/
theorem OriginalTerminalTemplates.reached_box_with_frame
    (a:M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (materialCore:Set M) (inside:materialCore⊆(extChartAt IM (chart i)).source)
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx:x∈materialCore) (old:Old x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor (inside mx) old‖<r)
    («near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ addr:book.Address i side,addr.mark=(terminalMark (chart i) terminalWidth x,
      originalChartTensorEquiv tensor (inside mx) old) ∧ addr.readsFrame book (seeds.basis a) ∧
      ∃ d:ℝ,addr.Box book N y v d := by
  let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old)
  let x₀ := (extChartAt IM (chart i)).symm w.1.1
  obtain ⟨addr,selected,hC,hJ⟩ := book.address_at i side w inShell (seeds.basis a x₀)
  obtain ⟨d,paid⟩ := addr.open_box book N y atN v (by simpa only [selected] using stressNear) (by
    have equation := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      tensor basis₀ i (chart i) a (charts i) materialCore inside center y hy solve hs rangeχ marked imm rad
      geom rot hd hflag hsite smooth x actual mx old
    rw [hC,hJ,←equation]
    exact «near»)
  refine ⟨addr,selected,?_,d,paid⟩
  unfold OriginalTerminalTemplates.Address.readsFrame
  simpa only [selected] using And.intro hC hJ

include hh rawSmooth in
/-- Forget the two explicit operator identities while keeping the same address and box. -/
theorem OriginalTerminalTemplates.reached_box
    (a:M) (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (materialCore:Set M) (inside:materialCore⊆(extChartAt IM (chart i)).source)
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (mx:x∈materialCore) (old:Old x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor (inside mx) old‖<r)
    («near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ addr:book.Address i side,addr.mark=(terminalMark (chart i) terminalWidth x,
      originalChartTensorEquiv tensor (inside mx) old) ∧ ∃ d:ℝ,addr.Box book N y v d := by
  obtain ⟨addr,hw,_,d₁,box⟩ := book.reached_box_with_frame (side:=side) (terminalWidth:=terminalWidth)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    a charts materialCore inside center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    x actual mx old N atN v inShell stressNear «near»
  exact ⟨addr,hw,d₁,box⟩

/-- A finite family of possible material stems is fixed in each purchased
room. The smaller radius is used to locate the anchors only. The cell
guard, tested stress tolerance, angular radius and laws remain those of
the original template. -/
structure OriginalTerminalTemplates.Anchors (δ₁:ℝ) (positive:0<δ₁) (small:δ₁≤r) where
  family : ∀ i side (R:book.rooms i side),((book.template i side R).smaller δ₁ positive small).AnchoredFamily

theorem OriginalTerminalTemplates.has_anchors (δ₁:ℝ) (positive:0<δ₁) (small:δ₁≤r) :
    Nonempty (book.Anchors δ₁ positive small) :=
  ⟨⟨fun i side R=>Classical.choice (((book.template i side R).smaller δ₁ positive small).anchored_family)⟩⟩

section FixedIndexedStems

variable {book} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)

abbrev OriginalTerminalTemplates.Anchors.Label (i:«ι») (side:Bool) :=
  Σ R:book.rooms i side,Fin (anchors.family i side R).count

local notation "anchorFam" l₁:arg => anchors.family _ _ (Sigma.fst l₁)
local notation "anchorHost" l₁:arg => (l₁.1.val.core ×ˢ orthogonalOutputActions ObsOut)

def OriginalTerminalTemplates.Anchors.matched (l:anchors.Label i side) (z:anchorHost l)
    (member:z∈(anchorFam l).window l.2) : book.Address i side :=
  {room:=l.1,center:=(anchorFam l).index l.2,mark:=z.val.1,inCore:=z.property.1,
   action:=z.val.2,orthogonal:=z.property.2,selected:=(anchorFam l).inside l.2 member}

def OriginalTerminalTemplates.Anchors.frozen (l:anchors.Label i side) : book.Address i side :=
  anchors.matched l ((anchorFam l).anchor l.2) ((anchorFam l).at_anchor l.2)

/-- One of the fixed labels matches the entire actual physical pair.
The late action is retained as the reference point of the perturbation. -/
theorem OriginalTerminalTemplates.Anchors.select (i:«ι») (side:Bool) (w:ObsHost)
    (inShell:w∈roomShell basis₀ chart i)
    (frames:(x:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) :
    ∃ l:anchors.Label i side,∃ z:anchorHost l,∃ member:z∈(anchorFam l).window l.2,
      (anchors.matched l z member).mark=w ∧ (anchors.matched l z member).readsFrame book frames := by
  obtain ⟨R,inRooms,inRoom⟩ := book.cover i side w inShell
  let entry : book.rooms i side := ⟨R,inRooms⟩
  let A := anchors.family i side entry
  obtain ⟨action,orth,l,close,value,jet⟩ :=
    A.select_late_pair w inRoom names (frames ((extChartAt IM (chart i)).symm w.1.1))
  let z : R.core ×ˢ orthogonalOutputActions ObsOut := ⟨(w,action),inRoom,orth⟩
  have member : z∈A.window l := close (Metric.mem_closedBall_self A.positive.le)
  exact ⟨⟨entry,l⟩,z,member,rfl,value,jet⟩

/-- A prescribed spatial ball is licensed when the complete row and its
derivative stay in the original cell tube on that ball. The stress ball
is centered at the live material stress of the same anchor. -/
theorem OriginalTerminalTemplates.Anchors.frozen_box_on_ball (l:anchors.Label i side)
    (live:anchorHost l) (member:live∈(anchorFam l).window l.2)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (s:ℝ) (hs:0<s) (small:s≤r)
    (inside:Metric.ball y s⊆N.domain)
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (outputOrbitShape (l.1.val.shape (shapeₗ i)) live.val,
       outputOrbitJet (l.1.val.jet (jetₗ i)) live.val)≤r) :
    (anchors.frozen l).Box book N y live.val.1.2 s := by
  let A := anchorFam l
  let T := book.template i side l.1
  have stemNear : _root_.Dist.dist (A.stem l.2) live.val≤r :=
    (A.stem_near l.2 live member).le.trans (by linarith only [δpos,δsmall])
  have paid := (T.paid (A.index l.2)).2.2.2.2.2.2 live (A.inside l.2 member) (A.stem l.2) stemNear
  refine ⟨hs,inside,?_⟩
  intro z hz sample
  have clos := max_le_iff.mp (show max
    (_root_.Dist.dist (N.row z) (outputOrbitShape (l.1.val.shape (shapeₗ i)) live.val))
    (_root_.Dist.dist (fderiv ℝ N.row z) (outputOrbitJet (l.1.val.jet (jetₗ i)) live.val))≤r from «near» z hz)
  have test := paid (N.row z) (by simpa only [dist_eq_norm] using clos.1)
    (fderiv ℝ N.row z) (by simpa only [dist_eq_norm] using clos.2)
  have read (q:Fibre) (hq:‖q-live.val.1.2‖≤r) :=
    test q (by
      change ‖q-(l.1.val.stress (shapeₗ i) Prod.snd T.null live.val.1:Fibre)‖≤r
      rwa [l.1.val.stress_eq _ _ T.null _ live.property.1])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(read live.val.1.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  exact (read q (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hq).le.trans small)).2

/-- The mark fed to every column in this box is the fixed anchor.
Each occurrence of the stress perturbation is compared with the live
material stress to which the complete pair was matched. -/
theorem OriginalTerminalTemplates.Anchors.frozen_open_box (l:anchors.Label i side)
    (z₀:anchorHost l) (member:z₀∈(anchorFam l).window l.2)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (atN:y∈N.domain)
    (v:Fibre) (nearStress:‖v-z₀.val.1.2‖<r)
    (nearJet:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
       (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
        outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)<r) :
    ∃ t:ℝ,(anchors.frozen l).Box book N y v t := by
  let A := anchorFam l
  let T := book.template i side l.1
  let nominal := (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
    outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)
  let jet := fun z:Model=>(N.row z,fderiv ℝ N.row z)
  have sm := N.rowSmooth.contDiffAt (N.openDomain.mem_nhds atN)
  have first := (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds atN)
  have close : ∀ᶠ z in 𝓝 y,z∈N.domain ∧ jet z∈Metric.ball nominal r :=
    (N.openDomain.mem_nhds atN).inter
      ((sm.continuousAt.prodMk first.continuousAt) (Metric.isOpen_ball.mem_nhds nearJet))
  obtain ⟨h,hpos,within⟩ := Metric.mem_nhds_iff.mp close
  let t := min h (r-‖v-z₀.val.1.2‖)
  have ht : 0<t := lt_min hpos (sub_pos.mpr nearStress)
  have sub : Metric.ball y t⊆Metric.ball y h := Metric.ball_subset_ball (min_le_left _ _)
  have stemNear : _root_.Dist.dist (A.stem l.2) z₀.val≤r :=
    (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos,δsmall])
  have gate := (T.paid (A.index l.2)).2.2.2.2.2.2 z₀ (A.inside l.2 member) (A.stem l.2) stemNear
  refine ⟨t,ht,fun _ hz=>(within (sub hz)).1,?_⟩
  intro z hz sample
  have «near» := max_lt_iff.mp (show max (_root_.Dist.dist (N.row z) nominal.1)
    (_root_.Dist.dist (fderiv ℝ N.row z) nominal.2)<r from (within (sub hz)).2)
  have test := gate (N.row z) (by simpa only [dist_eq_norm] using «near».1.le)
    (fderiv ℝ N.row z) (by simpa only [dist_eq_norm] using «near».2.le)
  have read (q:Fibre) (hq:‖q-z₀.val.1.2‖≤r) :=
    test q (by
      change ‖q-(l.1.val.stress (shapeₗ i) Prod.snd T.null z₀.val.1:Fibre)‖≤r
      rwa [l.1.val.stress_eq _ _ T.null _ z₀.property.1])
      (signₗ side) (by simpa using T.positive.le)
  refine ⟨(read z₀.val.1.2 (by simpa using T.positive.le)).1,?_⟩
  intro q hq
  have step : _root_.Dist.dist q v<r-‖v-z₀.val.1.2‖ :=
    (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  have tri := dist_triangle q v z₀.val.1.2
  rw [dist_eq_norm q z₀.val.1.2,dist_eq_norm v z₀.val.1.2] at tri
  exact (read q (by linarith only [step,tri])).2

/-- The live comparison and the frozen polynomial stem have separate
fields. The original full row is read in the live frame, and only the
fixed anchor enters the integrand of the new menu. -/
def OriginalTerminalTemplates.Anchors.Hit (l:anchors.Label i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (y:Model) (x:M)
    (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
    (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u) (v:Fibre) : Prop :=
  ∃ z:anchorHost l,∃ member:z∈(anchorFam l).window l.2,
    (anchors.matched l z member).physicalAt book x hx stamp kernel frames v ∧
    ∃ t:ℝ,(anchors.frozen l).Box book N y v t

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_hit
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center y:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {p | χ h p=1})
    (imm:∀ p,Injective (mfderiv IM 𝓘(ℝ,Amb) f p)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (x:M) (hx:x∈(extChartAt IM (chart i)).source)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x) (old:Old x)
    (unit:stressMetricForm g x old old=1) (ker:old∈actualAngularKernel terminalWidth x)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N:NormalMeanChart Fibre qFrame F₁ e₁ σ₁) (atN:y∈N.domain) (v:Fibre)
    (inShell:((terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old):ObsHost)
      ∈roomShell basis₀ chart i)
    (stressNear:‖v-originalChartTensorEquiv tensor hx old‖<r)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalModel₀ terminalWidth i a center y,originalFast₀ terminalWidth basis₀ (chart i) a center y)<r) :
    ∃ l:anchors.Label i side,anchors.Hit l N y x hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) v := by
  let w:ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
  obtain ⟨l,z₀,mem,atOld,carried⟩ := anchors.select i side w inShell (seeds.basis a)
  let adr := anchors.matched l z₀ mem
  have inside:({x}:Set M)⊆(extChartAt IM (chart i)).source := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hx
  have model := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) {x} inside center y hy solve hs rangeχ marked imm rad geom rot
    hd hflag hsite smooth x actual (mem_singleton x) old
  let realPair := fun w:ObsHost =>
    let x₁ := (extChartAt IM (chart i)).symm w.1.1
    let fr := completeObservationMap names (Nrm x₁) (seeds.basis a x₁)
    (fr.comp ((shapeₗ i) w),((ContinuousLinearMap.compL ℝ Fibre ObsRaw ObsOut) fr).comp ((jetₗ i) w))
  have identity : (outputOrbitShape (l.1.val.shape (shapeₗ i)) z₀.val,
      outputOrbitJet (l.1.val.jet (jetₗ i)) z₀.val)=realPair adr.mark :=
    Prod.ext carried.1 carried.2
  have matches := identity.trans ((congrArg realPair atOld).trans model.symm)
  have close : ‖v-z₀.val.1.2‖<r := by
    change ‖v-adr.mark.2‖<r
    rw [atOld]
    exact stressNear
  obtain ⟨t,box⟩ := anchors.frozen_open_box l z₀ mem N y atN v close (by rw [matches]; exact «near»)
  exact ⟨l,z₀,mem,⟨carried,old,unit,ker,atOld,stressNear⟩,t,box⟩

end FixedIndexedStems

end IndexedTerminalCells

end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

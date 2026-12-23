import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Coefficients.NativeMaterialEnergyTransport
import CriticalEmbedding.Coefficients.NativePurchasedCurvatureWidths
import CriticalEmbedding.Coefficients.NativePreferredGaussianProgram
import CriticalEmbedding.Coefficients.NativeMeasuredNormalCalibration

/-! Modular slice `NativeMeasuredNormalFrames` extracted from `NativeMeasuredSmoothedShape.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 5000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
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
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_le_of_dist_le_and_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : _root_.Dist.dist x y ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have h1 : ‖x - y‖ ≤ a := by
    have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
    exact hd.symm ▸ hxy
  have hx : x = (x - y) + y := by
    apply ContinuousLinearMap.ext
    intro v
    exact (sub_add_cancel (x v) (y v)).symm
  calc ‖x‖ = ‖(x - y) + y‖ := congrArg (fun f : E →L[ℝ] F => ‖f‖) hx
       _ ≤ ‖x - y‖ + ‖y‖ := ContinuousLinearMap.opNorm_add_le (x - y) y
       _ ≤ a + b := add_le_add h1 hy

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
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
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
    (fun x => fundedTerminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => fundedTerminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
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
        (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
      (fundedHistoryStrength «D» χ strength (fun x =>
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
local notation "funded" i:arg y:arg start:arg => jetWithNativeTangentLift
  (receiptCarriedWindow
    (terminalFourierChartData
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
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
            pulseWidth x)))
      (pull i))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) (pull i))
    (fun y₀ => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) k) j ∘ (pull i))
    (fun j => fundedHistoryStrength «D» χ strength (fun x =>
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


section OriginalFrozenTarget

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


section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsHost" => HeldChartMark Model (n/20) × Fibre
local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "unitShell" b₀:arg c:arg k:arg =>
  nominalUnitChartCore (f:=f) b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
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

local notation "materialBody" chart:arg i:arg => originalCutoffBody atlas chart i
local notation "roomShell" basis₀:arg chart:arg i:arg => unitShell basis₀ (chart i) (materialBody chart i)
local notation "outputRoom" basis₀:arg chart:arg i:arg =>
  ReferenceOutputRoom f (roomShell basis₀ chart i) (fun w : ObsHost => (extChartAt IM (chart i)).symm w.1.1) names

local notation "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀


section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint

include hh in
/-- The late Gaussian frame is the original gained frame on the actual
native chart. Both polar operations preserve the gained norm at this
center. The bounds use only the strength elected before the run. -/
theorem reached_polar_normal_frame_two_sided (a:M) (centers:«ι»→Model) (start:Local)
    (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x))
    (small:(terminalWidth:ℝ)≤1) (y:Model) :
      let i := rooms.chart a
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      y∈V → ∀ (σ:ℝ) (N:NormalMeanChart Fibre qFrame Fbar e σ), y∈N.domain →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.frame y=actual y ∧ ‖N.frame y‖≤1 ∧ ∀ v:ObsOut,
          strength⁻¹*‖v‖≤‖N.frame y v‖ ∧ ‖N.frame y v‖=‖strength₁ y v‖ := by
  intro i w₀ V w frame f₀ f₁ base strength₁ moved actual native e paid yV σ N yN affine
  have ye := N.inside yN
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have smooth := (physical_chart_immersion Fbar hf hi e (native.maximal i)).1
  have centered (z:Model) : f₁ z=(terminalWidth:ℝ)⁻¹ • G z-off :=
    smul_sub (terminalWidth:ℝ)⁻¹ _ _
  have property := scaled_terminal_shape_reading tensor e.open_target G f₁ smooth (terminalWidth:ℝ)
    terminalWidth.property αt off centered moved strength₁
  let H := firstJetNormal (fderiv ℝ G y)
  have inH (v:ObsOut) : actual y v∈H := by
    change actual y v∈firstJetNormal (fderiv ℝ G y)
    rw [←(property y ye).1]
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection
      (terminalCarrierFrame w frame y (strength₁ y v))∈_
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  obtain ⟨L,_,frames⟩ := affine
  have atY : N.frame y=H.starProjection.comp (actual y) := by
    rw [frames]
    simp only [H,sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id]
    rfl
  have same : N.frame y=actual y := by
    rw [atY]
    apply ContinuousLinearMap.ext
    intro v
    exact Submodule.starProjection_eq_self_iff.mpr (inH v)
  have injN : Injective (N.frame y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let l := InnerProductSpace.toDual ℝ ObsOut v
    let p := (l.comp (N.row y)).toLinearMap.comp N.stress.symm.toLinearMap
    have eq : p.comp (symmetricSquareQuotient Model) = 0 := by
      apply TensorProduct.ext'
      intro a₀ b₀
      change inner ℝ v (N.row y (N.stress.symm (symmetricSquareProduct Model a₀ b₀))) = 0
      rw [N.shape y yN,real_inner_smul_right,(N.frame y).adjoint_inner_right,hv,inner_zero_left,mul_zero]
    have vanish (w₀ : SymmetricSquare Model) : p w₀ = 0 := by
      induction w₀ using Submodule.Quotient.induction_on with
      | _ t => exact DFunLike.congr_fun eq t
    obtain ⟨t,ht⟩ := N.onto y yN v
    have val := vanish (N.stress t)
    change inner ℝ v (N.row y (N.stress.symm (N.stress t))) = 0 at val
    rw [N.stress.symm_apply_apply,ht] at val
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp val
  have inj : Injective (actual y) := same ▸ injN
  obtain ⟨strengthEq,one,old⟩ := paid
  obtain ⟨image,cut,mid⟩ := old y yV
  have bound := terminal_frame_from_funded_normals w frame f₀ f₁ y one image cut mid inj
  refine ⟨same,same.symm ▸ bound.1,?_⟩
  intro v
  rw [same,←strengthEq]
  exact bound.2 v


include hh in
/-- The nonordinary projection keeps its full size in the reached frame at the
center. The comparison uses the installed held gain on the same row index. -/
theorem reached_nonordinary_frame_read (a:M) (centers:«ι»→Model) (start:Local)
    (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x))
    (small:(terminalWidth:ℝ)≤1) (y:Model) :
      let i := rooms.chart a
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      y∈V → ∀ (σ:ℝ) (N:NormalMeanChart Fibre qFrame Fbar e σ), y∈N.domain →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
        N.frame y=actual y ∧ ‖N.frame y‖≤1 ∧ ∀ v:ObsOut,
          ‖terminalNonordinaryProjection frame v‖≤‖N.frame y v‖ := by
  intro i w₀ V w frame f₀ f₁ base strength₁ moved actual native e paid innerY σ N yN affine
  obtain ⟨same,bounded,norms⟩:=reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) a centers start Fbar hf hi small y paid innerY
    σ N yN affine
  refine ⟨same,bounded,fun v=>?_⟩
  rw [(norms v).2]
  exact terminalNonordinaryProjection_held_norm frame w.C y v

include hh in
/-- The analytic state and the original column and complete first-jet receipts pay for the
calibrated row of this very chart on its observation buffer. The normal projector is formed
from the width-normalized map. Its parameter price is chosen before the state and its scale. -/
theorem reached_affine_normal_row_price (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (v:ℝ)≤β →
      ∀ (S:Set Model) (y:Model),y∈S → S⊆V∩e.target → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ (basis₀:Basis (Fin n) ℝ Model) (chart:«ι»→M) (tol:ℝ),
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| * P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((tol+‖fast‖+R)*K))*R) := by
  intro m₁ P
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Cproj,positive,purchase⟩ := AffineMeasuredShapeChart.normalized_weighted_row
    (n:=n) (qFrame:=qFrame) (M:=M) tensor d₁ α₀ P hα hP
  refine ⟨Cproj,positive,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit S y hy inner window
    N affine value deriv metric K early basis₀ chart tol old fast «near» H R
  have observed : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  obtain ⟨first,slope,curve⟩ := normalized_native_shape_budget atlas centers terminalWidth small
    blocks.block g Fout αt L α₀ low stage state analytic m₁ grade v unit fit i V observed
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  let Ω := V ∩ e.target
  have opV : IsOpen V := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_id.const_smul _))
  have op : IsOpen Ω := opV.inter e.open_target
  have facts := analytic.native_tables small
  have smooth : ContDiffOn ℝ ∞ G Ω :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono inter_subset_right
  have centered : (fun z => (terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z
    exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have inject : ∀ z∈Ω,Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (first z hz.1).2 (u₁-u₂)
    change α₀*‖u₁-u₂‖≤‖fderiv ℝ f₁ z (u₁-u₂)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have purchased := purchase v terminalWidth αt Fbar e off Ω S op inner smooth
  change ((∀ z∈Ω, Injective (fderiv ℝ (fun z => (terminalWidth:ℝ)⁻¹ • G z-off) z)) → _) at purchased
  rw [centered] at purchased
  have rows : WeightedJetBound m₁ v S (fderiv ℝ f₁) P :=
    ⟨slope.1,fun k hk z hz => slope.2 k hk z (inner hz).1⟩
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y (inner hy).1).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have same : actual y=(GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by
    ext u₁
    rfl
  have cap₁ : ‖actual y‖≤(qFrame:ℝ)*2 := by
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  have measuredCost : (v:ℝ)*‖fderiv ℝ field y‖≤tol+‖fast‖ :=
    (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) unit).trans
      (clm_norm_le_of_dist_le_and_norm_le
        ((le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le) (le_rfl : ‖fast‖ ≤ ‖fast‖))
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  exact purchased inject (fun z hz => (first z (inner hz).1).2) rows H hH
    (fun k hk z hz => curve k hk z (inner hz).1) y hy window actual ((qFrame:ℝ)*2) cap₁
    N affine metric K (value.symm ▸ early) field (tol+‖fast‖) deriv measuredCost

/-- The purchased affine formula defines this same row on the whole chart
target. Its smoothness there follows from immersion of the comparison map. -/
theorem AffineMeasuredShapeChart.row_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.row e.target := by
  let G := F ∘ (e.symm:Model→M)
  let ref := fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have hs : ContDiffOn ℝ ∞ ref e.target :=
    (smooth_normal_projector G e.open_target smooth imm).clm_comp contDiffOn_const
  have row := smooth_physical_shape_row tensor σ G e.open_target smooth ref hs
    (fun z _ v=>(firstJetNormal (fderiv ℝ G z)).starProjection_apply_mem _)
  obtain ⟨L,eq,_⟩ := affine
  rw [eq]
  exact (contDiffOn_const.add (L.contDiff.comp_contDiffOn
    (contDiffOn_id.sub contDiffOn_const))).clm_comp row


theorem AffineMeasuredShapeChart.frame_smooth_of_immersion
    (F:M→Target) (e:OpenPartialHomeomorph M Model) (σ:ℝ) (y:Model)
    (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Fibre qFrame F e σ)
    (affine:AffineMeasuredShapeChart tensor F e σ y actual N)
    (smooth:ContDiffOn ℝ ∞ (F ∘ (e.symm:Model→M)) e.target)
    (imm:∀z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm:Model→M)) z)) :
    ContDiffOn ℝ ∞ N.frame e.target := by
  let G:=F ∘ (e.symm:Model→M)
  let ref:=fun z=>(firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  have base:ContDiffOn ℝ ∞ ref e.target:=
    (smooth_normal_projector G e.open_target smooth imm).clm_comp contDiffOn_const
  obtain ⟨change,_,frame⟩:=affine
  let T:=fun z=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have smoothT:ContDiffOn ℝ ∞ T e.target:=contDiffOn_const.add
    (change.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))
  let star:(ObsOut→L[ℝ]ObsOut)≃ₗᵢ[ℝ](ObsOut→L[ℝ]ObsOut):=ContinuousLinearMap.adjoint
  let read:=star.toContinuousLinearEquiv.toContinuousLinearMap
  have adj:ContDiffOn ℝ ∞ (fun z=>(T z).adjoint) e.target:=
    read.contDiff.comp_contDiffOn smoothT
  rw [frame]
  exact base.clm_comp adj

include hh in
/-- Price the row on an observation buffer using the actual polar columns at its center. -/
theorem reached_affine_normal_row_at_source_order (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage order:ℕ) (state:State) (low:ℝ)
      (source:PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state)
      (grade : m₁+1≤order),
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (m₁≤1 ∨ (v:ℝ)≤β) →
      ∀ (O S:Set Model) (y:Model),IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      y∈V → y∈S → S⊆O → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ M₁:ℝ,‖fderiv ℝ field y‖≤M₁ →
      let H := |αt⁻¹| * P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((M₁+R)*K))*R) := by
  intro m₁ P
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Cproj,positive,purchase⟩ := AffineMeasuredShapeChart.normalized_weighted_row
    (n:=n) (qFrame:=qFrame) (M:=M) tensor d₁ α₀ P hα hP
  refine ⟨Cproj,positive,?_⟩
  intro a centers start small stage order state low source grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column v unit fit O S y op cover yinner hy inner window
    N affine value deriv metric K early M₁ paid H R
  obtain ⟨first,slope,curve⟩ := normalized_native_shape_budget_at_source_order atlas centers terminalWidth small
    blocks.block g Fout αt L α₀ low stage state order source m₁ grade v unit fit i O
    (fun _ hz=>(cover hz).1)
  let G := Fbar ∘ (e.symm : Model→M)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have facts := source.native_source small
  have smooth : ContDiffOn ℝ ∞ G O :=
    (physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)).1.mono (fun _ hz=>(cover hz).2)
  have centered : (fun z => (terminalWidth:ℝ)⁻¹ • G z-off)=f₁ := by
    funext z
    exact (smul_sub (terminalWidth:ℝ)⁻¹ _ _).symm
  have inject : ∀ z∈O,Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (first z hz).2 (u₁-u₂)
    change α₀*‖u₁-u₂‖≤‖fderiv ℝ f₁ z (u₁-u₂)‖ at bound
    rw [map_sub,eq,sub_self,norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have purchased := purchase v terminalWidth αt Fbar e off O S op inner smooth
  change ((∀ z∈O, Injective (fderiv ℝ (fun z => (terminalWidth:ℝ)⁻¹ • G z-off) z)) → _) at purchased
  rw [centered] at purchased
  have rows : WeightedJetBound m₁ v S (fderiv ℝ f₁) P :=
    ⟨slope.1,fun k hk z hz => slope.2 k hk z (inner hz)⟩
  let baseAt := (base y).comp (strength₁ y)
  have col (k:Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖≤2 :=
    (column k y yinner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have same : actual y=(GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by
    ext u₁
    rfl
  have cap₁ : ‖actual y‖≤(qFrame:ℝ)*2 := by
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  have measuredCost : (v:ℝ)*‖fderiv ℝ field y‖≤M₁ :=
    (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) unit).trans paid
  have hH : 0≤H := mul_nonneg (abs_nonneg _) hP
  exact purchased inject (fun z hz => (first z (inner hz)).2) rows H hH
    (fun k hk z hz => curve k hk z (inner hz)) y hy window actual ((qFrame:ℝ)*2) cap₁
    N affine metric K (value.symm ▸ early) field (M₁) deriv measuredCost

include hh in
/-- The same observation estimate using the standard next-grade table. -/
theorem reached_affine_normal_row_on_observation (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (v:{r:ℝ // 0<r}), (v:ℝ)≤1 → (m₁≤1 ∨ (v:ℝ)≤β) →
      ∀ (O S:Set Model) (y:Model),IsOpen O → O⊆atlas.observationSet centers terminalWidth i∩e.target →
      y∈V → y∈S → S⊆O → S⊆Metric.closedBall y (v:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric d₁ K (field y) →
      ∀ M₁:ℝ,‖fderiv ℝ field y‖≤M₁ →
      let H := |αt⁻¹| * P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      WeightedJetBound d₁ v S N.row ((1+((d₁:ℝ)+1)*((M₁+R)*K))*R) := by
  intro m₁ P
  obtain ⟨C,cp,buy⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    d₁ L α₀ hα
  refine ⟨C,cp,?_⟩
  intro a centers start small stage state low analytic grade
  exact buy a centers start small stage _ state low (analytic_correction_order_at_exit analytic) grade

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Before the feedback state choose one entry cap for both physical bands and every original
room. On the closed ball of any prescribed multiple of the wavelength, the same calibrated row
and its complete first derivative have the paid center price, up to η. -/
theorem reached_affine_row_on_sampled_band (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,kp,priced⟩ := original_complete_first_pair_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  obtain ⟨gap,hgap,geometry⟩ := rooms.native_interpolation_collars
  refine ⟨Kfast,kp,?_⟩
  intro J ord
  obtain ⟨C₁,c₁,lo⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) 1 L α₀ hα
  obtain ⟨C₂,c₂,hi⟩ := reached_affine_normal_row_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) (J+513) L α₀ hα
  intro stage K tol η b eta hb
  let rowPrice := fun (j:ℕ) (p:ℝ) =>
      let V := ∑ i:Fin qFrame,‖materialRowInsertion tensor i‖*
        (2^(max 1 j)*(((qFrame:ℝ)*2)*p)*(|αt⁻¹| * max L 1))
      (1+((j:ℝ)+1)*((tol+Kfast+V)*K))*V
  let kernel := fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
  let M₁ := rowPrice 1 C₁*kernelGainConstant volume kernel J+
    rowPrice (J+513) C₂*kernelTailConstant volume kernel 512
  let fee := 1+|M₁|+|rowPrice (J+513) C₂|
  let α := blockExponent stage/1024
  let gain := physicalFeedbackMargin stage-α-blockExponent stage/512
  have aPos : 0<α := div_pos (blockExponent_pos stage) (by norm_num)
  have gPos : 0<gain := by dsimp only [gain,α,physicalFeedbackMargin]; linarith only [blockExponent_pos stage]
  have hFee : 0≤fee := by dsimp only [fee]; positivity
  let roomFee := min (gap/4) (1/4)
  have roomPos : 0<roomFee := lt_min (by linarith only [hgap]) (by norm_num)
  let entry := min (fixedSourceThreshold 1 α roomFee) (fixedSourceThreshold (b*fee) gain (min η 1))
  refine ⟨entry,lt_min (fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) aPos roomPos).1
    (fixedSourceThreshold_spec (mul_nonneg hb.le hFee) gPos (lt_min eta zero_lt_one)).1,?_⟩
  intro a ha centers start small state low order standard source exp grade smallH i native e β σ Fn Din pair
    Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y inner N affine value
    deriv metric early old fast «near» par x label t B₁
  let u := β*state.amplitude^α
  obtain ⟨bw,bu,uh,ub,rootPos,_rootFits,_,_,power,pay⟩ :=
    native_flight_interpolation_window standard exp par x label.floor
  have th : 0<t := mul_pos hb rootPos
  have qfee₁ : fee*(t/u)≤min η 1 := by
    calc _ = (b*fee)*(Real.sqrt (state.amplitude^x)/u) := by dsimp only [t]; ring
         _ ≤ _ := pay (b*fee) (mul_nonneg hb.le hFee) (min η 1) (lt_min eta zero_lt_one)
           (smallH.trans (min_le_right _ _))
  have oneFee : 1≤fee := by
    dsimp only [fee]
    linarith only [abs_nonneg M₁,abs_nonneg (rowPrice (J+513) C₂)]
  have tu : t≤u := (div_le_one uh).mp <|
    (le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee).trans
      (qfee₁.trans (min_le_right _ _))
  have single := native_interpolation_buffer_fee (w:=1) state.positive le_rfl (blockExponent_pos stage)
    roomPos (smallH.trans (min_le_left _ _))
  have feas : state.amplitude^α≤roomFee := by simpa only [one_mul] using single
  have smallRatio : state.amplitude^α≤1/4 := feas.trans (min_le_right _ _)
  have smallRun : 4*u≤β := by
    have h := mul_le_mul_of_nonneg_left smallRatio bw.le
    dsimp only [u]
    linarith only [h]
  have shifted : u≤gap/4 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le α) bu).trans
      (feas.trans (min_le_left _ _))
  have reach : 4*u≤gap := by linarith only [shifted]
  obtain ⟨_,_,roomOK,collar⟩ := geometry a ha centers terminalWidth small
  let O := Metric.ball y (4*u)
  have target : O⊆atlas.observationSet centers terminalWidth i∩e.target :=
    fun _ hz=>roomOK (collar (4*u) reach y inner (Metric.ball_subset_closedBall hz))
  have hy : y∈O := Metric.mem_ball_self (by linarith only [uh])
  have window : O⊆Metric.closedBall y β := fun _ hz => Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hz).le.trans smallRun)
  have wunit : O⊆Metric.closedBall y 1 := window.trans (Metric.closedBall_subset_closedBall bu)
  have fastCost : ‖fast‖≤Kfast := (priced terminalWidth a (centers i) y inner).2
  have cost : ‖fderiv ℝ field y‖≤tol+Kfast :=
    clm_norm_le_of_dist_le_and_norm_le
      ((le_max_right (_root_.Dist.dist (field y) old) _).trans «near».le) fastCost
  have early₁ : FullMetricRowJetPrice metric 1 K (field y) :=
    ⟨early.1,early.2.1,early.2.2.1,fun j hj => early.2.2.2 j (by omega)⟩
  have lower : WeightedJetBound 1 ⟨1,zero_lt_one⟩ O N.row (rowPrice 1 C₁) :=
    lo a centers start small stage order state low source (by omega) column ⟨1,zero_lt_one⟩ le_rfl
      (Or.inl le_rfl) O O y Metric.isOpen_ball target inner hy (by rfl) wunit N affine
      value deriv metric K early₁ (tol+Kfast) cost
  have upper : WeightedJetBound (J+513) ⟨β,bw⟩ O N.row (rowPrice (J+513) C₂) :=
    hi a centers start small stage order state low source (by omega) column ⟨β,bw⟩ bu (Or.inr le_rfl)
      O O y Metric.isOpen_ball target inner hy (by rfl) window N affine value deriv metric K
      early (tol+Kfast) cost
  have tables := source.native_source small
  obtain ⟨hsF,injF⟩ := physical_chart_immersion Fbar tables.1 tables.2.1 e (native.maximal i)
  have sm : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine hsF injF).mono
      (fun _ hz=>(target hz).2)
  have val (z:Model) (hz:z∈O) : ‖fderiv ℝ N.row z‖≤rowPrice 1 C₁ := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using lower.2 1 le_rfl z hz
  have qfee := qfee₁.trans (min_le_left _ _)
  have denom₁ : 1+M₁≤fee := by
    dsimp only [fee]
    linarith only [le_abs_self M₁,abs_nonneg (rowPrice (J+513) C₂)]
  have fine : (1+M₁)*(t/u)≤η :=
    (mul_le_mul_of_nonneg_right denom₁ (div_nonneg th.le uh.le)).trans qfee
  let R := rowPrice (J+513) C₂
  have oldFee : ‖old‖≤Kfast := (priced terminalWidth a (centers i) y inner).1
  have atY : ‖N.row y‖≤tol+Kfast := by
    rw [value]
    exact clm_norm_le_of_dist_le_and_norm_le
      ((le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le) oldFee
  have inO : Metric.closedBall y u⊆O := fun z hz=>show _root_.Dist.dist z y<4*u from
    lt_of_le_of_lt hz (by linarith only [uh])
  have paidRow : WeightedJetBound (max 1 J) ⟨β,bw⟩ (Metric.closedBall y u) N.row R :=
    ⟨upper.1,fun j hj z hz=>upper.2 j (by omega) z (inO hz)⟩
  have dF := fun z (hz:z∈Metric.closedBall y u)=>
    (sm.contDiffAt (Metric.isOpen_ball.mem_nhds (inO hz))).differentiableAt (by simp)
  have rr := normal_row_price_on_refined_ball N.row y J ⟨β,bw⟩ u uh R paidRow dF
    (tol+Kfast) η atY eta
  have ok : 1+R≤fee := by
    dsimp only [fee,R]
    linarith only [abs_nonneg M₁,le_abs_self (rowPrice (J+513) C₂)]
  have smallRow : (1+R)*(t/β)≤η :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub)
      (by linarith only [upper.1] : 0≤1+R)).trans
      (mul_le_mul_of_nonneg_right ok (div_nonneg th.le uh.le))).trans qfee
  have smallMul : t*(1+R)≤η*β := (div_le_iff₀ bw).mp (by
    calc t*(1+R)/β=(1+R)*(t/β) := by ring
         _ ≤ η := smallRow)
  have rowResult := rr.2 ⟨t,th⟩ (le_min tu (le_min (tu.trans ub)
    ((le_div_iff₀ (by linarith only [upper.1] : 0<1+R)).mpr smallMul)))
  have unitScale:u≤1:=ub.trans bu
  have tSmall:t≤η:=by
    calc t=(t/u)*u:=by field_simp [ne_of_gt uh]
         _≤t/u:=mul_le_of_le_one_right (div_nonneg th.le uh.le) unitScale
         _≤fee*(t/u):=le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee
         _≤η:=qfee
  refine ⟨th,(Metric.closedBall_subset_closedBall tu).trans (inO.trans target),tSmall,rowResult.2,rowResult.1,?_⟩
  exact normal_derivative_on_feedback_ball N.row y J ord ⟨β,bw⟩ ⟨u,uh⟩ ⟨t,th⟩ tu power
    (rowPrice 1 C₁) (tol+Kfast) (rowPrice (J+513) C₂) η eta sm val lower.1
    (deriv.symm ▸ cost) upper fine

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_affine_row_on_feedback_lengths_at_source_order_with_chart (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  exact reached_affine_row_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_affine_row_on_feedback_lengths_at_source_order (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro J ord stage K tol η b hη hb
  obtain ⟨entry,he,go⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low order standard source exp grade cutoff i native e β σ Fn Din
    pair Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y hy N affine value
    deriv metric early old fast «near» par x label t B₁
  obtain ⟨ht,_,_,cost⟩ := go a ha centers start small state low order standard source exp grade
    cutoff column y hy N affine value deriv metric early «near» par x label
  exact ⟨ht,cost⟩

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- The standard analytic receipt gives the same estimates within its next grade. -/
theorem reached_affine_row_on_feedback_lengths_with_chart (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J:ℕ) (ord:1≤J) (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤(blocks.block (stage+1)).grade → state.amplitude≤entry →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro stage K tol η b hη hb
  obtain ⟨entry,he,atState⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard analytic exp grade
  exact atState a ha centers start small state low _ standard (analytic_correction_order_at_exit analytic)
    exp grade

include hh rawSmooth in
/-- The standard analytic receipt gives the same estimates within its next grade. -/
theorem reached_affine_row_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J:ℕ) (ord:1≤J) (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage:ℕ) (K tol η b:ℝ), 0<η → 0<b →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤(blocks.block (stage+1)).grade → state.amplitude≤entry →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,hK,all⟩ := reached_affine_row_on_feedback_lengths_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
    L α₀ hα
  refine ⟨Kfast,hK,?_⟩
  intro stage K tol η b hη hb
  obtain ⟨entry,he,atState⟩ := all J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard analytic exp grade
  exact atState a ha centers start small state low _ standard (analytic_correction_order_at_exit analytic)
    exp grade

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- At the requested MTJ order, the third-band order surplus pays every finite moment derivative. -/
theorem reached_affine_mtj_row_on_feedback_lengths_with_chart (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage m:ℕ) (K tol η b:ℝ),0<η → 0<b →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m returns) state →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, B₁⊆atlas.observationSet centers terminalWidth i∩e.target ∧ t≤η ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,pos,purchase⟩ := reached_affine_row_on_feedback_lengths_at_source_order_with_chart (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,pos,?_⟩
  intro stage m K tol η b hη hb returns J
  obtain ⟨ord,paid⟩ := native_quartic_moment_orders n stage m
  obtain ⟨entry,he,all⟩ := purchase J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard source exp
  exact all a ha centers start small state low (quarticFeedbackOrder m returns)
    standard source exp paid

include hh rawSmooth in
/-- At the requested MTJ order, the third-band order surplus pays every finite moment derivative. -/
theorem reached_affine_mtj_row_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) :
    ∃ Kfast>0,∀ (stage m:ℕ) (K tol η b:ℝ),0<η → 0<b →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m returns (0:Fin 2).castSucc+3
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m returns) state →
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
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre, FullMetricRowJetPrice metric (J+513) K (field y) →
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t := b * Real.sqrt (state.amplitude^x)
        let B₁ := Metric.closedBall y t
        ∃ ht:0<t, WeightedJetBound J ⟨t,ht⟩ B₁ N.row (tol+Kfast+η) ∧
          (∀ z∈B₁,‖N.row z-N.row y‖≤η) ∧ (∀ z∈B₁,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          WeightedJetBound J ⟨t,ht⟩ B₁ (fderiv ℝ N.row) (tol+Kfast+η) := by
  obtain ⟨Kfast,pos,purchase⟩ := reached_affine_row_on_feedback_lengths_at_source_order (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,pos,?_⟩
  intro stage m K tol η b hη hb returns J
  obtain ⟨ord,paid⟩ := native_quartic_moment_orders n stage m
  obtain ⟨entry,he,all⟩ := purchase J ord stage K tol η b hη hb
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard source exp
  exact all a ha centers start small state low (quarticFeedbackOrder m returns)
    standard source exp paid

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

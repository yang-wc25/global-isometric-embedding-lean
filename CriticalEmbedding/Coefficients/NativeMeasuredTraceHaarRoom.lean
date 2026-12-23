import CriticalEmbedding.Coefficients.NativeMeasuredNormalCover
import CriticalEmbedding.Coefficients.NativeMeasuredFixedHaarColumns

/-! Modular slice `NativeMeasuredTraceHaarRoom` extracted from `NativeMeasuredSmoothedShape.lean`. -/

noncomputable section

set_option quotPrecheck false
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section HessianSpaces
private def firstRowGroup (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : NormedAddCommGroup (E₁ →L[ℝ] E₂) :=
  ContinuousLinearMap.toNormedAddCommGroup
private def firstRowSpace (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : NormedSpace ℝ (E₁ →L[ℝ] E₂) :=
  ContinuousLinearMap.toNormedSpace
private def secondRowGroup (E₁ E₂ E₃ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] :
    NormedAddCommGroup (E₁ →L[ℝ] E₂ →L[ℝ] E₃) :=
  ContinuousLinearMap.toNormedAddCommGroup
private def secondRowSpace (E₁ E₂ E₃ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] :
    NormedSpace ℝ (E₁ →L[ℝ] E₂ →L[ℝ] E₃) :=
  ContinuousLinearMap.toNormedSpace
end HessianSpaces

attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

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
  nominalUnitChartCore (f := f) b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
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
local notation "meanRooms" b₀:arg metric₀:arg coords₀:arg chart₀:arg law₀:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg chartN:arg y₀:arg =>
  OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coords₀ chart₀
    law₀ supp₀ r₀ i₀ x₀ hx₀ chartN y₀


section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
variable (law : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))




section IndexedHaarPrices

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ p.1)
local notation "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ p.1)


/-- Uniform signed margin for a full physical Haar column in its
perturbation tube, for the actual rectangular frame and stress. -/
def OriginalTerminalTemplates.JointHaarFloor (δ₁ strength₁ upper margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      (∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖frame u‖) → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumn (registry:=book))
          (((a.mark,a.action),(row,jet)),frame) v

def OriginalTerminalTemplates.WholeHaarFloor (δ₁ strength₁ upper margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      (∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖frame u‖) → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumn (registry:=book))
          ((stem,(row,jet)),frame) v

/-- Relative norm of a positive frozen-sheet column at the same physical
stress that selects the sheet. The frame may be arbitrarily ill-conditioned. -/
def OriginalTerminalTemplates.PositiveColumnRatio (δ₁ upper V:ℝ) : Prop :=
  ∀ i (a:book.Address i true),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → ∀ v:Vg,‖v-a.mark.2‖≤r →
      let col:=(a.jointColumn (registry:=book)) ((stem,(row,jet)),frame)
      ‖col‖≤V*(col v)

theorem OriginalTerminalTemplates.whole_haar_floor (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (strength₁ upper:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ γ>0,book.WholeHaarFloor δ₁ strength₁ upper γ := by
  classical
  let I := Σ i:«ι»,Σ side:Bool,book.rooms i side
  have each (j:I) := (book.template j.1 j.2.1 j.2.2).joint_signed_haar_floor positive
    (cp j.1) (ca j.1) (haar j.1) (compact j.1) (mass j.1) strength₁ upper hs
  choose δ₀ pos₀ small₀ floor floorPos bound using each
  obtain ⟨b,posB,smallB⟩ := positive_floor_on_finset δ₀ pos₀ Finset.univ
  obtain ⟨γ,hγ,common⟩ := positive_floor_on_finset floor floorPos Finset.univ
  refine ⟨min r b,lt_min hr posB,min_le_left _ _,γ,hγ,?_⟩
  intro i side a stem move row jet «near» frame upperBound lowerBound v tested
  let j:I := ⟨i,side,a.room⟩
  let p₀ : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have fits : _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₀ j :=
    «near».trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)))
  have distRaw : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤δ₀ j :=
    max_le (move.trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)) )) fits
  exact (common j (Finset.mem_univ j)).trans (bound j a.center p₀ a.selected
    (stem,(row,jet)) distRaw frame upperBound lowerBound r hr le_rfl v tested
    (if side then 1 else -1) (by simpa only [sub_self,abs_zero] using hr.le))


theorem OriginalTerminalTemplates.joint_haar_floor (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (strength₁ upper:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ γ>0,book.JointHaarFloor δ₁ strength₁ upper γ := by
  obtain ⟨δ₁,hδ,small,γ,hγ,bounds⟩ :=
    book.whole_haar_floor hr positive cp ca haar compact mass strength₁ upper hs
  exact ⟨δ₁,hδ,small,γ,hγ,fun i side a=>bounds i side a (a.mark,a.action) (by simpa using hδ.le)⟩

theorem OriginalTerminalTemplates.original_joint_haar_bounds (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ γ>0,book.JointHaarFloor δ₁ strength₁ framePrice γ ∧
      ∃ M₀>0,book.JointHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.JointHaarPrice δ₁ framePrice J M₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart)
    (fun l=>originalCutoffBody_compact atlas chart l (cut l))
    (fun l=>originalCutoffBody_source atlas chart l (cut l)) menus i geom smooth hf hd hsf hds solved
    names met positive eb
  obtain ⟨δA,hA,ar,M₀,hm,atZero,all⟩ := book.joint_haar_prices hr positive
    (fun i=>(data i).2.2.1) (fun i=>(data i).2.2.2.1) haar compact framePrice
  obtain ⟨δB,hB,br,γ,hγ,lower⟩ := book.joint_haar_floor hr positive (fun i=>(data i).2.2.1)
    (fun i=>(data i).2.2.2.1) haar compact mass strength₁ framePrice hs
  have shrink {J:ℕ} {p:ℝ} (paid:book.JointHaarPrice δA framePrice J p) :
      book.JointHaarPrice (min δA δB) framePrice J p :=
    fun i s a row jet «near»=>paid i s a row jet («near».trans (min_le_left _ _))
  refine ⟨min δA δB,lt_min hA hB,(min_le_left _ _).trans ar,γ,hγ,?_,M₀,hm,shrink atZero,?_⟩
  · exact fun i s a row jet «near»=>lower i s a row jet («near».trans (min_le_right _ _))
  · intro J
    obtain ⟨p,hp,paid⟩ := all J
    exact ⟨p,hp,shrink paid⟩

theorem OriginalTerminalTemplates.original_whole_haar_bounds (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ γ>0,book.WholeHaarFloor δ₁ strength₁ framePrice γ ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart)
    (fun l=>originalCutoffBody_compact atlas chart l (cut l))
    (fun l=>originalCutoffBody_source atlas chart l (cut l)) menus i geom smooth hf hd hsf hds solved
    names met positive eb
  obtain ⟨δA,hA,ar,M₀,hm,atZero,all⟩ := book.whole_haar_prices hr positive
    (fun i=>(data i).2.2.1) (fun i=>(data i).2.2.2.1) haar compact framePrice
  obtain ⟨δB,hB,br,γ,hγ,lower⟩ := book.whole_haar_floor hr positive (fun i=>(data i).2.2.1)
    (fun i=>(data i).2.2.2.1) haar compact mass strength₁ framePrice hs
  have shrink {J:ℕ} {p:ℝ} (paid:book.WholeHaarPrice δA framePrice J p) :
      book.WholeHaarPrice (min δA δB) framePrice J p :=
    fun i s a stem move row jet «near»=>paid i s a stem (move.trans (min_le_left _ _)) row jet («near».trans (min_le_left _ _))
  refine ⟨min δA δB,lt_min hA hB,(min_le_left _ _).trans ar,γ,hγ,?_,M₀,hm,shrink atZero,?_⟩
  · exact fun i s a stem move row jet «near»=>lower i s a stem (move.trans (min_le_right _ _)) row jet («near».trans (min_le_right _ _))
  · intro J
    obtain ⟨p,hp,paid⟩ := all J
    exact ⟨p,hp,shrink paid⟩

local notation "HaarStem" => (HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)
local notation "HaarParameter" => (HaarStem × ((Vg→L[ℝ]ObsOut) ×
  (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)

/-- A statement on the full tube can be restricted after the reader price
is selected, before making the one finite choice of anchors. -/
def OriginalTerminalTemplates.WholeColumnTest (δ₁ upper:ℝ)
    (test:∀ (i:«ι») (side:Bool),book.Address i side→HaarParameter→Prop) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → test i side a ((stem,(row,jet)),frame)

theorem OriginalTerminalTemplates.whole_column_restrict {δ₁ δ₂ upper:ℝ}
    {test:∀ (i:«ι») (side:Bool),book.Address i side→HaarParameter→Prop}
    (small:δ₂≤δ₁) (paid:book.WholeColumnTest δ₁ upper test) :
    book.WholeColumnTest δ₂ upper test :=
  fun i side a stem move row jet «near» => paid i side a stem (move.trans small) row jet («near».trans small)

def OriginalTerminalTemplates.AngularHaarBounds (δ₁ strength₁ upper M₀ γ:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun _ side a host =>
    (∀ scale∈Icc 0 r,‖a.jointColumnAtScale (registry:=book) scale host‖≤M₀) ∧
    ((∀ v:ObsOut,strength₁⁻¹*‖v‖≤‖host.2 v‖) → ∀ scale∈Ioc 0 r,
      ∀ v:Vg,‖v-a.mark.2‖≤r →
        γ≤(if side then (1:ℝ) else -1)*a.jointColumnAtScale (registry:=book) scale host v))

def OriginalTerminalTemplates.AngularHaarJets (δ₁ upper scale:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun _ _ a host =>
    ∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumnAtScale (registry:=book) scale) host‖≤price)

/-- The smallest eigenvalue is tested on every direction. The amplitude
may vanish, and the compact angular body is the one selected by the original cell. -/
def OriginalTerminalTemplates.GaussianBounds (δ₁ upper λ value:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun i _ a host=>
    ∀ scale∈Icc 0 r,∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
      let raw:=a.gaussianRaw book (scale • θ,host)
      (∀ u:Model,λ*‖u‖^2≤raw.2.1 u u) ∧ ‖raw‖≤value)

def OriginalTerminalTemplates.GaussianJets (δ₁ upper:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  book.WholeColumnTest δ₁ upper (fun i _ a host=>
    ∀ scale∈Icc 0 r,∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
      ∀ k≤J,‖iteratedFDeriv ℝ k (a.gaussianRaw book) (scale • θ,host)‖≤price)


/-- The test uses exactly the two ambient vectors at the selected angular
point. The full output operator may have a small singular value elsewhere. -/
def OriginalTerminalTemplates.Address.GroundPairAtScale {side:Bool} (a:book.Address i side)
    (h:HaarParameter) (scale gain:ℝ) : Prop :=
  ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
    let p:=a.gaussianRaw book (scale • θ,h)
    gain≤‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2

def OriginalTerminalTemplates.Address.GroundPairAt {side:Bool} (a:book.Address i side)
    (h:HaarParameter) (gain:ℝ) : Prop :=
  ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),
    let p:=a.gaussianRaw book (r • θ,h)
    gain≤‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2

/-- The only lower bound on the output in this implication is the
selected pair test. All other directions can be discarded by the frame. -/
def OriginalTerminalTemplates.TestedAngularHaarFloor (δ₁ upper gain margin:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper → ∀ scale∈Ioc 0 r,
      a.GroundPairAtScale book ((stem,(row,jet)),frame) scale gain → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumnAtScale (registry:=book) scale) ((stem,(row,jet)),frame) v

def OriginalTerminalTemplates.TestedHaarFloor (δ₁ upper gain margin:ℝ) (angularScale:ℝ:=r) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:HaarStem,
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ → Surjective row →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤upper →
      a.GroundPairAtScale book ((stem,(row,jet)),frame) angularScale gain → ∀ v:Vg,‖v-a.mark.2‖≤r →
        margin≤(if side then (1:ℝ) else -1)*(a.jointColumnAtScale (registry:=book) angularScale) ((stem,(row,jet)),frame) v

/-- The physical angular displacement may shrink with the installed amplitude.
The radius of the signed stress neighborhood is the original positive `r`. -/
theorem angular_sampling_scale_mem {r h exponent:ℝ}
    (radius:0<r) (positive:0<h) (one:h≤1) (nonneg:0≤exponent) :
    r*h^exponent∈Ioc 0 r :=
  ⟨mul_pos radius (Real.rpow_pos_of_pos positive _),
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one positive.le one nonneg) radius.le⟩

theorem gaussian_form_mass_floor (dim:ℕ) (λ amp:ℝ) (hλ:0<λ) :
    ∃ m>0,∀ H:CriticalEmbedding.E dim→L[ℝ] CriticalEmbedding.E dim→L[ℝ]ℝ,
      ‖H‖≤amp → (∀ v,λ*‖v‖^2≤H v v) → m≤nativeGaussianMass H := by
  let X:=CriticalEmbedding.E dim
  let Form:=X→L[ℝ]X→L[ℝ]ℝ
  let K:Set Form:=Metric.closedBall 0 amp∩⋂ v:X,{H:Form | λ*‖v‖^2≤H v v}
  have closed:IsClosed (⋂ v:X,{H:Form | λ*‖v‖^2≤H v v}):=by
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (by fun_prop)
  have compact:IsCompact K:=(isCompact_closedBall (0:Form) amp).inter_right closed
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp compact
  letI:MeasurableSpace K:=borel K
  letI:BorelSpace K:=⟨rfl⟩
  have pd (H:K) (v:X) (nz:v≠0):0<H.val v v:=
    (mul_pos hλ (pow_pos (norm_pos_iff.mpr nz) 2)).trans_le (mem_iInter.mp H.property.2 v)
  have regular:=nativeGaussianMass_continuous (fun H:K=>H.val) continuous_subtype_val pd
  obtain ⟨m,hm,lower⟩:=isCompact_univ.exists_forall_le' regular.continuousOn (a:=0)
    (fun H _=>nativeGaussianMass_pos H.val (pd H))
  refine ⟨m,hm,?_⟩
  intro H norm pos
  exact lower (⟨H,by
    refine ⟨?_,mem_iInter.mpr pos⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using norm⟩:K) (mem_univ _)

/-- Every angular law in this minimum is the law of an original finite
cell center. A live material mark can vary without changing that law. -/
theorem OriginalTerminalTemplates.haar_mass_floor
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ m>0,∀ i side (a:book.Address i side),
      let l:=a.haarSheet (registry:=book)
      let k:=a.haarArity (registry:=book)
      m≤(compactMaterialHaar (bodies i l k) (laws i l k)).real univ := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
  let shell (j:I):pencilShellAt j.1:=
    ⟨j.2.2.2.val.val.1,j.2.2.1.val.subset j.2.2.2.val.property.1⟩
  let arity (j:I):=((book.template j.1 j.2.1 j.2.2.1).cell j.2.2.2).d
  let μ (j:I):=laws j.1 (shell j) (arity j)
  let L (j:I):=bodies j.1 (shell j) (arity j)
  let size (j:I):=(compactMaterialHaar (L j) (μ j)).real univ
  have pos (j:I):0<size j:=by
    letI:(μ j).IsAddHaarMeasure:=haar _ _ _
    letI:IsFiniteMeasure (compactMaterialHaar (L j) (μ j)) := (compactMaterialHaar_spec _ _ (compact _ _ _)).1
    exact ENNReal.toReal_pos (original_body_mass (μ j) (L j) (compact _ _ _) (mass _ _ _)).ne'
      (measure_ne_top _ _)
  obtain ⟨m,hm,lower⟩:=positive_floor_on_finset size pos Finset.univ
  exact ⟨m,hm,fun i side a=>lower ⟨i,side,a.room,a.center⟩ (Finset.mem_univ _)⟩

/-- A common physical lower bound follows from the center test on the two
true ground vectors, the bounded positive imaginary Hessian, and the original
positive Haar mass of each cell. -/
theorem OriginalTerminalTemplates.tested_angular_haar_floor_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {δ₁ upper λ amplitude gain:ℝ} (small:δ₁≤r) (hr:0<r) (hλ:0<λ) (hg:0<gain)
    (bounds:book.GaussianBounds δ₁ upper λ amplitude) :
    ∃ γ>0,book.TestedAngularHaarFloor δ₁ upper gain γ := by
  obtain ⟨m,hm,masses⟩:=book.haar_mass_floor haar compact mass
  obtain ⟨b,hb,hessian⟩:=gaussian_form_mass_floor n λ amplitude hλ
  let weight:=b*(1/2:ℝ)*gain
  have hw:0<weight:=mul_pos (mul_pos hb (by norm_num)) hg
  refine ⟨(weight*r)*m,mul_pos (mul_pos hw hr) hm,?_⟩
  intro i side a stem move row jet «near» onto frame upperBound amplitude₀ inRange pair q₀ qNear
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let src:=T.source a.center.val
  let l:=a.haarSheet (registry:=book)
  let L:=bodies i l cell.d
  let μ:=laws i l cell.d
  letI:μ.IsAddHaarMeasure:=haar i l cell.d
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have hC:‖row-(a.nominalJetPair book).1‖≤r:=by
    rw [←dist_eq_norm]
    exact (le_max_left (_root_.Dist.dist row (a.nominalJetPair book).1)
      (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small)
  have hD:‖jet-(a.nominalJetPair book).2‖≤r:=by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist row (a.nominalJetPair book).1)
      (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small)
  let sg:ℝ:=if side then 1 else -1
  have node:=T.haar_box a.center live a.selected stem (move.trans small) row hC jet hD q₀ qNear
    sg (by simpa only [sg,sub_self,abs_zero] using T.positive.le)
  obtain ⟨_,_,scale,_,opened,regular,_⟩:=T.paid a.center
  let law:=compactMaterialHaar L μ
  letI:IsFiniteMeasure law:=(compactMaterialHaar_spec L μ (compact i l cell.d)).1
  let field:=fun θ:L=>jointPhysicalHaarIntegrand j₀ met eb src cell amplitude₀ (θ.val,((stem,(row,jet)),frame))
  have integrable:Integrable field law:=jointPhysicalHaarColumn_integrable j₀ met eb src cell positive
    amplitude₀ inRange.1 (inRange.2.trans scale) L (compact i l cell.d) μ opened regular onto node.1 frame
  have comparison (θ:L):weight*r≤sg*field θ q₀:=by
    let p:=a.gaussianRaw book (amplitude₀ • θ.val,((stem,(row,jet)),frame))
    have gh:=bounds i side a stem move row jet «near» frame upperBound amplitude₀ ⟨inRange.1.le,inRange.2⟩ θ.val θ.property
    have form:‖p.2.1‖≤amplitude:=
      (show ‖p.2.1‖≤‖p‖ from (le_max_left _ _).trans (le_max_right _ _)).trans gh.2
    have mh:=hessian p.2.1 form gh.1
    have ground:=pair θ.val θ.property
    have angle: r≤sg*mixedStressCovector j₀ p.1 p.1 q₀:=
      ((node.2 amplitude₀ inRange.1 inRange.2).1 θ.val θ.property).1.le
    have scalar:weight≤nativeGaussianMass p.2.1*(1/2:ℝ)*(‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2):=
      mul_le_mul (mul_le_mul_of_nonneg_right mh (by norm_num)) ground hg.le
        (mul_nonneg (hb.le.trans mh) (by norm_num))
    calc
      weight*r≤(nativeGaussianMass p.2.1*(1/2:ℝ)*(‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2))*
          (sg*mixedStressCovector j₀ p.1 p.1 q₀):=mul_le_mul scalar angle hr.le (hw.le.trans scalar)
      _=sg*field θ q₀:=by change _=sg*((nativeGaussianMass p.2.1*(1/2:ℝ)*
          (‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2))*mixedStressCovector j₀ p.1 p.1 q₀);ring
  have integral:=integral_mono (integrable_const (weight*r))
    (((ContinuousLinearMap.apply ℝ ℝ q₀).integrable_comp integrable).const_mul sg) comparison
  have massBound:m≤law.real univ:=masses i side a
  calc
    (weight*r)*m ≤ (weight*r)*law.real univ:=mul_le_mul_of_nonneg_left massBound (mul_nonneg hw.le hr.le)
    _ ≤ sg*(a.jointColumnAtScale (registry:=book) amplitude₀) ((stem,(row,jet)),frame) q₀:=by
      change _≤sg*(∫ t,field t ∂law) q₀
      rw [ContinuousLinearMap.integral_apply integrable,←integral_const_mul]
      simpa only [integral_const,smul_eq_mul,mul_comm (law.real univ) (weight*r)] using integral

theorem OriginalTerminalTemplates.tested_haar_floor_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {δ₁ upper λ amplitude gain:ℝ} (small:δ₁≤r) (hr:0<r) (hλ:0<λ) (hg:0<gain)
    (bounds:book.GaussianBounds δ₁ upper λ amplitude) :
    ∃ γ>0,book.TestedHaarFloor δ₁ upper gain γ := by
  obtain ⟨γ,hγ,all⟩:=book.tested_angular_haar_floor_of_gaussian positive haar compact mass small hr hλ hg bounds
  exact ⟨γ,hγ,fun i side a stem move row jet «near» onto frame upperBound pair q qNear=>
    all i side a stem move row jet «near» onto frame upperBound r ⟨hr,le_rfl⟩ pair q qNear⟩

/-- The actual frequency supplied by the whole Gaussian value controls
the norm of the original positive-sheet integral relative to its own
reading. No singular-value estimate enters this purchase. -/
theorem OriginalTerminalTemplates.positive_column_ratio_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k))
    {δ₁ upper λ amplitude:ℝ} (small:δ₁≤r) (value:book.GaussianBounds δ₁ upper λ amplitude) :
    book.PositiveColumnRatio δ₁ upper (bareAngularStressPrice j₀ amplitude/r) := by
  intro i a stem move row jet «near» onto frame bound q₀ qNear
  let T:=book.template i true a.room
  let cell:=T.cell a.center
  let src:=T.source a.center.val
  let l:=a.haarSheet (registry:=book)
  let L:=bodies i l cell.d
  let μ:=laws i l cell.d
  letI:μ.IsAddHaarMeasure:=haar i l cell.d
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have hC:‖row-(a.nominalJetPair book).1‖≤r:=by
    rw [←dist_eq_norm]
    exact (le_max_left (_root_.Dist.dist row (a.nominalJetPair book).1)
      (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small)
  have hD:‖jet-(a.nominalJetPair book).2‖≤r:=by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.Dist.dist row (a.nominalJetPair book).1)
      (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small)
  have stressNear:‖q₀-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r:=by
    rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
    exact qNear
  have node:=T.haar_box a.center live a.selected stem (move.trans small) row hC jet hD q₀
    stressNear (1:ℝ) (by simpa only [sub_self,abs_zero] using T.positive.le)
  obtain ⟨_,_,scale,_,opened,regular,_⟩:=T.paid a.center
  apply jointPhysicalHaarColumn_self_price_of_frequency j₀ met eb src cell positive r T.positive
    scale L (compact i l cell.d) μ opened regular onto node.1 frame q₀ T.positive
  intro θ hθ
  let raw:=a.gaussianRaw book (r • θ,((stem,(row,jet)),frame))
  have cap:‖raw‖≤amplitude:=
    (value i true a stem move row jet «near» frame bound r ⟨T.positive.le,le_rfl⟩ θ hθ).2
  refine ⟨(show ‖raw.1‖≤‖raw‖ from le_max_left _ _).trans cap,?_⟩
  simpa only [one_mul] using ((node.2 r T.positive le_rfl).1 θ hθ).1.le

theorem OriginalTerminalTemplates.whole_gaussian_prices_before_scale (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (compact:∀ i l k,IsCompact (bodies i l k)) (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ λ>0,∃ value>0,book.GaussianBounds δ₁ upper λ value ∧
      ∀ J,∃ price>0,book.GaussianJets δ₁ upper J price := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,book.rooms i side
  have each (j:I):=(book.template j.1 j.2.1 j.2.2).joint_gaussian_prices_before_scale
    positive (cp j.1) (ca j.1) (compact j.1) upper
  choose d pos below λ₀ positiveλ cost posCost atZero jets using each
  obtain ⟨dd,posδ,tubes⟩:=positive_floor_on_finset d pos Finset.univ
  obtain ⟨λ,posλ,floors⟩:=positive_floor_on_finset λ₀ positiveλ Finset.univ
  have finitePrice (p:I→ℝ) (hp:∀ j,0<p j) :
      0<1+(∑ j,p j) ∧ ∀ j,p j≤1+(∑ j,p j) := by
    have nonneg:0≤∑ j,p j:=Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,?_⟩
    intro j
    have le:=Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)
    linarith
  obtain ⟨valuePos,values⟩:=finitePrice cost posCost
  let δ₁:=min r dd
  have cut (j:I):δ₁≤d j:=(min_le_right _ _).trans (tubes j (Finset.mem_univ j))
  refine ⟨δ₁,lt_min hr posδ,min_le_left _ _,λ,posλ,_,valuePos,?_,?_⟩
  · intro i side a stem move row jet «near» frame frameBound scale hs θ hθ
    let j:I:=⟨i,side,a.room⟩
    let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have h:=atZero j a.center live a.selected (stem,(row,jet)) ((max_le move «near»).trans (cut j))
      frame frameBound scale hs θ hθ
    exact ⟨fun u=>(mul_le_mul_of_nonneg_right (floors j (Finset.mem_univ j)) (sq_nonneg ‖u‖)).trans
      (h.1 u),h.2.trans (values j)⟩
  · intro J
    choose p hp paid using fun j:I=>jets j J
    obtain ⟨positiveP,prices⟩:=finitePrice p hp
    refine ⟨_,positiveP,?_⟩
    intro i side a stem move row jet «near» frame frameBound scale hs θ hθ k hk
    let j:I:=⟨i,side,a.room⟩
    let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    exact (paid j a.center live a.selected (stem,(row,jet)) ((max_le move «near»).trans (cut j))
      frame frameBound scale hs θ hθ k hk).trans (prices j)

/-- Both signs and every preferred chart use one closed perturbation tube.
The magnitude price and the physical margin precede the angular scale.
The positive scale and the derivative order may affect the derivative price. -/

theorem OriginalTerminalTemplates.whole_price_at_scale {δ₁ upper cost:ℝ} {J:ℕ} {a:ℝ}
    (paid:book.AngularHaarJets δ₁ upper a J cost) :
    book.WholeHaarPrice δ₁ upper J cost a := by
  intro i side live stem move row jet «near» frame bound
  have reads:=paid i side live stem move row jet «near» frame bound
  refine ⟨?_,reads⟩
  simpa only [norm_iteratedFDeriv_zero] using reads 0 (Nat.zero_le J)

theorem OriginalTerminalTemplates.whole_price_at_original_radius {δ₁ upper cost:ℝ} {J:ℕ}
    (paid:book.AngularHaarJets δ₁ upper r J cost) :
    book.WholeHaarPrice δ₁ upper J cost := book.whole_price_at_scale paid

theorem OriginalTerminalTemplates.tested_floor_at_scale {δ₁ upper gain margin:ℝ}
    {a:ℝ} (ha:a∈Ioc 0 r) (floor:book.TestedAngularHaarFloor δ₁ upper gain margin) :
    book.TestedHaarFloor δ₁ upper gain margin a := by
  intro i side live stem move row jet «near» onto frame bound
  exact floor i side live stem move row jet «near» onto frame bound a ha

theorem OriginalTerminalTemplates.tested_floor_at_original_radius {δ₁ upper gain margin:ℝ}
    (hr:0<r) (floor:book.TestedAngularHaarFloor δ₁ upper gain margin) :
    book.TestedHaarFloor δ₁ upper gain margin := book.tested_floor_at_scale ⟨hr,le_rfl⟩ floor

theorem OriginalTerminalTemplates.whole_uniform_angular_haar_jets (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∀ J:ℕ,∃ price>0,∀ scale∈Icc 0 r,
      book.AngularHaarJets δ₁ upper scale J price := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,book.rooms i side
  have each (j:I):=(book.template j.1 j.2.1 j.2.2).uniform_angular_haar_norms
    positive (cp j.1) (ca j.1) (haar j.1) (compact j.1) upper
  choose d pos smaller value positiveValue bounded all using each
  obtain ⟨dd,hd,small⟩:=positive_floor_on_finset d pos Finset.univ
  let δ₁:=min r dd
  have finiteMax (f₁:I→ℝ) (hp:∀ j,0<f₁ j) :
      0 < 1+(∑ j,f₁ j) ∧ ∀ j,f₁ j≤1+(∑ l,f₁ l) := by
    have nonneg : 0≤∑ j,f₁ j := Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,fun j=>?_⟩
    exact (Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)).trans (by linarith)
  refine ⟨δ₁,lt_min hr hd,min_le_left _ _,?_⟩
  intro J
  choose price positivePrice atJet using fun j:I=>all j J
  obtain ⟨hM,bounds⟩:=finiteMax price positivePrice
  refine ⟨_,hM,?_⟩
  intro scale hscale i side a stem move row jet «near» frame fit k hk
  let j:I:=⟨i,side,a.room⟩
  let anchor:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have close:_root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j:=
    (max_le move «near»).trans ((min_le_right r dd).trans (small j (Finset.mem_univ j)))
  exact (atJet j scale hscale a.center anchor a.selected (stem,(row,jet)) close frame fit k hk).trans (bounds j)

theorem OriginalTerminalTemplates.whole_haar_bounds_before_strength (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ γ>0,book.AngularHaarBounds δ₁ strength₁ upper M₀ γ) ∧
      ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ price>0,book.AngularHaarJets δ₁ upper scale J price := by
  classical
  let I := Σ i:«ι»,Σ s:Bool,book.rooms i s
  have each (j:I) := (book.template j.1 j.2.1 j.2.2).joint_haar_prices_before_strength
    positive (cp j.1) (ca j.1) (haar j.1) (compact j.1) (mass j.1) upper
  choose d pos smaller cap posCap floorAt jets using each
  obtain ⟨dd,hd,small₀⟩ := positive_floor_on_finset d pos Finset.univ
  let δ₁ := min r dd
  have shrink (j:I) : δ₁≤d j := (min_le_right _ _).trans (small₀ j (Finset.mem_univ j))
  have finiteMax (f₁:I→ℝ) (hp:∀ j,0<f₁ j) :
      0 < 1+(∑ j,f₁ j) ∧ ∀ j,f₁ j≤1+(∑ l,f₁ l) := by
    have nonneg : 0≤∑ j,f₁ j := Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,fun j=>?_⟩
    exact (Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)).trans (by linarith)
  obtain ⟨hCap,capped⟩ := finiteMax cap posCap
  refine ⟨δ₁,lt_min hr hd,min_le_left _ _,_,hCap,?_,?_⟩
  · intro strength₁ hs
    choose floor₁ posFloor bounds using fun j=>floorAt j strength₁ hs
    obtain ⟨γ,hγ,lower⟩:=positive_floor_on_finset floor₁ posFloor Finset.univ
    refine ⟨γ,hγ,?_⟩
    intro i side a stem move row jet «near» frame fit
    let j:I := ⟨i,side,a.room⟩
    let anchor : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have close : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j :=
      (max_le move «near»).trans (shrink j)
    obtain ⟨up,lo⟩ := bounds j a.center anchor a.selected (stem,(row,jet)) close frame fit
    refine ⟨fun scale hs' => (up scale hs').trans (capped j),?_⟩
    intro gain scale hscale v test
    exact (lower j (Finset.mem_univ j)).trans (lo gain scale hscale.1 hscale.2 v test
      (if side then 1 else -1) (by simpa only [sub_self,abs_zero] using hr.le))
  · intro scale hscale J
    choose p hp atJet using fun j:I=>jets j scale hscale J
    obtain ⟨hM,M⟩ := finiteMax p hp
    refine ⟨_,hM,?_⟩
    intro i side a stem move row jet «near» frame fit k hk
    let j:I := ⟨i,side,a.room⟩
    let anchor : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have close : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j :=
      (max_le move «near»).trans (shrink j)
    exact (atJet j a.center anchor a.selected (stem,(row,jet)) close frame fit k hk).trans (M j)

theorem OriginalTerminalTemplates.whole_haar_bounds_before_scale (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (strength₁ upper:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,∃ γ>0,book.AngularHaarBounds δ₁ strength₁ upper M₀ γ ∧
      ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ price>0,book.AngularHaarJets δ₁ upper scale J price := by
  obtain ⟨δ₁,hδ,cap,M₀,hM,paid,jets⟩:=
    book.whole_haar_bounds_before_strength hr positive cp ca haar compact mass upper
  obtain ⟨γ,hγ,lower⟩:=paid strength₁ hs
  exact ⟨δ₁,hδ,cap,M₀,hM,γ,hγ,lower,jets⟩

end IndexedHaarPrices

section TraceHaarRoom

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)

variable (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "sheetOf" a₁:arg => OriginalTerminalTemplates.Address.haarSheet (registry:=book) (addr:=a₁)
local notation "arityOf" a₁:arg => OriginalTerminalTemplates.Address.haarArity (registry:=book) (addr:=a₁)
local notation "markOf" a₁:arg => OriginalTerminalTemplates.Address.haarMark (registry:=book) (addr:=a₁) (N:=N)
local notation "μOf" a₁:arg => compactMaterialHaar (bodies i (sheetOf a₁) (arityOf a₁))
  (laws i (sheetOf a₁) (arityOf a₁))
local notation "unitAt" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1

/-- A receipt for each purchased column. Its law and angular map are those
of the indexed cell at the actual late stem. The two finite indices, room
label and template center, may recur with different late stems. -/
structure OriginalTerminalTemplates.HaarTrace (P:MaterialHaarRoom (laws i) (bodies i) N y) where
  address : Fin P.count→book.Address i true
  direction : Fin P.count→Vg
  size : Fin P.count→ℝ
  null : ∀ j,direction j∈(N.row y).ker
  unit : ∀ j,unitAt (direction j)
  physical : ∀ j,(address j).physicalAt book x hx stamp kernel frames (direction j)
  box : ∀ j,(address j).Box book N y (direction j) (size j)
  inside : ∀ j,P.window⊆Metric.ball y (size j)
  cover : ∀ w∈(N.row y).ker,unitAt w → ∃ j,w∈Metric.ball (direction j) (size j)
  stress_near : ∀ j w,w∈Metric.ball (direction j) (size j) → ‖w-(address j).mark.2‖≤r
  radius : P.samplingRadius=r
  coordinates_norm : ∀ u,‖P.coordinates.symm u‖=‖u‖
  center_projection : P.graph.coordinates=(N.row y).ker.orthogonalProjectionOnto
  inclusion_bound : ∀ z∈P.window,‖P.graph.inclusion z‖≤2
  basis_eq : P.basis=eb
  sheet_eq : ∀ j,P.sheet j=sheetOf (address j)
  arity_eq : ∀ j,P.arity j=arityOf (address j)
  mark_eq : ∀ j,HEq (P.mark j) (markOf (address j))
  column_eq : ∀ j z,N.primaryColumn z
      (compactMaterialHaar (bodies i (P.sheet j) (P.arity j)) (laws i (P.sheet j) (P.arity j)))
      (P.mark j z)=N.primaryColumn z (μOf (address j)) ((markOf (address j)) z)

/-- Make the finite menu by covering the prescribed-unit kernel of the
reached row. Exactly these addressed marks define the room on its entire
window. The cover, the sign and all column identities concern this one room. -/
theorem OriginalTerminalTemplates.material_haar_room_of_addresses
    (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (O:Set Model) (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O)
    (selected:∀ v∈(N.row y).ker,unitAt v → ∃ a:book.Address i true,
      a.physicalAt book x hx stamp kernel frames v ∧ ∃ d₁:ℝ,a.Box book N y v d₁) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window⊆O ∧ EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (book.HaarTrace hx stamp kernel frames P) := by
  classical
  let z₀ := (extChartAt IM (chart i)) x
  have target : z₀∈(extChartAt IM (chart i)).target := (extChartAt IM (chart i)).map_source hx
  let point := fun _ : Model => z₀
  obtain ⟨K,compactK,V,_,yV,_,cap⟩ := local_chart_unit_bound (g:=g) (atlas:=atlas) (tensor:=j₀)
    basis₀ chart charts i N.domain N.openDomain point continuousOn_const (fun _ _=>target) y atN
  let en := fun w:Vg => nominalChartEnergy basis₀ (chart i) j₀ g (z₀,w)
  have continuousE : Continuous en := continuousOn_univ.mp
    ((nominalChartEnergy_continuousOn basis₀ (chart i) j₀ g).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨target,mem_univ _⟩))
  let S := {v:Vg | (N.row y) v=0 ∧ en v=1}
  have closed : IsClosed S := (isClosed_eq (N.row y).continuous continuous_const).inter
    (isClosed_eq continuousE continuous_const)
  have compactS : IsCompact S := compactK.of_isClosed_subset closed (fun w hw=>cap y yV w hw.2)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compactS
  have enEq (w:Vg) := nominalChartEnergy_original basis₀ (chart i) j₀ g x hx w
  have units (u:S) : unitAt u.val := (enEq u.val).symm.trans u.property.2
  choose addr physical originalRad originalBox using fun u:S => selected u.val u.property.1 (units u)
  have centerNear (u:S) : ‖u.val-(addr u).mark.2‖<r := by
    obtain ⟨_,old,_,_,markEq,close⟩ := physical u
    simpa only [markEq] using close
  let rad (u:S) := min (originalRad u) (r-‖u.val-(addr u).mark.2‖)
  have radPos (u:S) : 0<rad u := lt_min (originalBox u).1 (sub_pos.mpr (centerNear u))
  have stressNear (u:S) (w:Vg) (hw:w∈Metric.ball u.val (rad u)) : ‖w-(addr u).mark.2‖≤r := by
    have step : _root_.Dist.dist w u.val<r-‖u.val-(addr u).mark.2‖ :=
      (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
    have tri := dist_triangle w u.val (addr u).mark.2
    rw [dist_eq_norm w (addr u).mark.2,dist_eq_norm u.val (addr u).mark.2] at tri
    linarith only [step,tri]
  have box (u:S) : (addr u).Box book N y u.val (rad u) := by
    have sub (p:Model) : Metric.ball p (rad u)⊆Metric.ball p (originalRad u) :=
      Metric.ball_subset_ball (min_le_left _ _)
    refine ⟨radPos u,(sub y).trans (originalBox u).2.1,?_⟩
    intro z hz
    obtain ⟨works,test⟩ := (originalBox u).2.2 z (sub y hz)
    exact ⟨works,fun w hw=>test w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩
  let balls (u:S) : Set S := (Subtype.val : S→Vg) ⁻¹' Metric.ball u.val (rad u)
  have allS : (univ:Set S)⊆⋃ u:S,balls u :=
    fun u _ => mem_iUnion.mpr ⟨u,Metric.mem_ball_self (box u).1⟩
  obtain ⟨indices,covered⟩ := isCompact_univ.elim_finite_subcover balls
    (fun _=>Metric.isOpen_ball.preimage continuous_subtype_val) allS
  have indexFor (v:Vg) (null:v∈(N.row y).ker) (unit:unitAt v) :
      ∃ u∈indices,v∈Metric.ball u.val (rad u) :=
    mem_iUnion₂.mp (covered (mem_univ (⟨v,null,(enEq v).trans unit⟩ : S)))
  obtain ⟨nullity,v,member,unit⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names
    (N.row y) (N.onto y atN)
  obtain ⟨v₀,hv₀,_⟩ := indexFor v member unit
  let J := {u:S // u∈indices}
  letI : Fintype J := Fintype.ofFinset indices (fun _=>Iff.rfl)
  letI : Nonempty J := ⟨⟨v₀,hv₀⟩⟩
  let count := Fintype.card J
  let index : Fin count ≃ J := (Fintype.equivFin J).symm
  let a (j:Fin count) := addr (index j).val
  let d₁ (j:Fin count) := rad (index j).val
  have paid (j:Fin count) := (a j).haar_field (registry:=book) (N:=N) metricPos stressEq
    isHaar compact mass y (index j).val.val (d₁ j) (box (index j).val)
  let field := fun j => (paid j).2.1.some
  obtain ⟨graph,graphInside,proj,inclusion⟩ := exists_normalized_mean_kernel_graph N y atN
  let coordI : (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr
    exact (congrArg (fun k => (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E k) nullity).mp e
  let coords := coordI.toContinuousLinearEquiv
  let W := (O∩graph.domain)∩⋂ j:Fin count,Metric.ball y (d₁ j)
  have openW : IsOpen W :=
    (openO.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _=>Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨atO,graph.center_mem⟩,mem_iInter.mpr fun j=>Metric.mem_ball_self (box (index j).val).1⟩
  have into (j:Fin count) : W⊆Metric.ball y (d₁ j) := fun _ hz=>mem_iInter.mp hz.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count,positiveCount:=Fintype.card_pos,sheet:=fun j=>sheetOf (a j),
      arity:=fun j=>arityOf (a j),mark:=fun j=>markOf (a j),
      graph:=graph,coordinates:=coords,window:=W,openWindow:=openW,atCenter:=yc,
      basis:=eb,samplingRadius:=r,radius_pos:=(book.template i true (addr v₀).room).positive,
      original:=fun j=>{anchor:=(field j).anchor,frequency:=(field j).frequency,
        angular:=(field j).angular,offset:=(field j).offset,
        offsetSmooth:=(field j).offsetSmooth.mono (into j),
        inside:=fun z hz t=>(field j).inside z (into j hz) t,
        realizes:=fun z hz t=>(field j).realizes z (into j hz) t},
      inGraph:=fun _ h=>h.1.2,inDomain:=fun _ h=>graphInside h.1.2,mass:=fun j=>(paid j).1,
      integrable:=fun z hz j=>((paid j).2.2.2 z (into j hz)).1,
      regular:=fun j=>(paid j).2.2.1.mono (into j) }
  have find (w:Vg) (null:w∈(N.row y).ker) (unit:unitAt w) :
      ∃ j:Fin count,w∈Metric.ball (index j).val.val (d₁ j) := by
    obtain ⟨u,iu,«near»⟩ := indexFor w null unit
    let j := index.symm ⟨u,iu⟩
    have found : (index j).val=u := congrArg Subtype.val (index.apply_symm_apply ⟨u,iu⟩)
    exact ⟨j,by simpa only [d₁,found] using «near»⟩
  refine ⟨P,fun _ h=>h.1.1,same.mono (fun _ h=>h.1.1),?_,?_⟩
  · apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
    intro w null unit
    obtain ⟨j,hj⟩ := find w null unit
    refine ⟨j,?_⟩
    rw [P.menu_column y P.atCenter]
    simpa using (((paid j).2.2.2 y (into j yc)).2 w hj).2
  · exact ⟨{ address:=a,direction:=fun j=>(index j).val.val,size:=d₁,
             null:=fun j=>(index j).val.property.1,unit:=fun j=>units (index j).val,
             physical:=fun j=>physical (index j).val,box:=fun j=>box (index j).val,
             inside:=into,cover:=find,stress_near:=fun j=>stressNear (index j).val,
             radius:=rfl,coordinates_norm:=fun u=>coordI.symm.norm_map u,
             center_projection:=proj,inclusion_bound:=fun z hz=>inclusion z hz.1.2,
             basis_eq:=rfl,sheet_eq:=fun _=>rfl,
             arity_eq:=fun _=>rfl,mark_eq:=fun _=>HEq.rfl,column_eq:=fun _ _=>rfl }⟩

include hh rawSmooth in
/-- Realize the addressed room at the reached physical normal chart. The
recovered original stress and the selected terminal basis enter the receipt
of every column. The forcing is restricted to one neighborhood of this center. -/
theorem OriginalTerminalTemplates.reached_material_haar_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (book.HaarTrace hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P) := by
  obtain ⟨O,sub,openO,atO⟩ := mem_nhds_iff.mp force
  have singleton : ({x}:Set M)⊆(extChartAt IM (chart i)).source := by
    intro x₁ hx₁
    simpa only [mem_singleton_iff.mp hx₁] using hx
  have selected : ∀ v∈(N.row y).ker,unitAt v → ∃ a₁:book.Address i true,
      a₁.physicalAt book x hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) v ∧
        ∃ d₁:ℝ,a₁.Box book N y v d₁ := by
    intro v null unit
    obtain ⟨old,unitOld,kerOld,nearV,visits⟩ := hits v null unit
    obtain ⟨R,hit,_,_,_⟩ := visits 1 (Or.inl rfl)
    obtain ⟨addr,atOld,atFrame,d₁,box⟩ := book.reached_box_with_frame (side:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts {x} singleton center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x actual (mem_singleton x) old N atN v (R.subset hit) nearV «near»
    exact ⟨addr,⟨atFrame,old,unitOld,kerOld,atOld,nearV⟩,d₁,box⟩
  obtain ⟨P,_,same,signed,trace⟩ := book.material_haar_room_of_addresses (N:=N) hx
    (terminalMark (chart i) terminalWidth x) (actualAngularKernel terminalWidth x:Set (Old x))
    (seeds.basis a) charts metricPos stressEq isHaar compact mass atN demand O openO atO
    (fun _ hz=>sub hz) selected
  exact ⟨P,same,signed,trace⟩

theorem OriginalTerminalTemplates.HaarTrace.joint_column
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (j:Fin P.count) (z:Model) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let a := trace.address j
    N.primaryColumn z (compactMaterialHaar (bodies i (P.sheet j) (P.arity j))
      (laws i (P.sheet j) (P.arity j))) (P.mark j z) = (a.jointColumn (registry:=book))
      (((a.mark,a.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  exact (trace.column_eq j z).trans ((trace.address j).jointColumn_at (registry:=book) (N:=N) z stress metric).symm

theorem OriginalTerminalTemplates.HaarTrace.priced_column
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) (early:book.JointHaarPrice δ₁ framePrice J price)
    (j:Fin P.count) (z:Model) (stress:N.stress=j₀) (metric:N.metric z=met)
    (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) ((trace.address j).nominalJetPair book)≤δ₁)
    (frame:‖N.frame z‖≤framePrice) :
    let a := trace.address j
    ‖N.primaryColumn z (compactMaterialHaar (bodies i (P.sheet j) (P.arity j))
      (laws i (P.sheet j) (P.arity j))) (P.mark j z)‖≤price ∧
      ∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumn (registry:=book))
        (((a.mark,a.action),(N.row z,fderiv ℝ N.row z)),N.frame z)‖≤price := by
  have paid := early i true (trace.address j) (N.row z) (fderiv ℝ N.row z) close (N.frame z) frame
  refine ⟨?_,paid.2⟩
  rw [trace.joint_column book hx stamp kernel frames j z stress metric]
  exact paid.1


/-- The menu selected for this row meets the early physical margin for
every prescribed-unit stress at its center. The test uses the late stem
of the covering column, with the original signed law and normal frame. -/
theorem OriginalTerminalTemplates.HaarTrace.unit_floor
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (δ₁ strength₁ upper γ:ℝ) (early:book.JointHaarFloor δ₁ strength₁ upper γ)
    (stress:N.stress=j₀) (metric:N.metric y=met)
    (close:∀ j,_root_.Dist.dist (N.row y,fderiv ℝ N.row y) ((trace.address j).nominalJetPair book)≤δ₁)
    (upperBound:‖N.frame y‖≤upper) (lowerBound:∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖) :
    ∀ v∈(N.row y).ker,unitAt v → ∃ j,γ≤(P.menu y P.atCenter).column j v := by
  intro v null unit
  obtain ⟨j,hits⟩ := trace.cover v null unit
  have paid := early i true (trace.address j) (N.row y) (fderiv ℝ N.row y) (close j)
    (N.frame y) upperBound lowerBound v (trace.stress_near j v hits)
  refine ⟨j,?_⟩
  rw [P.menu_column y P.atCenter,MaterialHaarRoom.sheetLaw,
    trace.joint_column book hx stamp kernel frames j y stress metric]
  simpa using paid

theorem OriginalTerminalTemplates.HaarTrace.coordinate_bound
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (z:Model) (hz:z∈P.window) : ∀ u,‖(P.menu z hz).coordinates.symm u‖≤2*‖u‖ :=
  normalized_mean_graph_coordinate_bound N y P.graph P.coordinates trace.coordinates_norm
    (P.inGraph hz) (trace.inclusion_bound z hz)


/-- The material cutoff comparison fixes the coordinate margin before
the space of angular labels, the measured chart and its menu are chosen. -/
theorem OriginalTerminalTemplates.coordinate_haar_floor
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (δ₁ strength₁ upper margin:ℝ) (positive:0<margin)
    (early:book.JointHaarFloor δ₁ strength₁ upper margin) :
    ∃ γ>0,∀ i x,∀ mx:x∈originalCutoffBody atlas chart i,
    ∀ hx:x∈(extChartAt IM (chart i)).source,∀ (stamp:HeldChartMark Model (n/20))
      (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u),
    ∀ {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
      (N:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (y:Model) (P:MaterialHaarRoom (laws i) (bodies i) N y)
      (trace:book.HaarTrace hx stamp kernel frames P),N.stress=j₀ → N.metric y=met →
      (∀ j,_root_.Dist.dist (N.row y,fderiv ℝ N.row y) ((trace.address j).nominalJetPair book)≤δ₁) →
      ‖N.frame y‖≤upper → (∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖) →
      ∀ u:CriticalEmbedding.E n,‖u‖=1→∃ j,γ≤ inner ℝ (P.vector y j) u := by
  obtain ⟨γ,hγ,cost⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) basis₀ j₀ g chart charts
    met margin positive
  refine ⟨γ,hγ,?_⟩
  intro i x mx hx stamp kernel frames F₁ e₁ σ₁ N y P trace stress metric close upperBound lowerBound u unit
  have phys := trace.unit_floor book hx stamp kernel frames δ₁ strength₁ upper margin early
    stress metric close upperBound lowerBound
  obtain ⟨j,hj⟩ := cost _ i x mx N y (P.inDomain P.atCenter) (P.menu y P.atCenter) metric
    (trace.coordinate_bound book hx stamp kernel frames y P.atCenter) phys u unit
  exact ⟨j,by simpa only [P.vector_eq y P.atCenter] using hj⟩

include hh rawSmooth in
/-- Every index of this menu has the very same nominal complete pair at
the reached center. Its source stress and its indexed Haar sheet still
belong to the individual address. -/
theorem OriginalTerminalTemplates.Address.reached_registered_pair
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {side:Bool} (adr:book.Address i side) (v:Vg)
    (physical:adr.physicalAt book x hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) v) :
    adr.nominalJetPair book =
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) := by
  obtain ⟨reads,old,_,_,stampEq,_⟩ := physical
  have inside : ({x}:Set M)⊆(extChartAt IM (chart i)).source := by
    intro x₁ hx₁
    simpa only [mem_singleton_iff.mp hx₁] using hx
  have model := original_reference_terminal_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    j₀ basis₀ i (chart i) a (charts i) {x} inside center y hy solve hs rangeχ marked imm rad geom rot
    hd hflag hsite smooth x actual (mem_singleton x) old
  let coord := fun w:HeldChartMark Model (n/20) × Vg =>
    let x₁ := (extChartAt IM (chart i)).symm w.1.1
    let fr := completeObservationMap names (Nrm x₁) (seeds.basis a x₁)
    let shape := nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1) B spray q
      (fun h x=>(fields.2.1 h x).2) (chart i) j₀ w.1
    let jet := nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1) B spray q
      (fun h x=>(fields.2.1 h x).2) (chart i) j₀ w.1
    (fr.comp shape,((ContinuousLinearMap.compL ℝ Vg ObsRaw ObsOut) fr).comp jet)
  have registered : adr.nominalJetPair book=coord adr.mark := Prod.ext reads.1 reads.2
  exact registered.trans ((congrArg coord stampEq).trans model.symm)


include hh rawSmooth in
theorem OriginalTerminalTemplates.HaarTrace.reached_nominal_pair
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (trace:book.HaarTrace hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P) (j:Fin P.count) :
    (trace.address j).nominalJetPair book =
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) := by
  apply OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    (trace.address j) (trace.direction j) (trace.physical j)

include hh rawSmooth in
/-- Spend the two early prices on this reached chart. One full jet
distance to the physical model covers all the actual signed columns. -/
theorem OriginalTerminalTemplates.HaarTrace.reached_prices
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (trace:book.HaarTrace hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (δ₁ strength₁ upper γ M₀:ℝ) (J:ℕ)
    (first:book.JointHaarFloor δ₁ strength₁ upper γ)
    (all:book.JointHaarPrice δ₁ upper J M₀)
    (stress:N.stress=j₀) (metric:N.metric y=met) (upperBound:‖N.frame y‖≤upper)
    (lowerBound:∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    (∀ v∈(N.row y).ker,unitAt v → ∃ j,γ≤(P.menu y P.atCenter).column j v) ∧
    ∀ j:Fin P.count,‖(P.menu y P.atCenter).column j‖≤M₀ ∧
      ∀ k≤J,let adr:=trace.address j
        ‖iteratedFDeriv ℝ k (adr.jointColumn (registry:=book))
          (((adr.mark,adr.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
  have «near» (j:Fin P.count) :
      _root_.Dist.dist (N.row y,fderiv ℝ N.row y) ((trace.address j).nominalJetPair book)≤δ₁ := by
    rw [trace.reached_nominal_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth j]
    exact close
  refine ⟨trace.unit_floor book hx _ _ _ δ₁ strength₁ upper γ first stress metric «near» upperBound lowerBound,?_⟩
  intro j
  have paid := trace.priced_column book hx _ _ _ δ₁ upper J M₀ all j y stress metric («near» j) upperBound
  refine ⟨?_,paid.2⟩
  rw [P.menu_column y P.atCenter]
  exact paid.1

end TraceHaarRoom

/-- Fix the positive half of the two signed menus already paid at this
material point. Reindex its actual finite set, restrict its original
Haar laws, and put all columns in one graph of the reached full row. -/
theorem FullNormalMeanPaymentAt.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  classical
  let S := {v : Vg | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) j₀ g (point y,v)=1}
  obtain ⟨inside,same,_,signs⟩ := paid
  obtain ⟨indices,size,boxes,covered⟩ := signs true
  have center : y∈Metric.closedBall y d₀ := Metric.mem_closedBall_self hd₀.le
  have atN := inside center
  obtain ⟨nullity,v,member,unit⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names (N.row y) (N.onto y atN)
  have readUnit (w : Vg) : nominalChartEnergy basis₀ (chart i) j₀ g (point y,w)=
      stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm w) ((originalChartTensorEquiv j₀ hx).symm w) := by
    rw [atPoint,nominalChartEnergy_original basis₀ (chart i) j₀ g x hx]
  obtain ⟨v₀,inSet,_,_⟩ := covered y center v member ((readUnit v).trans unit)
  let J := {u : S // u∈indices}
  letI : Fintype J := Fintype.ofFinset indices (fun _ => Iff.rfl)
  letI : Nonempty J := ⟨⟨v₀,inSet⟩⟩
  let count := Fintype.card J
  let index : Fin count ≃ J := (Fintype.equivFin J).symm
  have positiveCount : 0<count := Fintype.card_pos
  let rad := fun j : Fin count => size (index j).val
  have each (j : Fin count) :
      0<rad j ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→bodies i l k→MeanAngularMark n,
        let ν := compactMaterialHaar (bodies i l k) (laws i l k)
        0<ν univ ∧ Nonempty (MaterialHaarField N eb k (bodies i l k) (Metric.ball y (rad j)) r mark) ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y (rad j)) ∧
        ∀ z∈Metric.ball y (rad j),
          Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
          ∀ w∈Metric.ball (index j).val.val (rad j),
            (∀ t,0<(1:ℝ)*N.primaryIntegrand z (mark z t) w) ∧ 0<(1:ℝ)*N.primaryColumn z ν (mark z) w := by
    exact ActualNormalBox.haar_column_with_field (names:=names) (atlas:=atlas) (g:=g) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart i (laws i) (bodies i) N metricPos stressEq isHaar
      compact mass r 1 y (index j).val.val (rad j) (boxes (index j).val (index j).property)
  have hp (j : Fin count) := (each j).1
  choose sheet arity mark col using fun j => (each j).2
  let field := fun j => (col j).2.1.some
  have posR : 0<r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,posR,_⟩ := boxes v₀ inSet
    exact posR
  obtain ⟨graph,graphInside⟩ := PrimaryGaussianTransport.exists_native_kernel_graph N y atN
  let coords : (N.row y).ker≃L[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr.toContinuousLinearEquiv
    exact (congrArg (fun k => (N.row y).ker≃L[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (Metric.ball y d₀ ∩ graph.domain) ∩ ⋂ j : Fin count,Metric.ball y (rad j)
  have openW : IsOpen W :=
    (Metric.isOpen_ball.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨Metric.mem_ball_self hd₀,graph.center_mem⟩,mem_iInter.mpr fun j => Metric.mem_ball_self (hp j)⟩
  have into (j : Fin count) : W⊆Metric.ball y (rad j) := fun _ hz => mem_iInter.mp hz.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count, positiveCount:=positiveCount, sheet:=sheet, arity:=arity, mark:=mark,
      graph:=graph, coordinates:=coords, window:=W, openWindow:=openW, atCenter:=yc,
      basis:=eb, samplingRadius:=r, radius_pos:=posR,
      original:=fun j => { anchor:=(field j).anchor, frequency:=(field j).frequency,
        angular:=(field j).angular, offset:=(field j).offset,
        offsetSmooth:=(field j).offsetSmooth.mono (into j),
        inside:=fun z hz t => (field j).inside z (into j hz) t,
        realizes:=fun z hz t => (field j).realizes z (into j hz) t },
      inGraph:=fun _ h => h.1.2, inDomain:=fun _ h => graphInside h.1.2, mass:=fun j => (col j).1,
      integrable:=fun z hz j => ((col j).2.2.2 z (into j hz)).1, regular:=fun j => (col j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun _ hz => hz.1.1,fun z hz => same (Metric.ball_subset_closedBall hz.1.1),?_⟩
  apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
  intro w ker uw
  obtain ⟨u,iu,yu,wu⟩ := covered y center w ker ((readUnit w).trans uw)
  let j := index.symm ⟨u,iu⟩
  have found : (index j).val=u := congrArg Subtype.val (index.apply_symm_apply ⟨u,iu⟩)
  have «near» : w∈Metric.ball (index j).val.val (rad j) := by simpa only [rad,found] using wu
  have sign := (((col j).2.2.2 y (into j yc)).2 w «near»).2
  refine ⟨j,?_⟩
  rw [P.menu_column y P.atCenter]
  simpa only [one_mul] using sign

theorem FullNormalMeanPaymentAt.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,sub,same,signed⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ hd₀ x hx atPoint paid
  exact ⟨P,sub,same,signed⟩

/-- The unreduced local payment chooses its radius here; the point, kernel,
charged cells and Haar supports coincide with those in the one-radius case. -/
theorem FullNormalMeanLocalPayment.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨d₀,pos,localPay⟩ := paid
  obtain ⟨P,rad,_,same,sign⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ pos x hx atPoint localPay
  exact ⟨P,rad,same,sign⟩

theorem FullNormalMeanLocalPayment.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,same,signed⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand x hx atPoint paid
  exact ⟨P,same,signed⟩




end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

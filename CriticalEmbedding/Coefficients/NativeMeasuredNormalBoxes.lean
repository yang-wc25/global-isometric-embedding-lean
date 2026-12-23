import CriticalEmbedding.Coefficients.NativeMeasuredForcingPlateaus

/-! Modular slice `NativeMeasuredNormalBoxes` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_forcing_plateau_on_feedback_lengths (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J:ℕ) (ord:1≤J) (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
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
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  obtain ⟨Kfast,hK,all⟩ := reached_forcing_plateau_at_source_order
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords
  refine ⟨Kfast,hK,?_⟩
  intro stage K δ₁ tol η b limit hη hb hl enough bought
  obtain ⟨entry,he,go⟩ := all J ord stage K δ₁ tol η b limit hη hb hl enough bought
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard analytic exp grade
  exact go a ha centers start small state low _ standard (analytic_correction_order_at_exit analytic)
    exp grade

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- The purchased third feedback band pays the prescribed row, forcing, and graph on both physical balls. -/
theorem reached_mtj_forcing_plateau (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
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
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  obtain ⟨Kfast,hK,all⟩ := reached_forcing_plateau_at_source_order
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords
  refine ⟨Kfast,hK,?_⟩
  intro stage m₁ K δ₁ tol η b limit hη hb hl enough returns J bought
  obtain ⟨ord,paid⟩ := native_quartic_moment_orders n stage m₁
  obtain ⟨entry,he,go⟩ := all J ord stage K δ₁ tol η b limit hη hb hl enough bought
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard highOrder exp
  exact go a ha centers start small state low (quarticFeedbackOrder m₁ returns) standard highOrder
    exp paid

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_mtj_forcing_plateau_on_sampled_band_with_orders (grades : PaidMaterialGrades n) (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m₁) returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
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
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  obtain ⟨Kfast,hK,all⟩ := reached_forcing_plateau_on_sampled_band (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords
  refine ⟨Kfast,hK,?_⟩
  intro stage m₁ K δ₁ tol η b limit hη hb hl enough returns J bought
  obtain ⟨ord,paid⟩ := grades.orders stage m₁
  obtain ⟨entry,he,go⟩ := all J ord stage K δ₁ tol η b limit hη hb hl enough bought
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low standard highOrder exp
  exact go a ha centers start small state low (quarticFeedbackOrder m₁ returns) standard highOrder
    exp paid

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_mtj_forcing_plateau_on_sampled_band (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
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
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 :=
  reached_mtj_forcing_plateau_on_sampled_band_with_orders (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (tensor:=tensor) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_mtj_forcing_plateau_with_motion (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ),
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
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  exact reached_mtj_forcing_plateau_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords

/-- The normal mean decomposition, true mixed-stress readers, and both matrices of
one physical node, evaluated with the forcing of its realized chart. -/
open scoped ComplexOrder MatrixOrder in
def NormalMeanNodeReadings {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (coords : Basis (Fin n) ℝ Model)
    {x c : M} (hx : x∈(extChartAt IM c).source) (y : Model) (v : Fibre) (sg r : ℝ) : Prop :=
  ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→Fibre,
    ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let j := N.stress
      let met := N.metric y
      let C₀ := N.row y
      let first := fderiv ℝ N.row y
      let Qmap := originalChartTensorEquiv j hx
      let pullCov := fun b : StrongDual ℝ Model => b.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap
      let force := N.forcing y
      let mean := namedMeanRow met C₀ force
      let left₀ := fun l => Qmap.symm (left l)
      let eqrow := fun k => namedMixedStressRow j met C₀ a (right k)
      let tables := fun k => namedOriginalJetTable j hx coords first (right k) left₀ (eqrow k)
      let pair := (openedRightTable (fun k => (tables k).1),openedRightTable (fun k => (tables k).2))
      r<sg*mixedStressCovector j a a v ∧ finrank ℝ (mixedStressPencil j C₀ a).ker=2 ∧
      NativePhysicalSampleAt j met coords C₀ first a right left H ∧
      (phaseImaginaryWeight H).PosDef ∧ (phaseRowGram pair.1 pair.2).PosDef ∧
      Irrational (nativePhysicalRatio j met coords C₀ first a right left H) ∧
      OpenedScalarCorrection coords a H pair.1 pair.2 ∧
      (∀ A : Old x,let Q₀ := Qmap A
        force Q₀= -2*(∑ l,mean l*(C₀ Q₀) l)+force (N.kernelPart y Q₀)) ∧
      (∀ k (A : Old x),originalPolarRow x (pullCov a) (pullCov (right k)) (Qmap.symm (N.kernelPart y (Qmap A)))=0) ∧
      (∀ k (coeff : Fin qFrame→ℝ),
        (∀ A : Old x,∑ l,coeff l*(C₀ (Qmap A)) l=originalPolarRow x (pullCov a) (pullCov (right k)) A) ↔
          coeff=eqrow k) ∧
      (∀ k i l,(tables k).2 i l= -originalPolarRow x (pullCov a) (pullCov (right k))
        (Qmap.symm (fderiv ℝ (fun z₀ => metricKernelProjection (N.metric z₀) (N.row z₀)) y (coords i) (left l)))) ∧
      nativePhysicalPair j met coords C₀ first a right left=pair ∧ H*pair.1=pair.2

open scoped ComplexOrder MatrixOrder in
theorem OriginalMeasuredSignedNode.normal_mean_readings {F : M→Target} {e : OpenPartialHomeomorph M Model}
    {σ : ℝ} (N : NormalMeanChart Fibre qFrame F e σ) (coords : Basis (Fin n) ℝ Model)
    {x c : M} (hx : x∈(extChartAt IM c).source) (y : Model) (hy : y∈N.domain)
    (v : Fibre) (sg r : ℝ)
    (node : OriginalMeasuredSignedNode N.stress (N.metric y) coords (N.row y) (fderiv ℝ N.row y) v sg r) :
    NormalMeanNodeReadings N coords hx y v sg r := by
  obtain ⟨a,right,left,H,sign,corank,phys,imag,gram,irr,correction⟩ := node
  obtain ⟨mean,kills,unique,velocity,pairEq,interpolates⟩ :=
    original_normal_mean_sample_readings N.stress hx N.domain N.openDomain N.metric N.row
      (N.metricSmooth.of_le (by simp)) (N.rowSmooth.of_le (by simp)) N.positive N.onto hy (N.forcing y)
      coords a right left H phys
  refine ⟨a,right,left,H,sign,corank,phys,imag,?_,irr,?_,mean,kills,unique,velocity,pairEq,interpolates⟩
  · simpa only [pairEq] using gram
  · simpa only [pairEq] using correction

/-- Both signs on all prescribed-unit kernel stresses use the same realized normal
chart. Each signed room retains the neighborhood of its full jet and tested stress. -/
def OriginalNormalMeanRooms (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) : Prop :=
  ∀ v∈(N.row y).ker,let original := (originalChartTensorEquiv tensor hx).symm v
    stressMetricForm g x original original=1 →
    ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ R : outputRoom basis₀ chart i,w∈R.core ∧ r≤R.margin ∧
          R.servesNear tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
            (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w
              (N.row y) (fderiv ℝ N.row y) v ∧ NormalMeanNodeReadings N coords hx y v sg r

local notation "meanRooms" b₀:arg metric₀:arg coords₀:arg chart₀:arg law₀:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg chartN:arg y₀:arg =>
  OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coords₀ chart₀
    law₀ supp₀ r₀ i₀ x₀ hx₀ chartN y₀

/-- The reached signed nodes use the full center row and its derivative.
They therefore provide all the original rooms on the same chart after
the forcing cutoff has been chosen. -/
theorem OriginalTrueKernelNodes.normal_mean_rooms_at
    (basis₀:Basis (Fin n) ℝ Model) (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (coords:Basis (Fin n) ℝ Model) (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r:ℝ) (i:«ι») (x:M) (hx:x∈(extChartAt IM (chart i)).source)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ}
    (N:NormalMeanChart Fibre qFrame F e σ) (y:Model) (inside:y∈N.domain)
    (field:Model→Fibre→L[ℝ]ObsOut) (stress:N.stress=tensor) (met:N.metric y=metric)
    (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y)) :
    meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro v null₁ unit₁
  have null : v∈(field y).ker := row ▸ null₁
  obtain ⟨old,unit,kernel,close,both⟩ := nodes v null unit₁
  refine ⟨old,unit,kernel,close,?_⟩
  intro sg sign
  obtain ⟨R,mem,margin,_,_,node,guard⟩ := both sg sign
  refine ⟨R,mem,margin,?_,?_⟩
  · simpa only [row,jet] using guard
  · apply OriginalMeasuredSignedNode.normal_mean_readings N coords hx y inside v sg r
    simpa only [stress,met,row,jet] using node

include hh in
/-- At a reached center choose one chart from a true unit kernel stress. The
same chart then gives the physical matrix and full-jet room for every unit
stress and sign, with the forcing of the original smoothed correction pair. -/
theorem reached_signed_normal_mean_rooms_affine (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y∈e.target,Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i w
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) N) ∧
        y∈N.domain ∧ N.domain⊆e.target ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y hy epi nodes
  obtain ⟨w₀,kw₀,unit₀⟩ := (actual_full_row_unit_stress basis₀ «D» tensor g x hx names (field y) epi).2
  obtain ⟨old₀,_,_,_,both₀⟩ := nodes w₀ kw₀ unit₀
  obtain ⟨_,_,_,_,_,node₀,_⟩ := both₀ 1 (Or.inl rfl)
  obtain ⟨N,affine,inside,domain,stress,met,row,jet,force⟩ :=
    reached_normal_mean_chart_affine (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors)
      (blocks:=blocks) (tensor:=tensor) metric positive coords a centers start small stage state L α₀ low
      smoothFout analytic y hy epi w₀ 1 r node₀
  refine ⟨N,affine,inside,domain,stress,met,row,jet,force,?_⟩
  exact OriginalTrueKernelNodes.normal_mean_rooms_at (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor basis₀ metric
    coords chart law support r i x hx N y inside field stress (congrFun met y) row jet nodes

include hh in
theorem reached_signed_normal_mean_rooms (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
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
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y∈e.target,Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        y∈N.domain ∧ N.domain⊆e.target ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y hy epi nodes
  obtain ⟨N,_,rest⟩ := reached_signed_normal_mean_rooms_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y hy epi nodes
  exact ⟨N,rest⟩


/-- A room from a physical normal-mean chart supplies a single cell on a
neighborhood of the material center. The stress, sign and material input
may move continuously through their original center values. -/
theorem normal_mean_room_open_patch
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    (R : outputRoom basis₀ chart i) {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (p : Model→ObsHost) (tested : Model→Fibre) (polarity : Model→ℝ)
    (hp : ContinuousAt p y) (ht : ContinuousAt tested y) (hsg : ContinuousAt polarity y) (sign : polarity y=sg)
    (room : R.servesNear tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
      (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _=>sg) law support r (p y)
      (N.row y) (fderiv ℝ N.row y) (tested y)) :
    let packet := fun z₀ : ObsHost => (nominalShape basis₀ (chart i)) z₀.1
    let angular := fun z₀ : ObsHost => (nominalJet basis₀ (chart i)) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      ∃ V : Set Model,IsOpen V ∧ y∈V ∧ V⊆N.domain ∧
        ∀ z₀∈V,let sample := ((p z₀,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample (tested z₀) (polarity z₀) a t := by
  have rows := (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds hy)).continuousAt
  have jets := ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds hy)).continuousAt
  exact ReferenceOutputRoom.servesNear.open_patch y N.domain N.openDomain hy p N.row (fderiv ℝ N.row)
    tested polarity sign ((hp.prodMk (rows.prodMk jets)).prodMk (ht.prodMk hsg)) room

/-- The point supplied by the funded material slot is in the native chart and pulls
back to the same physical material point. -/
theorem reached_preferred_material_coordinate (chart : «ι»→M)
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (centers : «ι»→Model) (s₀ : FiniteInstallationFamily.Scale) (small : (s₀:ℝ)≤1) (i : «ι») (x : M)
    (hx : x∈(extChartAt IM (chart i)).source) (y : Model)
    (atPoint : centers i+(s₀:ℝ) • y=atlas.chart i x) :
    let localAtlas := TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    y∈(localAtlas.chart i).target ∧ (localAtlas.chart i).symm y=x := by
  have inside : x∈(atlas.chart i).source := by simpa only [←preferred i] using hx
  constructor
  · change centers i+(s₀:ℝ) • y∈(atlas.chart i).target
    rw [atPoint]
    exact (atlas.chart i).map_source inside
  · change (atlas.chart i).symm (centers i+(s₀:ℝ) • y)=x
    rw [atPoint,(atlas.chart i).left_inv inside]

/-- A signed cell controls a product neighborhood of the material center
and the tested stress. This includes every true kernel direction in that
neighborhood, and the Haar and sign bounds use the original cell. -/
theorem normal_mean_room_open_box
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    (R : outputRoom basis₀ chart i) {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (p : Model→ObsHost) (hp : ContinuousAt p y) (v : Fibre)
    (room : R.servesNear tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
      (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _=>sg) law support r (p y)
      (N.row y) (fderiv ℝ N.row y) v) :
    let packet := fun z₀ : ObsHost => (nominalShape basis₀ (chart i)) z₀.1
    let angular := fun z₀ : ObsHost => (nominalJet basis₀ (chart i)) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      ∃ d : ℝ,0<d ∧ Metric.ball y d⊆N.domain ∧
        ∀ z₀∈Metric.ball y d,let sample := ((p z₀,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ v'∈Metric.ball v d,∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample v' sg a t := by
  let dom := N.domain ×ˢ (univ : Set Fibre)
  have rows := (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds hy)).continuousAt
  have jets := ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
    (N.openDomain.mem_nhds hy)).continuousAt
  have stable := ReferenceOutputRoom.servesNear.open_patch (y,v) dom (N.openDomain.prod isOpen_univ)
    (show (y,v)∈dom from ⟨hy,mem_univ _⟩)
    (fun z₀ : Model×Fibre => p z₀.1) (fun z₀ => N.row z₀.1) (fun z₀ => fderiv ℝ N.row z₀.1)
    Prod.snd (fun _=>sg) rfl
    (((hp.comp continuousAt_fst).prodMk ((rows.comp continuousAt_fst).prodMk (jets.comp continuousAt_fst))).prodMk
      (continuousAt_snd.prodMk continuousAt_const)) room
  obtain ⟨T,hT,x,l,s,c,stress,sign,pos,scale,fee,opened,smooth,V,hV,here,inDom,works⟩ := stable
  obtain ⟨d,hd,sub⟩ := Metric.isOpen_iff.mp hV (y,v) here
  have both {z₀ : Model} {v' : Fibre} (hz : z₀∈Metric.ball y d) (hv : v'∈Metric.ball v d) : (z₀,v')∈V := by
    apply sub
    exact max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp hv)
  refine ⟨T,hT,x,l,s,c,stress,sign,pos,scale,fee,opened,smooth,d,hd,?_,?_⟩
  · intro z₀ hz
    exact (inDom (both hz (Metric.mem_ball_self hd))).1
  · intro z₀ hz
    refine ⟨(works (z₀,v) (both hz (Metric.mem_ball_self hd))).1,?_⟩
    intro v' hv
    exact (works (z₀,v') (both hz hv)).2

theorem finite_cells_on_compact_fiber {X S J : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (x : X) (K : Set S) (compact : IsCompact K) (discard : Set (X×S)) (opened : IsOpen discard)
    (box : J→Set (X×S)) (openBox : ∀ i,IsOpen (box i))
    (cover : ∀ v∈K,(x,v)∈discard ∨ ∃ j,(x,v)∈box j) :
    ∃ I : Finset J,∃ O : Set X,IsOpen O ∧ x∈O ∧
      ∀ z∈O,∀ v∈K,(z,v)∉discard → ∃ j∈I,(z,v)∈box j := by
  classical
  let A : Option J→Set (X×S) := fun i => i.elim discard box
  have openedA : ∀ i,IsOpen (A i) := by
    intro i
    cases i with
    | none => exact opened
    | some j => exact openBox j
  have holds : ({x} : Set X) ×ˢ K ⊆ ⋃ i,A i := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have eq : z=x := hz
    subst z
    rcases cover v hv with h|⟨j,h⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some j,h⟩
  obtain ⟨I,sub⟩ := (isCompact_singleton.prod compact).elim_finite_subcover A openedA holds
  have openU : IsOpen (⋃ i∈I,A i) := isOpen_iUnion fun i => isOpen_iUnion fun _ => openedA i
  obtain ⟨O,V,oO,_,xO,KV,incl⟩ := generalized_tube_lemma isCompact_singleton compact openU sub
  refine ⟨Finset.eraseNone I,O,oO,xO (mem_singleton _),?_⟩
  intro z hz v hv good
  obtain ⟨i,hi⟩ := mem_iUnion.mp (incl (show (z,v)∈O ×ˢ V from ⟨hz,KV hv⟩))
  obtain ⟨m,h⟩ := mem_iUnion.mp hi
  cases i with
  | none => exact (good h).elim
  | some j => exact ⟨j,Finset.mem_eraseNone.mpr m,h⟩

/-- One fixed signed center, measure, and cell on a material by stress ball. -/
def ActualNormalBox (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M) (i : «ι»)
    (law : (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r sg : ℝ)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (v : Fibre) (d : ℝ) : Prop :=
    ∃ w : ObsHost,∃ R : outputRoom basis₀ chart i,w∈R.core ∧ r≤R.margin ∧
    let packet := fun z₀ : ObsHost => (nominalShape basis₀ (chart i)) z₀.1
    let angular := fun z₀ : ObsHost => (nominalJet basis₀ (chart i)) z₀.1
    let marks := R.core ×ˢ orthogonalOutputActions ObsOut
    ∃ T∈orthogonalOutputActions ObsOut,∃ x : marks,∃ pivot : StrongDual ℝ (StrongDual ℝ Model),
    ∃ source : NativeCubicCenter 96 tensor metric coords (outputOrbitShape (R.shape packet) x)
      (outputOrbitJet (R.jet angular) x) pivot.ker pivot.ker (Fin 96),
    ∃ cell : NativeMarkedCell 96 (ObsHost × (ObsOut→L[ℝ] ObsOut)) pivot.ker Model Fibre ObsOut (Fin n),
      let here : roomShell basis₀ chart i := ⟨x.val.1,R.subset x.property.1⟩
      (source.stress:Fibre)=x.val.1.2 ∧ source.sign=sg ∧ 0<r ∧ r≤cell.scale ∧ 0<cell.constant ∧
      IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      0<d ∧ Metric.ball y d⊆N.domain ∧
        ∀ z₀∈Metric.ball y d,let sample := ((w,T),(N.row z₀,fderiv ℝ N.row z₀))
          cell.works tensor metric coords source (law here cell.d) (support here cell.d) sample ∧
          ∀ v'∈Metric.ball v d,∀ a : ℝ,0≤a → a≤r → ∀ t∈support here cell.d,
            r<cell.sampledStress tensor source.chart sample v' sg a t

/-- A local compact fibre bound on a chart neighborhood of an arbitrary
material point. The material chart is unmodified by the cutoff restriction. -/
theorem local_chart_unit_bound (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (i : «ι»)
    (U : Set Model) (opened : IsOpen U) (point : Model→Model) (hp : ContinuousOn point U)
    (inside : MapsTo point U (extChartAt IM (chart i)).target) (y : Model) (hy : y∈U) :
    ∃ K : Set Fibre,IsCompact K ∧ ∃ V : Set Model,IsOpen V ∧ y∈V ∧ V⊆U ∧
      ∀ z∈V,∀ v : Fibre,nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 → v∈K := by
  let e := atlas.chart i
  let ref := extChartAt IM (chart i)
  have target : e.target=ref.target := congrArg PartialEquiv.target (charts i)
  have source : e.source=ref.source := congrArg PartialEquiv.source (charts i)
  have inv : (e.symm : Model→M)=ref.symm := congrArg
    (fun E : PartialEquiv M Model => (E.symm : Model→M)) (charts i)
  have atY : point y∈e.target := target.symm ▸ inside hy
  obtain ⟨r,hr,fit⟩ := Metric.isOpen_iff.mp e.open_target (point y) atY
  let t := r/2
  have pos : 0<t := half_pos hr
  let K₀ := Metric.closedBall (point y) t
  have sub : K₀⊆e.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans fit
  let body := e.symm '' K₀
  have compact : IsCompact body := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono sub)
  have into : body⊆ref.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact source ▸ e.map_target (sub hz)
  obtain ⟨low,lowPos,_,_,bounds⟩ := chart_stress_bounds (g:=g) basis₀ tensor (chart i) body compact into
  let top : ℝ := max 1 (1/low)
  let V := U ∩ point ⁻¹' Metric.ball (point y) t
  refine ⟨Metric.closedBall 0 top,isCompact_closedBall _ _,V,hp.isOpen_inter_preimage opened Metric.isOpen_ball,
    ⟨hy,Metric.mem_ball_self pos⟩,inter_subset_left,?_⟩
  intro z hz v unit
  have old : e.symm (point z)∈body := ⟨point z,Metric.ball_subset_closedBall hz.2,rfl⟩
  have incident := sub (Metric.ball_subset_closedBall hz.2)
  have hx := into old
  have energy := nominalChartEnergy_original basis₀ (chart i) tensor g (e.symm (point z)) hx v
  have back : ref (e.symm (point z))=point z := by rw [inv,ref.right_inv (target ▸ incident)]
  rw [show (extChartAt IM (chart i)) (e.symm (point z))=point z from back] at energy
  have b := (bounds _ old v).1
  rw [←energy,unit] at b
  change _root_.Dist.dist v 0≤top
  rw [dist_zero_right]
  by_cases small : ‖v‖≤1
  · exact small.trans (le_max_left _ _)
  · have sq : ‖v‖≤‖v‖^2 := by
      rw [sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge small) (norm_nonneg v)
    have mul : ‖v‖*low≤1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left sq lowPos.le).trans b
    exact ((le_div_iff₀ lowPos).2 mul).trans (le_max_right _ _)

/-- At a material point a finite collection of the original signed cells
covers every true unit stress above nearby chart-core points. The open
set belongs to this reached state and the derivative is the full row jet. -/
theorem finite_normal_mean_kernel_cells_all
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y) (sg : ℝ) (sign : sg=1 ∨ sg= -1) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧
      nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    ∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val (size v)) ∧
      ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆N.domain ∧
        ∀ z∈O,∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  classical
  intro ref S
  obtain ⟨K,compactK,V,openV,inV,Vsub,cap⟩ :=
    local_chart_unit_bound (g:=g) (atlas:=atlas) (tensor:=tensor) basis₀ chart charts i N.domain N.openDomain point hpoint hdom y hy
  let energy (u : Model×Fibre) := nominalChartEnergy basis₀ (chart i) tensor g (point u.1,u.2)
  let data (u : Model×Fibre) := (N.row u.1 u.2,energy u)
  let domain := N.domain ×ˢ (univ : Set Fibre)
  have opened : IsOpen domain := N.openDomain.prod isOpen_univ
  have pointCont : ContinuousOn (fun u : Model×Fibre => (point u.1,u.2)) domain :=
    (hpoint.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
  have energyCont : ContinuousOn energy domain :=
    (nominalChartEnergy_continuousOn basis₀ (chart i) tensor g).comp pointCont
      (fun _ h => ⟨hdom h.1,mem_univ _⟩)
  have rowCont : ContinuousOn (fun u : Model×Fibre => N.row u.1 u.2) domain :=
    (N.rowSmooth.continuousOn.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd
  have dataCont : ContinuousOn data domain := rowCont.prodMk energyCont
  let discard := domain ∩ data ⁻¹' ({((0:ObsOut),(1:ℝ))}ᶜ)
  have openD : IsOpen discard := dataCont.isOpen_inter_preimage opened isClosed_singleton.isOpen_compl
  have one (v : S) : ∃ d>0,ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields)
      (spray:=spray) (g:=g) tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val d := by
    have unit : stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v.val)
        ((originalChartTensorEquiv tensor hx).symm v.val)=1 := by
      have val := v.property.2
      rw [atPoint,nominalChartEnergy_original basis₀ (chart i) tensor g x hx] at val
      exact val
    obtain ⟨old,_,_,_,both⟩ := hits v.val v.property.1 unit
    obtain ⟨R,inR,margin,«near»,_⟩ := both sg sign
    let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
    obtain ⟨T,hT,z,l,source,cell,stress,pol,pos,scale,fee,openCell,smooth,d,hd,dom,works⟩ :=
      normal_mean_room_open_box (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray)
        (g:=g) tensor basis₀ metric coords chart i (law i) (support i) r sg R N y hy
        (fun _=>w) continuousAt_const v.val «near»
    exact ⟨d,hd,w,R,inR,margin,T,hT,z,l,source,cell,stress,pol,pos,scale,fee,openCell,smooth,hd,dom,works⟩
  choose size pos cells using one
  let box (j : S) := Metric.ball y (size j) ×ˢ Metric.ball j.val (size j)
  have cover (v : Fibre) (_ : v∈K) : (y,v)∈discard ∨ ∃ j,(y,v)∈box j := by
    by_cases good : v∈S
    · exact Or.inr ⟨⟨v,good⟩,Metric.mem_ball_self (pos _),Metric.mem_ball_self (pos _)⟩
    · apply Or.inl
      refine ⟨⟨hy,mem_univ _⟩,?_⟩
      intro eq
      have eq₁ : data (y,v)=((0:ObsOut),(1:ℝ)) := eq
      exact good ⟨congrArg Prod.fst eq₁,congrArg Prod.snd eq₁⟩
  obtain ⟨I,O,openO,yO,covered⟩ := finite_cells_on_compact_fiber y K compactK discard openD box
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) cover
  refine ⟨I,size,fun v _ => cells v,O∩V,openO.inter openV,⟨yO,inV⟩,inter_subset_right.trans Vsub,?_⟩
  intro z hz v null unit
  have vK : v∈K := cap z hz.2 v unit
  have value : data (z,v)=((0:ObsOut),(1:ℝ)) := Prod.ext null unit
  exact covered z hz.1 v vK (fun outside => outside.2 value)

/-- At a material point a finite collection of the original signed cells
covers every true unit stress above nearby chart-core points. The open
set belongs to this reached state and the derivative is the full row jet. -/
theorem finite_normal_mean_kernel_cells
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y) (sg : ℝ) (sign : sg=1 ∨ sg= -1) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧
      nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    ∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r sg N y v.val (size v)) ∧
      ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆N.domain ∧
        ∀ z∈O,ref.symm (point z)∈originalCutoffBody atlas chart i → ∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  obtain ⟨I,size,cells,O,oO,atO,sub,all⟩ := finite_normal_mean_kernel_cells_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits sg sign
  exact ⟨I,size,cells,O,oO,atO,sub,fun z hz _ => all z hz⟩

theorem price_normal_field_on_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Model→W) (y : Model) (radius : ℝ) {O : Set Model} (openO : IsOpen O)
    (inside : Metric.closedBall y radius⊆O) (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    ∃ C≥0,∀ z∈Metric.closedBall y radius,∀ k≤m,‖iteratedFDeriv ℝ k f z‖≤C := by
  obtain ⟨C,hC,ok⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => Metric.closedBall y radius)
    (fun _ => isCompact_closedBall _ _) (fun _ => f)
    (fun _ z hz => hf.contDiffAt (openO.mem_nhds (inside hz))) 0 m
  exact ⟨C,hC,fun z hz k hk => by simpa only [Nat.add_zero] using ok () k hk z hz⟩

theorem priced_normal_chart_on_closed_ball {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (d : ℝ)
    (inside : Metric.closedBall y d⊆N.domain) (m : ℕ) :
    ∃ C≥0,∀ z∈Metric.closedBall y d,∀ k≤m,
      ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
      ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C := by
  obtain ⟨a,ha,A⟩ := price_normal_field_on_ball N.frame y d N.openDomain inside N.frameSmooth m
  obtain ⟨b,hb,B⟩ := price_normal_field_on_ball N.row y d N.openDomain inside N.rowSmooth m
  obtain ⟨c,hc,C⟩ := price_normal_field_on_ball N.forcing y d N.openDomain inside N.forcingSmooth m
  obtain ⟨d,hd,«D»⟩ := price_normal_field_on_ball N.position y d N.openDomain inside N.smooth_position m
  refine ⟨max (max a b) (max c d),ha.trans ((le_max_left a b).trans (le_max_left _ _)),?_⟩
  intro z hz k hk
  exact ⟨(A z hz k hk).trans ((le_max_left a b).trans (le_max_left _ _)),
    (B z hz k hk).trans ((le_max_right a b).trans (le_max_left _ _)),
    (C z hz k hk).trans ((le_max_left c d).trans (le_max_right _ _)),
    («D» z hz k hk).trans ((le_max_right c d).trans (le_max_right _ _))⟩

/-- Both signed finite menus and the jet prices of the reached chart on a
single closed material ball, inside the original forcing germ. The norm
prices are chosen after the chart, for an arbitrary subsequent order. -/
theorem finite_signed_normal_mean_prices_all
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y)
    (demand : Model→StrongDual ℝ Fibre) (forcing : N.forcing=ᶠ[𝓝 y] demand) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  classical
  intro ref S polarity
  have both (b : Bool) : polarity b=1 ∨ polarity b= -1 := by cases b <;> simp [polarity]
  have one (b : Bool) := finite_normal_mean_kernel_cells_all (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors)
    (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits
    (polarity b) (both b)
  choose indices size cells O opened atO inDomain covers using one
  have localEq : {z : Model | N.forcing z=demand z}∈𝓝 y := forcing
  have area := ((opened true).mem_nhds (atO true)).inter (((opened false).mem_nhds (atO false)).inter localEq)
  obtain ⟨ε,he,within⟩ := Metric.mem_nhds_iff.mp area
  let d := ε/2
  have hd : 0<d := half_pos he
  have fit := (Metric.closedBall_subset_ball (half_lt_self he)).trans within
  have domain : Metric.closedBall y d⊆N.domain := fun _ hz => inDomain true (fit hz).1
  refine ⟨d,hd,domain,(fun z hz => (fit hz).2.2),?_,?_⟩
  · exact priced_normal_chart_on_closed_ball N y d domain
  · intro b
    refine ⟨indices b,size b,cells b,?_⟩
    intro z hz
    have zO : z∈O b := by
      cases b with
      | false => exact (fit hz).2.1
      | true => exact (fit hz).1
    exact covers b z zO

/-- Both signed finite menus and the jet prices of the reached chart on a
single closed material ball, inside the original forcing germ. The norm
prices are chosen after the chart, for an arbitrary subsequent order. -/
theorem finite_signed_normal_mean_prices
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (point : Model→Model) (hpoint : ContinuousOn point N.domain)
    (hdom : MapsTo point N.domain (extChartAt IM (chart i)).target)
    (atPoint : point y=(extChartAt IM (chart i)) x)
    (hits : meanRooms basis₀ metric coords chart law support r i x hx N y)
    (demand : Model→StrongDual ℝ Fibre) (forcing : N.forcing=ᶠ[𝓝 y] demand) :
    let ref := extChartAt IM (chart i)
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    ∃ d>0,let ball := Metric.closedBall y d
      ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
      (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
          ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
          ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
      ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
        ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
          tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
        ∀ z∈ball,ref.symm (point z)∈originalCutoffBody atlas chart i → ∀ v∈(N.row z).ker,
          nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j) := by
  obtain ⟨d,hd,domain,force,prices,menus⟩ := finite_signed_normal_mean_prices_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart charts law support r i x hx N y hy point hpoint hdom atPoint hits demand forcing
  refine ⟨d,hd,domain,force,prices,?_⟩
  intro b
  obtain ⟨J,size,cells,covers⟩ := menus b
  exact ⟨J,size,cells,fun z hz _ => covers z hz⟩

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

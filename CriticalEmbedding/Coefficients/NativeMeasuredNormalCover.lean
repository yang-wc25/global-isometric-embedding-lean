import CriticalEmbedding.Coefficients.NativeMeasuredNormalBoxes

/-! Modular slice `NativeMeasuredNormalCover` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

private theorem window_point_preimage_ball_isOpen {n d N : ℕ} {Reg Lab Donor Copy : Type*}
    (w : Window Reg Lab Donor Copy n d N) (c : CriticalEmbedding.E n) (r : ℝ) :
    IsOpen (w.point ⁻¹' Metric.ball c r) := by
  have hcont : Continuous (fun y : CriticalEmbedding.E n => w.center + (w.scale : ℝ) • y) :=
    continuous_const.add (continuous_id.const_smul (w.scale : ℝ))
  exact Metric.isOpen_ball.preimage hcont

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


/-- The realized closed ball, full spatial jet bounds, and finite signed cell
menus of a given normal chart. -/
def NormalMeanLocalPayment
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) : Prop :=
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
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- The realized closed ball, full spatial jet bounds, and finite signed cell
menus of a given normal chart. -/
def FullNormalMeanLocalPayment
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) : Prop :=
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
          ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- Restrict the full paid neighborhood to points of the original cutoff body. -/
theorem FullNormalMeanLocalPayment.on_cutoff
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y point demand) :
    NormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y point demand := by
  obtain ⟨d,hd,domain,same,prices,both⟩ := paid
  refine ⟨d,hd,domain,same,prices,?_⟩
  intro b
  obtain ⟨I,size,cells,covers⟩ := both b
  exact ⟨I,size,cells,fun z hz _ => covers z hz⟩

include hh in
/-- The reached transfer state provides one normal chart, genuine forcing germ
and paid finite menus for both signs on a closed material neighborhood.
The material coordinate and the full measured jet are those of the same slot. -/
theorem reached_finite_normal_mean_prices_all_affine (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i w
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) N) ∧
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨inside,pullEq⟩ := reached_preferred_material_coordinate (atlas:=atlas)
    chart preferred centers terminalWidth small i x hx y atPoint
  obtain ⟨N,affine,atN,sub,stress,met,row,jet,force,hits⟩ := reached_signed_normal_mean_rooms_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) basis₀ metric positive coords chart law support r a centers
    start small stage state L α₀ low smoothFout analytic x hx y inside epi nodes
  let coord (z₀ : Model) := centers i+(terminalWidth:ℝ) • z₀
  have changes : (atlas.chart i : M→Model)=extChartAt IM (chart i) := by
    funext p
    exact congrArg (fun t : PartialEquiv M Model => t p) (preferred i)
  have maps : MapsTo coord N.domain (extChartAt IM (chart i)).target := by
    intro z₀ hz
    have ht := sub hz
    change centers i+(terminalWidth:ℝ) • z₀∈(atlas.chart i).target at ht
    simpa only [←preferred i] using ht
  refine ⟨N,affine,pullEq,atN,stress,met,row,jet,force,hits,?_⟩
  exact finite_signed_normal_mean_prices_all (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors)
    (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    tensor basis₀ metric coords chart preferred law support r i x hx N y atN coord
    ((continuous_const : Continuous fun _ : Model => centers i).add (continuous_id.const_smul (terminalWidth : ℝ))).continuousOn maps
    (atPoint.trans (congrFun changes x)) hits forcing force

include hh in
/-- The measured outer map, signed Haar rooms and normal row budget share a positive
closed observation buffer at the selected physical point. The forcing agrees throughout
each smaller closed ball and the native source is observed only inside its paid room. -/
theorem reached_priced_normal_mean_buffer (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (order : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 order
    let P := max L 1
    ∃ Cproj>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ),
      ContMDiff IM 𝓘(ℝ,Target) ∞ Fout →
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state →
      m₁+1≤(blocks.block (stage+1)).grade →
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
    let w₀ := funded i (centers i) start
    let V := w₀.point ⁻¹' roomBase a
    let w := workingShapeWindow w₀ V V
    let frame := actualFrame a i w
    let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
    let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let actual := fun z => (moved z).comp ((terminalHeldStrength frame w.C) z)
    OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y:Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x → atlas.chart i x∈roomBase a →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∀ tol:ℝ,let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) ((originalModel₀ terminalWidth i a (centers i)) y,fast)<tol →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z => centers i+(terminalWidth:ℝ) • z) forcing ∧
        ∃ gap>0,gap≤1 ∧ gap≤β ∧ ∀ v:{t:ℝ // 0<t},(v:ℝ)≤gap →
          let S := Metric.closedBall y (v:ℝ)
          S⊆V∩e.target ∧ S⊆N.domain ∧ EqOn N.forcing forcing S ∧
          ∀ K:ℝ,FullMetricRowJetPrice metric order K (field y) →
          let R := ∑ k:Fin qFrame,‖materialRowInsertion tensor k‖*
            (2^m₁*(((qFrame:ℝ)*2)*Cproj)*(|αt⁻¹| * P))
          WeightedJetBound order v S N.row ((1+((order:ℝ)+1)*((tol+‖fast‖+R)*K))*R) := by
  intro m₁ P
  obtain ⟨Cproj,pos,price⟩ := reached_affine_normal_row_price (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (tensor:=tensor)
    order L α₀ hα
  refine ⟨Cproj,pos,?_⟩
  intro a centers start small stage state low smoothFout analytic grade
    i native e β σ Fn Din pair Fbar field forcing w₀ V w frame f₀ f₁ moved actual
    columns x hx y coord inner epi nodes tol fast «near»
  obtain ⟨N,affine,pullEq,atN,stress,met,row,jet,force,roomsAt,payment⟩ :=
    reached_finite_normal_mean_prices_all_affine (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (tensor:=tensor)
      basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
      smoothFout analytic x hx y coord epi nodes
  have yV : y∈V := by
    change centers i+(terminalWidth:ℝ) • y∈roomBase a
    rw [coord]
    exact inner
  have opV : IsOpen V := window_point_preimage_ball_isOpen w₀ _ _
  have ye := (reached_preferred_material_coordinate (atlas:=atlas) chart preferred centers
    terminalWidth small i x hx y coord).1
  let O := (V∩e.target)∩(N.domain∩{z | N.forcing z=forcing z})
  have openAt : O∈𝓝 y := inter_mem
    (inter_mem (opV.mem_nhds yV) (e.open_target.mem_nhds ye)) (inter_mem (N.openDomain.mem_nhds atN) force)
  obtain ⟨δ₁,hδ₁,buffer⟩ := Metric.mem_nhds_iff.mp openAt
  have βpos : 0<β := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  let gap := min (δ₁/2) (min 1 β)
  have toOne : gap≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have toWidth : gap≤β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨N,affine,pullEq,atN,stress,met,row,jet,roomsAt,payment,gap,
    lt_min (half_pos hδ₁) (lt_min zero_lt_one βpos),toOne,toWidth,?_⟩
  intro v hv S
  have covered : S⊆O := (Metric.closedBall_subset_ball
    ((hv.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))).trans buffer
  refine ⟨fun _ hz=>(covered hz).1,fun _ hz=>(covered hz).2.1,fun _ hz=>(covered hz).2.2,?_⟩
  intro K early R
  exact price a centers start small stage state low analytic grade columns v (hv.trans toOne)
    (hv.trans toWidth) S y (Metric.mem_closedBall_self v.property.le) (fun _ hz=>(covered hz).1)
    Subset.rfl N affine row jet metric K early basis₀ chart tol «near»

include hh in
theorem reached_finite_normal_mean_prices_all (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨N,_,rest⟩ := reached_finite_normal_mean_prices_all_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y atPoint epi nodes
  exact ⟨N,rest⟩

include hh in
/-- The reached transfer state provides one normal chart, genuine forcing germ
and paid finite menus for both signs on a closed material neighborhood.
The material coordinate and the full measured jet are those of the same slot. -/
theorem reached_finite_normal_mean_prices (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    ∀ x : M,∀ hx : x∈(extChartAt IM (chart i)).source,∀ y : Model,
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x →
      Surjective (field y) →
      trueNodes basis₀ metric coords chart law support r i x hx (field y) (fderiv ℝ field y) →
      ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
        e.symm y=x ∧ y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
        N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧ N.forcing=ᶠ[𝓝 y] forcing ∧
        meanRooms basis₀ metric coords chart law support r i x hx N y ∧
        NormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
          tensor basis₀ metric coords chart law support r i N y (fun z₀ => centers i+(terminalWidth:ℝ) • z₀) forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing x hx y atPoint epi nodes
  obtain ⟨N,pullEq,atN,stress,met,row,jet,force,hits,paid⟩ := reached_finite_normal_mean_prices_all
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (doors:=doors) (blocks:=blocks) (tensor:=tensor)
    basis₀ metric positive coords chart preferred law support r a centers start small stage state L α₀ low
    smoothFout analytic x hx y atPoint epi nodes
  exact ⟨N,pullEq,atN,stress,met,row,jet,force,hits,
    FullNormalMeanLocalPayment.on_cutoff (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r i N y _ forcing paid⟩

/-- The single-radius form retains the elected cell menus when a finite material cover is chosen. -/
def FullNormalMeanPaymentAt
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (i : «ι») {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ) (y : Model) (point : Model→Model)
    (demand : Model→StrongDual ℝ Fibre) (d : ℝ) : Prop :=
    let S := {v : Fibre | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) tensor g (point y,v)=1}
    let polarity := fun b : Bool => if b then (1:ℝ) else -1
    let ball := Metric.closedBall y d
    ball⊆N.domain ∧ EqOn N.forcing demand ball ∧
    (∀ m : ℕ,∃ C≥0,∀ z∈ball,∀ k≤m,
        ‖iteratedFDeriv ℝ k N.frame z‖≤C ∧ ‖iteratedFDeriv ℝ k N.row z‖≤C ∧
        ‖iteratedFDeriv ℝ k N.forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k N.position z‖≤C) ∧
    ∀ b : Bool,∃ indices : Finset S,∃ size : S→ℝ,(∀ v∈indices,
      ActualNormalBox (names:=names) (atlas:=atlas) (fields:=fields) (spray:=spray) (g:=g)
        tensor basis₀ metric coords chart i (law i) (support i) r (polarity b) N y v.val (size v)) ∧
      ∀ z∈ball,∀ v∈(N.row z).ker,
        nominalChartEnergy basis₀ (chart i) tensor g (point z,v)=1 →
        ∃ j∈indices,z∈Metric.ball y (size j) ∧ v∈Metric.ball j.val (size j)

/-- For one reached global position and one transfer state, take a finite
cover of the physical manifold by the measured normal charts. Each inner
ball retains a compact collar in its original full paid ball. Spatial
prices are uniform across this finite family at every subsequent order. -/
theorem finite_reached_normal_mean_cover
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (centers : «ι»→Model) (terminal : FiniteInstallationFamily.Scale) (small : (terminal:ℝ)≤1)
    (F : M→Target) (σ : ℝ) (slot : M→«ι») (z₀ : M→Model)
    (N : ∀ x : M,NormalMeanChart Fibre qFrame F ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) σ)
    (demand : «ι»→Model→StrongDual ℝ Fibre)
    (material : ∀ x,((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)).symm (z₀ x)=x)
    (inside : ∀ x,z₀ x∈(N x).domain)
    (paid : ∀ x,FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r (slot x) (N x) (z₀ x)
      (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x))) :
    let e := fun x => (TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x∈I,gap≤width x/2 ∧ FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
        (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
        (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x)) (width x)) ∧
      (∀ p : M,∃ x∈I,p∈nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)) ∧
      (∀ x∈I,let core := (e x).symm '' Metric.closedBall (z₀ x) (width x/2)
        IsCompact core ∧ nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)⊆core ∧
        core⊆nativeNormalMaterialPatch (e x) (z₀ x) (width x)) ∧
      ∀ m : ℕ,∃ C≥0,∀ x∈I,∀ z∈Metric.closedBall (z₀ x) (width x),∀ k≤m,
        ‖iteratedFDeriv ℝ k (N x).frame z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).row z‖≤C ∧
        ‖iteratedFDeriv ℝ k (N x).forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).position z‖≤C := by
  classical
  intro e
  have each (x : M) : ∃ d>0,FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
      (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z) (demand (slot x)) d := paid x
  choose width positive ok using each
  let U (x : M) := nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)
  have target (x : M) : z₀ x∈(e x).target := (N x).inside (inside x)
  have covers : (univ : Set M)⊆⋃ x,U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x,?_⟩
    have hx : x∈(e x).source := by
      exact Eq.mp (congrArg (fun p : M => p ∈ (e x).source) (material x)) ((e x).map_target (target x))
    have here : (e x) x=z₀ x := by
      calc
        (e x) x=(e x) ((e x).symm (z₀ x)) := congrArg (fun m => (e x) m) (material x).symm
        _=z₀ x := (e x).right_inv (target x)
    refine ⟨hx,?_⟩
    change (e x) x∈Metric.ball (z₀ x) (width x/2)
    rw [here]
    exact Metric.mem_ball_self (half_pos (positive x))
  obtain ⟨I,sub⟩ := isCompact_univ.elim_finite_subcover U (fun x => native_normal_patch_open _ _ _) covers
  obtain ⟨gap,hgap,le⟩ := positive_floor_on_finset (fun x => width x/2) (fun x => half_pos (positive x)) I
  refine ⟨I,width,gap,hgap,fun x hx => ⟨le x hx,ok x⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    exact ⟨i,hi,hxi⟩
  · intro x _
    have inBall : Metric.closedBall (z₀ x) (width x/2)⊆Metric.ball (z₀ x) (width x) :=
      Metric.closedBall_subset_ball (half_lt_self (positive x))
    have inChart : Metric.closedBall (z₀ x) (width x/2)⊆(e x).target :=
      inBall.trans (Metric.ball_subset_closedBall.trans ((ok x).1.trans (N x).inside))
    refine ⟨(isCompact_closedBall _ _).image_of_continuousOn ((e x).continuousOn_symm.mono inChart),?_,?_⟩
    · intro p hp
      exact ⟨(e x) p,Metric.ball_subset_closedBall hp.2,(e x).left_inv hp.1⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨(e x).map_target (inChart hz),?_⟩
      change (e x) ((e x).symm z)∈Metric.ball (z₀ x) (width x)
      rw [(e x).right_inv (inChart hz)]
      exact inBall hz
  · intro m
    have bounds (x : M) := (ok x).2.2.1 m
    choose C nonneg bound using bounds
    let total := ∑ x∈I,C x
    have nn : 0≤total := Finset.sum_nonneg (fun x _ => nonneg x)
    refine ⟨total,nn,?_⟩
    intro x hx z hz k hk
    have leC : C x≤total := Finset.single_le_sum (fun w (_ : w∈I) => nonneg w) hx
    obtain ⟨a,b,c,d⟩ := bound x z hz k hk
    exact ⟨a.trans leC,b.trans leC,c.trans leC,d.trans leC⟩

/-- Simultaneously select the finite physical rooms, their full signed
payments, and the normal mean partition for the smoothed state's actual
forcing. All spatial derivative identities use the same finite fields. -/
theorem finite_reached_mean_residual
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r : ℝ) (centers : «ι»→Model) (terminal : FiniteInstallationFamily.Scale) (small : (terminal:ℝ)≤1)
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (T : TensorSection (I:=IM) (M:=M))
    (slot : M→«ι») (z₀ : M→Model)
    (N : ∀ x : M,NormalMeanChart Fibre qFrame F
        ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) σ)
    (stress : ∀ x,(N x).stress=tensor)
    (material : ∀ x,((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)).symm (z₀ x)=x)
    (inside : ∀ x,z₀ x∈(N x).domain)
    (paid : ∀ x,FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      tensor basis₀ metric coords chart law support r (slot x) (N x) (z₀ x)
      (fun z => centers (slot x)+(terminal:ℝ) • z)
      (integerFeedbackStressRead tensor ∘ chartTensorField
        ((TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)) T)) :
    let e := fun x => (TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small).chart (slot x)
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x∈I,gap≤width x/2 ∧ FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
        (fields:=fields) (spray:=spray) tensor basis₀ metric coords chart law support r (slot x)
        (N x) (z₀ x) (fun z => centers (slot x)+(terminal:ℝ) • z)
        (integerFeedbackStressRead tensor ∘ chartTensorField (e x) T) (width x)) ∧
      (∀ p:M,∃ x∈I,p∈nativeNormalMaterialPatch (e x) (z₀ x) (width x/2)) ∧
      (∀ m : ℕ,∃ C≥0,∀ x∈I,∀ z∈Metric.closedBall (z₀ x) (width x),∀ k≤m,
        ‖iteratedFDeriv ℝ k (N x).frame z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).row z‖≤C ∧
        ‖iteratedFDeriv ℝ k (N x).forcing z‖≤C ∧ ‖iteratedFDeriv ℝ k (N x).position z‖≤C) ∧
      PlacedNormalRemainder F σ (fun x:I => e x.val) (fun x:I => N x.val) T
        (fun x:I => z₀ x.val) (fun x:I => width x.val) := by
  classical
  intro e
  let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminal small
  let demand := fun i => integerFeedbackStressRead tensor ∘ chartTensorField (native.chart i) T
  obtain ⟨I,width,gap,pos,receipts,covers,_,prices⟩ :=
    finite_reached_normal_mean_cover (atlas:=atlas) (names:=names) (fields:=fields) (spray:=spray)
      (g:=g) tensor basis₀ metric coords chart law support r centers terminal small F σ slot z₀ N
      demand material inside paid
  refine ⟨I,width,gap,pos,receipts,covers,prices,?_⟩
  have shrink (x:I) : Metric.ball (z₀ x.val) (width x.val/2) ⊆
      Metric.closedBall (z₀ x.val) (width x.val) := by
    have h := (receipts x.val x.property).1
    exact (Metric.ball_subset_ball (show width x.val/2≤width x.val by linarith)).trans
      Metric.ball_subset_closedBall
  apply finite_placed_mean_residual F σ smoothF scale (fun x:I => e x.val)
    (fun x => native.maximal (slot x.val)) (fun x:I => N x.val) T (fun x:I => z₀ x.val)
    (fun x:I => width x.val)
  · intro p
    obtain ⟨x,hx,atx⟩ := covers p
    exact ⟨⟨x,hx⟩,atx⟩
  · exact fun x => (shrink x).trans (receipts x.val x.property).2.1
  · intro x
    rw [stress x.val]
    exact (receipts x.val x.property).2.2.1.mono (shrink x)

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

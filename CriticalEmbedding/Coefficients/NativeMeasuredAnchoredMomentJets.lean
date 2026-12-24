import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredReadings
import CriticalEmbedding.Coefficients.NativeMeasuredHaarRatio
import CriticalEmbedding.Coefficients.NativeMeasuredHaarTests
import CriticalEmbedding.Coefficients.NativeMeasuredHaarSpatialPrices

/-! Gaussian jets and fixed-moment responses before choosing a template window. -/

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

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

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
variable {names}
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable (blocks : PhysicalTransferBlocks atlas)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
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



section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsOut" => CriticalEmbedding.E qFrame

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(Recipe.pulsePhase innerData) x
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




section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint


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

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))




section FirstAnchoredMenu

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)
  (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "unitOn" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1
local notation "validLabel" l₁:arg v₁:arg => anchors.Hit l₁ N y x hx stamp kernel frames v₁
local notation "earlyLabel" => anchors.Label i true
local notation "fixedMark" l₁:arg => (anchors.frozen l₁).haarMark (registry:=book) (N:=N)
local notation "fixedSheet" l₁:arg => (anchors.frozen l₁).haarSheet (registry:=book)
local notation "fixedArity" l₁:arg => (anchors.frozen l₁).haarArity (registry:=book)


-- The coordinate transform is the private estimate in NativeAngularMomentLayouts.
-- Keep both coordinate directions bounded by the same price in this module.
private theorem anchored_moment_transform_bound {k:ℕ} {arity:Fin k→ℕ} (Host:Type*)
    [NormedAddCommGroup Host] [NormedSpace ℝ Host]
    {Angle:Type*} [NormedAddCommGroup Angle] [NormedSpace ℝ Angle]
    (read:NativeMomentSpace arity→L[ℝ]Angle) (contract:‖read‖≤1) {B:ℝ}
    (one:1≤B) (coordinate:‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤B) :
    let e:=nativeMomentEuclidean arity
    let op:=((read.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ Host _)).prod
      (ContinuousLinearMap.fst ℝ Host _)
    max 1 ‖op‖≤B := by
  intro e op
  apply max_le one
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans one)
  intro u
  change max ‖read (e.symm u.2)‖ ‖u.1‖≤B*‖u‖
  apply max_le
  · calc
      _≤‖read‖*‖e.symm u.2‖:=read.le_opNorm _
      _≤‖e.symm u.2‖:=by simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg _)
      _≤‖e.symm.toContinuousLinearMap‖*‖u.2‖:=e.symm.toContinuousLinearMap.le_opNorm _
      _≤B*‖u‖:=mul_le_mul coordinate (le_max_right _ _) (norm_nonneg _) (zero_le_one.trans one)
  · change ‖u.1‖ ≤ B * ‖u‖
    exact (le_max_left ‖u.1‖ ‖u.2‖).trans (by
      change ‖u‖ ≤ B * ‖u‖
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one (norm_nonneg u))

private abbrev momentDerivativeNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (fn : X → Y) (x : X) : ℝ := ‖iteratedFDeriv ℝ k fn x‖

/-- The live stress and its output action select the guard. The source
and the angular coordinate are those of the matching fixed label. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_jet_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper:ℝ) (J:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper J price)
    (z:Model) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁)
    (frame:‖N.frame z‖≤upper) (j:Fin P.count) (scale:ℝ) (hs:scale∈Icc 0 r)
    (θ:NativeMarkSource 96 (P.arity j)) (member:θ∈bodies i (P.sheet j) (P.arity j)) :
    let a:=anchors.frozen (menu.index j).val
    ∀ k≤J,momentDerivativeNorm k (a.gaussianRaw book)
      (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z)≤price := by
  intro a k hk
  let l:anchors.Label i true:=(menu.index j).val
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let stem:=(a.mark,a.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).le.trans (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  exact paid i true live stem move (N.row z) (fderiv ℝ N.row z) fits (N.frame z) frame scale hs
    (menu.sourceAngle anchors hx stamp kernel frames j θ)
    (menu.sourceAngle_maps anchors hx stamp kernel frames j member) k hk

/-- The complete addressed raw map is smooth at the actual translated
angle, using the open guard of the original cell and the norm tube of
the original live stress. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_smooth_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (z:Model) (hz:z∈N.domain)
    (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) :
    let a:=anchors.frozen (menu.index j).val
    ∃ U,IsOpen U ∧ ContDiffOn ℝ ∞ (a.gaussianRaw book) U ∧
      ∀ scale∈Icc (0:ℝ) r,∀ θ:NativeMarkSource 96 (P.arity j),θ∈bodies i (P.sheet j) (P.arity j) →
        (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z)∈U := by
  intro a
  let l:anchors.Label i true:=(menu.index j).val
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let T:=book.template i true live.room
  let cell:=T.cell live.center
  let src:=T.source live.center.val
  let stem:=(a.mark,a.action)
  let sig:=live.haarSheet (registry:=book)
  let L:=bodies i sig cell.d
  let μ:=laws i sig cell.d
  let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((live.mark,live.action),live.nominalJetPair book) r
  obtain ⟨opened,og,rg,works,marked⟩:=live.gaussian_guard_domain book
  have move:_root_.Dist.dist stem (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).trans_le (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  have inO:frozen_mean_jet N stem z∈O:=
    ⟨N.onto z hz,(max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall⟩
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain j₀ met eb src cell
    positive L μ og rg O opened (fun w hw=>(works w hw).1) (fun w hw=>(works w hw).2)
  exact ⟨_,openU,smoothU,fun scale hs θ member=>
    ⟨inO,marked _ inO scale hs _ (menu.sourceAngle_maps anchors hx stamp kernel frames j member)⟩⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.gaussian_smooth_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (z:Model) (hz:z∈N.domain)
    (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) (scale:ℝ) (hs:scale∈Icc 0 r) (θ:NativeMarkSource 96 (P.arity j))
    (member:θ∈bodies i (P.sheet j) (P.arity j)) :
    let a:=anchors.frozen (menu.index j).val
    ContDiffAt ℝ ∞ (a.gaussianRaw book)
      (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z) := by
  intro a
  obtain ⟨U,openU,regular,admitted⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive z hz close j
  exact regular.contDiffAt (openU.mem_nhds (admitted scale hs θ member))



open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- Fixed moments compare the actual coefficient germ and its original angular
integral. The material table is needed through order m; the additional
moment degree is paid entirely by the early Gaussian parameter table. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_coefficient_remainder
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (j:Fin P.count) (source:nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (z:Model) (hz:z∈N.domain) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (frame:‖N.frame z‖≤upper) (degree slots m:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (price:ℝ) (nonneg:0≤price) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord)
    (v:{c:ℝ // 0<c}) (R R₁ S:ℝ)
    (row:WeightedJetBound m v {z} N.row R) (drow:WeightedJetBound m v {z} (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound m v {z} N.frame S)
    (width:ℝ) {count:ℕ} (coefficient:NativeMomentSpace P.arity×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (germ:∀ θ:nativeMomentBody P.arity,coefficient=ᶠ[𝓝 (θ.val,(width,z))] fun p=>
      repeatGroundCoefficient count (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+
        P.samplingRadius • p.1 j) p.2.1)) (l:Fin count) :
    let a:=anchors.frozen (menu.index j).val
    let hostFee:=max 1 (max (max ‖(a.mark,a.action)‖ (max R R₁)) S)
    let jets:=fun θ:nativeMomentBody P.arity=>iteratedFDeriv ℝ m (fun u:Model=>
      let mark:=coefficient (θ.val,(width,u))
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) z
    (v:ℝ)^m*‖rule.atoms.read jets-∫ θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
      ((2*(m.factorial:ℝ)*(price*coord^(degree+1+m))*hostFee^m*coord^(degree+1)/(degree.factorial:ℝ))*
        P.samplingRadius^(degree+1)) := by
  intro a hostFee jets
  let stem:=(a.mark,a.action)
  let host:=frozen_mean_host N stem
  let project:NativeMomentSpace P.arity→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  let change:=(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap
  let read:=change.comp project
  have member (θ:nativeMomentBody P.arity):θ.val j∈bodies i (P.sheet j) (P.arity j):=
    source (θ.property j (mem_univ j))
  have contract:‖read‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
    exact norm_le_pi_norm θ j
  have radiusPay:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
  have scalePay {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) r:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,(mul_le_of_le_one_left P.radius_pos.le ht.2).trans radiusPay⟩
  obtain ⟨U,openU,smoothU,allowedAngle⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive z hz close j
  have path (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),host z)∈U:=by
    rw [smul_smul]
    exact allowedAngle _ (scalePay ht) _ (member θ)
  have all (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (b:ℕ) (hb:b≤m):
      momentDerivativeNorm (degree+1+b) (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),host z)≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper _ price paid
      z close.le frame j _ (scalePay ht) _ (member θ) _ (by omega)
  have inside:({z}:Set Model)⊆N.domain:=singleton_subset_iff.mpr hz
  have hf:=frozen_mean_host_weighted_of_jet N stem inside v m row drow framesPaid
  have hi (b:ℕ) (_:1≤b) (hb:b≤m):(v:ℝ)^b*momentDerivativeNorm b host z≤hostFee:=
    (hf.2 b hb z (mem_singleton _)).trans (le_max_right 1 _)
  have actual (θ:nativeMomentBody P.arity):iteratedFDeriv ℝ m
      (fun u=>a.gaussianRaw book (P.samplingRadius • read θ.val,host u)) z=jets θ:=by
    have point:=menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j
      project coefficient θ.val width z (germ θ) l
    have toPoint:Tendsto (fun u:Model=>(θ.val,(width,u))) (𝓝 z) (𝓝 (θ.val,(width,z))):=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact ((point.comp_tendsto toPoint).iteratedFDeriv (𝕜:=ℝ) m).self_of_nhds.symm
  have result:=rule.material_remainder (a.gaussianRaw book) read host z m (v:ℝ) P.samplingRadius price hostFee
    v.property P.radius_pos.le nonneg (le_max_left 1 _) openU smoothU path N.openDomain hz
    (frozen_mean_host_smooth N stem) all hi
  dsimp only at result
  have hJets : (fun θ : nativeMomentBody P.arity =>
      iteratedFDeriv ℝ m (fun u => a.gaussianRaw book (P.samplingRadius • read θ.val, host u)) z) =
      jets := funext actual
  rw [← hJets]
  apply result.trans
  let Host := (((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)))×(ObsOut→L[ℝ]Target)
  let T := ((read.comp (nativeMomentEuclidean P.arity).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.snd ℝ Host (EuclideanSpace ℝ (Fin (Module.finrank ℝ (NativeMomentSpace P.arity)))))).prod
    (ContinuousLinearMap.fst ℝ Host (EuclideanSpace ℝ (Fin (Module.finrank ℝ (NativeMomentSpace P.arity)))))
  have htrans : max 1 ‖T‖ ≤ coord := anchored_moment_transform_bound Host read contract one backward
  have hpow1 : (max 1 ‖T‖)^(degree+1+m) ≤ coord^(degree+1+m) :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left (1 : ℝ) ‖T‖)) htrans (degree+1+m)
  have hpow2 : ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖^(degree+1) ≤
      coord^(degree+1) :=
    pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) forward (degree+1)
  have h1 : price * (max 1 ‖T‖)^(degree+1+m) ≤ price * coord^(degree+1+m) :=
    mul_le_mul_of_nonneg_left hpow1 nonneg
  have hhost : 0 ≤ hostFee := zero_le_one.trans (le_max_left 1 _)
  have hcoord : 0 ≤ coord := zero_le_one.trans one
  have h2fac : (0 : ℝ) ≤ 2 * (m.factorial : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg m.factorial)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2fac) (pow_nonneg hhost m)
  have h3 := mul_le_mul h2 hpow2
    (pow_nonneg (ContinuousLinearMap.opNorm_nonneg _) (degree+1))
    (mul_nonneg (mul_nonneg h2fac (mul_nonneg nonneg (pow_nonneg hcoord (degree+1+m))))
      (pow_nonneg hhost m))
  have h4 := div_le_div_of_nonneg_right h3 (Nat.cast_nonneg degree.factorial)
  have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg P.radius_pos.le (degree+1))
  exact mul_le_mul_of_nonneg_left h5 MeasureTheory.measureReal_nonneg

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
/-- At a fixed grid center the width, density, tuple and angular nodes stay
fixed while the observation offset varies. The integrated field is the
response of the actual marked coefficient on each original Haar sheet. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_frozen_response
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (j:Fin P.count) (source:nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (c:Model) (hc:c∈N.domain) (close:_root_.Dist.dist (N.row c,fderiv ℝ N.row c) nominal<δ₁)
    (upper:ℝ) (frame:‖N.frame c‖≤upper) (degree slots m:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (price:ℝ) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord)
    (width:ℝ) {count:ℕ} (coefficient:NativeMomentSpace P.arity×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (germ:∀θ:nativeMomentBody P.arity,coefficient=ᶠ[𝓝 (θ.val,(width,c))] fun p=>
      repeatGroundCoefficient count (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+
        P.samplingRadius • p.1 j) p.2.1)) (l:Fin count)
    {Out:Type*} [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (response:((StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target))))×Model)→Out)
    (smoothResponse:ContDiff ℝ ∞ response) (Y:Model) (profileFee:ℝ) (posFee:0≤profileFee)
    (responsePrice:∀θ:nativeMomentBody P.arity,∀a∈Icc (0:ℝ) P.samplingRadius,∀b≤degree+1+m,
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+a • θ.val j) width
      momentDerivativeNorm b response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)≤profileFee) :
    let J:=degree+1+m
    let jets:=fun θ:nativeMomentBody P.arity=>
      let mark:=coefficient (θ.val,(width,c))
      iteratedFDeriv ℝ m (fun u:Model=>response ((mark.frequency,(mark.damping,
        (mark.chirp,(mark.realCoeff l,mark.imagCoeff l)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 price)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  intro J jets
  let a:=anchors.frozen (menu.index j).val
  let H:=frozen_mean_host N (a.mark,a.action) c
  let project:NativeMomentSpace P.arity→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  let change:=(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap
  let read:=change.comp project
  have member(θ:nativeMomentBody P.arity):θ.val j∈bodies i (P.sheet j) (P.arity j):=
    source (θ.property j (mem_univ j))
  have contract:‖read‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
    exact norm_le_pi_norm θ j
  have mulIn {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) P.samplingRadius:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,mul_le_of_le_one_left P.radius_pos.le ht.2⟩
  have small {t:ℝ} (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) r:=
    ⟨(mulIn ht).1,(mulIn ht).2.trans (menu.radius.le.trans menu.scale_le)⟩
  obtain ⟨U,op,sU,valid⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive c hc close j
  have path(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),H)∈U:=by
    rw [smul_smul]
    exact valid _ (small ht) _ (member θ)
  have paidRaw(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(b:ℕ)(hb:b≤J):
      momentDerivativeNorm b (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),H)≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      c close.le frame j _ (small ht) _ (member θ) b hb
  have paidProfile(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(b:ℕ)(hb:b≤J):
      momentDerivativeNorm b response (a.gaussianRaw book (t • (P.samplingRadius • read θ.val),H),Y)≤profileFee:=by
    have original:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j c (congrFun metric c)
      (t*P.samplingRadius) (θ.val j) width
    rw [smul_smul]
    change momentDerivativeNorm b response
      ((anchors.frozen (menu.index j).val).gaussianRaw book
        ((t * P.samplingRadius) • menu.sourceAngle anchors hx stamp kernel frames j (θ.val j),
          frozen_mean_host N ((anchors.frozen (menu.index j).val).mark,
            (anchors.frozen (menu.index j).val).action) c), Y) ≤ profileFee
    rw [← original]
    exact responsePrice θ _ (mulIn ht) b hb
  have same(θ:nativeMomentBody P.arity):iteratedFDeriv ℝ m
      (fun u:Model=>response (a.gaussianRaw book (P.samplingRadius • read θ.val,H),u)) Y=jets θ:=by
    have original:=(menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j project
      coefficient θ.val width c (germ θ) l).eq_of_nhds
    dsimp only [jets]
    rw [original]
  have result:=rule.frozen_response (a.gaussianRaw book) H read contract response smoothResponse
    Y m P.samplingRadius price profileFee coord P.radius_pos.le posFee one forward backward
    op sU path paidRaw paidProfile
  dsimp only at result
  have hJets : (fun θ : nativeMomentBody P.arity =>
      iteratedFDeriv ℝ m (fun u : Model =>
        response (a.gaussianRaw book (P.samplingRadius • read θ.val, H), u)) Y) = jets :=
    funext same
  rw [← hJets]
  exact result

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

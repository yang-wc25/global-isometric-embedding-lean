import CriticalEmbedding.Coefficients.NativeMeasuredHaarMenuData
import CriticalEmbedding.Coefficients.NativeMeasuredHaarCoordinates

/-! Finite layouts and uniform coordinate margins at the anchored labels. -/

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


theorem OriginalTerminalTemplates.Anchors.HaarMenu.count_uniform
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    P.count≤∑ j:«ι»,Fintype.card (anchors.Label j true) := by
  classical
  exact (menu.count_le anchors hx stamp kernel frames).trans
    (Finset.single_le_sum (fun j _=>Nat.zero_le (Fintype.card (anchors.Label j true))) (Finset.mem_univ i))


/-- All arities come from the same finite family of frozen labels before
its active subset is selected. -/
def OriginalTerminalTemplates.Anchors.momentArityBound : ℕ :=
  ∑ i:«ι»,∑ l:anchors.Label i true,(anchors.frozen l).haarArity (registry:=book)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.arity_le
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) (j:Fin P.count) :
    P.arity j≤anchors.momentArityBound := by
  classical
  let l := (menu.index j).val
  rw [menu.arity_eq j]
  exact (Finset.single_le_sum (fun k _=>Nat.zero_le ((anchors.frozen (i:=i) (side:=true) k).haarArity (registry:=book)))
    (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ k:anchors.Label u true,
      (anchors.frozen k).haarArity (registry:=book))) (Finset.mem_univ i))

/-- The common count and the restored square-root amplitude bound are
fixed by the same early labels. The actual layout can be read directly
in its own sheet order, without transporting its source measure. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_layouts (degree:ℕ) :
    ∃ slots>0,∃ amplitude>0,
      ∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrata arity degree slots ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude :=
  finite_native_moment_layouts _ _ degree

/-- The correction size, the allowable rejected Haar mass and the physical
square-root amplitude sum are fixed over the complete early set of layouts. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_packets (degree:ℕ) :
    ∃ slots>0,∃ amplitude>0,∃ rejection>0,
      ∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrataAt arity degree slots rejection ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude := by
  obtain ⟨slots,count,amplitude,positive,buy⟩:=anchors.initial_fixed_moment_layouts degree
  obtain ⟨rejection,hr,correct⟩:=finite_native_moment_rejection _ _ degree slots
    (fun k hk arity ha=>(buy k hk arity ha).1)
  exact ⟨slots,count,amplitude,positive,rejection,hr,fun k hk arity ha=>
    ⟨correct k hk arity ha,(buy k hk arity ha).2⟩⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.fixed_moment_strata
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (degree slots:ℕ) (amplitude:ℝ)
    (early:∀ k:ℕ,k≤∑ u:«ι»,Fintype.card (anchors.Label u true) →
      ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
        NativeMomentStrata arity degree slots ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude) :
    NativeMomentStrata P.arity degree slots ∧
      Real.sqrt ((nativeMomentHaar P.arity).real univ)*Real.sqrt slots≤amplitude :=
  early P.count (menu.count_uniform anchors hx stamp kernel frames) P.arity
    (menu.arity_le anchors hx stamp kernel frames)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.coordinate_bound
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (z:Model) (hz:z∈P.window) : ∀ u,‖(P.menu z hz).coordinates.symm u‖≤2*‖u‖ :=
  normalized_mean_graph_coordinate_bound N y P.graph P.coordinates menu.coordinates_norm (P.inGraph hz)
    (menu.inclusion_bound z hz)


/-- The possible active subsets and their finite enumerations are fixed
by the purchased anchors, including the empty subset. -/
abbrev OriginalTerminalTemplates.Anchors.Layout :=
  Σ i:«ι»,Finset (anchors.Label i true)


/-- For this finite layout the angular labels, the number of physical
columns in each menu, and the nominated slot are already specified. -/
abbrev OriginalTerminalTemplates.Anchors.TemplateLabels (t:anchors.Layout) :=
  Fin (Fintype.card t.2)

def OriginalTerminalTemplates.Anchors.templateCount (t:anchors.Layout) (_:anchors.TemplateLabels t) : ℕ :=
  Fintype.card t.2

def OriginalTerminalTemplates.Anchors.templateDim (t:anchors.Layout) (_:anchors.TemplateLabels t) : ℕ := n

def OriginalTerminalTemplates.Anchors.templateSlot (t:anchors.Layout) (a:anchors.TemplateLabels t) :
    Fin (anchors.templateCount t a) := a

def OriginalTerminalTemplates.Anchors.layoutLabel (t:anchors.Layout)
    (j:Fin (Fintype.card t.2)) : anchors.Label t.1 true :=
  ((Fintype.equivFin t.2).symm j).val

theorem OriginalTerminalTemplates.Anchors.HaarMenu.layout_readings
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    let t:anchors.Layout:=⟨i,menu.active⟩
    P.count=Fintype.card t.2 ∧
      ∃ slots:Fin P.count≃Fin (Fintype.card t.2),∀ j,
        anchors.layoutLabel t (slots j)=(menu.index j).val ∧
        P.sheet j=(anchors.frozen (anchors.layoutLabel t (slots j))).haarSheet (registry:=book) ∧
        P.arity j=(anchors.frozen (anchors.layoutLabel t (slots j))).haarArity (registry:=book) := by
  classical
  refine ⟨(Fintype.card_fin _).symm.trans (Fintype.card_congr menu.index),
    menu.index.trans (Fintype.equivFin menu.active),?_⟩
  intro j
  have same : anchors.layoutLabel ⟨i,menu.active⟩ ((Fintype.equivFin menu.active) (menu.index j))=
      (menu.index j).val := congrArg Subtype.val ((Fintype.equivFin menu.active).symm_apply_apply _)
  simpa only [Equiv.trans_apply,same] using
    (show (menu.index j).val=(menu.index j).val ∧
      P.sheet j=fixedSheet (menu.index j).val ∧ P.arity j=fixedArity (menu.index j).val from
      ⟨rfl,menu.sheet_eq j,menu.arity_eq j⟩)

/-- The norm of a frozen stem is bounded before the active subset of labels
is known. The empty family contributes zero to this sum. -/
def OriginalTerminalTemplates.Anchors.stemBudget : ℝ :=
  ∑ i:«ι»,∑ l:anchors.Label i true,‖((anchors.frozen l).mark,(anchors.frozen l).action)‖

theorem OriginalTerminalTemplates.Anchors.stem_le (l:anchors.Label i true) :
    ‖((anchors.frozen l).mark,(anchors.frozen l).action)‖≤anchors.stemBudget := by
  classical
  let stemSize (j : «ι») (k : anchors.Label j true) : ℝ :=
    ‖((anchors.frozen k).mark, (anchors.frozen k).action)‖
  have nonneg (j : «ι») (k : anchors.Label j true) : 0 ≤ stemSize j k := norm_nonneg _
  have inside : stemSize i l ≤ ∑ k : anchors.Label i true, stemSize i k :=
    Finset.single_le_sum (f := stemSize i) (fun k _ => nonneg i k) (Finset.mem_univ l)
  exact inside.trans (Finset.single_le_sum
    (f := fun j : «ι» => ∑ k : anchors.Label j true, stemSize j k)
    (fun j _ => Finset.sum_nonneg (fun k _ => nonneg j k)) (Finset.mem_univ i))


/-- A single bound on the angular coordinates of all fixed labels is
available before choosing the reached room or its active subset. -/
theorem OriginalTerminalTemplates.Anchors.angle_budget
    (compact:∀ i l k,IsCompact (bodies i l k)) :
    ∃ cap>0,∀ i,∀ l:anchors.Label i true,
      let a:=anchors.frozen l
      ∀ θ∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖θ‖≤cap := by
  classical
  let I:=Σ i:«ι»,anchors.Label i true
  have each (j:I):∃ fee>0,∀ θ∈bodies j.1 ((anchors.frozen j.2).haarSheet (registry:=book))
      ((anchors.frozen j.2).haarArity (registry:=book)),‖θ‖≤fee:=by
    obtain ⟨fee,cap⟩:=(compact j.1 ((anchors.frozen j.2).haarSheet (registry:=book))
      ((anchors.frozen j.2).haarArity (registry:=book))).bddAbove_image continuous_norm.continuousOn
    refine ⟨max 1 fee,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro θ hθ
    exact (cap ⟨θ,hθ,rfl⟩).trans (le_max_right _ _)
  choose fee pos cap using each
  have nonneg:0≤∑ j:I,fee j:=Finset.sum_nonneg fun j _=>(pos j).le
  refine ⟨1+(∑ j:I,fee j),by linarith,?_⟩
  intro i l a θ member
  have small:=Finset.single_le_sum (fun j _=>(pos j).le) (Finset.mem_univ (⟨i,l⟩:I))
  exact (cap ⟨i,l⟩ θ member).trans (by linarith)

/-- This bijection is the outer label map for the actual Gaussian family.
The same bijection enumerates each copy of its unique physical menu. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.slots
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) :
    anchors.TemplateLabels ⟨i,menu.active⟩≃Fin P.count :=
  (Fintype.equivFin menu.active).symm.trans menu.index.symm

theorem OriginalTerminalTemplates.Anchors.HaarMenu.slots_label
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:anchors.TemplateLabels ⟨i,menu.active⟩) :
    anchors.layoutLabel ⟨i,menu.active⟩ j=(menu.index (menu.slots anchors hx stamp kernel frames j)).val := by
  simp only [OriginalTerminalTemplates.Anchors.layoutLabel,OriginalTerminalTemplates.Anchors.HaarMenu.slots,
    Equiv.trans_apply,Equiv.apply_symm_apply]

def OriginalTerminalTemplates.Anchors.CoordinateMargin (physical γ:ℝ) : Prop :=
  ∀ i x,∀ mx:x∈originalCutoffBody atlas chart i,∀ hx:x∈(extChartAt IM (chart i)).source,
    ∀ (stamp:HeldChartMark Model (n/20)) (kernel:Set (Old x))
      (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u),
    ∀ {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
      (N:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (y:Model) (P:MaterialHaarRoom (laws i) (bodies i) N y),
      ∀ {angularScale:ℝ},anchors.HaarMenu hx stamp kernel frames P angularScale → N.metric y=met →
      (∀ v∈(N.row y).ker,stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v)
        ((originalChartTensorEquiv j₀ hx).symm v)=1 → ∃ j,physical≤(P.menu y P.atCenter).column j v) →
      ∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ≤ inner ℝ (P.vector y j) u

theorem OriginalTerminalTemplates.Anchors.coordinate_margin
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (physical:ℝ) (positive:0<physical) :
    ∃ γ>0,anchors.CoordinateMargin physical γ := by
  obtain ⟨γ,hγ,paid⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) basis₀ j₀ g chart charts
    met physical positive
  refine ⟨γ,hγ,?_⟩
  intro i x mx hx stamp kernel frames _ _ _ N y P angularScale menu metric floor u unit
  obtain ⟨j,hj⟩ := paid _ i x mx N y (P.inDomain P.atCenter) (P.menu y P.atCenter) metric
    (menu.coordinate_bound anchors hx stamp kernel frames y P.atCenter) floor u unit
  exact ⟨j,by simpa only [P.vector_eq y P.atCenter] using hj⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

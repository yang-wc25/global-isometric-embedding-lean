import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuotePrograms
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredMomentBounds

/-! Flight rooms for the selected labels. -/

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


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
/-- The same fixed-moment quote is spent at its first physical room. The support and the stress radius stay fixed
while the physical displacement uses the installed amplitude. -/
theorem OriginalTerminalTemplates.Anchors.first_fixed_moment_material_at_sampled_exponent (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (uniform:quote.uniformAngles) (σangle:ℝ) (nonneg:0≤σangle)
    (m₀:ℕ) (b bill lowBound Λ entry H maxμ:ℝ) (hb:0<b) (entryOne:entry≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry → 0<w → w≤1 →
      2*(w*h^(blockExponent 0/2048))≤atlas.radius) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R:=max 1 (tol+quote.Kfast+quote.η)
    let host:=max (max anchors.stemBudget (max R R)) 2
    let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
      (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*R)^J)) 1)
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L α₀ bill lowBound 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+b) Λ entry H maxμ →
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
      0<αt → αt≤maxμ → (blocks.block 0).grade=m₀ →
      ∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low 0 order state →
      ‖state.low atlas centers terminalWidth‖≤lowBound → max 1 (J+513)+1≤order →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block 0).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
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
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small 0 state
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n 0) (exponent:ℝ),
        sampledFeedbackBand true par exponent → exponent≤blockExponent 0 →
        let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P (r*state.amplitude^σangle),
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*quote.jointFee*
                    (1+((J:ℝ)+1)*max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max R R)) 2))^J)) ∧
                ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                  (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent 0/4096)
                  (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                  (blocks.block 0).grade=Checks.outputGrade (blockExponent 0) →
                  let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block 0) g Fout
                    smoothFout αt slopePos slopeOne 0 fine finePos smallFine state phase wave
                  let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
                    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                  P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (quote.unit:ℝ) true := by
  refine anchors.first_material_at_angular_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass quote (fun h=>r*h^σangle) ?_ m₀ b bill lowBound Λ entry H maxμ hb entryOne bufferAt
  intro h positiveH smallH J a
  have ha:a∈Ioc 0 r:=angular_sampling_scale_mem (δpos.trans_le δsmall) positiveH smallH nonneg
  obtain ⟨value,first,top⟩:=uniform.2 a ⟨ha.1.le,ha.2⟩
  exact ⟨ha,book.tested_floor_at_scale ha uniform.1,book.whole_price_at_scale value,
    book.whole_price_at_scale first,book.whole_price_at_scale top⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_weak_material_window_at_initial_entry (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (m₀:ℕ) (b bill lowBound Λ entry H maxμ:ℝ) (hb:0<b) (entryOne:entry≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry → 0<w → w≤1 →
      2*(w*h^(blockExponent 0/2048))≤atlas.radius) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R:=max 1 (tol+quote.Kfast+quote.η)
    let host:=max (max anchors.stemBudget (max R R)) 2
    let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
      (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*R)^J)) 1)
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L α₀ bill lowBound 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+b) Λ entry H maxμ →
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
      0<αt → αt≤maxμ → (blocks.block 0).grade=m₀ →
      ∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low 0 order state →
      ‖state.low atlas centers terminalWidth‖≤lowBound → max 1 (J+513)+1≤order →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block 0).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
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
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small 0 state
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n 0) (band loss:ℝ),
        (band=blockExponent 0 ∨ band=blockExponent 0+2*par.β) → 0≤loss → loss≤2*par.η →
        let exponent:=band-2*par.β-2*loss
        let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*quote.jointFee*
                    (1+((J:ℝ)+1)*max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max R R)) 2))^J)) ∧
                ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                  (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent 0/4096)
                  (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                  (blocks.block 0).grade=Checks.outputGrade (blockExponent 0) →
                  let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block 0) g Fout
                    smoothFout αt slopePos slopeOne 0 fine finePos smallFine state phase wave
                  let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
                    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                  P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (quote.unit:ℝ) true := by
  intro J R host slow fieldsPaid curve μpos μcap grade a ha centers start small state low order
    standard highOrder lowPaid enoughOrder exp used i native e β σ Fn Din pair Fbar w₀ V w frame
    f₀ f₁ base strength₁ moved actual field normals y hy xm hx atChart atPoint nodes old fast «near»
    par band loss label nonneg lossPaid exponent
  have measured : sampledFeedbackBand true par exponent := gaussian_flight_exponent par label lossPaid
  have coarse : exponent≤blockExponent 0 := by
    rcases label with h | h <;> dsimp only [exponent] <;> rw [h] <;> linarith only [nonneg,par.beta_pos]
  exact anchors.first_weak_material_at_sampled_exponent (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
    isHaar compact mass quote m₀ b bill lowBound Λ entry H maxμ hb entryOne bufferAt fieldsPaid curve
    μpos μcap grade a ha centers start small state low order standard highOrder lowPaid enoughOrder exp
    used normals y hy xm hx atChart atPoint nodes «near» par exponent measured coarse

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
/-- Both first-stage material bands on the actual installed state. The selected
material point is shared by the correction, the complete signed jet, and every
sampled parameter. The charge, flight cap and density are the quoted ones. -/
theorem OriginalTerminalTemplates.Anchors.installed_first_weak_material_windows (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (b bill Λ entry H maxμ:ℝ) (hb:0<b) (entryOne:entry≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry → 0<w → w≤1 →
      2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (requestCaps:ℕ→ℝ) (requestPositive:∀ k,0<requestCaps k) (guard:ℝ) (guardPositive:0<guard)
    (starts:«ι»→Model→Local) (comparison velocity:ℕ→ℝ≥0)
    (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (initialPaid:installedQuarticAmplitude atlas blocks requestCaps guard guardPositive≤entry)
    (normals:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (installed:OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=requestCaps) (hα:=requestPositive) (guard:=guard) (hg:=guardPositive))
    (gaussian:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard guardPositive starts L α₀ tol) :
    let J:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R:=max 1 (tol+quote.Kfast+quote.η)
    let host:=max (max anchors.stemBudget (max R R)) 2
    let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
      (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*R)^J)) 1)
    rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      (blocks.block 0).grade J L α₀ bill guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
      r quote.η (1+b) Λ entry H maxμ →
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J+513)) bill H →
      0<αt → αt≤maxμ →
      let h₀:=installedQuarticAmplitude atlas blocks requestCaps guard guardPositive
      let bounds:=installedQuarticAmplitude_spec atlas blocks requestCaps requestPositive guard guardPositive
      let state:=PhysicalIterationState.first (n:=n) (M:=M) h₀ bounds.1 bounds.2.1
      ∃ slot:M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
        ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
          (∀k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
          installedQuarticAmplitude atlas blocks budget guard guardPositive=h₀ ∧
          EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard guardPositive ∧
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) 0 state ∧ state.amplitude=h₀ ∧
          state.low atlas centers terminalWidth=0 ∧
          ∀ xm:M,∃y:Model,let a:=slot xm
            let start:=starts (rooms.chart a) (centers (rooms.chart a))
            let i := rooms.chart a
            let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
            let e := native.chart i
            let β := state.width*state.amplitude^(blocks.block 0).ε
            let σ := (terminalWidth:ℝ)*αt
            let Fn := installedPosition Fout state.position σ
            let Din := originalTransferDemand g Fn σ state.amplitude
            let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart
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
            let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
              (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
              (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small 0 state
            centers i+(terminalWidth:ℝ) • y=atlas.chart i xm ∧ y∈V ∧
            ∃ hx:xm∈(extChartAt IM (chart i)).source,
              PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
                (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) state ∧
              let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
                (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                (terminalWidth:=terminalWidth) j₀ i a (centers i) y
              let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
                (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
              _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol ∧
              Function.Surjective (field y) ∧
              OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
                (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
                (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) ∧
              ∀ (par:PhysicalFeedbackParameters n 0) (band loss:ℝ),
                (band=blockExponent 0 ∨ band=blockExponent 0+2*par.β) → 0≤loss → loss≤2*par.η →
                let exponent:=band-2*par.β-2*loss
                let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
                let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
                ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
                  AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
                  N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
                  ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
                    EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
                    ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
                      (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
                      Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
                      ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                        (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2),
                        Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                        W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                        (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                          WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                        P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                        (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                          P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*quote.jointFee*
                            (1+((J:ℝ)+1)*max (r*max quote.angularCap 1) (max (max anchors.stemBudget (max R R)) 2))^J)) ∧
                        ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                          (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent 0/4096)
                          (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                          let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block 0) g Fout
                            smoothFout αt slopePos slopeOne 0 fine finePos smallFine state phase wave
                          let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent 0),
                            Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                          P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (quote.unit:ℝ) true := by
  classical
  intro J R host slow fieldPurchase curvature μpos μcap h₀ bounds state
  have hInit := OriginalRoomQuarticIteration.installed_first_state
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (blocks:=blocks) j₀ basis₀ met eb chart laws bodies r requestCaps guard guardPositive starts L α₀ tol
    requestPositive installed gaussian
  exact Exists.elim hInit fun slot hSlot =>
    have material := hSlot.1
    have atCenters := hSlot.2
    ⟨slot, material, by
      intro centers
      exact Exists.elim (atCenters centers) fun small hSmall =>
        Exists.elim hSmall fun budget hBud =>
          have paid := hBud.1
          have zero := hBud.2.1
          have sameHeight := hBud.2.2.1
          have table := hBud.2.2.2.1
          have standard := hBud.2.2.2.2.1
          have amplitude := hBud.2.2.2.2.2.1
          have vanishes := hBud.2.2.2.2.2.2.2.1
          have sites := hBud.2.2.2.2.2.2.2.2
          ⟨small, budget, paid, zero, sameHeight, table, standard, amplitude, vanishes, by
            intro xm
            exact Exists.elim (sites xm) fun y hY =>
              have xy := hY.1
              have inner := hY.2.1
              Exists.elim hY.2.2 fun hx hHx => by
                have order := hHx.1
                have nodes := hHx.2.1
                have «near» := hHx.2.2
                let a := slot xm
                let i := rooms.chart a
                have atPreferred : (extChartAt IM (chart i)) xm = atlas.chart i xm := by
                  change (extChartAt IM (chart i)) xm = (atlas.chart i).toPartialEquiv xm
                  rw [charts i]
                have atChart : centers i + (terminalWidth : ℝ) • y = (extChartAt IM (chart i)) xm :=
                  xy.trans atPreferred.symm
                have target : centers i + (terminalWidth : ℝ) • y ∈ (extChartAt IM (chart i)).target := by
                  rw [atChart]
                  exact (extChartAt IM (chart i)).map_source hx
                have inverse : (extChartAt IM (chart i)).symm (centers i + (terminalWidth : ℝ) • y) = xm := by
                  rw [atChart, (extChartAt IM (chart i)).left_inv hx]
                have enough : max 1 (J + 513) + 1 ≤ quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) := by
                  have moment := (native_quartic_moment_orders n 0 (blocks.block 1).grade).2
                  dsimp only [J]
                  omega
                have low : ‖state.low atlas centers terminalWidth‖ ≤ guard :=
                  (OriginalInstalledCorrectionAt.first_state_arguments installed centers small budget zero).2.2.2.1
                exact ⟨y, xy, inner, hx, order, «near», nodes.1, nodes.2, by
                  intro par band loss label lossPos lossCap
                  have hWin :=
                    anchors.first_weak_material_window_at_initial_entry
                      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
                      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
                      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
                      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout
                      positive isHaar compact mass quote (blocks.block 0).grade b bill guard Λ entry H maxμ hb
                      entryOne bufferAt fieldPurchase curvature μpos μcap rfl a (material xm).1 centers
                      (starts i (centers i)) small state guard _ standard order low enough (ordinary.prices 0).2.1
                      (amplitude.le.trans initialPaid) (normals a (material xm).1 (centers i)) y inner xm hx target inverse
                      nodes.2 «near» par band loss label lossPos lossCap
                  exact Exists.elim hWin fun ht hN =>
                    Exists.elim hN fun N hA =>
                      Exists.elim hA.2.2.2.2.2 fun P hP =>
                        Exists.elim hP.2.2.2 fun menu hMenu =>
                          Exists.elim hMenu.2 fun W hW =>
                            ⟨ht, N, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                              menu, hMenu.1, W, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
                              fun win slopePos slopeOne fine finePos fineCap phase wave =>
                                hW.2.2.2.2.2.2 win slopePos slopeOne fine finePos fineCap phase wave (ordinary.prices 0).1⟩
                ⟩
          ⟩
    ⟩

set_option maxHeartbeats 8000000 in
set_option profiler true in
set_option profiler.threshold 5000 in
open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
/-- Apply the already selected anchor family at its purchased tolerance
to the reached model and its actual two-band fields. -/
theorem OriginalTerminalTemplates.Anchors.first_gaussian_material_from_prepaid_bounds
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8) :
      ∃ physical>(0:ℝ),book.WholeHaarFloor δ₁ strength 3 physical ∧
      ∃ γ>(0:ℝ),anchors.CoordinateMargin physical γ ∧
      ∃ M₀>(0:ℝ),book.WholeHaarPrice δ₁ 3 0 M₀ ∧
      ∃ K₀>(0:ℝ),∃ K₁>(0:ℝ),∃ price>(0:ℝ),book.WholeHaarPrice δ₁ 3 1 price ∧
      ∃ «λ»>(0:ℝ),∃ gaussianValue>(0:ℝ),book.GaussianBounds δ₁ 3 «λ» gaussianValue ∧
      ∃ scalar>(0:ℝ),∃ angularCap>(0:ℝ),
      ∃ η>(0:ℝ),η+tol≤δ₁/2 ∧
        (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2 ∧
      ∃ Kfast>(0:ℝ),∀ stage m₁:ℕ,
      let returns:=nativeGridFeedbackDepth n stage
      let J:=quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      ∃ K>(0:ℝ),∀ b:ℝ,0<b →
      ∃ pJ>(0:ℝ),book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>(0:ℝ),book.GaussianJets δ₁ 3 J jointFee ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>(0:ℝ),∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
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
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
        (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → loss≤2*par.η →
        let exponent:=band-2*par.β-2*loss
        let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                P.PolynomialGaussianBounds P.samplingRadius «λ» gaussianValue ∧
                (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max R R)) 2))^J)) ∧
                ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                  (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                  (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                  (blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                    smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                  let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                  P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (unit:ℝ) := by
  classical
  exact cash.elim fun readers hC1 =>
    Exists.elim hC1 fun M₀ hC2 =>
      hC2.elim fun hM hC3 =>
        hC3.elim fun value hC4 =>
          hC4.elim fun floorAt hC5 =>
            hC5.elim fun haar hC6 =>
              Exists.elim hC6 fun «λ» hC7 =>
                hC7.elim fun hlam hC8 =>
                  Exists.elim hC8 fun gaussianValue hC9 =>
                    hC9.elim fun hg hC10 =>
                      hC10.elim fun gauss gaussJets =>
                        Exists.elim (floorAt strength (lt_of_lt_of_le zero_lt_one hs)) fun physical hF1 =>
                          hF1.elim fun hphys hF2 =>
                            hF2.elim fun floor hF3 =>
                              Exists.elim hF3 fun γ hF4 =>
                                hF4.elim fun hγ coord =>
                                  Exists.elim (readers 0) fun K₀ hR0 =>
                                    hR0.elim fun hK₀ R₀ =>
                                      Exists.elim (readers 1) fun K₁ hR1 =>
                                        hR1.elim fun hK₁ R₁ =>
                                          Exists.elim (haar 1) fun price hP1 =>
                                            hP1.elim fun hp first =>
                                              Exists.elim
                                                (anchors.first_gaussian_material_and_coefficient_prices (width:=width) (pulseWidth:=pulseWidth)
                                                  (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
                                                  (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                                                  (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
                                                  charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
                                                  isHaar compact mass physical γ M₀ K₀ K₁ price δ₁ hγ hM.le hK₁.le hp.le floor value first
                                                  coord (R₀ δ₁ le_rfl) (R₁ δ₁ le_rfl) haar «λ» gaussianValue gauss gaussJets (keepFloor:=false))
                                                fun scalar hSc =>
                                                  hSc.elim fun hscalar h1 =>
                                                    Exists.elim h1 fun angularCap hCap =>
                                                      hCap.elim fun hcap h2 =>
                                                        Exists.elim h2 fun osc hOsc =>
                                                          hOsc.elim fun hOsc1 h3 =>
                                                            h3.elim fun margin h4 =>
                                                              Exists.elim h4 fun Kfast hFast =>
                                                                hFast.elim fun hfast buy => by
                                                                  have hη : 0 < min osc tol := lt_min hOsc1 ht
                                                                  have fit : min osc tol + tol ≤ δ₁ / 2 := by
                                                                    calc
                                                                      min osc tol + tol ≤ tol + tol := add_le_add (min_le_right _ _) le_rfl
                                                                      _ ≤ δ₁ / 2 := by linarith only [within, ht]
                                                                  have coeffPos : 0 ≤ (‖met.symm.toContinuousLinearMap‖ * K₁) * (price + M₀) :=
                                                                    mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
                                                                  refine ⟨physical, hphys, floor, γ, hγ, coord, M₀, hM, value, K₀, hK₀, K₁, hK₁,
                                                                    price, hp, first, «λ», hlam, gaussianValue, hg, gauss, scalar, hscalar, angularCap, hcap,
                                                                    min osc tol, hη, fit, (mul_le_mul_of_nonneg_left (min_le_left _ _) coeffPos).trans_lt margin,
                                                                    Kfast, hfast, ?_⟩
                                                                  intro stage m₁ returns J
                                                                  have inside : δ₁ / 2 ≤ δ₁ := half_le_self δpos.le
                                                                  exact Exists.elim (readers (J + 513)) fun K hRK =>
                                                                    hRK.elim fun hK pay =>
                                                                      ⟨K, hK, fun b hb => buy stage m₁ K (δ₁ / 2) tol (min osc tol) b hη (min_le_left _ _) hb fit
                                                                        le_rfl inside (pay (δ₁ / 2) inside)⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

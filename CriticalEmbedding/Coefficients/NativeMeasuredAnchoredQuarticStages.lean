import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuarticStagesCore

/-! Flight rooms for the selected labels. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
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
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_row_prices
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol + quote.Kfast + quote.η) ∧ inverseCost 0 = quote.K ∧
      ∀ keepRows : Bool, quote.QuarticStagesSelectingWithRowPrices
      (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  classical
  have hBuy :=
    quote.material_stage_windows_with_rows (keepRows:=true) (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash allStages ht within
  exact Exists.elim hBuy fun angularCap hCap =>
    Exists.elim hCap.2 fun η hEta =>
      Exists.elim hEta.2.2.2 fun Kfast hKf => by
        have buy := hKf.2
        let order := fun j => quarticFeedbackBase (grades.grade j (blocks.block (j+1)).grade) (nativeGridFeedbackDepth n j)
          (0:Fin 2).castSucc+3
        choose K hK stagePrice using fun j:ℕ => buy j (blocks.block (j+1)).grade
        choose P hP colPrice Gcost hgCost fieldPrice evaluation using
          fun j:ℕ => stagePrice j (flight j) (flightPos j)
        let R := max 1 (tol+Kfast+η)
        let host := max (max anchors.stemBudget (max R R)) 2
        let slow := fun j => max (((order j).factorial:ℝ)*P j*(1+((order j:ℝ)+1)*host)^(order j))
          (max (‖met.symm.toContinuousLinearMap‖*(((order j).factorial:ℝ)*K j*
             (1+((order j:ℝ)+1)*R)^(order j))) 1)
        let jointCost := fun j => ((order j).factorial:ℝ)*Gcost j*
          (1+((order j:ℝ)+1)*max (r*max angularCap 1) host)^(order j)
        let unit := fun j => (evaluation j).2.choose
        let entry := fun j => (evaluation j).2.choose_spec.choose
        have entryPos : ∀ j, 0 < entry j := fun j => (evaluation j).2.choose_spec.choose_spec.1
        have hSucc := OriginalRoomQuarticIteration.with_successor_entries (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
            (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
            (terminalWidth:=terminalWidth) (blocks:=blocks)
          j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol signed entry entryPos
        let rowCost := fun j : ℕ => if j=0 then max 1 (tol + quote.Kfast + quote.η) else R
        let inverseCost := fun j : ℕ => if j=0 then quote.K else K j
        exact Exists.elim hSucc fun slot hSlot =>
          have member := hSlot.1
          have windows := hSlot.2
          ⟨rowCost, inverseCost, by simp [rowCost], by simp [inverseCost], by
            intro keepRows
            let J₀ := quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
            let R₀ := max 1 (tol+quote.Kfast+quote.η)
            let host₀ := max (max anchors.stemBudget (max R₀ R₀)) 2
            let slow₀ := max ((J₀.factorial:ℝ)*quote.pJ*(1+((J₀:ℝ)+1)*host₀)^J₀)
              (max (‖met.symm.toContinuousLinearMap‖*((J₀.factorial:ℝ)*quote.K*(1+((J₀:ℝ)+1)*R₀)^J₀)) 1)
            let joint₀ := (J₀.factorial:ℝ)*quote.jointFee*
              (1+((J₀:ℝ)+1)*max (r*max quote.angularCap 1) host₀)^J₀
            let scales := fun j:ℕ => if j=0 then slow₀ else slow j
            let joints := fun j:ℕ => if j=0 then joint₀ else jointCost j
            let units := fun j:ℕ => if j=0 then quote.unit else unit j
            have slowGe : ∀ j, 1 ≤ scales j := by
              intro j
              by_cases h : j = 0
              · simp only [scales, if_pos h]
                exact (le_max_right _ _).trans (le_max_right _ _)
              · simpa only [scales, if_neg h] using (evaluation j).1
            exact ⟨scales, joints, units, by simp [scales], by simp [joints], by simp [units], slowGe, slot, member, by
              intro centers
              exact Exists.elim (windows centers) fun small hSm =>
                Exists.elim hSm fun budget hBud =>
                  ⟨small, budget, hBud.1, hBud.2.1, hBud.2.2.1, hBud.2.2.2.1, by
                    intro xm
                    exact Exists.elim (hBud.2.2.2.2 xm) fun y hY =>
                      Exists.elim hY.2.2 fun hx atState =>
                        ⟨y, hY.1, hx, by
                          intro stage state standard h₀ tail low
                          let a := slot xm
                          let i := rooms.chart a
                          have hSt := atState stage state standard h₀ tail low
                          have capped := hSt.1
                          have source := hSt.2.1
                          have ranked := hSt.2.2.1
                          have «near» := hSt.2.2.2
                          have atPreferred : (extChartAt IM (chart i)) xm = atlas.chart i xm := by
                            change (extChartAt IM (chart i)) xm = (atlas.chart i).toPartialEquiv xm
                            rw [charts i]
                          have xy : centers i + (terminalWidth:ℝ) • y = (extChartAt IM (chart i)) xm := hY.1.trans atPreferred.symm
                          have target : centers i + (terminalWidth:ℝ) • y ∈ (extChartAt IM (chart i)).target := by
                            rw [xy]
                            exact (extChartAt IM (chart i)).map_source hx
                          have inverse : (extChartAt IM (chart i)).symm (centers i + (terminalWidth:ℝ) • y) = xm := by
                            rw [xy, (extChartAt IM (chart i)).left_inv hx]
                          have receipts := columns a (member xm).1 (centers i)
                          refine ⟨source, ranked, «near», ?_⟩
                          by_cases initial : stage = 0
                          · subst stage
                            have many := (grades.orders 0 (blocks.block 1).grade).2
                            have enough : max 1 (J₀+513)+1 ≤ quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) := by
                              change J₀+514 ≤ _ at many
                              omega
                            intro par band loss bandOK lossPos lossBound
                            apply MaterialAngularScales.prove (δpos.trans_le δsmall)
                            intro angularScale fitsAngle fixed
                            have hAP := allStages.prices (anchors:=anchors) cash
                            have floorPay := hAP.2.1
                            have valuePay := hAP.2.2.1
                            have onePay := hAP.2.2.2.1
                            have topPay := hAP.2.2.2.2.1
                            have supply := anchors.first_material_at_angular_scale_with_rows (keepRows:=true)
                              (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
                              (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
                              (terminalWidth:=terminalWidth) (blocks:=blocks)
                              charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
                              isHaar compact mass quote (fun _ => angularScale)
                              (fun _ _ _ => ⟨fitsAngle, floorPay.take angularScale fitsAngle fixed, valuePay.take angularScale fitsAngle fixed,
                                onePay.take angularScale fitsAngle fixed, topPay.take angularScale fitsAngle fixed⟩) (blocks.block 0).grade (flight 0) bill guard Λ entry₀ H maxμ (flightPos 0)
                              entryOne bufferAt firstBand curvature μpos μcap rfl a (member xm).1 centers (starts i (centers i))
                              small state guard (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0))
                              standard source low enough (ordinary.prices 0).2.1 (h₀.trans entryPaid) receipts.1
                              y hY.2.1 xm hx target inverse ranked.2 «near»
                            let exponent := band - 2*par.β - 2*loss
                            have fitBand : sampledFeedbackBand true par exponent := materialWindowLoss.band par bandOK lossBound
                            have coarse : exponent ≤ blockExponent 0 := by
                              rcases bandOK with h | h <;> dsimp only [exponent] <;> rw [h] <;> linarith only [lossPos, par.beta_pos]
                            exact Exists.elim (supply par exponent fitBand coarse) fun ht hN =>
                              Exists.elim hN fun N hA =>
                                Exists.elim hA.2.2.2.2.2 fun P hP =>
                                  Exists.elim hP.2.2.2 fun menu hMenu =>
                                    Exists.elim hMenu.2 fun W hW => by
                                      have metric := hA.2.2.1
                                      have domain := hW.2.1
                                      have rawFee := hW.2.2.2.1.1
                                      have rowBounds := hW.2.2.2.1.2
                                      have polynomial := hW.2.2.2.2.1
                                      have coefficient := hW.2.2.2.2.2.1
                                      have mean := hW.2.2.2.2.2.2
                                      have common := menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
                                        (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                                        (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
                                        anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
                                      exact ⟨ht, N, hA.1, hA.2.1, metric, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                                        menu, hMenu.1, W, hW.1, domain, hW.2.2.1,
                                        MaterialEstimateWithRows.of_pair keepRows
                                          (by simpa only [scales, if_pos rfl] using rawFee)
                                          ⟨(by simpa only [rowCost, inverseCost, if_pos rfl] using rowBounds),
                                           W.registered_raw_window anchors hx _ _ _ domain common⟩,
                                        polynomial,
                                        (by simpa only [joints, if_pos rfl] using coefficient),
                                        fun degree m price coord cost hcoord forward backward body =>
                                          ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
                                            degree m price cost coord hcoord forward backward,
                                           W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩,
                                        fun win slopePos slopeOne fine finePos fineBound phase wave =>
                                          (by simpa only [units, if_pos rfl] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices 0).1)⟩
                          · have below : state.amplitude ≤ entry stage := by simpa only [if_neg initial] using capped
                            have supply := (evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
                              (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
                              receipts.2 receipts.1 y hY.2.1 xm hx target inverse ranked.2 «near»
                            intro par band loss bandOK lossPos lossBound
                            apply MaterialAngularScales.prove (δpos.trans_le δsmall)
                            intro angularScale fitsAngle fixed
                            exact Exists.elim (MaterialAngularScales.take (supply par band loss bandOK lossPos lossBound) angularScale fitsAngle fixed) fun ht hN =>
                              Exists.elim hN fun N hA =>
                                Exists.elim hA.2.2.2.2.2 fun P hP =>
                                  Exists.elim hP.2.2.2 fun menu hMenu =>
                                    Exists.elim hMenu.2 fun W hW => by
                                      have metric := hA.2.2.1
                                      have domain := hW.2.1
                                      have rawFee := hW.2.2.2.1.1
                                      have rowBounds := hW.2.2.2.1.2
                                      have polynomial := hW.2.2.2.2.1
                                      have coefficient := hW.2.2.2.2.2.1
                                      have mean := hW.2.2.2.2.2.2
                                      have common := menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
                                        (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                                        (rawSmooth:=rawSmooth) (U:=U) (terminalWidth:=terminalWidth)
                                        anchors hx a charts (centers i) target inverse solve hs rangeχ marked imm rad geom rot hd hsf hds hw
                                      exact ⟨ht, N, hA.1, hA.2.1, metric, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                                        menu, hMenu.1, W, hW.1, domain, hW.2.2.1,
                                        MaterialEstimateWithRows.of_pair keepRows
                                          (by simpa only [scales, if_neg initial] using rawFee)
                                          ⟨(by simpa only [rowCost, inverseCost, if_neg initial] using rowBounds),
                                           W.registered_raw_window anchors hx _ _ _ domain common⟩,
                                        polynomial,
                                        (by simpa only [joints, if_neg initial] using coefficient),
                                        fun degree m price coord cost hcoord forward backward body =>
                                          ⟨W.frozen_moment_responses anchors hx _ _ _ domain common positive metric body
                                            degree m price cost coord hcoord forward backward,
                                           W.frozen_angular_jets anchors hx _ _ _ domain common positive metric (degree+1+m) price cost⟩,
                                        fun win slopePos slopeOne fine finePos fineBound phase wave =>
                                          (by simpa only [units, if_neg initial] using mean win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1)⟩
                        ⟩
                  ⟩
            ⟩
          ⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations_with_orders
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (allStages:quote.AngularStageLaw (anchors:=anchors) sampleAll) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    quote.QuarticStagesWithOrders (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  have hRow := quote.quartic_iterations_with_row_prices (anchors:=anchors)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks)
    (sampleAll:=sampleAll) (grades:=grades) (interpolation:=interpolation) (charts:=charts) (solve:=solve)
    (hs:=hs) (rangeχ:=rangeχ) (marked:=marked) (imm:=imm) (rad:=rad) (geom:=geom) (rot:=rot) (hd:=hd)
    (hsf:=hsf) (hds:=hds) (hw:=hw) (L:=L) (α₀:=α₀) (hα:=hα) (smoothFout:=smoothFout) (positive:=positive)
    (isHaar:=isHaar) (compact:=compact) (mass:=mass) (cash:=cash) (tol:=tol) (ht:=ht) (within:=within)
    (requestCaps:=requestCaps) (guard:=guard) (gpos:=gpos) (starts:=starts) (signed:=signed)
    (columns:=columns) (flight:=flight) (flightPos:=flightPos) (comparison:=comparison)
    (velocity:=velocity) (ordinary:=ordinary) (physical:=physical) (γ:=γ) (scalar:=scalar)
    (allStages:=allStages) (bill:=bill) (Λ:=Λ) (entry₀:=entry₀) (H:=H) (maxμ:=maxμ) (entryOne:=entryOne)
    (bufferAt:=bufferAt) (firstBand:=firstBand) (curvature:=curvature) (μpos:=μpos) (μcap:=μcap)
    (entryPaid:=entryPaid)
  exact Exists.elim hRow fun _ h1 => Exists.elim h1 fun _ h2 => h2.2.2 false

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.quartic_iterations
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
    (cash:anchors.PrepaidGaussianBounds 3) (tol:ℝ) (ht:0<tol) (within:tol≤δ₁/8)
    (requestCaps:ℕ→ℝ) (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local)
    (signed:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol)
    (columns:∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
        (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center))
    (flight:ℕ→ℝ) (flightPos:∀ stage,0<flight stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    {physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (allStages:anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1)
      (γ/2) scalar) (bill Λ entry₀ H maxμ:ℝ) (entryOne:entry₀≤1)
    (bufferAt:∀ h w:ℝ,0<h → h≤entry₀ → 0<w → w≤1 → 2*(w*h^(blockExponent 0/2048))≤atlas.radius)
    (firstBand:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) (blocks.block 0).grade J₀ L α₀ bill
        guard 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+flight 0) Λ entry₀ H maxμ)
    (curvature:let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      InstalledReferenceCurvatureAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (max 1 (J₀+513)) bill H)
    (μpos:0<αt) (μcap:αt≤maxμ)
    (entryPaid:installedQuarticAmplitude atlas blocks requestCaps guard gpos≤entry₀) :
    quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight := by
  classical
  let J₀ := quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let R₀ := max 1 (tol+quote.Kfast+quote.η)
  let host₀ := max (max anchors.stemBudget (max R₀ R₀)) 2
  let slow₀ := max ((J₀.factorial:ℝ)*quote.pJ*(1+((J₀:ℝ)+1)*host₀)^J₀)
    (max (‖met.symm.toContinuousLinearMap‖*((J₀.factorial:ℝ)*quote.K*(1+((J₀:ℝ)+1)*R₀)^J₀)) 1)
  let joint₀ := (J₀.factorial:ℝ)*quote.jointFee*
    (1+((J₀:ℝ)+1)*max (r*max quote.angularCap 1) host₀)^J₀
  have hBuy :=
    quote.material_stage_windows (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash allStages ht within
  exact Exists.elim hBuy fun angularCap hCap =>
    Exists.elim hCap.2 fun η hEta =>
      Exists.elim hEta.2.2.2 fun Kfast hKf => by
        have buy := hKf.2
        let order := fun j => quarticFeedbackBase (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j)
          (0:Fin 2).castSucc+3
        choose K hK stagePrice using fun j:ℕ => buy j (blocks.block (j+1)).grade
        choose P hP colPrice Gcost hgCost fieldPrice evaluation using
          fun j:ℕ => stagePrice j (flight j) (flightPos j)
        let R := max 1 (tol+Kfast+η)
        let host := max (max anchors.stemBudget (max R R)) 2
        let slow := fun j => max (((order j).factorial:ℝ)*P j*(1+((order j:ℝ)+1)*host)^(order j))
          (max (‖met.symm.toContinuousLinearMap‖*(((order j).factorial:ℝ)*K j*
             (1+((order j:ℝ)+1)*R)^(order j))) 1)
        let jointCost := fun j => ((order j).factorial:ℝ)*Gcost j*
          (1+((order j:ℝ)+1)*max (r*max angularCap 1) host)^(order j)
        let unit := fun j => (evaluation j).2.choose
        let entry := fun j => (evaluation j).2.choose_spec.choose
        have entryPos : ∀ j, 0 < entry j := fun j => (evaluation j).2.choose_spec.choose_spec.1
        have hSucc := OriginalRoomQuarticIteration.with_successor_entries (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
            (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
            (terminalWidth:=terminalWidth) (blocks:=blocks)
          j₀ basis₀ met eb chart laws bodies r requestCaps guard gpos starts L α₀ tol signed entry entryPos
        let scales := fun j:ℕ => if j=0 then slow₀ else slow j
        let joints := fun j:ℕ => if j=0 then joint₀ else jointCost j
        let units := fun j:ℕ => if j=0 then quote.unit else unit j
        have slowGe : ∀ j, 1 ≤ scales j := by
          intro j
          by_cases h : j = 0
          · simp only [scales, if_pos h]
            exact (le_max_right _ _).trans (le_max_right _ _)
          · simpa only [scales, if_neg h] using (evaluation j).1
        exact Exists.elim hSucc fun slot hSlot =>
          have member := hSlot.1
          have windows := hSlot.2
          ⟨scales, joints, units, by simp [scales], by simp [joints], by simp [units], slowGe, slot, member, by
            intro centers
            exact Exists.elim (windows centers) fun small hSm =>
              Exists.elim hSm fun budget hBud =>
                ⟨small, budget, hBud.1, hBud.2.1, hBud.2.2.1, hBud.2.2.2.1, by
                  intro xm
                  exact Exists.elim (hBud.2.2.2.2 xm) fun y hY =>
                    Exists.elim hY.2.2 fun hx atState =>
                      ⟨y, hY.1, hx, by
                        intro stage state standard h₀ tail low
                        let a := slot xm
                        let i := rooms.chart a
                        have hSt := atState stage state standard h₀ tail low
                        have capped := hSt.1
                        have source := hSt.2.1
                        have ranked := hSt.2.2.1
                        have «near» := hSt.2.2.2
                        have atPreferred : (extChartAt IM (chart i)) xm = atlas.chart i xm := by
                          change (extChartAt IM (chart i)) xm = (atlas.chart i).toPartialEquiv xm
                          rw [charts i]
                        have xy : centers i + (terminalWidth:ℝ) • y = (extChartAt IM (chart i)) xm := hY.1.trans atPreferred.symm
                        have target : centers i + (terminalWidth:ℝ) • y ∈ (extChartAt IM (chart i)).target := by
                          rw [xy]
                          exact (extChartAt IM (chart i)).map_source hx
                        have inverse : (extChartAt IM (chart i)).symm (centers i + (terminalWidth:ℝ) • y) = xm := by
                          rw [xy, (extChartAt IM (chart i)).left_inv hx]
                        have receipts := columns a (member xm).1 (centers i)
                        refine ⟨source, ranked, «near», ?_⟩
                        by_cases initial : stage = 0
                        · subst stage
                          have many := (native_quartic_moment_orders n 0 (blocks.block 1).grade).2
                          have enough : max 1 (J₀+513)+1 ≤ quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) := by
                            change J₀+514 ≤ _ at many
                            omega
                          have supply := anchors.first_weak_material_window_at_initial_entry
                            (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
                            (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
                            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
                            (terminalWidth:=terminalWidth) (blocks:=blocks)
                            charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
                            isHaar compact mass quote (blocks.block 0).grade (flight 0) bill guard Λ entry₀ H maxμ (flightPos 0)
                            entryOne bufferAt firstBand curvature μpos μcap rfl a (member xm).1 centers (starts i (centers i))
                            small state guard (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0))
                            standard source low enough (ordinary.prices 0).2.1 (h₀.trans entryPaid) receipts.1
                            y hY.2.1 xm hx target inverse ranked.2 «near»
                          exact fun par band loss bandOK lossPos lossBound =>
                            Exists.elim (supply par band loss bandOK lossPos lossBound) fun ht hN =>
                              Exists.elim hN fun N hA =>
                                Exists.elim hA.2.2.2.2.2 fun P hP =>
                                  Exists.elim hP.2.2.2 fun menu hMenu =>
                                    Exists.elim hMenu.2 fun W hW =>
                                      ⟨ht, N, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                                        menu, hMenu.1, W, hW.1, hW.2.1, hW.2.2.1,
                                        (by simpa only [scales, if_pos rfl] using hW.2.2.2.1),
                                        hW.2.2.2.2.1,
                                        (by simpa only [joints, if_pos rfl] using hW.2.2.2.2.2.1),
                                        fun win slopePos slopeOne fine finePos fineBound phase wave =>
                                          (by simpa only [units, if_pos rfl] using hW.2.2.2.2.2.2 win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices 0).1)⟩
                        · have below : state.amplitude ≤ entry stage := by simpa only [if_neg initial] using capped
                          have supply := (evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
                            (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
                            receipts.2 receipts.1 y hY.2.1 xm hx target inverse ranked.2 «near»
                          exact fun par band loss bandOK lossPos lossBound =>
                            Exists.elim (supply par band loss bandOK lossPos lossBound) fun ht hN =>
                              Exists.elim hN fun N hA =>
                                Exists.elim hA.2.2.2.2.2 fun P hP =>
                                  Exists.elim hP.2.2.2 fun menu hMenu =>
                                    Exists.elim hMenu.2 fun W hW =>
                                      ⟨ht, N, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                                        menu, hMenu.1, W, hW.1, hW.2.1, hW.2.2.1,
                                        (by simpa only [scales, if_neg initial] using hW.2.2.2.1),
                                        hW.2.2.2.2.1,
                                        (by simpa only [joints, if_neg initial] using hW.2.2.2.2.2.1),
                                        fun win slopePos slopeOne fine finePos fineBound phase wave =>
                                          (by simpa only [units, if_neg initial] using hW.2.2.2.2.2.2 win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1)⟩
                      ⟩
                ⟩
          ⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

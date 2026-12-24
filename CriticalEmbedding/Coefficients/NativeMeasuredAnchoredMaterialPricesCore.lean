import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredTemplateMargins
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredFlightWindows

/-! Modular slice `NativeMeasuredAnchoredMaterialPrices` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

private theorem clm_norm_sub_lt_of_dist_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y < a) :
    ‖x - y‖ < a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

private theorem clm_mem_ball_of_norm_sub_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : ‖x - y‖ < a) :
    x ∈ Metric.ball y a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact Metric.mem_ball.mpr (hd.symm ▸ hxy)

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


open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_window_of_source (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:book.WholeHaarFloor δ₁ strength 3 physical ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        book.TestedHaarFloor δ₁ 3 (r^2) physical)) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window :=
  anchors.first_gaussian_flight_window_of_source_with_orders (sampleAll:=false) (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass
    physical γ M₀ K₀ K₁ price ρ₁ hγ hM hK hp sourceFloor value one coordinate zeroJet firstJet

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_window (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  exact anchors.first_gaussian_flight_window_of_source (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp (Or.inl floor) value one coordinate zeroJet firstJet

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_feedback_window (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤r ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δread ∧
            FullMetricRowJetPrice met (J+513) K (N.row z) ∧ FullMeanReaderJetPrice met (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.frame z-N.frame y‖≤η ∧ ‖N.frame z‖≤2 ∧
            ∀ v:CriticalEmbedding.E qFrame,(strength⁻¹-η)*‖v‖≤‖N.frame z v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),W.domain=P.window := by
  exact anchors.first_gaussian_flight_window (flight:=false)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Pay the complete material raw data on every subset of the first flight room at the chosen or any smaller observation length. -/
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_metric_rows (keepRows : Bool) (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:(if sampleAll then False else book.WholeHaarFloor δ₁ strength 3 physical) ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        MaterialAngularScales sampleAll r (fun amp=>book.TestedHaarFloor δ₁ 3 (r^2) physical amp))) (value:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 0 M₀ amp))
    (one:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 1 price amp)) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 J fee amp)) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m₁) returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 J pJ amp) ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        MaterialAngularScales sampleAll r fun angularScale =>
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                MaterialEstimateWithRows keepRows (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow ∧
                    WeightedJetBound J bslow Z N.row R ∧ WeightedJetBound J bslow Z (fderiv ℝ N.row) R ∧
                    WeightedJetBound J bslow Z N.frame 2)
                  (∀ z∈W.domain, FullMetricRowJetPrice met (J+513) K (N.row z)) := by
  have hWin := anchors.first_gaussian_flight_window_of_source_with_orders (sampleAll:=sampleAll) (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp sourceFloor value one coordinate zeroJet firstJet
  exact Exists.elim hWin fun osc hOsc =>
    Exists.elim hOsc.2.2 fun Kfast hKf =>
      ⟨osc, hOsc.1, hOsc.2.1, Kfast, hKf.1, by
        intro stage m₁ K δread tol η b hη ηle hb enough hhalf hread returns J bought
        exact Exists.elim (allOrders J) fun pJ hpJ =>
          ⟨pJ, hpJ.1, hpJ.2, by
            intro R host columnFee readerFee slow
            have oneSlow:1≤slow:=(le_max_right _ _).trans (le_max_right _ _)
            have pJpos := hpJ.1
            have all := hpJ.2
            exact Exists.elim (hKf.2 stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought) fun entry hEnt =>
              ⟨oneSlow, entry, hEnt.1, by
                intro a ha centers start small state low standard highOrder exp budget i native e β σ Fn Din pair Fbar
                  w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
                  nodes old fast «near» par angle band
                apply MaterialAngularScales.prove (δpos.trans_le δsmall)
                intro angularScale fitsAngle fixed
                intro t source
                have hTake := MaterialAngularScales.take (hEnt.2 a ha centers start small state low standard highOrder exp budget columns normals y hy
                  xm hx atChart atPoint nodes «near» par angle band) angularScale fitsAngle fixed
                exact Exists.elim hTake fun ht hN =>
                  Exists.elim hN fun N hA =>
                    have aff := hA.1
                    have stress := hA.2.1
                    have metN := hA.2.2.1
                    have val := hA.2.2.2.1
                    have der := hA.2.2.2.2.1
                    have hA5 := hA.2.2.2.2.2.2.2
                    have observed := hA5.1
                    have prices := hA5.2.2.1
                    have rowCost := hA5.2.2.2.1
                    have jetCost := hA5.2.2.2.2.1
                    have frameCost := hA5.2.2.2.2.2.2.2.1
                    Exists.elim hA5.2.2.2.2.2.2.2.2 fun P hP =>
                      have window := hP.1
                      have original := hP.2.1
                      have fitGraph := hP.2.2.2.1
                      Exists.elim hP.2.2.2.2 fun menu hMenu =>
                        have receipt := hMenu.1
                        Exists.elim hMenu.2 fun W equals => by
                          have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
                            (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
                            (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
                            anchors hx a charts (centers i) atChart atPoint solve hs rangeχ marked imm rad geom rot hd hsf hds hw
                          have space:W.domain⊆Metric.closedBall y (2*t):=by
                            rw [equals,window]
                            exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]))
                          refine ⟨ht,N,aff,stress,metN,val,der,P,window,original,fitGraph,menu,receipt,W,observed,equals,
                            (fun z hz=>W.signed_at anchors hx _ _ _ (half_pos hγ) z hz),?_⟩
                          refine MaterialEstimateWithRows.of_pair keepRows ?_ (fun z hz => (prices z (space hz)).2.1)
                          intro bslow bfit Z obs
                          have inside:=obs.trans space
                          have priceK:0≤K:=(ContinuousLinearMap.opNorm_nonneg _).trans
                            (prices y (Metric.mem_closedBall_self (by positivity))).2.2.1
                          have maxR:tol+Kfast+η≤R:=le_max_right _ _
                          have row:WeightedJetBound J bslow Z N.row R:=by
                            refine ⟨rowCost.1.trans maxR,?_⟩
                            intro k hk z hz
                            exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bslow.property.le bfit k) (norm_nonneg _)).trans
                              ((rowCost.2 k hk z (inside hz)).trans maxR)
                          have jets:WeightedJetBound J bslow Z (fderiv ℝ N.row) R:=by
                            refine ⟨jetCost.1.trans maxR,?_⟩
                            intro k hk z hz
                            exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bslow.property.le bfit k) (norm_nonneg _)).trans
                              ((jetCost.2 k hk z (inside hz)).trans maxR)
                          have framesPaid:WeightedJetBound J bslow Z N.frame 2:=by
                            refine ⟨frameCost.1,?_⟩
                            intro k hk z hz
                            exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bslow.property.le bfit k) (norm_nonneg _)).trans
                              (frameCost.2 k hk z (inside hz))
                          refine ⟨?_,row,jets,framesPaid⟩
                          apply W.raw_spatial_price anchors hx _ _ _ registered positive (isHaar i) (compact i)
                            stress (fun z _=>congrFun metN z) obs bslow J R R 2 K pJ priceK pJpos.le (MaterialAngularScales.take (all) angularScale fitsAngle fixed) row jets framesPaid
                          intro z hz
                          have reader:FullMeanReaderJetPrice met (J+513) K (N.row z):=(prices z (inside hz)).2.2
                          exact ⟨reader.1,fun k hk=>reader.2.1 k (by omega),reader.2.2.1,
                            fun k hk=>reader.2.2.2 k (by omega)⟩
              ⟩
          ⟩
      ⟩

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_rows_of_source_with_orders (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:(if sampleAll then False else book.WholeHaarFloor δ₁ strength 3 physical) ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        MaterialAngularScales sampleAll r (fun amp=>book.TestedHaarFloor δ₁ 3 (r^2) physical amp))) (value:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 0 M₀ amp))
    (one:MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 1 price amp)) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 J fee amp)) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m₁) returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,MaterialAngularScales sampleAll r (fun amp=>book.WholeHaarPrice δ₁ 3 J pJ amp) ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        MaterialAngularScales sampleAll r fun angularScale =>
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                ∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow ∧
                    WeightedJetBound J bslow Z N.row R ∧ WeightedJetBound J bslow Z (fderiv ℝ N.row) R ∧
                    WeightedJetBound J bslow Z N.frame 2 := by
  exact anchors.first_gaussian_flight_raw_with_metric_rows (keepRows:=false)
    (sampleAll:=sampleAll) (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
    isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁ hγ hM hK hp sourceFloor value
    one coordinate zeroJet firstJet allOrders

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_raw_with_rows_of_source (flight:Bool:=true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (sourceFloor:book.WholeHaarFloor δ₁ strength 3 physical ∨
      ((∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
        book.TestedHaarFloor δ₁ 3 (r^2) physical)) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee) :
    ∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧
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
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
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
                ∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) slow ∧
                    WeightedJetBound J bslow Z N.row R ∧ WeightedJetBound J bslow Z (fderiv ℝ N.row) R ∧
                    WeightedJetBound J bslow Z N.frame 2 :=
  anchors.first_gaussian_flight_raw_with_rows_of_source_with_orders (sampleAll:=false) (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass
    physical γ M₀ K₀ K₁ price ρ₁ hγ hM hK hp sourceFloor value one coordinate zeroJet firstJet allOrders

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

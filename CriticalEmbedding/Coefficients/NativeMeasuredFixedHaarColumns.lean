import CriticalEmbedding.Coefficients.NativeMeasuredNormalBoxes

/-! Modular slice `NativeMeasuredFixedHaarColumns` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

/-- One selected normal box yields the same Haar law and full physical
column throughout its material ball. A sign bound for a stress changes
neither the cell nor the angular radius used in the integral. -/
theorem ActualNormalBox.haar_column_with_field
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(law l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (support l k)) (mass : ∀ l k,0<law l k (support l k))
    (r sg : ℝ) (y : Model) (v : Vg) (rad : ℝ)
    (box : ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i law support r sg N y v rad) :
    0<rad ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→support l k→MeanAngularMark n,
      let ν := compactMaterialHaar (support l k) (law l k)
      0<ν univ ∧ Nonempty (MaterialHaarField N eb k (support l k) (Metric.ball y rad) r mark) ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
      ∀ z∈Metric.ball y rad,
        Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
        ∀ w∈Metric.ball v rad, (∀ t,0<sg*N.primaryIntegrand z (mark z t) w) ∧
          0<sg*N.primaryColumn z ν (mark z) w := by
  classical
  let Shell := pencilShell
  subst j₀
  obtain ⟨w,R,wR,reserve⟩ := box
  obtain ⟨margin,T,hT,x,pivot,source,cell,atStress,sign,hr,hscale,constant,
    op,sm,hrad,dom,price⟩ := reserve
  let l : Shell := ⟨x.val.1,R.subset x.property.1⟩
  let Bdy := support l cell.d
  let ν := compactMaterialHaar Bdy (law l cell.d)
  letI : (law l cell.d).IsAddHaarMeasure := isHaar l cell.d
  letI : CompactSpace Bdy := isCompact_iff_compactSpace.mp (compact l cell.d)
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec Bdy (law l cell.d) (compact l cell.d)).1
  let stem := (w,T)
  let jet := frozen_mean_jet N stem
  let offset := fun z => cell.sectionPoint (jet z)
  let markPoint := fun (z : Model) (t : Bdy) => (jet z,offset z+r • t.val)
  let ξ := fun z (t : Bdy) => source.chart (1,cell.angle (markPoint z t))
  let geom := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun z (t : Bdy) => markHessianForm (cell.hessian (markPoint z t)) geom Complex.imCLM
  let mark := fun z (t : Bdy) => N.complexColumnMark z (ξ z t) (cell.right (markPoint z t) 0)
    (cell.right (markPoint z t) 1) (1*nativeGaussianMass (damp z t)*1)
  have one (z : Model) (hz : z∈Metric.ball y rad) :
      Integrable (fun t : Bdy => N.primaryIntegrand z (mark z t)) ν ∧ 0<ν univ ∧
      ∀ w'∈Metric.ball v rad,(∀ t : Bdy,0<sg*N.primaryIntegrand z (mark z t) w') ∧
        0<sg*N.primaryColumn z ν (mark z) w' := by
    obtain ⟨works,read⟩ := price z hz
    let co := (stdOrthonormalBasis ℝ (N.row z).ker).repr.toContinuousLinearEquiv
    obtain ⟨int,mass',col⟩ := purchased_angular_column (N:=N) (hy:=dom hz)
      (metric:=met) (basis:=eb) (source:=source) (cell:=cell) (stem:=stem)
      (opened:=op) (smooth:=sm) (works:=works) metricPos (compact l cell.d)
      (mass l cell.d) geom co r hr hscale 1 zero_lt_one (fun _ => 1) continuous_const (fun _ => zero_lt_one)
    refine ⟨int,mass',?_⟩
    intro w' hw'
    exact col sg w' (fun t => hr.trans (read w' hw' r hr.le le_rfl t.val t.property))
  have yc : y∈Metric.ball y rad := Metric.mem_ball_self hrad
  let O := Metric.ball y rad
  let G := frozen_purchased_angular_field (N:=N) (hy:=dom yc) (metric:=met) (basis:=eb)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=op) (smooth:=sm) (works:=(price y yc).1) metricPos
  let Z := NativeMarkSource 96 cell.d
  let site : Z × Model → Model × Z := fun p => (p.2,offset p.2+r • p.1)
  let W := Prod.snd ⁻¹' O ∩ site ⁻¹' G.guard
  have offsetSmooth : ContDiffOn ℝ ∞ offset O := by
    intro z hz
    exact ((price z hz).1.2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt (N.openDomain.mem_nhds (dom hz)))).contDiffWithinAt
  have reg : ContDiffOn ℝ ∞ site (Prod.snd ⁻¹' O) :=
    contDiffOn_snd.prodMk ((offsetSmooth.comp contDiffOn_snd (fun _ h => h)).add (contDiffOn_fst.const_smul r))
  have openD : IsOpen (Prod.snd ⁻¹' O : Set (Z×Model)) := Metric.isOpen_ball.preimage continuous_snd
  have openW : IsOpen W := reg.continuousOn.isOpen_inter_preimage openD G.isOpen_guard
  have mj := G.unitColumn_smooth.comp (reg.mono (show W⊆Prod.snd ⁻¹' O from inter_subset_left))
    (show MapsTo site W G.guard from fun _ h => h.2)
  have joint (z : Model) (hz : z∈O) (t : Bdy) : (t.val,z)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (price z hz).1
    exact ⟨hz,dom hz,(fiber r hr hscale).1 t.property⟩
  let shader : MaterialHaarField N eb cell.d Bdy O r mark :=
    { anchor:=(y,offset y), frequency:=fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)),
      angular:=G, offset:=offset, offsetSmooth:=offsetSmooth, inside:=fun z hz t => (joint z hz t).2,
      realizes:=by
        intro z hz t
        change N.complexColumnMark z (ξ z t) _ _ (1*nativeGaussianMass (damp z t)*1)=
          N.complexColumnMark z (ξ z t) _ _ (nativeGaussianMass (damp z t))
        simp only [one_mul,mul_one]
        rfl }
  refine ⟨hrad,l,cell.d,mark,(one y yc).2.1,⟨shader⟩,?_,fun z hz => ⟨(one z hz).1,(one z hz).2.2⟩⟩
  apply (compact_parameter_integral_smoothOn ν W openW O Metric.isOpen_ball
    (fun p => G.unitColumn (site p)) mj ((↑) : Bdy→Z) continuous_subtype_val joint).congr
  intro z hz
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have same := G.unitColumn_same (site (t.val,z)) 1 1
    exact same.trans (by simp only [one_mul,one_smul])

section FixedHaarColumns

variable {rr:ℝ}
variable (laws : (t:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart t) j₀ g (originalCutoffBody atlas chart t))→∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (t:«ι»)→(nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart t) j₀ g (originalCutoffBody atlas chart t))→∀ k,Set (NativeMarkSource 96 k))
  (registry : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (fields:=fields) (spray:=spray) j₀ basis₀ chart met eb laws bodies rr)
  {side:Bool} (addr:registry.Address i side)

variable {j₀ basis₀ met eb chart i N laws bodies registry}

local notation "issued" => registry.template i side addr.room
local notation "birth" => (issued).source addr.center.val
local notation "tile" => (issued).cell addr.center
local notation "baseₗ" => (⟨addr.center.val.val.1,addr.room.val.subset addr.center.val.property.1⟩:
  pencilShellAt i)
local notation "rawStem" => (addr.mark,addr.action)


def OriginalTerminalTemplates.Address.haarSheet : pencilShellAt i := baseₗ

def OriginalTerminalTemplates.Address.haarArity : ℕ := (tile).d

theorem OriginalTerminalTemplates.Address.actualNormalBox (y:Model) (v:Vg) (d₁:ℝ)
    (box:addr.Box registry N y v d₁) :
    ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i (laws i) (bodies i) rr (if side then 1 else -1) N y v d₁ := by
  obtain ⟨_,_,scale,fee,openCell,smoothCell,_⟩ := (issued).paid addr.center
  exact ⟨addr.mark,addr.room.val,addr.inCore,registry.margin i side addr.room,addr.action,
    addr.orthogonal,addr.center.val,(issued).covector addr.center.val,birth,tile,
    (issued).source_stress addr.center.val,(issued).source_sign addr.center.val,
    (issued).positive,scale,fee,openCell,smoothCell,box⟩

/-- The angular mark is determined on the whole model by the early indexed
source and cell and the actual material stem. Its translated angular argument
uses the unchanged row and full derivative of the reached chart. -/
def OriginalTerminalTemplates.Address.haarMark (z:Model) (t:bodies i baseₗ (tile).d) : MeanAngularMark n :=
  let jet := frozen_mean_jet N rawStem z
  let node := (jet,(tile).sectionPoint jet+rr • t.val)
  let angle := (birth).chart (1,(tile).angle node)
  let damp := markHessianForm (tile.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  N.complexColumnMark z angle (tile.right node 0) (tile.right node 1) (1*nativeGaussianMass damp*1)

/-- Vary only the angular dilation inside the same selected cell. The
sheet, source measure, section and full material jet remain fixed. -/
def OriginalTerminalTemplates.Address.haarMarkAtScale (scale:ℝ) (z:Model)
    (t:bodies i baseₗ (tile).d) : MeanAngularMark n :=
  let jet := frozen_mean_jet N rawStem z
  let node := (jet,(tile).sectionPoint jet+scale • t.val)
  let angle := (birth).chart (1,(tile).angle node)
  let damp := markHessianForm (tile.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  N.complexColumnMark z angle (tile.right node 0) (tile.right node 1) (1*nativeGaussianMass damp*1)

def OriginalTerminalTemplates.Address.sheetRatioAtShift (z:Model)
    (shift:NativeMarkSource 96 (tile).d) : ℝ :=
  let w:=frozen_mean_jet N rawStem z
  let p:=(w,(tile).sectionPoint w+shift)
  nativePhysicalRatio j₀ met eb (N.row z) (fderiv ℝ N.row z)
    (birth.chart (1,(tile).angle p)) (tile.right p) (tile.left p) (tile.hessian p)

def OriginalTerminalTemplates.Address.physicalPairAtShift (z:Model)
    (shift:NativeMarkSource 96 (tile).d) :=
  let w:=frozen_mean_jet N rawStem z
  let p:=(w,(tile).sectionPoint w+shift)
  (nativePhysicalPair j₀ met eb (N.row z) (fderiv ℝ N.row z)
    (birth.chart (1,(tile).angle p)) (tile.right p) (tile.left p),(tile).hessian p)

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_with_pair_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      (∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
      (∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift) ∧
      ∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.physicalPairAtShift z shift=addr.physicalPairAtShift (registry:=registry) (N:=N) z shift) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  classical
  subst j₀
  intro ν₀ mark₀
  let source := (issued).source addr.center.val
  let cell := (issued).cell addr.center
  let l : pencilShellAt i := baseₗ
  let r := amp
  let sg : ℝ := if side then 1 else -1
  let w := addr.mark
  let T := addr.action
  let law := laws i
  let support := bodies i
  have hr := positiveAmp
  obtain ⟨_,_,paidScale,_,op,sm,_⟩ := (issued).paid addr.center
  have hscale:=within.trans paidScale
  obtain ⟨hrad,dom,price⟩ := box
  let Bdy := support l cell.d
  let ν := compactMaterialHaar Bdy (law l cell.d)
  letI : (law l cell.d).IsAddHaarMeasure := isHaar l cell.d
  letI : CompactSpace Bdy := isCompact_iff_compactSpace.mp (compact l cell.d)
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec Bdy (law l cell.d) (compact l cell.d)).1
  let stem := (w,T)
  let jet := frozen_mean_jet N stem
  let offset := fun z => cell.sectionPoint (jet z)
  let markPoint := fun (z : Model) (t : Bdy) => (jet z,offset z+r • t.val)
  let ξ := fun z (t : Bdy) => source.chart (1,cell.angle (markPoint z t))
  let geom := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun z (t : Bdy) => markHessianForm (cell.hessian (markPoint z t)) geom Complex.imCLM
  let mark := fun z (t : Bdy) => N.complexColumnMark z (ξ z t) (cell.right (markPoint z t) 0)
    (cell.right (markPoint z t) 1) (1*nativeGaussianMass (damp z t)*1)
  have one (z : Model) (hz : z∈Metric.ball y rad) :
      Integrable (fun t : Bdy => N.primaryIntegrand z (mark z t)) ν ∧ 0<ν univ ∧
      ∀ w'∈Metric.ball v rad,(∀ t : Bdy,0<sg*N.primaryIntegrand z (mark z t) w') ∧
        0<sg*N.primaryColumn z ν (mark z) w' := by
    obtain ⟨works,read⟩ := price z hz
    let co := (stdOrthonormalBasis ℝ (N.row z).ker).repr.toContinuousLinearEquiv
    obtain ⟨int,mass',col⟩ := purchased_angular_column (N:=N) (hy:=dom hz)
      (metric:=met) (basis:=eb) (source:=source) (cell:=cell) (stem:=stem)
      (opened:=op) (smooth:=sm) (works:=works) metricPos (compact l cell.d)
      (mass l cell.d) geom co r hr hscale 1 zero_lt_one (fun _ => 1) continuous_const (fun _ => zero_lt_one)
    refine ⟨int,mass',?_⟩
    intro w' hw'
    exact col sg w' (fun t => (issued).positive.trans (read w' hw' r hr.le within t.val t.property))
  have yc : y∈Metric.ball y rad := Metric.mem_ball_self hrad
  let O := Metric.ball y rad
  let G := frozen_purchased_angular_field (N:=N) (hy:=dom yc) (metric:=met) (basis:=eb)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=op) (smooth:=sm) (works:=(price y yc).1) metricPos
  let Z := NativeMarkSource 96 cell.d
  let site : Z × Model → Model × Z := fun p => (p.2,offset p.2+r • p.1)
  let W := Prod.snd ⁻¹' O ∩ site ⁻¹' G.guard
  have offsetSmooth : ContDiffOn ℝ ∞ offset O := by
    intro z hz
    exact ((price z hz).1.2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt (N.openDomain.mem_nhds (dom hz)))).contDiffWithinAt
  have reg : ContDiffOn ℝ ∞ site (Prod.snd ⁻¹' O) :=
    contDiffOn_snd.prodMk ((offsetSmooth.comp contDiffOn_snd (fun _ h => h)).add (contDiffOn_fst.const_smul r))
  have openD : IsOpen (Prod.snd ⁻¹' O : Set (Z×Model)) := Metric.isOpen_ball.preimage continuous_snd
  have openW : IsOpen W := reg.continuousOn.isOpen_inter_preimage openD G.isOpen_guard
  have mj := G.unitColumn_smooth.comp (reg.mono (show W⊆Prod.snd ⁻¹' O from inter_subset_left))
    (show MapsTo site W G.guard from fun _ h => h.2)
  have joint (z : Model) (hz : z∈O) (t : Bdy) : (t.val,z)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (price z hz).1
    exact ⟨hz,dom hz,(fiber r hr hscale).1 t.property⟩
  let shader : MaterialHaarField N eb cell.d Bdy O r mark :=
    { anchor:=(y,offset y), frequency:=fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)),
      angular:=G, offset:=offset, offsetSmooth:=offsetSmooth, inside:=fun z hz t => (joint z hz t).2,
      realizes:=by
        intro z hz t
        change N.complexColumnMark z (ξ z t) _ _ (1*nativeGaussianMass (damp z t)*1)=
          N.complexColumnMark z (ξ z t) _ _ (nativeGaussianMass (damp z t))
        simp only [one_mul,mul_one]
        rfl }
  have reads (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.gaussianParameters z shift=
        jointPhysicalGaussianRaw N.stress met eb birth tile (shift,frozen_mean_host N rawStem z) := by
    simpa only [one_smul] using
      (jointPhysicalGaussianRaw_at_chart N.stress met eb birth tile N z rawStem 1 shift rfl hm).symm
  have ratios (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift := by
    unfold MaterialHaarField.ratioAtShift OriginalTerminalTemplates.Address.sheetRatioAtShift
    dsimp only
    rw [hm] <;> rfl
  have pairs (z:Model) (hm:N.metric z=met) (shift:NativeMarkSource 96 (tile).d) :
      shader.physicalPairAtShift z shift=addr.physicalPairAtShift (registry:=registry) (N:=N) z shift := by
    unfold MaterialHaarField.physicalPairAtShift OriginalTerminalTemplates.Address.physicalPairAtShift
    dsimp only
    rw [hm] <;> rfl
  refine ⟨(one y yc).2.1,⟨shader,reads,ratios,pairs⟩,?_,fun z hz => ⟨(one z hz).1,(one z hz).2.2⟩⟩
  apply (compact_parameter_integral_smoothOn ν W openW O Metric.isOpen_ball
    (fun p => G.unitColumn (site p)) mj ((↑) : Bdy→Z) continuous_subtype_val joint).congr
  intro z hz
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have same := G.unitColumn_same (site (t.val,z)) 1 1
    exact same.trans (by simp only [one_mul,one_smul])

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_and_ratio_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      (∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
      ∀ z:Model,N.metric z=met → ∀shift:NativeMarkSource 96 (tile).d,
        field.ratioAtShift z shift=addr.sheetRatioAtShift (registry:=registry) (N:=N) z shift) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass',⟨field,reads,ratios,_⟩,smooth,signed⟩:=addr.haar_gaussian_field_with_pair_at_scale
    (registry:=registry) (N:=N) metricPos stressEq isHaar compact mass y v rad box amp positiveAmp within
  exact ⟨mass',⟨field,reads,ratios⟩,smooth,signed⟩

theorem OriginalTerminalTemplates.Address.haar_gaussian_field_at_scale
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) (amp:ℝ) (positiveAmp:0<amp) (within:amp≤rr) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMarkAtScale (registry:=registry) (addr:=addr) (N:=N) amp
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) amp mark,
      ∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass',⟨field,reads,_⟩,smooth,signed⟩:=addr.haar_gaussian_field_and_ratio_at_scale
    (registry:=registry) (N:=N) metricPos stressEq isHaar compact mass y v rad box amp positiveAmp within
  exact ⟨mass',⟨field,reads⟩,smooth,signed⟩

theorem OriginalTerminalTemplates.Address.haar_gaussian_field
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMark (registry:=registry) (addr:=addr) (N:=N)
    0<ν univ ∧ (∃ field:MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) rr mark,
      ∀ z:Model,N.metric z=met → ∀ shift:NativeMarkSource 96 (tile).d,
        field.gaussianParameters z shift=
          jointPhysicalGaussianRaw j₀ met eb birth tile (shift,frozen_mean_host N rawStem z)) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  exact addr.haar_gaussian_field_at_scale (registry:=registry) (N:=N) metricPos stressEq
    isHaar compact mass y v rad box rr (issued).positive le_rfl

theorem OriginalTerminalTemplates.Address.haar_field
    (metricPos : ∀ v:Vg,v≠0→0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (y:Model) (v:Vg) (rad:ℝ) (box:addr.Box registry N y v rad) :
    let ν := compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)
    let mark := OriginalTerminalTemplates.Address.haarMark (registry:=registry) (addr:=addr) (N:=N)
    0<ν univ ∧ Nonempty (MaterialHaarField N eb (tile).d (bodies i baseₗ (tile).d) (Metric.ball y rad) rr mark) ∧
    ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
    ∀ z∈Metric.ball y rad,Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
      ∀ w∈Metric.ball v rad,(∀ t,0<(if side then (1:ℝ) else -1)*N.primaryIntegrand z (mark z t) w) ∧
        0<(if side then (1:ℝ) else -1)*N.primaryColumn z ν (mark z) w := by
  obtain ⟨mass₀,⟨field,_⟩,smooth,positive⟩:=addr.haar_gaussian_field (registry:=registry) (N:=N)
    metricPos stressEq isHaar compact mass y v rad box
  exact ⟨mass₀,⟨field⟩,smooth,positive⟩

/-- The unintegrated parameters are the complete stem, row, derivative
and ambient frame. The law and support are fixed at the earlier center. -/
def OriginalTerminalTemplates.Address.jointColumn :=
  jointPhysicalHaarColumn j₀ met eb birth tile rr (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)

theorem OriginalTerminalTemplates.Address.jointColumn_at (z:Model)
    (stress:N.stress=j₀) (metric:N.metric z=met) :
    addr.jointColumn (registry:=registry) ((rawStem,(N.row z,fderiv ℝ N.row z)),N.frame z)=
      N.primaryColumn z (compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d))
        (addr.haarMark (registry:=registry) (N:=N) z) :=
  jointPhysicalHaarColumn_at_chart j₀ met eb birth tile rr (bodies i baseₗ (tile).d)
    (laws i baseₗ (tile).d) N z rawStem stress metric

def OriginalTerminalTemplates.Address.jointColumnAtScale (scale:ℝ) :=
  jointPhysicalHaarColumn j₀ met eb birth tile scale (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d)

theorem OriginalTerminalTemplates.Address.jointColumnAtScale_at (scale:ℝ) (z:Model)
    (stress:N.stress=j₀) (metric:N.metric z=met) :
    addr.jointColumnAtScale (registry:=registry) scale ((rawStem,(N.row z,fderiv ℝ N.row z)),N.frame z)=
      N.primaryColumn z (compactMaterialHaar (bodies i baseₗ (tile).d) (laws i baseₗ (tile).d))
        (addr.haarMarkAtScale (registry:=registry) (N:=N) scale z) :=
  jointPhysicalHaarColumn_at_chart j₀ met eb birth tile scale (bodies i baseₗ (tile).d)
    (laws i baseₗ (tile).d) N z rawStem stress metric

end FixedHaarColumns

theorem ActualNormalBox.haar_column
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(law l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (support l k)) (mass : ∀ l k,0<law l k (support l k))
    (r sg : ℝ) (y : Model) (v : Vg) (rad : ℝ)
    (box : ActualNormalBox (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
      j₀ basis₀ met eb chart i law support r sg N y v rad) :
    0<rad ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→support l k→MeanAngularMark n,
      let ν := compactMaterialHaar (support l k) (law l k)
      0<ν univ ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y rad) ∧
      ∀ z∈Metric.ball y rad,
        Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
        ∀ w∈Metric.ball v rad, (∀ t,0<sg*N.primaryIntegrand z (mark z t) w) ∧
          0<sg*N.primaryColumn z ν (mark z) w := by
  obtain ⟨pos,l,k,mark,mass',_,sm,paid⟩ := ActualNormalBox.haar_column_with_field
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray)
    j₀ basis₀ met eb chart i law support N metricPos stressEq isHaar compact mass r sg y v rad box
  exact ⟨pos,l,k,mark,mass',sm,paid⟩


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

def OriginalTerminalTemplates.Address.nominalJetPair {side:Bool} (a:book.Address i side) :=
  (outputOrbitShape (a.room.val.shape (value₁ i)) (a.mark,a.action),
   outputOrbitJet (a.room.val.jet (jet₁ i)) (a.mark,a.action))


/-- The frequency, imaginary and real Hessians and both ambient ground
vectors of the addressed source at its translated angular argument. -/
def OriginalTerminalTemplates.Address.gaussianRaw {side:Bool} (a:book.Address i side) :=
  let T:=book.template i side a.room
  jointPhysicalGaussianRaw j₀ met eb (T.source a.center.val) (T.cell a.center)

/-- An open domain for differentiating the complete Gaussian at an
address. The translated support remains in the original guard down to
zero angular displacement. -/
theorem OriginalTerminalTemplates.Address.gaussian_guard_domain {side:Bool} (a:book.Address i side) :
    let T:=book.template i side a.room
    let l:=a.haarSheet (registry:=book)
    let cell:=T.cell a.center
    let src:=T.source a.center.val
    let L:=bodies i l cell.d
    let μ:=laws i l cell.d
    let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
        ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
    IsOpen O ∧ IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      (∀ w∈O,Surjective w.2.1 ∧ cell.works j₀ met eb src μ L w) ∧
      ∀ w∈O,∀ scale∈Icc 0 r,∀ θ∈L,(w,cell.sectionPoint w+scale • θ)∈cell.guard := by
  intro T l cell src L μ O
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨_,_,small,_,op,regular,gate⟩:=T.paid a.center
  have opened:IsOpen O:=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp continuous_snd)).inter Metric.isOpen_ball
  have works (w) (hw:w∈O):cell.works j₀ met eb src μ L w:=by
    obtain ⟨move,pair⟩:=max_lt_iff.mp
      (show _root_.Dist.dist w ((a.mark,a.action),a.nominalJetPair book)<r from hw.2)
    obtain ⟨row,jet⟩:=max_lt_iff.mp pair
    have owns:=gate live a.selected w.1 move.le w.2.1
      (clm_norm_sub_le_of_dist_le row.le) w.2.2 (clm_norm_sub_le_of_dist_le jet.le)
    have atStress:‖a.mark.2-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r:=by
      rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 atStress (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  refine ⟨opened,op,regular,fun w hw=>⟨hw.1,works w hw⟩,?_⟩
  intro w hw scale hs θ hθ
  have data:=works w hw
  by_cases zero:scale=0
  · simpa only [zero,zero_smul,add_zero] using data.1
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=data
    exact (fiber scale (lt_of_le_of_ne hs.1 (Ne.symm zero)) (hs.2.trans small)).1 hθ

/-- The ordinary ratio of the addressed physical pencil. The Hessian and both
kernel frames are evaluated at the same translated mark as the Gaussian. -/
def OriginalTerminalTemplates.Address.ordinaryRatio {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut)) (z:Model)
    (radius:ℝ) (t:NativeMarkSource 96 (a.haarArity (registry:=book))) : ℝ :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let w:=frozen_mean_jet N₁ stem z
  let pt:=(w,cell.sectionPoint w+radius • t)
  nativePhysicalRatio j₀ met eb (N₁.row z) (fderiv ℝ N₁.row z)
    ((T.source a.center.val).chart (1,cell.angle pt)) (cell.right pt) (cell.left pt) (cell.hessian pt)

def OriginalTerminalTemplates.Address.ordinaryRatioFee {side:Bool} (a:book.Address i side) : ℝ :=
  let cell:=(book.template i side a.room).cell a.center
  cell.constant * (4*(2*(cell.cutoff:ℝ)+3))

open MeasureTheory Endpoint in
/-- The same native source used by the physical Gaussian controls the excluded
integer ratios for every positive angular radius in the purchased interval. -/
theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure_of_works {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model)
    (works:let T:=book.template i side a.room
           let c:=T.cell a.center
           let key:=a.haarSheet (registry:=book)
           c.works j₀ met eb (T.source a.center.val) (laws i key c.d) (bodies i key c.d)
             (frozen_mean_jet N₁ stem z))
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  intro T cell key K law ratio
  letI : law.IsAddHaarMeasure:=isHaar key cell.d
  let w:=frozen_mean_jet N₁ stem z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=works
  obtain ⟨_,_,fits,constant,_,_,_⟩:=T.paid a.center
  have cpos:0<cell.constant:=constant
  have feePos:0<a.ordinaryRatioFee book:=by
    change 0<cell.constant*(4*(2*(cell.cutoff:ℝ)+3));positivity
  have bound:=((fiber radius positive (small.trans fits)).2 K (compact key cell.d).measurableSet
    Subset.rfl (fun _=>1) 1 (Filter.Eventually.of_forall (fun _=>le_rfl))).2.2 ε₀ nonneg unit
  have estimate: law.restrict K (spectralFailure ratio ε₀)≤
      ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀):=by
    simpa only [MeasureTheory.withDensity_const,ENNReal.coe_one,one_smul,one_mul] using bound
  have prod:ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius):=by
    rw [←ENNReal.ofReal_mul (div_nonneg cpos.le positive.le)]
    congr 1
    change cell.constant/radius*(4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      cell.constant*(4*(2*(cell.cutoff:ℝ)+3))*ε₀/radius
    ring
  refine ⟨feePos,?_⟩
  exact (spectral_failure_bound_of_source_law (compactMaterialHaar K law) (law.restrict K)
    Subtype.val measurable_subtype_coe (compactMaterialHaar_spec K law (compact key cell.d)).2
    ratio ε₀ _ estimate).trans_eq prod

theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model) (hz:z∈N₁.domain)
    (inside:_root_.Dist.dist (frozen_mean_jet N₁ stem z) ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  obtain ⟨_,_,_,raw,_⟩:=a.gaussian_guard_domain book
  exact a.ordinary_ratio_failure_of_works book N₁ stem z
    (raw (frozen_mean_jet N₁ stem z) ⟨N₁.onto z hz,inside⟩).2
    radius positive small isHaar compact ε₀ nonneg unit

/-- The entire joint ball is licensed by the original cell at the live
address. Only surjective rows are used. The stem of a frozen column
may differ from this address inside that ball. -/
theorem OriginalTerminalTemplates.Address.spatial_column_price_at_scale {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumnAtScale (registry:=book) angularScale)
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) := by
  let live: a.room.val.core ×ˢ orthogonalOutputActions ObsOut := ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  let T := book.template i side a.room
  let cell := T.cell a.center
  let src := T.source a.center.val
  let l := a.haarSheet (registry:=book)
  let μ := laws i l cell.d
  let L := bodies i l cell.d
  letI : μ.IsAddHaarMeasure := haar l cell.d
  let Host := (((HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) ×
    ((Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)
  let O:Set Host:=(fun z:Host=>z.1.2.1) ⁻¹' {C | Surjective C} ∩
    Prod.fst ⁻¹' Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
  have op:IsOpen O :=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).inter
      (Metric.isOpen_ball.preimage continuous_fst)
  obtain ⟨_,_,scale,_,og,rg,gate⟩ := T.paid a.center
  have works (z:Host) (hz:z∈O) : cell.works j₀ met eb src μ L z.1 := by
    have hraw : _root_.Dist.dist z.1 ((a.mark,a.action),a.nominalJetPair book)<r := hz.2
    obtain ⟨move,rowJet⟩ := max_lt_iff.mp hraw
    obtain ⟨rowClose,jetClose⟩ := max_lt_iff.mp rowJet
    let owns := gate live a.selected z.1.1 move.le z.1.2.1
      (clm_norm_sub_le_of_dist_le rowClose.le) z.1.2.2
      (clm_norm_sub_le_of_dist_le jetClose.le)
    have stressNear : ‖a.mark.2-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r := by
      rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 stressNear (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  exact jointPhysicalHaarColumn_from_spatial_jet j₀ met eb src cell positive angularScale hscale.1 (hscale.2.trans scale)
    L (compact l cell.d) μ O op og rg (fun _ h=>h.1) works N₁ stem inside
    (fun z hz=>⟨N₁.onto z (inside hz),within z hz⟩) v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price_of_jet {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) :=
  a.spatial_column_price_at_scale book N₁ r ⟨(book.template i side a.room).positive,le_rfl⟩
    positive haar compact stem inside within v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound (J+1) v Z N₁.row R) (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,‖iteratedFDeriv ℝ k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)‖≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R (R/(v:ℝ)))) S)^J) := by
  have first:WeightedJetBound J v Z N₁.row R :=
    ⟨row.1,fun k hk=>row.2 k (hk.trans (Nat.le_succ _))⟩
  exact a.spatial_column_price_of_jet book N₁ positive haar compact stem inside within v J
    R (R/(v:ℝ)) S price hp first (weighted_jet_fderiv N₁.row Z v J row) frame column

/-- All charts, signs, and original ordinary cells use one exponent and
one material sublevel bound before any cubature degree is chosen. The
dimension allowance counts the independent radial coordinate on each
sheet as well as the coordinates of its original angular host. -/
theorem OriginalTerminalTemplates.quadratic_sublevel_inventory
    (haar : ∀ i l k,(laws i l k).IsAddHaarMeasure)
    (windows : ∀ i side room,(book.template i side room).QuadraticWindows) :
    ∃ C ε : ℝ, ∃ m dᵥ : ℕ, 0<C ∧ 0<ε ∧ ε≤1 ∧ 0<m ∧ 0<dᵥ ∧
      ∀ i side room,∀ k : (book.template i side room).centers,
        finrank ℝ (NativeMarkSource 96 ((book.template i side room).cell k).d)+1 ≤ dᵥ ∧
        (book.template i side room).QuadraticCellPrice k C ε m := by
  classical
  let Idx := Σ i : «ι»,Σ side : Bool,Σ room : book.rooms i side,(book.template i side room).centers
  let dim (u : Idx) := finrank ℝ (NativeMarkSource 96
    ((book.template u.1 u.2.1 u.2.2.1).cell u.2.2.2).d)+1
  have buy (u : Idx) := (book.template u.1 u.2.1 u.2.2.1).quadratic_cell_price
    (windows u.1 u.2.1 u.2.2.1) (haar u.1) u.2.2.2
  choose cost threshold order hC hε hm paid using buy
  obtain ⟨δ,hδ,below⟩ := positive_floor_on_finset threshold hε Finset.univ
  let cap := min δ 1
  let price := 1+∑ u : Idx,cost u
  let m := 1+∑ u : Idx,order u
  let dᵥ := 1+∑ u : Idx,dim u
  have total : 0≤∑ u : Idx,cost u := Finset.sum_nonneg fun u _ => (hC u).le
  refine ⟨price,cap,m,dᵥ,by dsimp [price]; linarith,lt_min hδ one_pos,min_le_right _ _,
    by dsimp [m]; omega,by dsimp [dᵥ]; omega,?_⟩
  intro i side room k
  let u : Idx := ⟨i,side,room,k⟩
  have boundDim : dim u≤∑ v : Idx,dim v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundOrd : order u≤∑ v : Idx,order v := Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
  have boundCost : cost u≤∑ v : Idx,cost v := Finset.single_le_sum (fun v _ => (hC v).le) (Finset.mem_univ u)
  refine ⟨(show dim u≤dᵥ by dsimp [dᵥ]; omega),?_⟩
  apply (paid u).weaken (hm u) (hC u).le (by dsimp [price]; linarith)
    ((min_le_left δ 1).trans (below u (Finset.mem_univ u))) (min_le_right δ 1)
  dsimp [m]
  omega

/-- All pairs of the original finite directional charts share a single
positive determinant coefficient floor. An empty index set requires no
choice of a particular sheet. Each first sheet keeps its kernel basis
as the second chart varies. -/
theorem OriginalTerminalTemplates.registered_hessian_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∃κ>0,∀u v:Idx,(templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
          ((templ v).source v.2.2.2.val).chart κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices (windows _ _ _) u.2.2.2
  choose β rows price using buy
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨β,rows,κ,hκ,fun u v=>(paid (u,v)).weaken (sub (u,v) (Finset.mem_univ _))⟩

/-- Fix the original row and covector bases once, before taking the
bounds on the changes of material chart. Only the actual inverse norm
of the second covector change enters the common floor. -/
theorem OriginalTerminalTemplates.registered_hessian_transport_inventory
    (windows:∀i side room,(book.template i side room).QuadraticWindows) :
    let Idx:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rows:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
        ∀A:ℝ,0≤A→∃κ>0,∀u v:Idx,∀L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model,
          ‖L.symm.toContinuousLinearMap‖≤A →
          (templ u).RegisteredHessianPrice u.2.2.2 (β u) (rows u)
            (((templ v).source v.2.2.2.val).chart.trans L) κ := by
  classical
  intro Idx templ
  have buy (u:Idx) := (templ u).registered_hessian_prices_transport (windows _ _ _) u.2.2.2
  choose β rows price using buy
  refine ⟨β,rows,?_⟩
  intro A nonneg
  have pair (uv:Idx×Idx) := price uv.1 ((templ uv.2).source uv.2.2.2.2.val).chart A nonneg
  choose fee positive paid using pair
  obtain ⟨κ,hκ,sub⟩:=positive_floor_on_finset fee positive Finset.univ
  exact ⟨κ,hκ,fun u v L hL=>(paid (u,v) L hL).weaken (sub (u,v) (Finset.mem_univ _))⟩

/-- This price concerns derivatives in all joint parameters. It holds for
every allowed late stem even when several stems have the same early index. -/
def OriginalTerminalTemplates.JointHaarPrice (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) : Prop :=
  ∀ i side (a:book.Address i side),∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤framePrice →
      let col := a.jointColumn (registry:=book)
      let at₁ := (((a.mark,a.action),(row,jet)),frame)
      ‖col at₁‖≤price ∧ ∀ k≤J,‖iteratedFDeriv ℝ k col at₁‖≤price

/-- A single aperture or all the positive apertures in its original window. -/
def MaterialAngularScales (select : Bool) (r : ℝ) (test : ℝ→Prop) : Prop :=
  match select with
  | false => test r
  | true => ∀ a∈Ioc 0 r,test a

theorem MaterialAngularScales.prove {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (hr:0<r) (run:∀ a∈Ioc 0 r,(select=false → a=r) → test a) :
    MaterialAngularScales select r test := by
  cases select with
  | false => exact run r ⟨hr,le_rfl⟩ (fun _=>rfl)
  | true => exact fun a ha=>run a ha (by simp)

theorem MaterialAngularScales.take {select:Bool} {r:ℝ} {test:ℝ→Prop}
    (paid:MaterialAngularScales select r test) (a:ℝ) (ha:a∈Ioc 0 r)
    (fixed:select=false → a=r) : test a := by
  cases select with
  | false => simpa only [fixed rfl] using paid
  | true => exact paid a ha

/-- A minimum over the finite original chart, sign and room labels fixes
the perturbation tolerance before any terminal frame is chosen. The
sum of the finite positive prices bounds each column separately. -/
def OriginalTerminalTemplates.WholeHaarPrice (δ₁ framePrice:ℝ) (J:ℕ) (price:ℝ) (angularScale:ℝ:=r) : Prop :=
  ∀ i side (a:book.Address i side),∀ stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut),
    _root_.Dist.dist stem (a.mark,a.action)≤δ₁ → ∀ (row:Vg→L[ℝ]ObsOut) (jet:Model→L[ℝ]Vg→L[ℝ]ObsOut),
    _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₁ →
    ∀ frame:ObsOut→L[ℝ]Target,‖frame‖≤framePrice →
      let col := a.jointColumnAtScale (registry:=book) angularScale
      let at₁ := ((stem,(row,jet)),frame)
      ‖col at₁‖≤price ∧ ∀ k≤J,‖iteratedFDeriv ℝ k col at₁‖≤price

theorem OriginalTerminalTemplates.whole_haar_prices (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
  classical
  let I := Σ i:«ι»,Σ s:Bool,book.rooms i s
  have each (j:I) := (book.template j.1 j.2.1 j.2.2).joint_haar_prices positive (cp j.1)
    (ca j.1) (haar j.1) (compact j.1) r hr le_rfl framePrice
  choose δ₀ pos₀ small₀ cost using each
  obtain ⟨b,posB,smallB⟩ := positive_floor_on_finset δ₀ pos₀ Finset.univ
  let δ₁ := min r b
  have prices (J:ℕ) : ∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
    choose p hp bounds using fun j:I=>cost j J
    let total := ∑ j:I,p j
    have nonneg : 0≤total := Finset.sum_nonneg (fun j _=>(hp j).le)
    have common (j:I) : p j≤1+total :=
      (Finset.single_le_sum (fun k _=>(hp k).le) (Finset.mem_univ j)).trans (by linarith)
    refine ⟨1+total,by linarith,?_⟩
    intro i side a stem move row jet «near» frame capped
    let j:I := ⟨i,side,a.room⟩
    let p₀ : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have fits : _root_.Dist.dist (row,jet) (a.nominalJetPair book)≤δ₀ j :=
      «near».trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)))
    have distRaw : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤δ₀ j :=
      max_le (move.trans ((min_le_right _ _).trans (smallB j (Finset.mem_univ j)) )) fits
    have bound := bounds j a.center p₀ a.selected (stem,(row,jet)) distRaw frame capped
    exact ⟨bound.1.trans (common j),fun k hk=>(bound.2 k hk).trans (common j)⟩
  obtain ⟨M₀,positiveM,atZero⟩ := prices 0
  exact ⟨δ₁,lt_min hr posB,min_le_left _ _,M₀,positiveM,atZero,prices⟩


theorem OriginalTerminalTemplates.joint_haar_prices (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn (value₁ i) (pencilShellAt i))
    (ca:∀ i,ContinuousOn (jet₁ i) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,book.JointHaarPrice δ₁ framePrice 0 M₀ ∧
      ∀ J:ℕ,∃ M₁>0,book.JointHaarPrice δ₁ framePrice J M₁ := by
  obtain ⟨δ₁,hδ,small,M₀,positiveM,atZero,all⟩ :=
    book.whole_haar_prices hr positive cp ca haar compact framePrice
  have fixed {J:ℕ} {C:ℝ} (p:book.WholeHaarPrice δ₁ framePrice J C) :
      book.JointHaarPrice δ₁ framePrice J C :=
    fun i side a=>p i side a (a.mark,a.action) (by simpa using hδ.le)
  refine ⟨δ₁,hδ,small,M₀,positiveM,fixed atZero,?_⟩
  intro J
  obtain ⟨p,hp,bounds⟩ := all J
  exact ⟨p,hp,fixed bounds⟩

theorem OriginalTerminalTemplates.original_joint_haar_prices (hr:0<r)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (framePrice:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,book.JointHaarPrice δ₁ framePrice 0 M₀ ∧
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
  exact book.joint_haar_prices hr positive (fun i=>(data i).2.2.1)
    (fun i=>(data i).2.2.2.1) haar compact framePrice

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

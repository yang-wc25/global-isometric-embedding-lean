import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWindowData

/-! Support margins for the actual stress window. -/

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


theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.physical_margin
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (z:Model) (hz:z∈W.domain) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
    ∃ j,γ≤ inner ℝ (P.vector z j) u := by
  let slots:=menu.slots anchors hx stamp kernel frames
  let a:=slots.symm ⟨0,P.positiveCount⟩
  obtain ⟨j,h⟩:=W.margin z hz a u unit
  refine ⟨slots j,?_⟩
  simpa only [(P.templateRaw_columns slots z (W.subset hz) a j).2.1] using h

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.signed_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (positive:0<γ) (z:Model) (hz:z∈W.domain) : (P.menu z (W.subset hz)).Signed := by
  intro u hu
  have hn:0<‖u‖:=norm_pos_iff.mpr hu
  let v:=‖u‖⁻¹ • u
  have hv:‖v‖=1:=by
    change ‖‖u‖⁻¹ • u‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨j,hj⟩:=W.physical_margin anchors hx stamp kernel frames z hz v hv
  have h:0<‖u‖⁻¹*inner ℝ (P.vector z j) u:=by
    simpa only [v,real_inner_smul_right] using positive.trans_le hj
  refine ⟨j,?_⟩
  rw [←P.vector_eq z (W.subset hz) j]
  by_contra! neg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) neg)) h

/-- The Riesz read of an original unit stress is bounded below in the fixed
chart coordinates, uniformly over the original cutoff atlas. -/
theorem original_cutoff_stress_dual_price (b : Basis (Fin n) ℝ Model)
    (tensor : Vg≃ₗ[ℝ]SymmetricSquare Model) (metric : Vg≃L[ℝ]StrongDual ℝ Vg)
    (chart₀ : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart₀ i))
    (positive : ∀ v:Vg,v≠0→0<metric v v) :
    ∃ c>0,∀ i x, x∈originalCutoffBody atlas chart₀ i →
      ∀ hx':x∈(extChartAt IM (chart₀ i)).source,∀ v:Vg,
        let Q:=(originalChartTensorEquiv tensor hx').symm v
        stressMetricForm g x Q Q=1 → c*‖v‖≤metric v v := by
  classical
  obtain ⟨K,compact,gap,gapPos,away,collect⟩ :=
    original_cutoff_unit_stress_compact (atlas:=atlas) (g:=g) b tensor chart₀ charts
  let ratio:=fun v:Vg=>metric v v/max 1 ‖v‖
  have denom (v:Vg) : 0<max 1 ‖v‖ := zero_lt_one.trans_le (le_max_left _ _)
  have continuous : Continuous ratio :=
    (metric.continuous.clm_apply continuous_id).div (continuous_const.max continuous_norm)
      (fun v=>(denom v).ne')
  have bound : ∃ c>0,∀ v∈K,c≤ratio v := by
    by_cases nonempty:K.Nonempty
    · obtain ⟨v,hv,minimum⟩:=compact.exists_isMinOn nonempty continuous.continuousOn
      have vn:v≠0:=norm_pos_iff.mp (gapPos.trans_le (away v hv))
      exact ⟨ratio v,div_pos (positive v vn) (denom v),fun _ h=>minimum h⟩
    · exact ⟨1,zero_lt_one,fun v h=>(nonempty ⟨v,h⟩).elim⟩
  obtain ⟨c,hc,fee⟩:=bound
  refine ⟨c,hc,?_⟩
  intro i x member hx' v Q unit
  have hv:v∈K:=collect i x member v unit
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans
    ((le_div_iff₀ (denom v)).mp (fee v hv))

/-- The coordinate margin reads the actual integrated covector on each true
kernel. The coordinates are the center's orthogonal projection followed by
its fixed isometry. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.integral_of_riesz_floor
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (z:Model) (hz:z∈W.domain) (v:Vg) (null:v∈(N.row z).ker) (nz:v≠0)
    (c:ℝ) (cpos:0<c) (γpos:0≤γ) (lower:c*‖v‖≤N.metric z v v) :
    ∃ j:Fin P.count,γ*c≤N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
  let K:=(N.row z).ker
  let q':K:=⟨v,null⟩
  let A:=P.menu z (W.subset hz)
  let B:K→L[ℝ]StrongDual ℝ K:=
    ((N.metric z).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  let dual:=(B q').comp A.coordinates.symm.toContinuousLinearMap
  let sharp:CriticalEmbedding.E A.dim≃ₗᵢ[ℝ]StrongDual ℝ (CriticalEmbedding.E A.dim):=
    InnerProductSpace.toDual ℝ _
  let u:=sharp.symm dual
  have read (w:K) : inner ℝ (A.coordinates w) u=N.metric z (w:Vg) v := by
    calc
      _=inner ℝ u (A.coordinates w):=real_inner_comm _ _
      _=dual (A.coordinates w):=congrArg
        (fun T:StrongDual ℝ (CriticalEmbedding.E A.dim)=>T (A.coordinates w)) (sharp.apply_symm_apply dual)
      _=_:=by
        change N.metric z (A.coordinates.symm (A.coordinates w):K) v=_
        rw [A.coordinates.symm_apply_apply]
  have basisNorm (w:(N.row y).ker) : ‖P.coordinates w‖=‖w‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (menu.coordinates_norm (P.coordinates w)).symm
  have contraction (w:K) : ‖A.coordinates w‖≤‖(w:Vg)‖ := by
    change ‖P.coordinates ((P.graph.fiberEquiv z (P.inGraph (W.subset hz))).symm w)‖≤_
    rw [basisNorm,←P.graph.coordinates_eq z (P.inGraph (W.subset hz)) w,menu.center_projection]
    exact (N.row y).ker.norm_orthogonalProjectionOnto_apply_le _
  have vn:=norm_pos_iff.mpr nz
  have compare:c*‖v‖≤‖u‖*‖v‖ := by
    calc
      _≤N.metric z v v:=lower
      _=inner ℝ (A.coordinates q') u:=(read q').symm
      _≤‖A.coordinates q'‖*‖u‖:=real_inner_le_norm _ _
      _≤‖(q':Vg)‖*‖u‖:=mul_le_mul_of_nonneg_right (contraction q') (norm_nonneg _)
      _=‖u‖*‖v‖:=mul_comm _ _
  have uc:c≤‖u‖:=le_of_not_gt (fun contrary=>compare.not_gt (mul_lt_mul_of_pos_right contrary vn))
  have un:=cpos.trans_le uc
  obtain ⟨j,hj⟩:=W.physical_margin anchors hx stamp kernel frames z hz (‖u‖⁻¹ • u)
    (norm_smul_inv_norm (norm_pos_iff.mp un))
  have div:γ≤ inner ℝ (P.vector z j) u/‖u‖ := by
    simpa only [real_inner_smul_right,div_eq_mul_inv,mul_comm] using hj
  have rhs:inner ℝ (P.vector z j) u=N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
    rw [P.vector_eq z (W.subset hz) j]
    change inner ℝ (A.coordinates (N.projectMean z (P.inDomain (W.subset hz)) (A.column j))) u=_
    rw [read]
    have trueRead:=projected_mean_kernel_read (N:=N) (y:=z) (hy:=P.inDomain (W.subset hz)) (A.column j) q'
    exact trueRead.trans (congrArg (fun T:StrongDual ℝ Vg=>T v) (P.menu_column z (W.subset hz) j))
  exact ⟨j,((mul_le_mul_of_nonneg_left uc γpos).trans ((le_div_iff₀ un).mp div)).trans_eq rhs⟩

/-- A single prescribed-norm margin serves all true correction kernels on the
whole native window. The original point of each test is the inverse of the
actual scaled chart at that window point. -/
theorem OriginalTerminalTemplates.Anchors.original_window_stress_margins
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (positive : ∀ v:Vg,v≠0→0<met v v) (γ:ℝ) (γpos:0<γ) :
    ∃ κ>0,∀ (centers:«ι»→Model) (s:Installation.FiniteInstallationFamily.Scale) (small:(s:ℝ)≤1) (i:«ι»),
      let e:=(TransferAtlas.ofBufferedScalarAtlas atlas centers s small).chart i
      ∀ (xm:M) (hx':xm∈(extChartAt IM (chart i)).source)
        (mark:HeldChartMark Model (n/20)) (K:Set (Old xm))
        (bases:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
        (Fbar:M→Target) (σ:ℝ) (N₁:NormalMeanChart Vg qFrame Fbar e σ) (y:Model)
        (P:MaterialHaarRoom (laws i) (bodies i) N₁ y) (menu:anchors.HaarMenu hx' mark K bases P)
        (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper rawCost:ℝ)
        (W:menu.TemplateWindow anchors hx' mark K bases nominal upper rawCost γ),
        N₁.metric=(fun _=>met) → W.domain⊆atlas.observationSet centers s i →
        ∀ z∈W.domain,∃ hz':e.symm z∈(extChartAt IM (chart i)).source,
        ∀ Q:Old (e.symm z),Q≠0 →
          let χ:=originalChartTensorEquiv j₀ hz'
          χ Q∈(N₁.row z).ker →
          let size:=Real.sqrt (stressMetricForm g (e.symm z) Q Q)
          ∃ j k : Fin P.count,κ*size<N₁.primaryColumn z (P.sheetLaw j) (P.mark j z) (χ Q) ∧
            N₁.primaryColumn z (P.sheetLaw k) (P.mark k z) (χ Q)< -(κ*size) := by
  obtain ⟨c,cpos,read⟩:=original_cutoff_stress_dual_price (atlas:=atlas) (g:=g)
    basis₀ j₀ met chart charts positive
  have floorPos:=mul_pos γpos cpos
  refine ⟨γ*c/2,half_pos floorPos,?_⟩
  intro centers s small i e xm hx' mark K bases Fbar σ N₁ y P menu nominal upper rawCost W metric observed z hz
  let point:=centers i+(s:ℝ) • z
  have obs:=observed hz
  have cut:point∈tsupport (atlas.cutoff i):=by
    change z∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) s) at obs
    rwa [nativeOuterCutoff_tsupport] at obs
  have back:(extChartAt IM (chart i)).symm point=e.symm z:=by
    change (extChartAt IM (chart i)).symm point=(atlas.chart i).symm point
    exact (congrArg (fun a:PartialEquiv M Model=>a.symm point) (charts i)).symm
  have member:e.symm z∈originalCutoffBody atlas chart i:=⟨point,cut,back⟩
  have support:tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  have here:=originalCutoffBody_source atlas chart i support member
  refine ⟨here,?_⟩
  intro Q nonzero χ null size
  let q':=prescribedStressDirection g (e.symm z) Q
  let v:=χ q'
  obtain ⟨sizePos,mulQ,inside,unit⟩:=prescribedStressDirection_kernel_unit j₀ here g Q nonzero (N₁.row z) null
  have scaled:size • v=χ Q:=((χ.map_smul size q').symm).trans (congrArg χ mulQ)
  have live:v≠0:=by
    intro h
    have vanish:χ Q=0:=by rw [←scaled,h,smul_zero]
    exact nonzero (χ.injective (vanish.trans (map_zero χ).symm))
  have dual:c*‖v‖≤N₁.metric z v v:=by
    rw [metric]
    apply read i (e.symm z) member here
    simpa only [v,q',χ,LinearEquiv.symm_apply_apply] using unit
  have dualNeg:c*‖-v‖≤N₁.metric z (-v) (-v):=by
    simpa only [norm_neg,map_neg,_root_.neg_apply,neg_neg] using dual
  obtain ⟨j,hj⟩:=W.integral_of_riesz_floor anchors hx' mark K bases z hz v inside live c cpos γpos.le dual
  obtain ⟨k,hk⟩:=W.integral_of_riesz_floor anchors hx' mark K bases z hz (-v)
    ((N₁.row z).ker.neg_mem inside) (neg_ne_zero.mpr live) c cpos γpos.le dualNeg
  let column:=fun j:Fin P.count=>N₁.primaryColumn z (P.sheetLaw j) (P.mark j z)
  have scaledCol (l:Fin P.count) : column l (χ Q)=size*column l v:=by
    rw [←scaled,map_smul,smul_eq_mul]
  have plus:γ*c/2<column j v:=(half_lt_self floorPos).trans_le hj
  have minus:column k v< -(γ*c/2):=by
    change γ*c≤column k (-v) at hk
    rw [map_neg] at hk
    linarith only [hk,floorPos]
  refine ⟨j,k,?_,?_⟩
  · change (γ*c/2)*size<column j (χ Q)
    rw [scaledCol,mul_comm (γ*c/2) size]
    exact mul_lt_mul_of_pos_left plus sizePos
  · change column k (χ Q)< -((γ*c/2)*size)
    rw [scaledCol,mul_comm (γ*c/2) size,←mul_neg]
    exact mul_lt_mul_of_pos_left minus sizePos

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

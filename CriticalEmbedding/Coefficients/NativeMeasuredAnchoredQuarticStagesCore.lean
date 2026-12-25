import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuarticIter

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
/-- Price the reached Gaussian fields for all correction stages on one
refined tail. Only the entry test at the installed first amplitude remains. -/
theorem OriginalTerminalTemplates.Anchors.quartic_material_iterations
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
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity) :
    anchors.QuarticMaterialStages (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      smoothFout requestCaps guard gpos starts L α₀ tol flight := by
  classical
  have hFirst :=
    anchors.first_gaussian_material_from_prepaid_bounds (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass cash tol ht within
  exact Exists.elim hFirst fun physical h1 =>
    Exists.elim h1.2.2 fun γ h2 =>
      Exists.elim h2.2.2 fun M₀ h3 =>
        Exists.elim h3.2.2 fun K₀ h4 =>
          Exists.elim h4.2 fun K₁ h5 =>
            Exists.elim h5.2 fun price h6 =>
              Exists.elim h6.2.2 fun «λ» h7 =>
                Exists.elim h7.2 fun gaussianValue h8 =>
                  Exists.elim h8.2.2 fun scalar h9 =>
                    Exists.elim h9.2 fun angularCap h10 =>
                      Exists.elim h10.2 fun η h11 =>
                        Exists.elim h11.2.2.2 fun Kfast h12 => by
                          have hγ := h2.1
                          have hlam := h7.1
                          have hg := h8.1
                          have hscl := h9.1
                          have buy := h12.2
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
                          exact Exists.elim hSucc fun slot hSlot =>
                            have member := hSlot.1
                            have windows := hSlot.2
                            ⟨γ, hγ, max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1,
                              «λ», hlam, gaussianValue, hg, scalar, hscl, slow, jointCost, unit, entry,
                              fun j => ⟨entryPos j, (evaluation j).1⟩, slot, member, by
                                intro centers
                                exact Exists.elim (windows centers) fun small hSm =>
                                  Exists.elim hSm fun budget hBud =>
                                    ⟨small, budget, hBud.1, hBud.2.1, hBud.2.2.1, hBud.2.2.2.1, by
                                      intro xm
                                      exact Exists.elim (hBud.2.2.2.2 xm) fun y hY =>
                                        Exists.elim hY.2.2 fun hx atState =>
                                          ⟨y, hY.1, hx, by
                                            intro stage state standard h₀ tail low initial
                                            let a := slot xm
                                            let i := rooms.chart a
                                            have hSt := atState stage state standard h₀ tail low
                                            have capped := hSt.1
                                            have source := hSt.2.1
                                            have ranked := hSt.2.2.1
                                            have «near» := hSt.2.2.2
                                            have below : state.amplitude ≤ entry stage := by
                                              by_cases zero : stage = 0
                                              · simpa only [zero] using initial zero
                                              · simpa only [if_neg zero] using capped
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
                                            have supply := (evaluation stage).2.choose_spec.choose_spec.2 a (member xm).1 centers
                                              (starts i (centers i)) small state guard standard source (ordinary.prices stage).2.1 below
                                              receipts.2 receipts.1 y hY.2.1 xm hx target inverse ranked.2 «near»
                                            exact ⟨source, ranked, «near», fun par band loss bandOK lossPos lossBound =>
                                              Exists.elim (supply par band loss bandOK lossPos lossBound) fun ht hN =>
                                                Exists.elim hN fun N hA =>
                                                  Exists.elim hA.2.2.2.2.2 fun P hP =>
                                                    Exists.elim hP.2.2.2 fun menu hMenu =>
                                                      Exists.elim hMenu.2 fun W hW =>
                                                        ⟨ht, N, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, P, hP.1, hP.2.1, hP.2.2.1,
                                                          menu, hMenu.1, W, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
                                                          fun win slopePos slopeOne fine finePos fineBound phase wave =>
                                                            hW.2.2.2.2.2.2 win slopePos slopeOne fine finePos fineBound phase wave (ordinary.prices stage).1⟩⟩
                                          ⟩
                                    ⟩
                            ⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- One installed iteration, with its first material quote and the prices of all
successive stages. The tail may shrink, whereas its first amplitude is preserved. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStagesSelectingWithRowPrices
    (keepRows : Bool) (rowCost inverseCost : ℕ → ℝ)
    (useAngle:ℕ→ℝ→(ℝ→Prop)→Prop) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
    let J₀:=quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R₀:=max 1 (tol+quote.Kfast+quote.η)
    let host₀:=max (max anchors.stemBudget (max R₀ R₀)) 2
    let slow₀:=max ((J₀.factorial:ℝ)*quote.pJ*(1+((J₀:ℝ)+1)*host₀)^J₀)
      (max (‖met.symm.toContinuousLinearMap‖*((J₀.factorial:ℝ)*quote.K*(1+((J₀:ℝ)+1)*R₀)^J₀)) 1)
    let joint₀:=(J₀.factorial:ℝ)*quote.jointFee*
      (1+((J₀:ℝ)+1)*max (r*max quote.angularCap 1) host₀)^J₀
    let valueBound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
    ∃ slow jointCost:ℕ→ℝ,∃ unit:ℕ→ℝ≥0,
      slow 0=slow₀ ∧ jointCost 0=joint₀ ∧ unit 0=quote.unit ∧
      (∀ j,1≤slow j) ∧
      ∃ slot:M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
      ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
        (∀ j,0<budget j ∧ budget j≤requestCaps j) ∧ budget 0=requestCaps 0 ∧
        installedQuarticAmplitude atlas blocks budget guard gpos=
          installedQuarticAmplitude atlas blocks requestCaps guard gpos ∧
        EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard gpos ∧
        ∀ xm:M,∃ y:Model,let a:=slot xm
        let i:=rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i xm ∧
        ∃ hx:xm∈(extChartAt IM (chart i)).source,∀ stage (state:State),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos →
        state.amplitude≤finiteExitCap atlas blocks budget guard gpos stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        let J:=quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
          (0:Fin 2).castSucc+3
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
        let e := native.chart i
        let β := state.width*state.amplitude^(blocks.block stage).ε
        let σ := (terminalWidth:ℝ)*αt
        let Fn := installedPosition Fout state.position σ
        let Din := originalTransferDemand g Fn σ state.amplitude
        let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
          native.cutoff state.position Din
        let Fbar := installedPosition Fout pair.1 σ
        let w₀ := funded i (centers i) (starts i (centers i))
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
          (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers (starts i (centers i)) small stage state
        let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ i a (centers i) y
        let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
        (Surjective (field y) ∧ OriginalTrueKernelNodes
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
          (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
          (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx
          (field y) (fderiv ℝ field y)) ∧
        _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol ∧
        ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
          (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → materialWindowLoss interpolation par band loss →
          useAngle stage state.amplitude fun angularScale =>
          let exponent:=band-2*par.β-2*loss
          let t:=(1+flight stage)*Real.sqrt (state.amplitude^exponent)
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
                  valueBound (γ/2),
                  Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                  W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                  MaterialEstimateWithRows keepRows (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                    WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) (slow stage))
                    (PurchasedNormalRowBounds N met J W.domain t (rowCost stage) (inverseCost stage) ∧
                      menu.RegisteredRawWindow anchors hx _ _ _) ∧
                  P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                  (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                    P.JointCoefficientPrice J bslow Z (jointCost stage)) ∧
                  (∀ (degree m:ℕ) (price coord:ℝ),book.GaussianJets δ₁ 3 (degree+1+m) price →
                    1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
                    ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
                    (∀ j:Fin P.count,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
                    P.FrozenMomentResponses degree m price coord ∧ P.FrozenAngularJets (degree+1+m) price) ∧
                  ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                    (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                    (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),

                    let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                      smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                    let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                      Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (unit stage:ℝ) true

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStagesSelectingWithOrders
    (useAngle:ℕ→ℝ→(ℝ→Prop)→Prop) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
  quote.QuarticStagesSelectingWithRowPrices (keepRows:=false) (rowCost:=fun _=>0) (inverseCost:=fun _=>0)
    (useAngle:=useAngle) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout requestCaps guard gpos starts L α₀ flight

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStagesWithOrders
    (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
  quote.QuarticStagesSelectingWithOrders (useAngle:=fun _ _=>MaterialAngularScales sampleAll r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
  quote.QuarticStagesSelectingWithOrders (useAngle:=fun _ _=>MaterialAngularScales true r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStagesAtAngularRadiusWithOrders
    (angularAt:ℕ→ℝ→ℝ) (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
  quote.QuarticStagesSelectingWithOrders (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.row_prices_at_angular_radius
    (rowCost inverseCost : ℕ → ℝ)
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ)
    (paid:quote.QuarticStagesSelectingWithRowPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun _ _=>MaterialAngularScales true r) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight)
    (angularAt:ℕ→ℝ→ℝ) (within:∀ j:ℕ,∀ h:ℝ,0<h →
      h≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos → angularAt j h∈Ioc 0 r) :
    quote.QuarticStagesSelectingWithRowPrices (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight := by
  exact Exists.elim paid fun slow h1 =>
    Exists.elim h1 fun joint h2 =>
      Exists.elim h2 fun unit h3 =>
        Exists.elim h3.2.2.2.2 fun slot h4 =>
          ⟨slow, joint, unit, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, slot, h4.1, fun center =>
            Exists.elim (h4.2 center) fun small h5 =>
              Exists.elim h5 fun budget h6 =>
                ⟨small, budget, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, fun x =>
                  Exists.elim (h6.2.2.2.2 x) fun y h7 =>
                    Exists.elim h7.2 fun hx stateAt =>
                      ⟨y, h7.1, hx, fun stage state standard amplitude cap low =>
                        let h8 := stateAt stage state standard amplitude cap low
                        ⟨h8.1, h8.2.1, h8.2.2.1, fun par band loss hb hl window =>
                          h8.2.2.2 par band loss hb hl window (angularAt stage state.amplitude)
                            (within stage state.amplitude state.positive amplitude)⟩⟩⟩⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
    (grades : PaidMaterialGrades n) (interpolation : Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ)
    (paid:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight)
    (angularAt:ℕ→ℝ→ℝ) (within:∀ j:ℕ,∀ h:ℝ,0<h →
      h≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos → angularAt j h∈Ioc 0 r) :
    quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    smoothFout requestCaps guard gpos starts L α₀ flight := by
  exact Exists.elim paid fun slow h1 =>
    Exists.elim h1 fun joint h2 =>
      Exists.elim h2 fun unit h3 =>
        Exists.elim h3.2.2.2.2 fun slot h4 =>
          ⟨slow, joint, unit, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, slot, h4.1, fun center =>
            Exists.elim (h4.2 center) fun small h5 =>
              Exists.elim h5 fun budget h6 =>
                ⟨small, budget, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, fun x =>
                  Exists.elim (h6.2.2.2.2 x) fun y h7 =>
                    Exists.elim h7.2 fun hx stateAt =>
                      ⟨y, h7.1, hx, fun stage state standard amplitude cap low =>
                        let h8 := stateAt stage state standard amplitude cap low
                        ⟨h8.1, h8.2.1, h8.2.2.1, fun par band loss hb hl window =>
                          h8.2.2.2 par band loss hb hl window (angularAt stage state.amplitude)
                            (within stage state.amplitude state.positive amplitude)⟩⟩⟩⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.QuarticStages
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (requestCaps:ℕ→ℝ)
    (guard:ℝ) (gpos:0<guard) (starts:«ι»→Model→Local) (L α₀:ℝ) (flight:ℕ→ℝ) : Prop :=
    let J₀:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R₀:=max 1 (tol+quote.Kfast+quote.η)
    let host₀:=max (max anchors.stemBudget (max R₀ R₀)) 2
    let slow₀:=max ((J₀.factorial:ℝ)*quote.pJ*(1+((J₀:ℝ)+1)*host₀)^J₀)
      (max (‖met.symm.toContinuousLinearMap‖*((J₀.factorial:ℝ)*quote.K*(1+((J₀:ℝ)+1)*R₀)^J₀)) 1)
    let joint₀:=(J₀.factorial:ℝ)*quote.jointFee*
      (1+((J₀:ℝ)+1)*max (r*max quote.angularCap 1) host₀)^J₀
    let valueBound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
    ∃ slow jointCost:ℕ→ℝ,∃ unit:ℕ→ℝ≥0,
      slow 0=slow₀ ∧ jointCost 0=joint₀ ∧ unit 0=quote.unit ∧
      (∀ j,1≤slow j) ∧
      ∃ slot:M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
      ∀ centers:«ι»→Model,∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
        (∀ j,0<budget j ∧ budget j≤requestCaps j) ∧ budget 0=requestCaps 0 ∧
        installedQuarticAmplitude atlas blocks budget guard gpos=
          installedQuarticAmplitude atlas blocks requestCaps guard gpos ∧
        EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard gpos ∧
        ∀ xm:M,∃ y:Model,let a:=slot xm
        let i:=rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i xm ∧
        ∃ hx:xm∈(extChartAt IM (chart i)).source,∀ stage (state:State),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard gpos →
        state.amplitude≤finiteExitCap atlas blocks budget guard gpos stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        let J:=quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
          (0:Fin 2).castSucc+3
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
        let e := native.chart i
        let β := state.width*state.amplitude^(blocks.block stage).ε
        let σ := (terminalWidth:ℝ)*αt
        let Fn := installedPosition Fout state.position σ
        let Din := originalTransferDemand g Fn σ state.amplitude
        let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
          native.cutoff state.position Din
        let Fbar := installedPosition Fout pair.1 σ
        let w₀ := funded i (centers i) (starts i (centers i))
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
          (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers (starts i (centers i)) small stage state
        let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ i a (centers i) y
        let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
          (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
          (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
        (Surjective (field y) ∧ OriginalTrueKernelNodes
          (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
          (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
          (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx
          (field y) (fderiv ℝ field y)) ∧
        _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol ∧
        ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
          (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → loss≤2*par.η →
          let exponent:=band-2*par.β-2*loss
          let t:=(1+flight stage)*Real.sqrt (state.amplitude^exponent)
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
                  valueBound (γ/2),
                  Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                  W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                  (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                    WeightedJetBound J bslow Z (P.templateRaw (menu.slots anchors hx _ _ _)) (slow stage)) ∧
                  P.PolynomialGaussianBounds P.samplingRadius quote.«λ» quote.gaussianValue ∧
                  (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                    P.JointCoefficientPrice J bslow Z (jointCost stage)) ∧
                  ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                    (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                    (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),

                    let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                      smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                    let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                      Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    P.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J v scalar (unit stage:ℝ) true


end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

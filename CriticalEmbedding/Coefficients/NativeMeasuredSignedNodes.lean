import CriticalEmbedding.Coefficients.NativePurchasedShapeHistory
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates

/-! Modular slice `NativeMeasuredSignedNodes` extracted from `NativeMeasuredSmoothedShape.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle ComplexOrder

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
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget hiding Scale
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
    (fun x => terminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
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
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
      (paidHistoryStrength «D» χ strength (fun x =>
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
local notation "funded" i:arg y:arg start:arg => withNativeTangentLift
  (carriedTerminalWindow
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
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase k) j ∘ (pull i))
    (fun j => paidHistoryStrength «D» χ strength (fun x =>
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
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x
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



include hh in
/-- For every material point and original unit stress, the actual smoothed
map uses a cell from the prepaid signed book. A narrower analytic tolerance
is allowed without changing the cell's signed margin or source measure. -/
theorem original_smoothed_orbit_cells
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (posTol : 0<tol) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let price := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀ (fun h x => (fields.2.1 h x).2)
      smooth rawSmooth hd hflag hsite solve.2.1 validCutoff price (tol/4)
      (completePacketOutputBound_pos _ _).le (div_pos posTol (by norm_num))
    0<early.choose ∧ ∃ last>0,∀ e : Scale,(e:ℝ)/(pulseWidth:ℝ)<early.choose → (e:ℝ)<last →
      ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
        let i := rooms.chart a
        centers i+(e:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,
        ∀ (tested : Old x),stressMetricForm g x tested tested=1 → tested∈actualAngularKernel e x → ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        let w : ObsHost := (terminalMark (chart i) e x,originalChartTensorEquiv tensor hx tested)
        ∃ room : outputRoom basis₀ chart i, w∈room.core ∧ r≤room.margin ∧
        room.sampled tensor metric coords (fun v => (nominalShape basis₀ (chart i)) v.1)
          (fun v => (nominalJet basis₀ (chart i)) v.1) Prod.snd (fun _ => sg) (law i) (support i) r ∧
        ∀ (start : Local) (small : (e:ℝ)≤1) (stage : ℕ) (state : State),
          shapeAt₀ e a centers start small stage state tol →
          let measured := physicalShapeJetAt (smoothed₀ e a centers start small stage state) y
          room.serves tensor metric coords (fun v => (nominalShape basis₀ (chart i)) v.1)
            (fun v => (nominalJet basis₀ (chart i)) v.1) Prod.snd (fun _ => sg) (law i) (support i) r w
            measured.1 measured.2 := by
  intro validCutoff price early
  obtain ⟨hcap,last,hlast,pay⟩ := OriginalPolarSeeds.original_terminal_width
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇)
    (hu:=place.smooth) (heightSmooth:=hh) (hi:=place.immersive) (door:=place.door) (weak:=weak)
    (fields:=fields) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ href imm rawSmooth hd hflag hsite solve.2.1 smooth chart charts
    price (tol/4) (completePacketOutputBound_pos _ _).le (div_pos posTol (by norm_num))
  refine ⟨hcap,last,hlast,?_⟩
  intro e ratio narrow x
  obtain ⟨a,ha,arrives⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts x
  refine ⟨a,ha,?_⟩
  intro centers
  obtain ⟨y,hy,coord,atPoint,inner,inRoom⟩ := arrives centers
  let i := rooms.chart a
  let body := materialBody chart i
  have inside : body⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (validCutoff i)
  have hc : atlas.chart i x∈Metric.closedBall (atlas.chart i a) (rooms.radius a) := by
    have rr := rooms.positive a
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rr]) inner)
  have mx : x∈body := by
    refine ⟨atlas.chart i x,subset_tsupport _ ((rooms.supported a _ hc).2.1.trans_ne one_ne_zero),?_⟩
    rw [←coord]
    exact atPoint
  refine ⟨y,coord,inside mx,?_⟩
  intro tested unit kernel sg hsg
  let w : ObsHost := (terminalMark (chart i) e x,originalChartTensorEquiv tensor (inside mx) tested)
  obtain ⟨J,cover,paidRoom⟩ := book i sg hsg
  have available := nominalUnitChartCore_contains_terminal
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields)
    (radii:=width) (slopes:=fun k : Fin «D».beforePulse => A * ratios k) (rp:=pulseWidth) (up:=A * rp) (gap:=doors) (Radii:=fun _ _ => 1)
    (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g body inside x mx e tested unit kernel
  obtain ⟨room,member,hit⟩ := cover w available.1
  refine ⟨room,hit,(paidRoom room member).1,(paidRoom room member).2,?_⟩
  intro start small stage state hstate
  let measured := physicalShapeJetAt (smoothed₀ e a centers start small stage state) y
  have «near» := (inRoom start small stage state tol hstate (pay e pulseWidth ratio narrow a ha).le).le.trans fits
  exact original_reference_cell_on_terminal_jet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=e)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit (paidRoom room member).2 measured.1 measured.2 «near»

theorem FiniteGaussianChartRooms.original_preferred_orbit_book
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R → originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r := by
  let validSlot (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨R,hR,handles⟩ := FiniteGaussianChartRooms.original_signed_sampling_radius
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart
    (originalCutoffBody atlas chart) (fun i => originalCutoffBody_compact atlas chart i (validSlot i))
    (fun i => originalCutoffBody_source atlas chart i (validSlot i)) menus geom smooth hf hd hsf hds solved
    metric positive coords law haar support supports
  refine ⟨R,hR,?_⟩
  intro r hr fits i sg hsg
  obtain ⟨rooms,cover,keep⟩ := handles i sg hsg
  exact ⟨rooms,cover,keep r hr fits⟩


/-- Carry the nominated nonzero weak right through the first finite choice
of material charts, both signs, reference rooms and angular sources. All
subsequent radii use the same selected sources and measures. -/
theorem FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R →
      ∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
        (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
        (∀ i side entry,(book.template i side entry).WeakFloor (nativeWeakOutputRead names)) ∧
        ∀ i side entry,(book.template i side entry).QuadraticWindows := by
  classical
  let shell:=fun i=>roomShell basis₀ chart i
  let sg (s:Bool):ℝ:=if s then 1 else -1
  have sign (s:Bool):sg s=1 ∨ sg s= -1:=by cases s <;> simp [sg]
  let cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=tensor) g imm old regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus i geom smooth hf hd hsf hds solved
    names metric positive coords
  have choices (i:«ι»):∃ J:Finset (outputRoom basis₀ chart i),
      ∀ w∈shell i,∃ room∈J,w∈room.core :=
    finite_actual_reference_rooms href imm (chart i) (fun w:ObsHost=>w.1.1)
      (contDiff_fst.comp contDiff_fst) (shell i) (data i).1 (data i).2.1 names
  choose J cover using choices
  let I:=Σ i:«ι»,Bool×J i
  let packet (i:«ι»):=fun w:ObsHost=>(nominalShape basis₀ (chart i)) w.1
  let angular (i:«ι»):=fun w:ObsHost=>(nominalJet basis₀ (chart i)) w.1
  let Template (u:I) (r:ℝ):=ReferenceOutputRoom.SamplingTemplate u.2.2.val tensor metric coords
    (packet u.1) (angular u.1) Prod.snd (fun _=>sg u.2.1) (law u.1) (support u.1) r
  have pick (u:I):∃ R>0,∃ T:Template u R,T.WeakFloor (nativeWeakOutputRead names) ∧ T.QuadraticWindows :=by
    let i:=u.1
    let room:=u.2.2.val
    let dim:=original_output_dimension («D»:=«D») tensor (chart i) basis₀ names
    apply room.weak_sampling_template_with_quadratics tensor metric positive coords dim (packet i) (angular i)
      Prod.snd (fun _=>sg u.2.1) (data i).2.2.1 (data i).2.2.2.1
      continuous_snd.continuousOn continuousOn_const (nativeWeakOutputRead names) _ g
      (law i) (haar i) (support i) (supports i)
    intro w hw frame
    obtain ⟨ker,won⟩:=(data i).2.2.2.2 (sg u.2.1) (sign u.2.1) w hw frame
    refine ⟨ker,fun T=>?_⟩
    obtain ⟨l,s,stress,signEq,_,_,ind⟩:=won.output_center positive ker dim T
    exact ⟨l,s,stress,signEq,ind.ne_zero 0⟩
  choose radius positiveRadius template keep quadratics using pick
  let fee (u:I):=min (radius u) u.2.2.val.margin
  obtain ⟨R,posR,lower⟩:=positive_floor_on_finset fee
    (fun u=>lt_min (positiveRadius u) u.2.2.val.positive) Finset.univ
  refine ⟨R,posR,?_⟩
  intro r pos fit
  have below (u:I):r≤fee u:=fit.trans (lower u (Finset.mem_univ _))
  have cell (u:I):r≤radius u:=(below u).trans (min_le_left _ _)
  let book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r:=
    {rooms:=fun i _=>J i,cover:=fun i _=>cover i,
     margin:=fun i side entry=>(below ⟨i,side,entry⟩).trans (min_le_right _ _),
     template:=fun i side entry=>(template ⟨i,side,entry⟩).smaller r pos (cell _)}
  refine ⟨book,?_,?_⟩
  · intro i side entry
    let u:I:=⟨i,side,entry⟩
    exact (template u).weakFloor_smaller (nativeWeakOutputRead names) (keep u) r pos (cell u)
  · intro i side entry
    let u:I:=⟨i,side,entry⟩
    exact (template u).quadraticWindows_smaller (quadratics u) r pos (cell u)

theorem FiniteGaussianChartRooms.original_preferred_weak_templates
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ R>0,∀ r,0<r → r≤R →
      ∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
        (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
        ∀ i side entry,(book.template i side entry).WeakFloor (nativeWeakOutputRead names) := by
  obtain ⟨R,pos,paid⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  refine ⟨R,pos,?_⟩
  intro r hr₁ small
  obtain ⟨book,floor,_⟩ := paid r hr₁ small
  exact ⟨book,floor⟩


/-- The same early tolerance works for the future, normalized kernel of
every reached shape. Its comparison is in the original material metric
and its stress perturbation stays within the signed cell radius. -/
def originalNominalKernelAllowance (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M) (r tol : ℝ) : Prop :=
  ∀ i (w : ObsHost),w∈roomShell basis₀ chart i →
    let x := (extChartAt IM (chart i)).symm w.1.1
    ∀ late : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal),
    ∀ basis : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) basis).comp ((nominalShape basis₀ (chart i)) w.1)
      ∀ F : Fibre→L[ℝ] ObsOut,‖F-C₁‖≤tol → ∀ v∈F.ker,nominalChartEnergy basis₀ (chart i) tensor g (w.1.1,v)=1 →
        ∃ u∈C₁.ker,nominalChartEnergy basis₀ (chart i) tensor g (w.1.1,u)=1 ∧
          (w.1,u)∈roomShell basis₀ chart i ∧ ‖v-u‖<r
/-- A single chart menu bounds the distance at which every full shaped row remains onto. -/
def originalFullRankAllowance (basis₀ : Basis (Fin n) ℝ Model) (chart : «ι»→M) (tol : ℝ) : Prop :=
  ∀ i,NominalFullRowRankAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) (chart i) tensor g (materialBody chart i) qFrame tol

theorem FiniteGaussianChartRooms.original_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ tol>0,tol≤r ∧
      originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart metric coords law support r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  classical
  obtain ⟨r,positiveR,book⟩ := FiniteGaussianChartRooms.original_preferred_orbit_book
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
    menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨δ₁,hδ,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old href regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names metric positive coords r positiveR
  refine ⟨r,positiveR,min r δ₁,lt_min positiveR hδ,min_le_left _ _,book r positiveR le_rfl,?_,?_⟩
  · intro i w hwin late basis F «near» v null unit
    exact (keep i).2 w hwin late basis F («near».trans (min_le_right _ _)) v null unit
  · intro i w hwin late basis F «near»
    exact (keep i).1 w hwin late basis F («near».trans (min_le_right _ _))

theorem FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      (∀ i side R,(book.template i side R).QuadraticWindows) ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  classical
  obtain ⟨r,positiveR,book⟩ := FiniteGaussianChartRooms.original_preferred_weak_quadratic_templates
    (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
    basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
    menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨δ₁,hδ,keep⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x => (fields.2.1 h x).2) (j:=tensor) g imm old href regular order rawRadius κ
    jets total geometry hr hk chart (originalCutoffBody atlas chart)
    (fun i => originalCutoffBody_compact atlas chart i (cut i))
    (fun i => originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names metric positive coords r positiveR
  obtain ⟨chosen,weak,quadratics⟩:=book r positiveR le_rfl
  refine ⟨r,positiveR,chosen,weak,quadratics,min r δ₁,lt_min positiveR hδ,min_le_left _ _,?_,?_⟩
  · intro i w hwin late basis F «near» v null unit
    exact (keep i).2 w hwin late basis F («near».trans (min_le_right _ _)) v null unit
  · intro i w hwin late basis F «near»
    exact (keep i).1 w hwin late basis F («near».trans (min_le_right _ _))

theorem FiniteGaussianChartRooms.original_weak_rank_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ book:OriginalTerminalTemplates (names:=names) (spray:=spray) (g:=g)
      (atlas:=atlas) (fields:=fields) tensor basis₀ chart metric coords law support r,
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      ∃ tol>0,tol≤r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol ∧
      originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
        (fields:=fields) tensor basis₀ chart tol := by
  obtain ⟨r,hr₁,book,weak,_,rest⟩ :=
    FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts
      menus geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr₁,book,weak,rest⟩

theorem FiniteGaussianChartRooms.original_recovery_and_sampling
    (basis₀ : Basis (Fin n) ℝ Model) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Parameter)
    (regular : OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ
      radius₁ B imm q)
    (order : ℕ) (rawRadius κ jets total geometry : ℝ) (hr : 0≤rawRadius) (hk : 0≤κ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g tensor chart (originalCutoffBody atlas chart)
        (fun i => originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ tested : Fibre,tested≠0→0<metric tested tested)
    (coords : Basis (Fin n) ℝ Model)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i x d,(law i x d).IsAddHaarMeasure)
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i x d,IsCompact (support i x d)) :
    ∃ r>0,∃ tol>0,tol≤r ∧
      originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart metric coords law support r ∧
      originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
        (fields:=fields) tensor basis₀ chart r tol := by
  obtain ⟨r,hr₁,tol,htol,le,book,allowance,_⟩ :=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling
      (tensor:=tensor) (names:=names) (spray:=spray) (q:=q) (seed:=seed) (fields:=fields)
      basis₀ href imm old regular order rawRadius κ jets total geometry hr hk chart charts menus
      geom smooth hf hd hsf hds solved metric positive coords law haar support supports
  exact ⟨r,hr₁,tol,htol,le,book,allowance⟩

/-- A node uses the two null rows and the phase Hessian of the actual smoothed operator. -/
def OriginalMeasuredSignedNode (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut)
    (v : Fibre) (sg r : ℝ) : Prop :=
  ∃ angle : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→Fibre,
    ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let samplePair := nativePhysicalPair tensor metric coords rowOp rowJet angle right left
      let rate := nativePhysicalRatio tensor metric coords rowOp rowJet angle right left H
      r<sg*mixedStressCovector tensor angle angle v ∧ finrank ℝ (mixedStressPencil tensor rowOp angle).ker=2 ∧
      NativePhysicalSampleAt tensor metric coords rowOp rowJet angle right left H ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram samplePair.1 samplePair.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection coords angle H samplePair.1 samplePair.2

/-- The nominal witness is recovered from the measured kernel. Both signed cells
refer to the same prescribed-unit stress, full shape, and spatial derivative. -/
def OriginalTrueKernelNodes (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut) : Prop :=
  ∀ v∈rowOp.ker,let original := (originalChartTensorEquiv tensor hx).symm v
    stressMetricForm g x original original=1 →
      ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ room : outputRoom basis₀ chart i,w∈room.core ∧ r≤room.margin ∧
          room.sampled tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
            (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r ∧
          room.serves tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
            (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w
            rowOp rowJet ∧ OriginalMeasuredSignedNode tensor metric coords rowOp rowJet v sg r ∧
          room.servesNear tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
            (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w rowOp rowJet v

/-- Material tangent and stress slots of a measured node for an unnormalized tensor. -/
def OriginalMaterialConeNode (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    {c x : M} (hx : x∈(extChartAt IM c).source) (rowOp : Fibre→L[ℝ] ObsOut)
    (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut) (tested : Old x) (sg r : ℝ) : Prop :=
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 2→Old x,∃ H : Matrix (Fin n) (Fin n) ℂ,
      let angle := a.comp (chart_tangent_equiv hx).choose.toContinuousLinearMap
      let left := fun k => (originalChartTensorEquiv tensor hx) (actual k)
      let tab := originalOpenedPair tensor hx metric coords rowOp rowJet a right actual
      let rate := nativePhysicalRatio tensor metric coords rowOp rowJet a right left H
      r*Real.sqrt (stressMetricForm g x tested tested)<sg*originalPolarRow x angle angle tested ∧
      (∀ k (P : Old x),(originalChartTensorEquiv tensor hx) P∈rowOp.ker → originalPolarRow x angle ((right k).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap) P=0) ∧
      (∀ k,(originalChartTensorEquiv tensor hx) (actual k)∈rowOp.ker ∧
        ∀ v : StrongDual ℝ (TangentSpace IM x),originalPolarRow x angle v (actual k)=0) ∧
      finrank ℝ (mixedStressPencil tensor rowOp a).ker=2 ∧ NativePhysicalSampleAt tensor metric coords rowOp rowJet a right left H ∧
      H.transpose=H ∧ H*tab.1=tab.2 ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram tab.1 tab.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection coords a H tab.1 tab.2

theorem OriginalTrueKernelNodes.on_original_cone (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (rowOp : Fibre→L[ℝ] ObsOut) (rowJet : Model→L[ℝ] Fibre→L[ℝ] ObsOut)
    (nodes : OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g)
      (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor basis₀ metric
      coords chart law support r i x hx rowOp rowJet)
    (tested : Old x) (nonzero : tested≠0) (null : originalChartTensorEquiv tensor hx tested∈rowOp.ker) :
    let scale := Real.sqrt (stressMetricForm g x tested tested)
    let v := originalChartTensorEquiv tensor hx (prescribedStressDirection g x tested)
    0<scale ∧ scale • v=originalChartTensorEquiv tensor hx tested ∧
    ∃ old : Old x,stressMetricForm g x old old=1 ∧ old∈actualAngularKernel terminalWidth x ∧
      let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor hx old)
      ‖v-w.2‖<r ∧ ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ∃ room : outputRoom basis₀ chart i,w∈room.core ∧ r≤room.margin ∧
          room.servesNear tensor metric coords (fun z₀ => (nominalShape basis₀ (chart i)) z₀.1)
            (fun z₀ => (nominalJet basis₀ (chart i)) z₀.1) Prod.snd (fun _ => sg) (law i) (support i) r w rowOp rowJet v ∧
          OriginalMaterialConeNode (g:=g) tensor metric coords hx rowOp rowJet tested sg r := by
  intro scale v
  obtain ⟨pos,scaled,mem,unit⟩ := prescribedStressDirection_kernel_unit tensor hx g tested nonzero rowOp null
  have unit' : stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
      ((originalChartTensorEquiv tensor hx).symm v)=1 := by
    simpa only [v,LinearEquiv.symm_apply_apply] using unit
  obtain ⟨old,unitOld,kernel,close,sgs⟩ := nodes v mem unit'
  refine ⟨pos,((originalChartTensorEquiv tensor hx).map_smul scale _).symm.trans
    (congrArg (originalChartTensorEquiv tensor hx) scaled),old,unitOld,kernel,close,?_⟩
  intro sg hsg
  obtain ⟨room,member,margin,_,_,named,stable⟩ := sgs sg hsg
  exact ⟨room,member,margin,stable,measured_signed_node_on_original_cone tensor hx g metric coords
    rowOp rowJet tested nonzero sg r named⟩

local notation "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀

def rankedKernelData {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (requireRank : Bool) (rowOp : S→L[ℝ] Y) (nodes : Prop) : Prop :=
  match requireRank with
  | true => Surjective rowOp ∧ nodes
  | false => nodes

include hh in
/-- At the purchased widths, recover a stress from the measured kernel and sample both signs on the same full jet. -/
theorem funded_signed_kernel_data
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (requireRank : Bool)
    (rankBought : requireRank=true → originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas)
      (spray:=spray) (q:=q) (g:=g) (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k)) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∀ x : M,∃ a∈rooms.centers,atlas.chart (rooms.chart a) x∈roomBase a ∧
      ∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ (start : Local) (small : (terminalWidth:ℝ)≤1)
        (stage : ℕ) (state : State),shapeAt₀ terminalWidth a centers start small stage state tol →
        let measured := physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y
        rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured ((originalModel₀ terminalWidth i a (centers i)) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  intro validCutoff rates allFees x
  obtain ⟨a,ha,arrives⟩ := funded_polar_smoothed_target (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts x
  obtain ⟨_,_,_,_,originalInside,_⟩ := arrives (fun _ => 0)
  refine ⟨a,ha,originalInside,?_⟩
  intro centers
  obtain ⟨y,hy,coord,atPoint,inner,inRoom⟩ := arrives centers
  let i := rooms.chart a
  let body := materialBody chart i
  have inside : body⊆(extChartAt IM (chart i)).source := originalCutoffBody_source atlas chart i (validCutoff i)
  have hc : atlas.chart i x∈Metric.closedBall (atlas.chart i a) (rooms.radius a) := by
    have rr := rooms.positive a
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rr]) inner)
  have mx : x∈body := by
    refine ⟨atlas.chart i x,subset_tsupport _ ((rooms.supported a _ hc).2.1.trans_ne one_ne_zero),?_⟩
    rw [←coord]
    exact atPoint
  refine ⟨y,coord,inside mx,?_⟩
  intro start small stage state hstate measured
  have «near» := inRoom start small stage state tol hstate (allFees a ha).le
  let fixedAt (p : M) := (completeObservationMap names (Nrm p) (seeds.basis a p)).comp
    ((nominalShape basis₀ (chart i)) ((extChartAt IM (chart i)) p,angleMark terminalWidth p,realPhase p))
  have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ i (chart i) a (charts i) (centers i) y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  have zeroEq : (originalModel₀ terminalWidth i a (centers i)) y=fixedAt x :=
    frozen.1.trans (congrArg fixedAt atPoint)
  have close : ‖measured.1-fixedAt x‖≤tol := by
    rw [←zeroEq,←dist_eq_norm]
    exact (le_max_left _ (_root_.Dist.dist measured.2 (originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y))).trans «near».le
  refine ⟨?_,«near»⟩
  suffices proofNodes : trueNodes basis₀ metric coords chart law support r i x (inside mx) measured.1 measured.2 by
    cases requireRank with
    | false => exact proofNodes
    | true =>
      refine ⟨?_,proofNodes⟩
      apply original_terminal_full_rank_at
        (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
        (weight:=weight) (rp:=pulseWidth) (Radii:=fun _ _ => 1)
        (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
        (c:=chart i) (j:=tensor) g body inside rawSmooth solve.2.1 tol (rankBought rfl i)
        x mx (inside mx) terminalWidth names (seeds.basis a x) measured.1 close
  intro v null original unit
  have recovered := original_terminal_kernel_recovery_at
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength)
    (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s) (hu:=place.smooth)
    (hh:=inventoryHeight_smooth «D» hh) (hi:=place.immersive) (door:=place.door) (weak:=weak) (fields:=fields)
    (radii:=width) (slopes:=fun k : Fin «D».beforePulse => A * ratios k) (rp:=pulseWidth) (up:=A * rp) (gap:=doors) (Radii:=fun _ _ => 1)
    (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x => (fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g body inside rawSmooth solve.2.1 tol r (allowance i)
    x mx (inside mx) terminalWidth names (seeds.basis a x) measured.1 close v null unit
  obtain ⟨tested,hu,oldKernel,inCore,stressNear⟩ := recovered
  let w : ObsHost := (terminalMark (chart i) terminalWidth x,originalChartTensorEquiv tensor (inside mx) tested)
  refine ⟨tested,hu,oldKernel,stressNear,?_⟩
  intro sg hsg
  obtain ⟨J,cover,samplePair⟩ := book i sg hsg
  obtain ⟨room,member,hit⟩ := cover w inCore
  obtain ⟨margin,record⟩ := samplePair room member
  have serves := original_reference_cell_on_terminal_jet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit record measured.1 measured.2 («near».le.trans fits)
  have persists := original_reference_cell_on_terminal_jet_near (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords i (chart i) a (charts i) body inside (centers i) y hy solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth x atPoint mx tested r sg (law i) (support i)
    room hit record measured.1 measured.2 v stressNear («near».trans_le fits)
  exact ⟨room,hit,margin,record,serves,serves.exists_signed_irrational_node (supports i) (mass i) v stressNear.le,persists⟩

include hh in
theorem funded_smoothed_signed_nodes
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k)) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∀ x : M,∃ a∈rooms.centers,∀ centers : «ι»→Model,∃ y : Model,
      let i := rooms.chart a
      centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
      ∃ hx : x∈(extChartAt IM (chart i)).source,∀ (start : Local) (small : (terminalWidth:ℝ)≤1)
        (stage : ℕ) (state : State),shapeAt₀ terminalWidth a centers start small stage state tol →
        let measured := physicalShapeJetAt (smoothed₀ terminalWidth a centers start small stage state) y
        trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2 := by
  intro validCutoff rates allFees x
  obtain ⟨a,ha,_,serve⟩ := funded_signed_kernel_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass allFees x
  refine ⟨a,ha,?_⟩
  intro centers
  obtain ⟨y,coord,hx,atState⟩ := serve centers
  exact ⟨y,coord,hx,fun start small stage state ready => (atState start small stage state ready).1⟩

/-- The signed nodes use the same correction state, budget and smoothed
map as the physical transfer block. The polar chart is chosen once for
each material point, before the chart centers and the iteration state. -/
def OriginalSignedIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ : ℝ) (requireRank : Bool := false) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2)

/-- The selected chart contains the original point in its paid inner room, on the same slot
that supplies all signed measurements at every observing center and state. -/
def OriginalRoomSignedIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (requireRank : Bool := false) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData requireRank measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured ((originalModel₀ terminalWidth i a (centers i)) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol

/-- The full source order, true kernel and distance to the frozen jet
are read on the same state and with the same initial amplitude. -/
def OriginalRoomQuarticIteration (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) : Prop :=
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
            (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured ((originalModel₀ terminalWidth i a (centers i)) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol

include hh in
/-- Evaluate the signed Gaussian iteration at the first state carried by the
same terminal doors. Every observing center and both physical signs retain
their selected material points, full jet, and quartic-order correction. -/
theorem OriginalRoomQuarticIteration.installed_first_state (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (requestPos:∀ k,0<requestCaps k)
    (installed:OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=requestCaps) (hα:=requestPos) (guard:=guard) (hg:=positive))
    (gaussian:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol) :
  let h₀:=installedQuarticAmplitude atlas blocks requestCaps guard positive
  let firstBounds:=installedQuarticAmplitude_spec atlas blocks requestCaps requestPos guard positive
  let state:=PhysicalIterationState.first (n:=n) (M:=M) h₀ firstBounds.1 firstBounds.2.1
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) 0 state ∧
      state.amplitude=h₀ ∧ state.amplitude≤finiteExitCap atlas blocks budget guard positive 0 ∧
      state.low atlas centers terminalWidth=0 ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard 0
            (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small 0 state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured ((originalModel₀ terminalWidth i a (centers i)) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  intro h₀ firstBounds state
  obtain ⟨slot,material,atCenters⟩:=gaussian
  refine ⟨slot,material,?_⟩
  intro centers
  obtain ⟨small,budget,allows,zero,amount,table,atSite⟩:=atCenters centers
  obtain ⟨standard,height,exit,low,_,vanishes⟩:=
    OriginalInstalledCorrectionAt.first_state_arguments installed centers small budget zero
  refine ⟨small,budget,allows,zero,amount,table,standard,height,exit,vanishes,?_⟩
  intro x
  obtain ⟨y,point,inner,hx,rows⟩:=atSite x
  exact ⟨y,point,inner,hx,rows 0 state standard height.le exit low⟩

include hh in
theorem OriginalRoomSignedIteration.at_feedback_order
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ) (G₁:ℕ)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks G₁ j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (signed:OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true)
    (feedback:OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
      (analytic:=requestCaps) (guard:=guard) (hg:=positive) G₁ L α₀) :
    OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol := by
  obtain ⟨slot,material,atCenters⟩:=signed
  refine ⟨slot,material,?_⟩
  intro centers
  obtain ⟨small,q₁,paid₁,zero₁,_,table₁,atMaterial⟩:=atCenters centers
  obtain ⟨_,q₂,paid₂,zero₂,_,_,correction⟩:=feedback.2 centers
  let budget:=fun j=>min (q₁ j) (q₂ j)
  have left (j:ℕ):budget j≤q₁ j:=min_le_left _ _
  have right (j:ℕ):budget j≤q₂ j:=min_le_right _ _
  have zero:budget 0=requestCaps 0:=by simp only [budget,zero₁,zero₂,min_self]
  refine ⟨small,budget,fun j=>⟨lt_min (paid₁ j).1 (paid₂ j).1,(left j).trans (paid₁ j).2⟩,
    zero,installedQuarticAmplitude_initial_congr atlas blocks budget requestCaps guard positive zero,?_,?_⟩
  · intro stage amp w pos paid wp wone i k hk high y hy
    exact table₁ stage amp w pos (paid.trans
      (finiteExitCap_mono atlas blocks budget q₁ guard positive left (stage+1))) wp wone i k hk high y hy
  · intro x
    obtain ⟨y,arrives,hx,served⟩:=atMaterial x
    let a:=slot x
    let i:=rooms.chart a
    have interiorAt:y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a:=by
      change centers i+(terminalWidth:ℝ) • y∈roomBase a
      rw [arrives]
      exact (material x).2
    refine ⟨y,arrives,interiorAt,hx,?_⟩
    intro stage state standard amplitude paid low
    have data:=served stage state standard amplitude (paid.trans
      (finiteExitCap_mono atlas blocks budget q₁ guard positive left stage)) low
    have source:=correction stage state standard amplitude (paid.trans
      (finiteExitCap_mono atlas blocks budget q₂ guard positive right stage)) low
    exact ⟨stageOrder stage ▸ source,data.2⟩

include hh in
/-- Refine the positive-stage budgets after all charts and stage entry
thresholds are fixed. The first amplitude is the installed amplitude. -/
theorem OriginalRoomQuarticIteration.with_successor_entries
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d)) (r : ℝ)
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local)
    (L α₀ tol : ℝ)
    (paid:OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol)
    (entries:ℕ→ℝ) (entryPos:∀ k,0<entries k) :
  ∃ slot : M→M,(∀ x,slot x∈rooms.centers ∧ atlas.chart (rooms.chart (slot x)) x∈roomBase (slot x)) ∧
  ∀ centers : «ι»→Model,∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤requestCaps k) ∧ budget 0=requestCaps 0 ∧
      installedQuarticAmplitude atlas blocks budget guard positive=
        installedQuarticAmplitude atlas blocks requestCaps guard positive ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard positive ∧
      ∀ x : M,∃ y : Model,
        let a := slot x
        let i := rooms.chart a
        centers i+(terminalWidth:ℝ) • y=atlas.chart i x ∧
        y∈(funded i (centers i) (starts i (centers i))).point ⁻¹' roomBase a ∧
        ∃ hx : x∈(extChartAt IM (chart i)).source,∀ stage (state : State),
          PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
            ((terminalWidth:ℝ)*αt) stage state →
          state.amplitude≤ installedQuarticAmplitude atlas blocks requestCaps guard positive →
          state.amplitude≤finiteExitCap atlas blocks budget guard positive stage →
          ‖state.low atlas centers terminalWidth‖≤guard →
          state.amplitude≤(if stage=0 then installedQuarticAmplitude atlas blocks requestCaps guard positive else entries stage) ∧
          PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
            (quarticFeedbackOrder (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
          let measured := physicalShapeJetAt
            (smoothed₀ terminalWidth a centers (starts i (centers i)) small stage state) y
          rankedKernelData true measured.1 (trueNodes basis₀ metric coords chart law support r i x hx measured.1 measured.2) ∧
          _root_.Dist.dist measured ((originalModel₀ terminalWidth i a (centers i)) y,
            originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y)<tol := by
  obtain ⟨slot,member,serve⟩:=paid
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,old,oldPos,atZero,_,oldTable,read⟩:=serve centers
  let budget:=fun k:ℕ=>if k=0 then old k else min (old k) (entries k)
  have below (k:ℕ):budget k≤old k:=by
    by_cases z:k=0
    · simp only [budget,if_pos z,le_refl]
    · simpa only [budget,if_neg z] using min_le_left (old k) (entries k)
  have pos (k:ℕ):0<budget k:=by
    by_cases z:k=0
    · simpa only [budget,if_pos z] using (oldPos k).1
    · simpa only [budget,if_neg z] using lt_min (oldPos k).1 (entryPos k)
  have zero:budget 0=requestCaps 0:=by simpa only [budget,if_pos rfl] using atZero
  refine ⟨small,budget,fun k=>⟨pos k,(below k).trans (oldPos k).2⟩,zero,
    installedQuarticAmplitude_initial_congr atlas blocks budget requestCaps guard positive zero,?_,?_⟩
  · intro stage amp w ha entry wp wone i k hk high y hy
    exact oldTable stage amp w ha (entry.trans
      (finiteExitCap_mono atlas blocks budget old guard positive below (stage+1))) wp wone i k hk high y hy
  · intro x
    obtain ⟨y,coord,yV,hx,atState⟩:=read x
    refine ⟨y,coord,yV,hx,?_⟩
    intro stage state standard amp entered low
    refine ⟨?_,atState stage state standard amp
      (entered.trans (finiteExitCap_mono atlas blocks budget old guard positive below stage)) low⟩
    by_cases z:stage=0
    · simpa only [if_pos z] using amp
    · have cap:budget stage≤entries stage:=by
        simpa only [budget,if_neg z] using min_le_right (old stage) (entries stage)
      simpa only [if_neg z] using (entered.trans
        ((finiteExitCap_le_uniform atlas blocks budget guard positive stage).trans
          ((min_le_left _ _).trans cap)))

include hh in
theorem refined_signed_iteration_data
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (requireRank : Bool)
    (rankBought : requireRank=true → originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas)
      (spray:=spray) (q:=q) (g:=g) (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local) (L α₀ : ℝ)
    (states : OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor blocks requestCaps guard positive starts L α₀ tol) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol requireRank := by
  classical
  intro validCutoff rates allFees
  have nodes := funded_signed_kernel_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance requireRank rankBought supports mass allFees
  choose slot member inRoom atSlot using nodes
  refine ⟨slot,fun x => ⟨member x,inRoom x⟩,?_⟩
  intro centers
  obtain ⟨small,budget,bound,zero,same,initialTable,atStage⟩ := states centers
  refine ⟨small,budget,bound,zero,same,initialTable,?_⟩
  intro x
  obtain ⟨y,coord,hx,applyNode⟩ := atSlot x centers
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,shapeHere⟩ := atStage stage state standard amp₀ entered low
  exact ⟨analyticHere,applyNode _ small stage state (shapeHere (slot x) (member x))⟩


include hh in
theorem OriginalRefinedShapeStates.funded_signed_iteration
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (law : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Measure (NativeMarkSource 96 d))
    (support : (i : «ι») → (roomShell basis₀ chart i) → ∀ d,Set (NativeMarkSource 96 d))
    (r tol : ℝ) (fits : tol≤r)
    (book : originalTerminalOrbitBook (names:=names) (spray:=spray) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart metric coords law support r)
    (allowance : originalNominalKernelAllowance (qFrame:=qFrame) (spray:=spray) (q:=q) (g:=g) (atlas:=atlas)
      (fields:=fields) tensor basis₀ chart r tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (guard : ℝ) (positive : 0<guard) (starts : «ι»→Model→Local) (L α₀ : ℝ)
    (states : OriginalRefinedShapeStates (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
      (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
      tensor blocks requestCaps guard positive starts L α₀ tol) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(seeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨slot,member,serve⟩ := refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
    (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass
    requestCaps guard positive starts L α₀ states allFees
  refine ⟨slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩


end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

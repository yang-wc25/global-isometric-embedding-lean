import CriticalEmbedding.Coefficients.NativeMeasuredHaarTests
import CriticalEmbedding.Coefficients.NativeMeasuredHaarSpatialPrices
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredGaussianJets

/-! Modular slice `NativeMeasuredAnchoredStressTests` extracted from `NativeMeasuredSmoothedShape.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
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
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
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
    (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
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
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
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
      (fun i : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i)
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
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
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
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases innerData.pulsePhase innerData.phase k) j ∘ (pull i))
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
  nominalUnitChartCore b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*innerData.pulsePhase x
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
variable (law : (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i

variable (laws : (i : «ι») → (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))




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
    ∀ k≤J,‖iteratedFDeriv ℝ k (a.gaussianRaw book)
      (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,frozen_mean_host N (a.mark,a.action) z)‖≤price := by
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
      ‖iteratedFDeriv ℝ (degree+1+b) (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),host z)‖≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper _ price paid
      z close.le frame j _ (scalePay ht) _ (member θ) _ (by omega)
  have inside:({z}:Set Model)⊆N.domain:=singleton_subset_iff.mpr hz
  have hf:=frozen_mean_host_weighted_of_jet N stem inside v m row drow framesPaid
  have hi (b:ℕ) (_:1≤b) (hb:b≤m):(v:ℝ)^b*‖iteratedFDeriv ℝ b host z‖≤hostFee:=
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
  simp only [actual] at result
  apply result.trans
  gcongr
  · exact native_moment_transform_bound _ read contract one backward
  · exact forward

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
      ‖iteratedFDeriv ℝ b response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profileFee) :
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
      ‖iteratedFDeriv ℝ b (a.gaussianRaw book) (t • (P.samplingRadius • read θ.val),H)‖≤price:=by
    rw [smul_smul]
    exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      c close.le frame j _ (small ht) _ (member θ) b hb
  have paidProfile(θ:nativeMomentBody P.arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(b:ℕ)(hb:b≤J):
      ‖iteratedFDeriv ℝ b response (a.gaussianRaw book (t • (P.samplingRadius • read θ.val),H),Y)‖≤profileFee:=by
    have original:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j c (congrFun metric c)
      (t*P.samplingRadius) (θ.val j) width
    rw [smul_smul,←original]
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
  simpa only [same] using result

/-- An actual observation room for the finite early layout. The raw
bound and support radius are supplied before this spatial set. Its
row and frame remain in the common tube at every point. -/
structure OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper rawCost γ:ℝ) where
  domain : Set Model
  opened : IsOpen domain
  center : y∈domain
  subset : domain⊆P.window
  row_near : ∀ z∈domain,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁
  frame_bound : ∀ z∈domain,‖N.frame z‖≤upper
  regular : ContDiffOn ℝ ∞ (P.templateRaw (menu.slots anchors hx stamp kernel frames)) domain
  cost : ∀ z∈domain,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤rawCost
  margin : ∀ z∈domain,∀ a:anchors.TemplateLabels ⟨i,menu.active⟩,∀ u:CriticalEmbedding.E n,‖u‖=1 →
    let raw:=P.templateRaw (menu.slots anchors hx stamp kernel frames) z a
    ∃ j,γ≤ inner ℝ (raw.2.1 (raw.1 j)) u
  hull : ∀ z∈domain,Metric.closedBall (0:CriticalEmbedding.E n) γ⊆convexHull ℝ (range (P.vector z))
  accept : ∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁ →
    ‖N.frame z‖<upper → ‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖<rawCost →
    (∀ j,‖P.vector z j-P.vector y j‖<γ) → z∈domain


/-- Each frozen sheet has a fixed live address whose full nominal
pair controls the material row on the entire purchased window. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.RegisteredRawWindow
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) : Prop :=
  ∀ j:Fin P.count,let l:anchors.Label i true:=(menu.index j).val
    let frozen:=anchors.frozen l
    ∃ observer:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ member:observer∈(anchors.family i true l.1).window l.2,
        let live:=anchors.matched l observer member
        ∀ z∈P.window,_root_.Dist.dist (frozen_mean_jet N (frozen.mark,frozen.action) z)
            ((live.mark,live.action),live.nominalJetPair book)<r

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.registered_raw_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost margin:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (common:menu.CommonPair anchors hx stamp kernel frames nominal) :
    menu.RegisteredRawWindow anchors hx stamp kernel frames := by
  intro j l frozen
  obtain ⟨observer,member,pair⟩:=common j
  refine ⟨observer,member,?_⟩
  intro live z hz
  have move:_root_.Dist.dist (frozen.mark,frozen.action) (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 observer member).trans_le
      (by linarith only [δpos])
  have price:=W.row_near z (whole.symm ▸ hz)
  rw [←pair] at price
  exact (max_lt_iff.mpr ⟨move,price⟩).trans_le δsmall


open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_angular_jets
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (J:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper J price) :
    P.FrozenAngularJets J price := by
  intro j c hc
  let a:=anchors.frozen (menu.index j).val
  let H:=frozen_mean_host N (a.mark,a.action) c
  let e:=menu.sourceAngle anchors hx stamp kernel frames j
  let key:=fun t:NativeMarkSource 96 (P.arity j)=>(e t,H)
  let Host:=(((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)))×(ObsOut→L[ℝ]Target)
  let op:=e.toContinuousLinearEquiv.toContinuousLinearMap.prod (0 : NativeMarkSource 96 (P.arity j)→L[ℝ]Host)
  have contract:‖op‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by
    change max ‖e t‖ ‖(0:Host)‖≤1*‖t‖
    simp)
  have atW:c∈W.domain:=whole.symm ▸ hc
  obtain ⟨U,opened,smooth,inside⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive c (P.inDomain hc) (W.row_near c atW) j
  have actual:(P.original j).gaussianParameters c=(a.gaussianRaw book) ∘ key := by
    funext t
    have eqn:=read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j c (congrFun metric c))
      (matchingAngularSpace_heq (menu.arity_eq j) t) (1:ℝ)
    simpa [key,e,H,a] using eqn
  have sk:ContDiff ℝ ∞ key:=e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.prodMk contDiff_const
  refine ⟨key ⁻¹' U,opened.preimage sk.continuous,by rw [actual]; exact smooth.comp sk.contDiffOn (fun _ h=>h),?_⟩
  intro θ a₀ ha
  have fit:a₀∈Icc (0:ℝ) r:=⟨ha.1,ha.2.trans (menu.radius.le.trans menu.scale_le)⟩
  have mem:key (a₀ • θ.val)∈U:=by simpa [key,e] using inside a₀ fit θ.val θ.property
  refine ⟨mem,?_⟩
  intro k hk
  have eqKey:key=fun t=>(0,H)+op t:=by funext t;simp [key,op,e]
  rw [actual,eqKey]
  apply (native_shifted_pullback_jet op contract (0,H) (a.gaussianRaw book) opened smooth _
    (by rw [←congrFun eqKey (a₀ • θ.val)];exact mem) k).trans
  simpa [op,e,H,a] using menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J
    price paid c (W.row_near c atW).le (W.frame_bound c atW) j a₀ fit θ.val θ.property k hk

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_moment_responses
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (source:∀ j:Fin P.count,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (degree m:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord) :
    P.FrozenMomentResponses degree m price coord := by
  intro j c hc d slots rule response reg Y fee hfee read
  let coefficient:=fun p:NativeMomentSpace P.arity×(ℝ×Model)=>repeatGroundCoefficient 1
    (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)
  have member:c∈W.domain:=whole.symm ▸ hc
  exact menu.fixed_moment_frozen_response anchors hx stamp kernel frames nominal registered
    positive metric j (source j) c (P.inDomain hc) (W.row_near c member) upper (W.frame_bound c member)
    degree slots m rule price paid coord one forward backward d coefficient (fun _=>Filter.EventuallyEq.rfl)
    0 response reg Y fee hfee read

/-- The complete Taylor coefficients of the polynomial chosen on the
compact-center collar have one joint angular, width and center price.
The source-to-sheet projection is a contraction for the physical product
menu. The width coordinate remains part of the derivative. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_joint_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ w:Vg,w≠0→0<met w w) (metric:N.metric=(fun _=>met))
    {Z:Set Model} (inside:Z⊆N.domain)
    (close:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (boundedFrame:∀ z∈Z,‖N.frame z‖≤upper)
    (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (paid:book.GaussianJets δ₁ upper J price)
    (rows:WeightedJetBound J v Z N.row R) (jets:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound J v Z N.frame S)
    (j:Fin P.count) {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j)) (contract:‖project‖≤1)
    (Kθ:Set Θ) (cap:ℝ) (hcap:0≤cap) (angleBound:∀ θ∈Kθ,‖θ‖≤cap)
    (projects:MapsTo project Kθ (bodies i (P.sheet j) (P.arity j)))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (same:∀ θ∈Kθ,∀ z∈Z,∀ d:ℝ,coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) :
    WeightedJetBound J v {p:Θ×(ℝ×Model)|p.1∈Kθ ∧ p.2.2∈Z}
      (fun p=>let mark:=coefficient p
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l)))))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  let slot:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen slot
  let stem:=(fixed.mark,fixed.action)
  obtain ⟨live,zmem,pair⟩:=registered j
  let addr:=anchors.matched slot live zmem
  let T:=book.template i true addr.room
  let cell:=T.cell addr.center
  let src:=T.source addr.center.val
  let key:=addr.haarSheet (registry:=book)
  let L:=bodies i key cell.d
  let μ:=laws i key cell.d
  let angle:Θ→L[ℝ]NativeMarkSource 96 cell.d:=
    (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
  let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((addr.mark,addr.action),addr.nominalJetPair book) r
  obtain ⟨opened,og,regular,works,guard⟩:=addr.gaussian_guard_domain book
  have raw (z:Model) (hz:z∈Z):frozen_mean_jet N stem z∈O:=by
    have move:_root_.Dist.dist stem (addr.mark,addr.action)<δ₁:=
      ((anchors.family i true slot.1).stem_near slot.2 live zmem).trans_le (by linarith only [δpos])
    have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (addr.nominalJetPair book)<δ₁:=by
      rw [show addr.nominalJetPair book=nominal from pair]
      exact close z hz
    exact ⟨N.onto z (inside hz),(max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall⟩
  have scaled:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have jetsPaid:=jointPhysicalGaussianRaw_from_joint_jet j₀ met eb src cell positive L μ og regular O
    opened (fun w hw=>(works w hw).1) (fun w hw=>(works w hw).2) N stem angle r P.samplingRadius cap scaled
    hcap Kθ angleBound inside v small J hp rows jets framesPaid raw
    (fun θ hθ z hz=>guard _ (raw z hz) _ scaled _ (menu.sourceAngle_maps anchors hx stamp kernel frames j
      (projects hθ)))
    (fun θ hθ z hz=>menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      z (close z hz).le (boundedFrame z hz) j P.samplingRadius scaled (project θ) (projects hθ))
  have angleLe:‖angle‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (project θ)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map]
    exact (project.le_opNorm θ).trans (mul_le_mul_of_nonneg_right contract (norm_nonneg _))
  have hr:0≤r:=δpos.le.trans δsmall
  have hangle:r*‖angle‖*max cap 1≤r*max cap 1:=by
    calc
      _ ≤ r*1*max cap 1:=by gcongr
      _ = _:=by rw [mul_one]
  have host:max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S)≤
      max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S):=
    max_le_max hangle (max_le_max (max_le_max (anchors.stem_le slot) le_rfl) le_rfl)
  have hostNonneg:0≤max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S):=
    (mul_nonneg (mul_nonneg hr (norm_nonneg _)) ((show (0:ℝ)≤1 from zero_le_one).trans (le_max_right _ _))).trans
      (le_max_left _ _)
  have enlarge:(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S))^J≤
      (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J:=by
    gcongr
  refine ⟨jetsPaid.1.trans enlarge,?_⟩
  intro k hk p hp₀
  obtain ⟨θ,d,z⟩:=p
  have eqn:=menu.coefficient_gaussian_jet_eq anchors hx stamp kernel frames metric j
    project coefficient θ d z (same θ hp₀.1 z hp₀.2 d) l k
  rw [eqn]
  exact (jetsPaid.2 k hk (θ,(d,z)) hp₀).trans enlarge

theorem OriginalTerminalTemplates.Anchors.HaarMenu.common_coefficient_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ w:Vg,w≠0→0<met w w) (metric:N.metric=(fun _=>met))
    {Z:Set Model} (inside:Z⊆N.domain)
    (close:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (boundedFrame:∀ z∈Z,‖N.frame z‖≤upper)
    (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (paid:book.GaussianJets δ₁ upper J price)
    (rows:WeightedJetBound J v Z N.row R) (jets:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound J v Z N.frame S)
    (cap:ℝ) (hcap:0≤cap) (angles:∀ l:anchors.Label i true,let a:=anchors.frozen l
      ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤cap) :
    P.JointCoefficientPrice J v Z ((J.factorial:ℝ)*price*
      (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  intro Θ K j count coefficient same l
  let project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  have contraction:‖project‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    simpa only [one_mul] using norm_le_pi_norm θ j
  exact menu.coefficient_joint_price anchors hx stamp kernel frames nominal registered positive metric
    inside close upper boundedFrame v small J R R₁ S price hp paid rows jets framesPaid j project
    contraction K cap hcap (fun θ hθ=>menu.product_body_bound anchors hx stamp kernel frames cap hcap
      angles θ (fun j=>hθ j (Set.mem_univ j))) (fun θ hθ=>hθ j (Set.mem_univ j)) coefficient same l

/-- The common damping floor and the complete zeroth-order price apply
to the same polynomial that enters the Gaussian table. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_bounds
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper λ value:ℝ) (paid:book.GaussianBounds δ₁ upper λ value)
    (z:Model) (metric:N.metric z=met)
    («near»:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁) (frame:‖N.frame z‖≤upper)
    (j:Fin P.count) (scale:ℝ) (hscale:scale∈Icc 0 r) (θ:bodies i (P.sheet j) (P.arity j)) (d:ℝ) :
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ.val) d
    (∀ u:Model,λ*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value := by
  intro mark
  let l:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen l
  obtain ⟨t,ht,pair⟩:=registered j
  let live:=anchors.matched l t ht
  let stem:=(fixed.mark,fixed.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    ((anchors.family i true l.1).stem_near l.2 t ht).le.trans (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact «near»
  obtain ⟨u,_,actual⟩:=menu.sheet_gaussian anchors hx stamp kernel frames j z metric θ
  have bound:=paid i true live stem move (N.row z) (fderiv ℝ N.row z) fits (N.frame z) frame
    scale hscale u.val u.property
  have source:=actual scale d
  have damping:=congrArg (fun v:StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
    ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target)))=>v.2.1) source
  refine ⟨fun x=>?_,(congrArg norm source).le.trans bound.2⟩
  change λ*‖x‖^2≤mark.damping x x
  rw [show mark.damping=_ from damping]
  exact bound.1 x

/-- The zeroth-order price applies throughout a purchased room whenever
the live row and its complete derivative remain in the common tube. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.raw_bound_at
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (upper M₀ K:ℝ) (paid:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale)
    (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met)
    («near»:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁) (frame:‖N.frame z‖≤upper)
    (inverse:‖metricKernelProjection met (N.row z)‖≤K) :
    ‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1) := by
  apply P.templateRaw_bound _ z hz M₀ (‖met.symm.toContinuousLinearMap‖*K)
  · intro j
    let l:anchors.Label i true := (menu.index j).val
    obtain ⟨p,member,eqn⟩ := registered j
    let live:=anchors.matched l p member
    let fixed:=anchors.frozen l
    let stem:=(fixed.mark,fixed.action)
    have move:_root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
      ((anchors.family i true l.1).stem_near l.2 p member).le.trans (by linarith only [δpos])
    have rowNear:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)≤δ₁ := by
      rw [show live.nominalJetPair book=nominal from eqn]
      exact «near»
    rw [menu.joint_column_at_scale anchors hx stamp kernel frames j z hz stress metric]
    exact (paid i true live stem move (N.row z) (fderiv ℝ N.row z) rowNear (N.frame z) frame).1
  · exact normalizedMeanGraphRead_norm N y P.graph P.coordinates menu.center_projection
      menu.coordinates_norm met z metric K inverse

/-- Spatial jets of the complete Haar covector and its actual coordinate
vector on a common observation set. The derivative of the row is charged
at one higher order and contributes the displayed inverse width. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.spatial_prices_of_jet
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S K price upper:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price angularScale)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (framesPaid:∀ z∈Z,‖N.frame z‖≤upper) (rowPaid:WeightedJetBound J v Z N.row R)
    (derivativePaid:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R R₁)) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) reader ∧
      ∀ j:Fin P.count,
        WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col ∧
        WeightedJetBound J v Z (fun z=>P.vector z j) (2^J*reader*col) := by
  intro host col reader
  have inside:Z⊆N.domain := obs.trans P.inDomain
  have read := normalizedMeanGraphRead_weighted_jets N y P.graph P.coordinates menu.center_projection
    menu.coordinates_norm met positive metric inside v J R K hK rowPaid inverse
  refine ⟨read,?_⟩
  intro j
  let l : anchors.Label i true := (menu.index j).val
  let A:=anchors.family i true l.1
  obtain ⟨z₀,member,registeredPair⟩ := registered j
  let live:=anchors.matched l z₀ member
  let fixed:=anchors.frozen l
  let stem:=(fixed.mark,fixed.action)
  have move : _root_.Dist.dist stem (live.mark,live.action)<δ₁ :=
    (A.stem_near l.2 z₀ member).trans_le (by linarith only [δpos])
  have close (z:Model) (hz:z∈Z) : _root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁ := by
    rw [show live.nominalJetPair book=nominal from registeredPair]
    exact «near» z hz
  have actual := live.spatial_column_price_at_scale book N angularScale
    ⟨lt_of_lt_of_eq P.radius_pos menu.radius,menu.scale_le⟩ positive haar compact stem inside
    (fun z hz=>(max_lt_iff.mpr ⟨move,close z hz⟩).trans_le δsmall) v J R R₁ S price hp rowPaid derivativePaid framePaid
    (fun z hz=>(all i true live stem move.le (N.row z) (fderiv ℝ N.row z) (close z hz).le
      (N.frame z) (framesPaid z hz)).2)
  have eq : EqOn (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z))
      (fun z=>live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem z)) P.window := by
    intro z hz
    rw [←P.menu_column z hz j]
    exact menu.joint_column_at_scale anchors hx stamp kernel frames j z hz stress (metric (P.inDomain hz))
  let H:=max (max ‖stem‖ (max R R₁)) S
  have hH : H≤host := max_le_max (max_le_max (anchors.stem_le l) le_rfl) le_rfl
  have hH₀ : 0≤H := framePaid.1.trans (le_max_right _ _)
  have scalar : (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*H)^J≤col := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hp)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH (by positivity))) _
  have priceCol : WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col := by
    refine ⟨actual.1.trans scalar,?_⟩
    intro k hk z hz
    rw [((eq.eventuallyEq_of_mem (P.openWindow.mem_nhds (obs hz))).iteratedFDeriv ℝ k).eq_of_nhds]
    exact (actual.2 k hk z hz).trans scalar
  refine ⟨priceCol,?_⟩
  exact weighted_jet_apply (nativeMeanGraphRead N P.graph P.coordinates)
    (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) P.openWindow
    ((nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain) (P.regular j)
    obs v J read priceCol

theorem OriginalTerminalTemplates.Anchors.HaarMenu.spatial_prices
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (R S K price upper:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (framesPaid:∀ z∈Z,‖N.frame z‖≤upper) (rowPaid:WeightedJetBound (J+1) v Z N.row R)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R (R/(v:ℝ)))) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) reader ∧
      ∀ j:Fin P.count,
        WeightedJetBound J v Z (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) col ∧
        WeightedJetBound J v Z (fun z=>P.vector z j) (2^J*reader*col) := by
  have rowJ : WeightedJetBound J v Z N.row R :=
    ⟨rowPaid.1,fun k hk=>rowPaid.2 k (hk.trans (Nat.le_succ _))⟩
  exact menu.spatial_prices_of_jet anchors hx stamp kernel frames nominal registered positive
    haar compact stress metric obs v J R (R/(v:ℝ)) S K price upper hK hp all «near» framesPaid rowJ
    (weighted_jet_fderiv N.row Z v J rowPaid) framePaid inverse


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
    ∃ κ>0,∀ (centers:«ι»→Model) (s:Scale) (small:(s:ℝ)≤1) (i:«ι»),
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

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (B:Set Model) (inside:B⊆P.window)
    («near»:∀ z∈B,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈B,‖N.frame z‖<upper)
    (raw:∀ z∈B,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖<rawCost)
    (small:∀ z∈B,∀ j,‖P.vector z j-P.vector y j‖<γ) : B⊆W.domain :=
  fun z hz=>W.accept z (inside hz) («near» z hz) (frame z hz) (raw z hz) (small z hz)

/- Pay motion of each true column on a closed observation ball using
its first spatial derivative at the purchased width. -/
/-- Compare the actual fixed Haar columns and their kernel coordinates at two points of the first room. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.vector_oscillation
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k))
    (upper M₀ K price η δread:ℝ) (hM:0≤M₀) (hK:0≤K) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (read:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K C)
    (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (my:N.metric y=met) (mz:N.metric z=met)
    (withinY:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal≤δ₁/2)
    (withinZ:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (readY:‖N.row y-nominal.1‖<δread) (readZ:‖N.row z-nominal.1‖<δread)
    (fy:‖N.frame y‖≤upper) (fz:‖N.frame z‖≤upper)
    (drow:‖N.row z-N.row y‖≤η) (djet:‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η)
    (dframe:‖N.frame z-N.frame y‖≤η) (j:Fin P.count) :
    ‖P.vector z j-P.vector y j‖≤(‖met.symm.toContinuousLinearMap‖*K)*(price+M₀)*η := by
  let l:anchors.Label i true:=(menu.index j).val
  let A:=anchors.family i true l.1
  let T:=book.template i true l.1
  obtain ⟨p,hw,eq⟩:=registered j
  let live:=anchors.matched l p hw
  let fixed:=anchors.frozen l
  let stem:=(fixed.mark,fixed.action)
  have eqn:live.nominalJetPair book=nominal:=eq
  have stemClose:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    (A.stem_near l.2 p hw).le.trans (by linarith only [δpos])
  have inside (u:Model) («near»:_root_.Dist.dist (N.row u,fderiv ℝ N.row u) nominal≤δ₁/2) :
      ‖N.row u-(live.nominalJetPair book).1‖≤δ₁/2 ∧
        ‖fderiv ℝ N.row u-(live.nominalJetPair book).2‖≤δ₁/2 := by
    rw [eqn]
    exact ⟨by simpa only [dist_eq_norm] using (le_max_left (_root_.Dist.dist (N.row u) nominal.1)
      (_root_.Dist.dist (fderiv ℝ N.row u) nominal.2)).trans «near»,
      by simpa only [dist_eq_norm] using (le_max_right (_root_.Dist.dist (N.row u) nominal.1)
        (_root_.Dist.dist (fderiv ℝ N.row u) nominal.2)).trans «near»⟩
  have cy:=inside y withinY
  have cz:=inside z withinZ
  have buyer:=T.anchored_column_oscillation pos haar compact δpos δsmall A l.2 p hw angularScale
    (lt_of_lt_of_eq P.radius_pos menu.radius) menu.scale_le N y z hη hp cy.1 cz.1 cy.2 cz.2 fy fz drow djet dframe
    (fun C nearC=>onto C (by simpa only [←eqn] using nearC))
  have diff:‖live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem z)-
      live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem y)‖≤price*η:=by
    apply buyer
    intro C hC D₁ hD b hb
    have nearCD:_root_.Dist.dist (C,D₁) (live.nominalJetPair book)≤δ₁ :=
      max_le (by simpa only [dist_eq_norm] using hC) (by simpa only [dist_eq_norm] using hD)
    exact (one i true live stem stemClose C D₁ nearCD b hb).2 1 le_rfl
  let col (u:Model):=N.primaryColumn u (P.sheetLaw j) (P.mark j u)
  have identify (u:Model) (hu:u∈P.window) (hm:N.metric u=met) :
      col u=live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem u):=by
    rw [show col u=(P.menu u hu).column j from (P.menu_column u hu j).symm]
    exact menu.joint_column_at_scale anchors hx stamp kernel frames j u hu stress hm
  have centerNear:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁:=by
    rw [eqn]
    exact withinY.trans (half_le_self δpos.le)
  have basePrice:‖col y‖≤M₀:=by
    rw [identify y P.atCenter my]
    exact (value i true live stem stemClose (N.row y) (fderiv ℝ N.row y) centerNear (N.frame y) fy).1
  have moveCol:‖col z-col y‖≤price*η:=by rw [identify z hz mz,identify y P.atCenter my];exact diff
  let O:=Metric.ball nominal.1 δread
  have valid (C:Vg→L[ℝ]ObsOut) (hC:C∈O) := read C (by simpa only [Metric.mem_ball,dist_eq_norm] using hC)
  exact normalizedMeanGraphColumn_oscillation N y z P.graph P.coordinates menu.center_projection
    menu.coordinates_norm met pos my mz O Metric.isOpen_ball (convex_ball _ _) (fun C hC=>(valid C hC).1)
    (by simpa only [Metric.mem_ball,dist_eq_norm] using readY)
    (by simpa only [Metric.mem_ball,dist_eq_norm] using readZ) hK hη hp hM
    (fun C hC=>(valid C hC).2) drow col basePrice moveCol

/-- The original coordinate margin persists on any specified subset of the first room
where its three measured fields have the prepaid oscillation. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains_of_column_motion
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K₀ γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (Z:Set Model) (yZ:y∈Z) (inside:Z⊆P.window)
    (K₁ price η δread:ℝ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (reader:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K₁ C)
    (price₀:∀ z∈Z,‖metricKernelProjection met (N.row z)‖≤K₀)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (rowIn:∀ z∈Z,‖N.row z-nominal.1‖<δread) (frame:∀ z∈Z,‖N.frame z‖<upper)
    (motion:∀ z∈Z,‖N.row z-N.row y‖≤η ∧ ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η)
    (fits:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ) : Z⊆W.domain := by
  have fullNear z (hz:z∈Z):_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁:=
    («near» z hz).trans_lt (half_lt_self δpos)
  apply W.contains anchors hx stamp kernel frames Z inside fullNear frame
  · intro z hz
    have raw:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K₀
      value z (inside hz) stress (metric (P.inDomain (inside hz))) (fullNear z hz).le (frame z hz).le (price₀ z hz)
    exact raw.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    obtain ⟨drow,djet,dframe⟩:=motion z hz
    exact (menu.vector_oscillation anchors hx stamp kernel frames nominal registered pos haar compact
      upper M₀ K₁ price η δread hM hK hp hη value one onto reader z (inside hz) stress
      (metric (P.inDomain P.atCenter)) (metric (P.inDomain (inside hz))) («near» y yZ) («near» z hz)
      (rowIn y yZ) (rowIn z hz) (frame y yZ).le (frame z hz).le drow djet dframe j).trans_lt fits

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_spatial_price
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (paid:book.WholeHaarPrice δ₁ upper 0 M₀)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (inverse:∀ z∈Metric.closedBall y s,‖metricKernelProjection met (N.row z)‖≤K)
    (w:{t:ℝ // 0<t}) (fee:ℝ)
    (cost:∀ j:Fin P.count,WeightedJetBound 1 w (Metric.closedBall y s) (fun z=>P.vector z j) fee)
    (room:s*fee<γ*(w:ℝ)) : Metric.closedBall y s⊆W.domain := by
  refine W.contains anchors hx stamp kernel frames _ inside «near» frame ?_ ?_
  · intro z hz
    have h:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K
      paid z (inside hz) stress (metric (P.inDomain (inside hz))) («near» z hz).le (frame z hz).le (inverse z hz)
    exact h.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    let f:=fun z=>P.vector z j
    have derivative (p:Model) (hp:p∈Metric.closedBall y s) : ‖fderiv ℝ f p‖≤fee/(w:ℝ) := by
      apply (le_div_iff₀ w.property).mpr
      simpa only [mul_comm, pow_one, norm_iteratedFDeriv_one] using (cost j).2 1 le_rfl p hp
    have diff (p:Model) (hp:p∈Metric.closedBall y s) : DifferentiableAt ℝ f p :=
      ((P.vector_smooth j).contDiffAt (P.openWindow.mem_nhds (inside hp))).differentiableAt (by simp)
    have estimate := (convex_closedBall y s).norm_image_sub_le_of_norm_fderiv_le diff derivative
      (Metric.mem_closedBall_self hs) hz
    have displacement:‖z-y‖≤s := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc
      ‖P.vector z j-P.vector y j‖≤(fee/(w:ℝ))*‖z-y‖:=estimate
      _≤(fee/(w:ℝ))*s:=mul_le_mul_of_nonneg_left displacement (div_nonneg (cost j).1 w.property.le)
      _=(s*fee)/(w:ℝ):=by ring
      _<γ:=(div_lt_iff₀ w.property).mpr room

/-- Test a prescribed observation radius against the paid spatial row,
its derivative, the frame, and the variation of the fixed Haar menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_row_frame
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (w:{t:ℝ // 0<t}) (R R₁ S price:ℝ) (hK:0≤K) (hp:0≤price)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀) (derivative:book.WholeHaarPrice δ₁ upper 1 price)
    (rowPaid:WeightedJetBound 1 w (Metric.closedBall y s) N.row R)
    (firstPaid:WeightedJetBound 1 w (Metric.closedBall y s) (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound 1 w (Metric.closedBall y s) N.frame S)
    (inverse:∀ z∈Metric.closedBall y s,FullMeanReaderJetPrice met 1 K (N.row z)) :
    let H:=max (max anchors.stemBudget (max R R₁)) S
    let vectorFee:=2*(‖met.symm.toContinuousLinearMap‖*(K*(1+2*R)))*(price*(1+2*H))
    s*vectorFee<γ*(w:ℝ) → Metric.closedBall y s⊆W.domain := by
  intro H vectorFee fits
  obtain ⟨_,columns⟩ := menu.spatial_prices_of_jet anchors hx stamp kernel frames
    nominal registered positive haar compact stress metric inside w 1 R R₁ S K price upper
    hK hp derivative «near» (fun z hz=>(frame z hz).le) rowPaid firstPaid framePaid inverse
  refine W.closedBall_of_spatial_price anchors hx stamp kernel frames registered value
    stress metric s hs inside «near» frame (fun z hz=>(inverse z hz).1) w vectorFee ?_ fits
  intro j
  simpa [vectorFee,H,Nat.factorial,add_assoc] using (columns j).2

theorem OriginalTerminalTemplates.Anchors.HaarMenu.template_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper A B γ:ℝ)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal<δ₁)
    (frame:‖N.frame y‖<upper) (hγ:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1→∃ j,γ≤ inner ℝ (P.vector y j) u)
    (columns:∀ j,‖(P.menu y P.atCenter).column j‖≤A)
    (reader:‖nativeMeanGraphRead N P.graph P.coordinates y‖≤B) :
    Nonempty (menu.TemplateWindow anchors hx stamp kernel frames nominal upper (max A (max B 1)+1) (γ/2)) := by
  classical
  let slots:=menu.slots anchors hx stamp kernel frames
  let Mraw:=max A (max B 1)+1
  let shape:=fun z=>(N.row z,fderiv ℝ N.row z)
  let W₀:=P.window ∩ shape ⁻¹' Metric.ball nominal δ₁
  let W₁:=W₀∩N.frame ⁻¹' Metric.ball 0 upper
  let W₂:=W₁∩(P.templateRaw slots) ⁻¹' Metric.ball 0 Mraw
  let W:=W₂ ∩ (fun z=>P.vector z-P.vector y) ⁻¹' Metric.ball (0:Fin P.count→CriticalEmbedding.E n) (γ/2)
  have shapeC:ContinuousOn shape P.window := ((N.rowSmooth.prodMk
    (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp))).mono P.inDomain).continuousOn
  have op₀:IsOpen W₀:=shapeC.isOpen_inter_preimage P.openWindow Metric.isOpen_ball
  have sub₀:W₀⊆P.window:=inter_subset_left
  have op₁:IsOpen W₁:=(N.frameSmooth.mono (sub₀.trans P.inDomain)).continuousOn.isOpen_inter_preimage op₀ Metric.isOpen_ball
  have sub₁:W₁⊆P.window:=inter_subset_left.trans sub₀
  have reg:=P.templateRaw_smooth slots
  have op₂:IsOpen W₂:=(reg.mono sub₁).continuousOn.isOpen_inter_preimage op₁ Metric.isOpen_ball
  have sub₂:W₂⊆P.window:=inter_subset_left.trans sub₁
  have vec:ContDiffOn ℝ ∞ P.vector W₂:=(contDiffOn_pi.mpr P.vector_smooth).mono sub₂
  have op:IsOpen W:=(vec.sub contDiffOn_const).continuousOn.isOpen_inter_preimage op₂ Metric.isOpen_ball
  have sub:W⊆P.window:=inter_subset_left.trans sub₂
  have accept (z:Model) (hz:z∈P.window) (jump:_root_.Dist.dist (shape z) nominal<δ₁)
      (fc:‖N.frame z‖<upper) (raw:‖P.templateRaw slots z‖<Mraw)
      (small:∀ j,‖P.vector z j-P.vector y j‖<γ/2) : z∈W := by
    have delta:‖P.vector z-P.vector y‖<γ/2:=(pi_norm_lt_iff (half_pos hγ)).mpr small
    exact ⟨⟨⟨⟨hz,jump⟩,by simpa only [Metric.mem_ball,dist_zero_right] using fc⟩,
      by simpa only [Metric.mem_ball,dist_zero_right] using raw⟩,
      by simpa only [Metric.mem_ball,dist_zero_right] using delta⟩
  have cy:y∈W:=accept y P.atCenter «near» frame
    ((P.templateRaw_bound slots y P.atCenter A B columns reader).trans_lt (by dsimp [Mraw]; linarith))
    (fun _=>by simpa only [sub_self,norm_zero] using half_pos hγ)
  have margin (z:Model) (hz:z∈W) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
      ∃ j,γ/2≤ inner ℝ (P.vector z j) u := by
    obtain ⟨j,h⟩:=floor u unit
    have dv:‖P.vector z-P.vector y‖<γ/2:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.2
    have diff:‖P.vector z j-P.vector y j‖≤γ/2:=(norm_le_pi_norm (P.vector z-P.vector y) j).trans dv.le
    have h₁:=real_inner_le_norm (P.vector y j-P.vector z j) u
    rw [inner_sub_left,unit,mul_one,norm_sub_rev] at h₁
    exact ⟨j,by linarith⟩
  refine ⟨{domain:=W,opened:=op,center:=cy,subset:=sub,row_near:=fun _ hz=>hz.1.1.1.2,
    frame_bound:=?_,regular:=reg.mono sub,cost:=?_,margin:=?_,hull:=?_,accept:=accept}⟩
  · intro z hz
    have h:‖N.frame z‖<upper:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.1.1.2
    exact h.le
  · intro z hz
    have h:‖P.templateRaw slots z‖<Mraw:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.1.2
    exact h.le
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z (sub hz) a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,by rw [real_inner_comm u (P.vector z j)];exact hj⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

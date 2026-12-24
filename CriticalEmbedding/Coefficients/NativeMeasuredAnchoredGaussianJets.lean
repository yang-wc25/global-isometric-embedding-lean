import CriticalEmbedding.Coefficients.NativeMeasuredHaarPriceCore
import CriticalEmbedding.Coefficients.NativeMeasuredHaarRatio
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredHaarMenu

/-! Modular slice `NativeMeasuredAnchoredGaussianJets` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_room_at_initial_entry (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∀ Kfast:ℝ,
      (∀ (trm:Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
        ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
          let w:=((extChartAt IM (chart i)) x,angleMark trm x,t)
          let T:=completeObservationMap names (Nrm x) frame
          let op:=nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          let first:=nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          ‖T.comp (op w)‖≤Kfast ∧ ‖((ContinuousLinearMap.compL ℝ Vg _ ObsOut) T).comp (first w)‖≤Kfast) →
      ∀ (m₀ J:ℕ) (K δread tol η b bill lowBound Λ entry H maxμ:ℝ),
      0<η → η+tol≤δread → δread≤r →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame) m₀ J L α₀ bill lowBound 1
        (tol+Kfast) (tol+Kfast) K r η b Λ entry H maxμ →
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
      ∀ (par:PhysicalFeedbackParameters n 0) (x:ℝ),
        sampledFeedbackBand true par x →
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
          N.frame y=actual y ∧ (∀v:ObsOut,‖N.frame y v‖=‖strength₁ y v‖) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.frame 2 ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,
            P.window=Metric.ball y t ∧ EqOn N.forcing source P.window ∧
            (P.menu y P.atCenter).Signed ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) :=
  anchors.first_room_at_initial_entry_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (blocks:=blocks)
    r ⟨δpos.trans_le δsmall,le_rfl⟩ charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Buy the row, frame, forcing, and first Haar menu at one feedback scale of the reached state. -/
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_room_with_orders (sampleAll:Bool:=false) (grades : PaidMaterialGrades n) (flight : Bool := true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase (grades.grade stage m₁) returns (0:Fin 2).castSucc+3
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
        MaterialAngularScales sampleAll r fun angularScale =>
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
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  obtain ⟨Kfast,kp,rowBuy⟩ := reached_mtj_forcing_plateau_on_sampled_band_with_orders (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout met positive eb
  obtain ⟨_,_,frameBuy⟩ := reached_mtj_frame_on_sampled_band_with_orders (grades:=grades) (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,kp,?_⟩
  intro stage m₁ K δread tol η b hη hb enough readCap returns J bought
  obtain ⟨entry,entryPos,rowPaid⟩ := rowBuy stage m₁ K δread tol η b r hη hb
    (δpos.trans_le δsmall) enough bought
  obtain ⟨_,_,_,_,framePrice⟩:=frameBuy K tol
  obtain ⟨entryF,entryFPos,framePaid⟩:=framePrice stage m₁ (2*b) η (by positivity) hη
  refine ⟨min entry entryF,lt_min entryPos entryFPos,?_⟩
  intro a ha centers start small state low standard highOrder exp budget i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» par angle band
  apply MaterialAngularScales.prove (δpos.trans_le δsmall)
  intro angularScale fitsAngle fixed
  intro t source
  have centerData:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw met (J+513) δread K bought
    terminalWidth a (centers i) y hy
  have centerMove:_root_.Dist.dist (field y) old<tol:=
    (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt «near»
  have atCenter:=centerData (field y) (by
    rw [←dist_eq_norm]
    exact centerMove.le.trans (by linarith only [hη,enough]))
  obtain ⟨v,kv,uv⟩ := (actual_full_row_unit_stress basis₀ «D» j₀ g xm hx names (field y) atCenter.1.1).2
  obtain ⟨_,_,_,_,both⟩:=nodes v kv uv
  obtain ⟨_,_,_,_,_,node,_⟩:=both 1 (Or.inl rfl)
  obtain ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,
    graph,fit,sub,proj,inclusion⟩:=
    rowPaid a ha centers start small state low standard highOrder exp (budget.trans (min_le_left _ _))
      columns y hy v 1 r node «near» par angle band
  have atN:y∈N.domain:=sub (fit (Metric.mem_closedBall_self (by positivity)))
  have lowPrice:FullMetricRowJetPrice met 1 K (field y):=
    ⟨atCenter.1.1,atCenter.1.2.1,atCenter.1.2.2.1,fun k hk=>atCenter.1.2.2.2 k (by omega)⟩
  obtain ⟨_,_,_,_,_,frameField⟩:=framePaid a ha centers start small state low standard highOrder exp
    (budget.trans (min_le_right _ _)) columns normals y hy N atN aff val der met lowPrice «near»
  obtain ⟨hframe,_,frameMove,_,frameCost⟩:=frameField par angle band
  have timeEq:(2*b)*Real.sqrt (state.amplitude^angle)=2*t:=by dsimp only [t];ring
  obtain ⟨P,sameGraph,sameWindow,forceP,signed,menu,receipt⟩:=
    anchors.reached_first_room_of_plateau_at_scale (N:=N)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale fitsAngle a charts (centers i) atChart atPoint
      solve hs rangeχ marked imm rad geom rot hd hsf hds hw positive stress (isHaar i) (compact i)
      (mass i) field (congrFun metN y) val der nodes source t δread ht lim readCap forces graph
      fit sub proj inclusion (fun z hz=>(prices z hz).1)
  refine ⟨ht,N,aff,stress,metN,val,der,dom,lim,domain,forces,prices,rowCost,jetCost,motion,?_,?_,
    P,sameWindow,forceP,signed,?_,menu,receipt⟩
  · simpa only [timeEq] using frameMove
  · simpa only [timeEq] using frameCost
  · simpa only [sameGraph] using fit

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_gaussian_flight_room (flight : Bool := true) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) :=
  anchors.first_gaussian_flight_room_with_orders (grades:=PaidMaterialGrades.blockGrades n) (flight:=flight) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.first_feedback_room (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ Kfast>0,∀ (stage m₁:ℕ) (K δread tol η b:ℝ), 0<η → 0<b → η+tol≤δread → δread≤r →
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
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  exact anchors.first_gaussian_flight_room (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P) := by
  obtain ⟨P,same,signed,menu,_⟩ := anchors.reached_material_haar_room_with_window
    (N:=N) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass
    atN demand force hits «near»
  exact ⟨P,same,signed,⟨menu⟩⟩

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
  exact (Finset.single_le_sum (fun k _=>norm_nonneg ((anchors.frozen k).mark,(anchors.frozen k).action))
    (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun k _=>norm_nonneg
      ((anchors.frozen (i:=i) (side:=true) k).mark,(anchors.frozen k).action))) (Finset.mem_univ i))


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

theorem OriginalTerminalTemplates.Anchors.HaarMenu.joint_column_at_scale
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let fz := anchors.frozen (menu.index j).val
    (P.menu z hz).column j=(fz.jointColumnAtScale (registry:=book) angularScale)
      (((fz.mark,fz.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  rw [P.menu_column z hz,menu.column_eq j z]
  exact ((anchors.frozen (menu.index j).val).jointColumnAtScale_at (registry:=book) (N:=N) angularScale z stress metric).symm


theorem OriginalTerminalTemplates.Anchors.HaarMenu.joint_column
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (j:Fin P.count) (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let fz := anchors.frozen (menu.index j).val
    (P.menu z hz).column j=(fz.jointColumn (registry:=book))
      (((fz.mark,fz.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  rw [P.menu_column z hz,menu.column_eq j z]
  exact ((anchors.frozen (menu.index j).val).jointColumn_at (registry:=book) (N:=N) z stress metric).symm


def matchingAngularSpace {l k:ℕ} (equal:l=k) :
    NativeMarkSource 96 l ≃ₗᵢ[ℝ] NativeMarkSource 96 k := by
  cases equal
  exact LinearIsometryEquiv.refl ℝ _

theorem matchingAngularSpace_heq {l k:ℕ} (equal:l=k) (θ:NativeMarkSource 96 l) :
    HEq θ (matchingAngularSpace equal θ) := by
  cases equal
  rfl

/-- The coordinate map for a selected sheet changes only the dependent
angular arity. It preserves the norm and introduces no new angle or measure. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    NativeMarkSource 96 (P.arity j)≃ₗᵢ[ℝ]
      NativeMarkSource 96 ((anchors.frozen (menu.index j).val).haarArity (registry:=book)) :=
  matchingAngularSpace (menu.arity_eq j)

theorem matchingAngularSpace_mem {H:Type*} (body:H→∀ k,Set (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) {θ:NativeMarkSource 96 k₁}
    (member:θ∈body i₁ k₁) : matchingAngularSpace arity θ∈body i₂ k₂ := by
  cases sheet
  cases arity
  exact member

theorem OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle_maps
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    let fz:=anchors.frozen (menu.index j).val
    MapsTo (menu.sourceAngle anchors hx stamp kernel frames j) (bodies i (P.sheet j) (P.arity j))
      (bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))) :=
  fun _ member=>matchingAngularSpace_mem (bodies i) (menu.sheet_eq j) (menu.arity_eq j) member

open MeasureTheory Endpoint in
theorem matchingRadialSheet {H:Type*}
    (body:H→∀k,Set (NativeMarkSource 96 k)) (law:H→∀k,Measure (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) :
    ∃ read:nativeRadialBody (body i₁ k₁)≃ᵐnativeRadialBody (body i₂ k₂),
      MeasurePreserving read
        (compactMaterialHaar (nativeRadialBody (body i₁ k₁)) (nativeRadialLaw (law i₁ k₁)))
        (compactMaterialHaar (nativeRadialBody (body i₂ k₂)) (nativeRadialLaw (law i₂ k₂))) ∧
      ∀ t,(nativeRadialSourceSplit k₂ (read t).val)=
        (matchingAngularSpace arity (nativeRadialAngularKey _ t).val,(nativeRadialSourceSplit k₁ t.val).2) := by
  cases sheet
  cases arity
  exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _=>rfl⟩

open MeasureTheory Endpoint in
/-- Both components of the original radial draw are preserved by the
coordinate identification between the material label and the early sheet. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.radial_source_angle
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) (j:Fin P.count) :
    let fz:=anchors.frozen (menu.index j).val
    let K:=bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))
    let μ:=laws i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book))
    ∃ read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐnativeRadialBody K,
      MeasurePreserving read
        (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
          (nativeRadialLaw (laws i (P.sheet j) (P.arity j))))
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
      ∀ t,(nativeRadialSourceSplit _ (read t).val)=
        (menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ t).val,
          (nativeRadialSourceSplit _ t.val).2) :=
  matchingRadialSheet (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j)


/-- The angular map of one label in the actual product source is a
coordinate projection followed by an isometry. Its norm is at most one
for every size of the active menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_angle_norm
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    let proj:((h:Fin P.count)→NativeMarkSource 96 (P.arity h))→L[ℝ]NativeMarkSource 96 (P.arity j):=
      ContinuousLinearMap.proj j
    ‖(menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp proj‖≤1 := by
  intro proj
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro θ
  change ‖menu.sourceAngle anchors hx stamp kernel frames j (θ j)‖≤1*‖θ‖
  rw [LinearIsometryEquiv.norm_map,one_mul]
  exact norm_le_pi_norm θ j

/-- The early angular bound covers the entire common product body at once.
Only the fixed labels enter the bound, and the norm on the common product
is its finite supremum. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_body_bound
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (cap:ℝ) (nonneg:0≤cap)
    (paid:∀ l:anchors.Label i true,let a:=anchors.frozen l
      ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤cap)
    (θ:(j:Fin P.count)→NativeMarkSource 96 (P.arity j))
    (member:∀ j,θ j∈bodies i (P.sheet j) (P.arity j)) : ‖θ‖≤cap := by
  apply (pi_norm_le_iff_of_nonneg nonneg).mpr
  intro j
  have bound:=paid (menu.index j).val (menu.sourceAngle anchors hx stamp kernel frames j (θ j))
    (menu.sourceAngle_maps anchors hx stamp kernel frames j (member j))
  simpa only [LinearIsometryEquiv.norm_map] using bound

theorem corresponding_angular_sample {H:Type*} (body:H→∀ k,Set (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂) (θ:body i₁ k₁) :
    ∃ t:body i₂ k₂,HEq θ.val t.val := by
  cases sheet
  cases arity
  exact ⟨θ,HEq.rfl⟩

theorem read_corresponding_angle {B₀:Type*} {k₁ k₂:ℕ} (arity:k₁=k₂)
    {f₁:NativeMarkSource 96 k₁→B₀} {f₂:NativeMarkSource 96 k₂→B₀} (field:HEq f₁ f₂)
    {θ₁:NativeMarkSource 96 k₁} {θ₂:NativeMarkSource 96 k₂} (sample:HEq θ₁ θ₂) (a:ℝ) :
    f₁ (a • θ₁)=f₂ (a • θ₂) := by
  cases arity
  rw [eq_of_heq field,eq_of_heq sample]

/-- Equality holds at every angular increment, so angular derivatives at
a boundary point of the compact integration body use the same formula. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian_at_shift
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (metric:N.metric z=met) (scale:ℝ)
    (θ:NativeMarkSource 96 (P.arity j)) (d:ℝ) :
    let a:=anchors.frozen (menu.index j).val
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ) d
    (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
      a.gaussianRaw book (scale • menu.sourceAngle anchors hx stamp kernel frames j θ,
        frozen_mean_host N (a.mark,a.action) z) := by
  intro a mark
  exact (P.sheetPolynomial_parameters j z (scale • θ) d).trans
    (read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j z metric)
      (matchingAngularSpace_heq (menu.arity_eq j) θ) scale)

/-- At a point of the compact-center collar the actual Gaussian parameters
agree as germs in the original angular input, the width, and the center.
Every named copy of the ground coefficient uses the same two vectors. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_germ
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (metric:N.metric=(fun _=>met)) (j:Fin P.count)
    {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (θ:Θ) (d:ℝ) (z:Model)
    (same:coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) :
    let a:=anchors.frozen (menu.index j).val
    let angle:Θ→L[ℝ]NativeMarkSource 96 (a.haarArity (registry:=book)):=
      (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
    (fun p=>let mark:=coefficient p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) =ᶠ[𝓝 (θ,(d,z))]
      fun p=>a.gaussianRaw book (P.samplingRadius • angle p.1,
        frozen_mean_host N (a.mark,a.action) p.2.2) := by
  intro a angle
  filter_upwards [same] with p hp
  simp only [hp,repeatGroundCoefficient]
  exact menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j p.2.2 (congrFun metric p.2.2)
    P.samplingRadius (project p.1) p.2.1

theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_gaussian_jet_eq
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (metric:N.metric=(fun _=>met)) (j:Fin P.count)
    {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (θ:Θ) (d:ℝ) (z:Model)
    (same:coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) (k:ℕ) :
    let a:=anchors.frozen (menu.index j).val
    let angle:Θ→L[ℝ]NativeMarkSource 96 (a.haarArity (registry:=book)):=
      (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
    iteratedFDeriv ℝ k (fun p=>let mark:=coefficient p
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))) (θ,(d,z))=
      iteratedFDeriv ℝ k (fun p=>a.gaussianRaw book (P.samplingRadius • angle p.1,
        frozen_mean_host N (a.mark,a.action) p.2.2)) (θ,(d,z)) := by
  intro a angle
  exact ((menu.coefficient_gaussian_germ anchors hx stamp kernel frames metric j project coefficient
    θ d z same l).iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

/-- The actual polynomial in the room has the original addressed
frequency, two Hessians and both ground vectors for every displacement. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.sheet_gaussian
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (hm:N.metric z=met) (θ:bodies i (P.sheet j) (P.arity j)) :
    let fz:=anchors.frozen (menu.index j).val
    ∃ u:bodies i (fz.haarSheet (registry:=book)) (fz.haarArity (registry:=book)),HEq θ.val u.val ∧
      ∀ scale d:ℝ,
        let point:=(z,(P.original j).offset z+scale • θ.val)
        let mark:=P.sheetPolynomial j 1 point d
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
          fz.gaussianRaw book (scale • u.val,frozen_mean_host N (fz.mark,fz.action) z) := by
  intro fz
  obtain ⟨u,matched⟩:=corresponding_angular_sample (bodies i) (menu.sheet_eq j) (menu.arity_eq j) θ
  refine ⟨u,matched,?_⟩
  intro scale d point mark
  exact (P.sheetPolynomial_parameters j z (scale • θ.val) d).trans
    (read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j z hm) matched scale)

def OriginalTerminalTemplates.Anchors.HaarMenu.CommonPair
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) : Prop :=
  ∀ j:Fin P.count,let l:anchors.Label i true:=(menu.index j).val
    ∃ z:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,∃ member:z∈(anchors.family i true l.1).window l.2,
      (anchors.matched l z member).nominalJetPair book=nominal

open MeasureTheory Endpoint in
theorem matchingAngularSpace_failure {H:Type*}
    (body:H→∀ k,Set (NativeMarkSource 96 k)) (law:H→∀k,Measure (NativeMarkSource 96 k))
    {i₁ i₂:H} {k₁ k₂:ℕ} (sheet:i₁=i₂) (arity:k₁=k₂)
    (f:NativeMarkSource 96 k₂→ℝ) (τ₀:ℝ) :
    compactMaterialHaar (body i₁ k₁) (law i₁ k₁)
      (spectralFailure (fun t:body i₁ k₁=>f (matchingAngularSpace arity t.val)) τ₀)=
    compactMaterialHaar (body i₂ k₂) (law i₂ k₂)
      (spectralFailure (fun t:body i₂ k₂=>f t.val) τ₀) := by
  cases sheet
  cases arity
  rfl

/-- All candidate sheets are finite before any spatial site or angular mark is selected. -/
def OriginalTerminalTemplates.Anchors.ordinaryRatioBudget : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,|((anchors.frozen l).ordinaryRatioFee book)|

theorem OriginalTerminalTemplates.Anchors.ordinaryRatioBudget_spec :
    1≤anchors.ordinaryRatioBudget ∧ ∀i,∀l:anchors.Label i true,
      (anchors.frozen l).ordinaryRatioFee book≤anchors.ordinaryRatioBudget := by
  classical
  let fee:=fun (i:«ι»)(l:anchors.Label i true)=>(anchors.frozen l).ordinaryRatioFee book
  have nonneg(i:«ι»):0≤∑l:anchors.Label i true,|fee i l|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have total:0≤∑i:«ι»,∑l:anchors.Label i true,|fee i l|:=Finset.sum_nonneg fun i _=>nonneg i
  change 1≤1+_ ∧ _
  constructor
  · linarith
  intro i l
  have first:=Finset.single_le_sum (f:=fun l:anchors.Label i true=>|fee i l|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ l)
  have second:=Finset.single_le_sum (f:=fun i:«ι»=>∑l:anchors.Label i true,|fee i l|)
    (fun i _=>nonneg i) (Finset.mem_univ i)
  change fee i l≤1+∑i:«ι»,∑l:anchors.Label i true,|fee i l|
  linarith [le_abs_self (fee i l)]

/-- The rate on the actual sheet is calculated before cubature. Its source coordinate
is exactly the one used to evaluate the Gaussian at this site. -/
def OriginalTerminalTemplates.Anchors.HaarMenu.ordinaryRatio
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (θ:bodies i (P.sheet j) (P.arity j)) : ℝ :=
  let a:=anchors.frozen (menu.index j).val
  a.ordinaryRatio book N (a.mark,a.action) z P.samplingRadius
    (menu.sourceAngle anchors hx stamp kernel frames j θ.val)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.fieldRatio_eq
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) (z:Model) (metric:N.metric z=met) :
    P.fieldRatio j z=menu.ordinaryRatio anchors hx stamp kernel frames j z := by
  funext t
  exact read_corresponding_angle (menu.arity_eq j) (menu.ratio_eq j z metric)
    (matchingAngularSpace_heq (menu.arity_eq j) t.val) P.samplingRadius

open MeasureTheory Endpoint in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    {demand:Model→StrongDual ℝ Vg}
    (receipt:menu.WindowReceipt anchors hx stamp kernel frames demand)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z:Model) (hz:z∈P.window)
    (j:Fin P.count) (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)≤
      ENNReal.ofReal (anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  let l:anchors.Label i true:=(menu.index j).val
  let a:=anchors.frozen l
  let stem:=(a.mark,a.action)
  have fit:=((receipt.contains_iff anchors hx stamp kernel frames P.window).mp Subset.rfl).2.2 j hz
  have works:=((receipt.box j).2.2 z fit).1
  have measured:=a.ordinary_ratio_failure_of_works book N stem z works P.samplingRadius
    P.radius_pos (menu.radius.le.trans menu.scale_le) isHaar compact ε₀ nonneg unit
  let fz:=a.ordinaryRatio book N stem z P.samplingRadius
  rw [show P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)=
      compactMaterialHaar (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (laws i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (spectralFailure (fun t=>fz t.val) ε₀) from
    matchingAngularSpace_failure (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j) fz ε₀]
  apply measured.2.trans (ENNReal.ofReal_le_ofReal _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (anchors.ordinaryRatioBudget_spec.2 i l) nonneg) P.radius_pos.le

open MeasureTheory Endpoint in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.ordinary_ratio_sheet_failure
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (z:Model) (hz:z∈N.domain) (close:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (j:Fin P.count) (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)≤
      ENNReal.ofReal (anchors.ordinaryRatioBudget*ε₀/P.samplingRadius) := by
  let l:anchors.Label i true:=(menu.index j).val
  let a:=anchors.frozen l
  obtain ⟨obs,member,pair⟩:=registered j
  let live:=anchors.matched l obs member
  let stem:=(a.mark,a.action)
  have move:_root_.Dist.dist stem (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 obs member).trans_le (by linarith only [δpos])
  have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (live.nominalJetPair book)<δ₁:=by
    rw [show live.nominalJetPair book=nominal from pair]
    exact close
  have whole:_root_.Dist.dist (frozen_mean_jet N stem z) ((live.mark,live.action),live.nominalJetPair book)<r:=
    (max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall
  have measured:=live.ordinary_ratio_failure book N stem z hz whole P.samplingRadius
    P.radius_pos (menu.radius.le.trans menu.scale_le) isHaar compact ε₀ nonneg unit
  let fz:=a.ordinaryRatio book N stem z P.samplingRadius
  rw [show P.sheetLaw j (spectralFailure (menu.ordinaryRatio anchors hx stamp kernel frames j z) ε₀)=
      compactMaterialHaar (bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (laws i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)))
        (spectralFailure (fun t=>fz t.val) ε₀) from
    matchingAngularSpace_failure (bodies i) (laws i) (menu.sheet_eq j) (menu.arity_eq j) fz ε₀]
  apply measured.2.trans (ENNReal.ofReal_le_ofReal _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (anchors.ordinaryRatioBudget_spec.2 i l) nonneg) P.radius_pos.le

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

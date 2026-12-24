import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredUniformQuotes
import CriticalEmbedding.Coefficients.NativeMeasuredTraceHaarRoom
import CriticalEmbedding.Coefficients.NativeInitialAffineFlight
import CriticalEmbedding.Coefficients.NativeMeasuredTerminalRun
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWeakQuotes

/-! Modular slice `NativeMeasuredAnchoredQuotePrograms` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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
open scoped NNReal in
/-- Every layout and stage uses this scalar and the same bound on the
unperturbed tuple. The grade-specific quote records its exact Gaussian plans. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuoteFamily (tol physical γ scalar:ℝ) : Prop :=
  ∃ Mraw>0,anchors.AllStageMaterialLaw Mraw (γ/2) scalar ∧
    ∀ m₁:ℕ,∃ quote:anchors.WeakMaterialQuote tol physical γ scalar m₁,
      max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1=Mraw

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
/-- Purchase one scalar for all initial grades from the early template and its
physical weak-sheet floor. No installed map or held strength is an input. -/
theorem OriginalTerminalTemplates.Anchors.initial_weak_material_quotes_all_stages
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,anchors.WeakMaterialQuoteFamily tol physical γ scalar := by
  classical
  obtain ⟨readers,M₀,hM,value,_,orders,λ,hλ,amp,hamp,gaussian,gaussianOrders⟩:=cash
  obtain ⟨K₀,hK₀,zero⟩:=readers 0
  obtain ⟨K₁,hK₁,one⟩:=readers 1
  obtain ⟨price,hp,jet₁⟩:=orders 1
  obtain ⟨angularCap,hcap,angles⟩:=anchors.angle_budget compact
  let change:=(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)
  have hchange:0≤change:=mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  have denom:0<1+change:=add_pos_of_pos_of_nonneg zero_lt_one hchange
  let η:=min tol ((γ/4)/(1+change))
  have hη:0<η:=lt_min ht (div_pos (by linarith only [hγ]) denom)
  have etaSmall:η≤tol:=min_le_left _ _
  have enough:η+tol≤δ₁/2:=by linarith only [etaSmall,fit,ht]
  have margin:change*η<γ/2:=by
    calc change*η≤(1+change)*η:=mul_le_mul_of_nonneg_right (by linarith) hη.le
         _=η*(1+change):=mul_comm _ _
         _≤γ/4:=(le_div_iff₀ denom).mp (min_le_right _ _)
         _<γ/2:=by linarith only [hγ]
  let Mraw:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
  have hraw:0≤Mraw:=add_nonneg (hM.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨scalar,scalarPos,pay⟩:=anchors.exists_physical_template_prices Mraw (γ/2) hraw (half_pos hγ) true
  have cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨Kfast,hfast,fast⟩:=nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) j₀ chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) smooth rawSmooth hd hflag hsite solved
  have rawPos:0<Mraw:=add_pos_of_nonneg_of_pos (hM.le.trans (le_max_left _ _)) zero_lt_one
  refine ⟨scalar,scalarPos,Mraw,rawPos,?_,?_⟩
  · intro level m₂ slow enough J
    obtain ⟨unit,applyMaterial⟩:=pay level m₂ slow enough
    exact ⟨unit,applyMaterial⟩
  intro m₁
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  obtain ⟨K,hK,reader⟩:=readers (J+513)
  obtain ⟨pJ,hjet,jets⟩:=orders J
  obtain ⟨jointFee,hjoint,joint⟩:=gaussianOrders J
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
  have enoughSlow:1≤slow:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨unit,law⟩:=pay 0 m₁ (fun _=>slow) (fun _=>enoughSlow)
  refine ⟨⟨M₀,K₀,K₁,price,K,Kfast,η,pJ,λ,amp,jointFee,angularCap,unit,
    ⟨hM,hK₀,hK₁,hp,hK,hfast,hη,hjet,hλ,hamp,hjoint,hcap⟩,hγ,weak,floor,coord,value,jet₁,
    zero δ₁ le_rfl,one δ₁ le_rfl,reader (δ₁/2) (half_le_self δpos.le),?_,enough,margin,
    jets,gaussian,joint,angles,law⟩,rfl⟩
  exact fun trm i x hx t frame=>fast trm i x hx t names frame

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- These bounds use the prices recorded by the same physical quote for
every amplitude in the initial interval, including the zero-amplitude jet. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.uniformAngles
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁) : Prop :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  book.TestedAngularHaarFloor δ₁ 3 (r^2) physical ∧
    ∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a 0 quote.M₀ ∧
      book.AngularHaarJets δ₁ 3 a 1 quote.price ∧ book.AngularHaarJets δ₁ 3 a J quote.pJ


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.AngularStageLaw
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (sampleAll:Bool) : Prop :=
  let law:=anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar
  match sampleAll with
  | false => law
  | true => law ∧ quote.uniformAngles ∧
      ∀ J:ℕ,∃ cost>0,∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a J cost

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.AngularStageLaw.prices
    {tol physical γ scalar:ℝ} {m₁:ℕ} {quote:anchors.WeakMaterialQuote tol physical γ scalar m₁}
    {sampleAll:Bool} (paid:quote.AngularStageLaw (anchors:=anchors) sampleAll)
    (cash:anchors.PrepaidGaussianBounds 3) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    anchors.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      MaterialAngularScales sampleAll r (fun a=>book.TestedHaarFloor δ₁ 3 (r^2) physical a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 0 quote.M₀ a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 1 quote.price a) ∧
      MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 J quote.pJ a) ∧
      ∀ k:ℕ,∃ cost>0,MaterialAngularScales sampleAll r (fun a=>book.WholeHaarPrice δ₁ 3 k cost a) := by
  intro J
  obtain ⟨_,_,_,_,_,orders,_,_,_,_,_,_⟩:=cash
  cases sampleAll with
  | false => exact ⟨paid,quote.floor,quote.value,quote.one,quote.jets,orders⟩
  | true =>
    obtain ⟨law,atGrade,all⟩:=paid
    refine ⟨law,fun _ ha=>book.tested_floor_at_scale ha atGrade.1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).2.1,
      fun a ha=>book.whole_price_at_scale (atGrade.2 a ⟨ha.1.le,ha.2⟩).2.2,?_⟩
    intro k
    obtain ⟨cost,hcost,fee⟩:=all k
    exact ⟨cost,hcost,fun a ha=>book.whole_price_at_scale (fee a ⟨ha.1.le,ha.2⟩)⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.FixedMomentQuoteFamily (tol physical γ scalar:ℝ) : Prop :=
  ∃ Mraw>0,anchors.AllStageMaterialLaw Mraw (γ/2) scalar ∧
    ∀ m₁:ℕ,∃ quote:anchors.WeakMaterialQuote tol physical γ scalar m₁,
      max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1=Mraw ∧ quote.uniformAngles

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
/-- Purchase one scalar for all initial grades from the early template and its
physical weak-sheet floor. No installed map or held strength is an input. -/
theorem OriginalTerminalTemplates.Anchors.initial_fixed_moment_quotes
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (hr:0<r) (cash:anchors.PrepaidGaussianBounds 3)
    (uniform:∀ J:ℕ,∃ p>0,∀ a∈Icc 0 r,book.AngularHaarJets δ₁ 3 a J p)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedAngularHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,anchors.FixedMomentQuoteFamily tol physical γ scalar := by
  classical
  obtain ⟨readers,_,_,_,_,_,λ,hλ,amp,hamp,gaussian,gaussianOrders⟩:=cash
  obtain ⟨M₀,hM,zeroAll⟩:=uniform 0
  have value:=book.whole_price_at_original_radius (zeroAll r ⟨hr.le,le_rfl⟩)
  have first:=book.tested_floor_at_original_radius hr floor
  obtain ⟨K₀,hK₀,zero⟩:=readers 0
  obtain ⟨K₁,hK₁,one⟩:=readers 1
  obtain ⟨price,hp,oneAll⟩:=uniform 1
  have jet₁:=book.whole_price_at_original_radius (oneAll r ⟨hr.le,le_rfl⟩)
  obtain ⟨angularCap,hcap,angles⟩:=anchors.angle_budget compact
  let change:=(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)
  have hchange:0≤change:=mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  have denom:0<1+change:=add_pos_of_pos_of_nonneg zero_lt_one hchange
  let η:=min tol ((γ/4)/(1+change))
  have hη:0<η:=lt_min ht (div_pos (by linarith only [hγ]) denom)
  have etaSmall:η≤tol:=min_le_left _ _
  have enough:η+tol≤δ₁/2:=by linarith only [etaSmall,fit,ht]
  have margin:change*η<γ/2:=by
    calc change*η≤(1+change)*η:=mul_le_mul_of_nonneg_right (by linarith) hη.le
         _=η*(1+change):=mul_comm _ _
         _≤γ/4:=(le_div_iff₀ denom).mp (min_le_right _ _)
         _<γ/2:=by linarith only [hγ]
  let Mraw:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
  have hraw:0≤Mraw:=add_nonneg (hM.le.trans (le_max_left _ _)) zero_le_one
  obtain ⟨scalar,scalarPos,pay⟩:=anchors.exists_physical_template_prices Mraw (γ/2) hraw (half_pos hγ) true
  have cut (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  obtain ⟨Kfast,hfast,fast⟩:=nominalPacket_complete_first_price basis₀ «D» raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) j₀ chart (originalCutoffBody atlas chart)
    (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) smooth rawSmooth hd hflag hsite solved
  have rawPos:0<Mraw:=add_pos_of_nonneg_of_pos (hM.le.trans (le_max_left _ _)) zero_lt_one
  refine ⟨scalar,scalarPos,Mraw,rawPos,?_,?_⟩
  · intro level m₂ slow enough J
    obtain ⟨unit,applyMaterial⟩:=pay level m₂ slow enough
    exact ⟨unit,applyMaterial⟩
  intro m₁
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  obtain ⟨K,hK,reader⟩:=readers (J+513)
  obtain ⟨pJ,hjet,highAll⟩:=uniform J
  have jets:=book.whole_price_at_original_radius (highAll r ⟨hr.le,le_rfl⟩)
  obtain ⟨jointFee,hjoint,joint⟩:=gaussianOrders J
  let R:=max 1 (tol+Kfast+η)
  let host:=max (max anchors.stemBudget (max R R)) 2
  let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
  have enoughSlow:1≤slow:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨unit,law⟩:=pay 0 m₁ (fun _=>slow) (fun _=>enoughSlow)
  refine ⟨⟨M₀,K₀,K₁,price,K,Kfast,η,pJ,λ,amp,jointFee,angularCap,unit,
    ⟨hM,hK₀,hK₁,hp,hK,hfast,hη,hjet,hλ,hamp,hjoint,hcap⟩,hγ,weak,first,coord,value,jet₁,
    zero δ₁ le_rfl,one δ₁ le_rfl,reader (δ₁/2) (half_le_self δpos.le),?_,enough,margin,
    jets,gaussian,joint,angles,law⟩,rfl,floor,fun a ha=>⟨zeroAll a ha,oneAll a ha,highAll a ha⟩⟩
  exact fun trm i x hx t frame=>fast trm i x hx t names frame

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include rawSmooth in
theorem OriginalTerminalTemplates.Anchors.initial_weak_material_quotes
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (weak:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (physical γ tol:ℝ) (hγ:0<γ) (ht:0<tol) (fit:tol≤δ₁/8)
    (floor:book.TestedHaarFloor δ₁ 3 (r^2) physical) (coord:anchors.CoordinateMargin physical γ) :
    ∃ scalar>0,∀ m₁:ℕ,Nonempty (anchors.WeakMaterialQuote tol physical γ scalar m₁) := by
  obtain ⟨scalar,hs,Mraw,_,_,grades⟩:=anchors.initial_weak_material_quotes_all_stages
    (rawSmooth:=rawSmooth) charts smooth hd hflag hsite solved compact cash weak physical γ tol
    hγ ht fit floor coord
  refine ⟨scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,_⟩:=grades m₁
  exact ⟨quote⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Fix the initial flight entry once on the purchased polar collar. A later
held height changes only the permitted amplitude of the terminal installation. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initial_entries
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (m₀:ℕ) (L₀ a₀ bill low b:ℝ) (hα:0<a₀) (hbill:0≤bill) (hlow:0≤low)
    (ht:0<tol) (hb:0<b) :
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    ∃ Λ≥0,∃ entry>0,entry≤1 ∧
      (∀ h w:ℝ,0<h → h≤entry → 0<w → w≤1 →
        2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
      ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
        m₀ J L₀ a₀ bill low 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K
        r quote.η (1+b) Λ entry H maxμ := by
  intro J
  obtain ⟨_,_,_,_,hK,hfast,hη,_⟩:=quote.numbers
  have value:0≤tol+quote.Kfast:=add_nonneg ht.le hfast.le
  have rad:0<r:=δpos.trans_le δsmall
  obtain ⟨r₁,r₁p,r₂,r₂p,f₁,f₁p,f₂,f₂p,Λ,hΛ,entry,ep,e1,_,flight,pay⟩:=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+b)
      hα hbill hlow zero_le_one value value hK.le rad hη (by linarith only [hb])
  obtain ⟨cap,cp,co,capAt⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos 0) (by norm_num : 0<(2048:ℝ)))
  refine ⟨Λ,hΛ,min entry cap,lt_min ep cp,(min_le_left _ _).trans e1,
    fun h w hp used wp wo=>(capAt h w hp (used.trans (min_le_right _ _)) wp wo).2.2,?_⟩
  have narrowed:rooms.InitialFlightAt (g:=g) J r₁ r₂ f₁ f₂ quote.K r quote.η (1+b) (min entry cap):=by
    intro κ fee motion blocks centers width small F μ state standard exponent used
    exact flight blocks centers width small F μ state standard exponent (used.trans (min_le_left _ _))
  exact InitialAffineFlightPrices.on_first_band (rooms:=rooms) m₀ J (by dsimp only [J]; omega) L₀ a₀ bill low 1
    (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η (1+b) r₁ r₂ f₁ f₂ Λ (min entry cap) pay
    narrowed rad hη

theorem OriginalTerminalTemplates.original_prepaid_gaussian_bounds_uniform (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      A.PrepaidGaussianBounds framePrice ∧
        ∀ J:ℕ,∃ cost>0,∀ scale∈Icc 0 r,book.AngularHaarJets δ₁ framePrice scale J cost := by
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,floorAt,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass framePrice
  obtain ⟨_,_,_,_,_,upper⟩:=floorAt 1 zero_lt_one
  refine ⟨δ₁,hδ,small,A,⟨readers,M₀,hM,?_,?_,?_,gauss⟩,jets⟩
  · intro i side a stem move row jet «near» frame fit
    have bound:=(upper i side a stem move row jet «near» frame fit).1 r ⟨hr.le,le_rfl⟩
    refine ⟨bound,?_⟩
    intro k hk
    have zero:k=0:=Nat.eq_zero_of_le_zero hk
    simpa only [zero,norm_iteratedFDeriv_zero] using bound
  · intro held hheld
    obtain ⟨physical,hphysical,γ,hγ,margin,paid⟩:=floorAt held hheld
    refine ⟨physical,hphysical,?_,γ,hγ,margin⟩
    intro i side a stem move row jet «near» frame fit gain v tested
    exact (paid i side a stem move row jet «near» frame fit).2 gain r ⟨hr,le_rfl⟩ v tested
  · intro J
    obtain ⟨p,hp,all⟩:=jets J
    have bought:=all r ⟨hr.le,le_rfl⟩
    refine ⟨p,hp,?_⟩
    intro i side a stem move row jet «near» frame fit
    have atJet:=bought i side a stem move row jet «near» frame fit
    refine ⟨?_,atJet⟩
    simpa only [norm_iteratedFDeriv_zero] using atJet 0 (Nat.zero_le J)

theorem OriginalTerminalTemplates.original_prepaid_gaussian_bounds (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (framePrice:ℝ) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      A.PrepaidGaussianBounds framePrice := by
  obtain ⟨d,hd,small,A,cash,_⟩:=book.original_prepaid_gaussian_bounds_uniform hr charts href imm old regular order
    rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass framePrice
  exact ⟨d,hd,small,A,cash⟩

/-- The same original orbit rooms cover the full-rank and signed stress tests
at the tolerance sent to the terminal installation. -/
def OriginalGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3

/-- Choose one installation tolerance from the full signed Gaussian chart
menus before any lower bound on the held columns is specified. -/
theorem FiniteGaussianChartRooms.original_gaussian_sampling_entrance
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    : ∃ radius>0,∃ tolerance>0,tolerance≤radius ∧
      OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨r,hr,initial,hi,ir,orbit,recover,rank⟩:=
    FiniteGaussianChartRooms.original_rank_recovery_and_sampling (tensor:=j₀) (names:=names)
      (spray:=spray) (q:=q) (seed:=seed) (fields:=fields) basis₀ href imm old regular order
      rawRadius κ jets total geometry rawPos hk chart charts menus geom smooth hf hd hsf hds solved
      met positive eb laws haar bodies compact
  obtain ⟨book⟩:=originalTerminalOrbitBook.templates (tensor:=j₀) (names:=names)
    (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields)
    basis₀ chart met eb laws bodies r orbit
  obtain ⟨δ₁,hδ,small,A,paid⟩:=
    book.original_prepaid_gaussian_bounds hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass 3
  let tolerance:=min initial (δ₁/8)
  have early:tolerance≤ initial:=min_le_left _ _
  refine ⟨r,hr,tolerance,lt_min hi (div_pos hδ (by norm_num)),early.trans ir,orbit,?_,?_,
    book,δ₁,hδ,small,A,min_le_right _ _,paid⟩
  · intro i w hw x late frame nominal F close
    exact recover i w hw late frame F (close.trans early)
  · intro i w hw x late frame nominal F close
    exact rank i w hw late frame F (close.trans early)

def OriginalWeakGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      (∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)) ∧
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧ book.TestedHaarFloor δ₁ 3 (radius^2) physical

def OriginalAllStageQuotedGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,A.WeakMaterialQuoteFamily tolerance physical γ scalar

include rawSmooth in
/-- Preserve one scalar for every physical correction block on the elected book. -/
theorem OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    {radius tolerance:ℝ} (ht:0<tolerance)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hw:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (sampling:OriginalWeakGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance) :
    OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,cash,weak,physical,hp,γ,hγ,coord,floor⟩:=sampling
  obtain ⟨scalar,positive,quotes⟩:=A.initial_weak_material_quotes_all_stages (rawSmooth:=rawSmooth)
    charts hw hd hsf hds solved compact cash weak physical γ tolerance hγ ht fit floor coord
  exact ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,cash,physical,hp,γ,hγ,scalar,positive,quotes⟩

def OriginalQuotedGaussianSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,∀ m₁:ℕ,Nonempty (A.WeakMaterialQuote tolerance physical γ scalar m₁)

include rawSmooth in
/-- Purchase the initial scalar and each grade on the same finite book that
recovers the actual material unit stresses. -/
theorem OriginalWeakGaussianSamplingAt.with_material_quotes
    {radius tolerance:ℝ} (ht:0<tolerance)
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (hw:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (solved:ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (compact:∀ i l k,IsCompact (bodies i l k))
    (sampling:OriginalWeakGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance) :
    OriginalQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,cash,weak,physical,hp,γ,hγ,coord,floor⟩:=sampling
  obtain ⟨scalar,positive,quotes⟩:=A.initial_weak_material_quotes (rawSmooth:=rawSmooth)
    charts hw hd hsf hds solved compact cash weak physical γ tolerance hγ ht fit floor coord
  exact ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,cash,physical,hp,γ,hγ,scalar,positive,quotes⟩

theorem OriginalWeakGaussianSamplingAt.toOriginal {radius tolerance:ℝ}
    (h:OriginalWeakGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance) :
    OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,bounds,_⟩:=h
  exact ⟨orbit,recover,rank,book,δ₁,pos,small,A,fit,bounds⟩

/-- Choose one installation tolerance from the full signed Gaussian chart
menus before any lower bound on the held columns is specified. -/
theorem FiniteGaussianChartRooms.original_weak_gaussian_sampling_entrance
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    : ∃ radius>0,∃ tolerance>0,tolerance≤radius ∧
      OriginalWeakGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨r,hr,book,weak,initial,hi,ir,recover,rank⟩:=
    FiniteGaussianChartRooms.original_weak_rank_recovery_and_sampling (tensor:=j₀) (names:=names)
      (spray:=spray) (q:=q) (seed:=seed) (fields:=fields) basis₀ href imm old regular order
      rawRadius κ jets total geometry rawPos hk chart charts menus geom smooth hf hd hsf hds solved
      met positive eb laws haar bodies compact
  obtain ⟨δ₁,hδ,small,A,paid⟩:=
    book.original_prepaid_gaussian_bounds hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass 3
  obtain ⟨M₀,hM₀,_,_,_,λ,hλ,amplitude,_,gaussian,_⟩:=paid.2
  obtain ⟨physical,hphys,first⟩:=book.tested_haar_floor_of_gaussian positive haar compact mass
    small hr hλ (show 0<r^2 by positivity) gaussian
  obtain ⟨γ,hγ,coord⟩:=A.coordinate_margin charts physical hphys
  let tolerance:=min initial (δ₁/8)
  have early:tolerance≤ initial:=min_le_left _ _
  refine ⟨r,hr,tolerance,lt_min hi (div_pos hδ (by norm_num)),early.trans ir,book.orbitBook (tensor:=j₀),?_,?_,
    book,δ₁,hδ,small,A,min_le_right _ _,paid,weak,physical,hphys,γ,hγ,coord,first⟩
  · intro i w hw x late frame nominal F close
    exact recover i w hw late frame F (close.trans early)
  · intro i w hw x late frame nominal F close
    exact rank i w hw late frame F (close.trans early)

def OriginalFixedMomentSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      (∀ J:ℕ,∃ p>0,∀ a∈Icc 0 radius,book.AngularHaarJets δ₁ 3 a J p) ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,A.FixedMomentQuoteFamily tolerance physical γ scalar

def OriginalQuadraticFixedMomentSamplingAt (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
      (∀ J:ℕ,∃ p>0,∀ a∈Icc 0 radius,book.AngularHaarJets δ₁ 3 a J p) ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,A.FixedMomentQuoteFamily tolerance physical γ scalar ∧
        ∀ i side room,(book.template i side room).QuadraticWindows

theorem FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    : ∃ radius>0,∃ tolerance>0,tolerance≤radius ∧
      OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨r,hr,book,weak,quadratics,initial,hi,ir,recover,rank⟩:=
    FiniteGaussianChartRooms.original_quadratic_rank_recovery_and_sampling (tensor:=j₀) (names:=names)
      (spray:=spray) (q:=q) (seed:=seed) (fields:=fields) basis₀ href imm old regular order
      rawRadius κ jets total geometry rawPos hk chart charts menus geom smooth hf hd hsf hds solved
      met positive eb laws haar bodies compact
  obtain ⟨δ₁,hδ,small,A,paid,uniform⟩:=
    book.original_prepaid_gaussian_bounds_uniform hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass 3
  obtain ⟨M₀,hM₀,_,_,_,λ,hλ,amplitude,_,gaussian,_⟩:=paid.2
  obtain ⟨physical,hphys,first⟩:=book.tested_angular_haar_floor_of_gaussian positive haar compact mass
    small hr hλ (show 0<r^2 by positivity) gaussian
  obtain ⟨γ,hγ,coord⟩:=A.coordinate_margin charts physical hphys
  let tolerance:=min initial (δ₁/8)
  have early:tolerance≤ initial:=min_le_left _ _
  have ht:0<tolerance:=lt_min hi (div_pos hδ (by norm_num))
  obtain ⟨scalar,hs,quotes⟩:=A.initial_fixed_moment_quotes (rawSmooth:=hf)
    charts smooth hd hsf hds solved compact hr paid uniform weak physical γ tolerance hγ ht
    (min_le_right _ _) first coord
  refine ⟨r,hr,tolerance,ht,early.trans ir,book.orbitBook (tensor:=j₀),?_,?_,
    book,δ₁,hδ,small,A,min_le_right _ _,paid,uniform,physical,hphys,γ,hγ,scalar,hs,quotes,quadratics⟩
  · intro i w hw x late frame nominal F close
    exact recover i w hw late frame F (close.trans early)
  · intro i w hw x late frame nominal F close
    exact rank i w hw late frame F (close.trans early)

theorem FiniteGaussianChartRooms.original_fixed_moment_quote_entrance
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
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
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    : ∃ radius>0,∃ tolerance>0,tolerance≤radius ∧
      OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance := by
  obtain ⟨r,hr,tol,ht,fit,orbit,recover,rank,book,δ₁,pos,small,A,cap,paid,uniform,phys,hphys,γ,hγ,scalar,hscalar,quotes,_⟩ :=
    FiniteGaussianChartRooms.original_quadratic_fixed_moment_quote_entrance
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (names:=names)
      (laws:=laws) (bodies:=bodies) (atlas:=atlas) (g:=g) (fields:=fields)
      charts href imm old regular order rawRadius κ jets total geometry rawPos hk menus geom
      smooth hf hd hsf hds solved positive haar compact mass
  exact ⟨r,hr,tol,ht,fit,orbit,recover,rank,book,δ₁,pos,small,A,cap,paid,uniform,
    phys,hphys,γ,hγ,scalar,hscalar,quotes⟩

/-- Fix the common recovery and sampling tolerance, then use that same
tolerance to purchase the original quartic terminal history. -/
theorem FiniteGaussianChartRooms.original_quartic_gaussian_purchase
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hsf hds fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨r,hr,tol,ht,fit,selected⟩:=
    FiniteGaussianChartRooms.original_gaussian_sampling_entrance
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom fields.1 rawSmooth hd hsf hds
      solve.2.1 positive haar compact mass
  refine ⟨r,hr,tol,ht,fit,selected,?_⟩
  intro shapeOrder high
  exact elect_full_quartic_measured_terminal (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    j₀ basis₀ href imm solve hd hsf hds fields.1 chart charts tol ht tol shapeOrder ht high
    unitCutoff switch ranged outer layer firsts hn hz prices

theorem FiniteGaussianChartRooms.original_weak_quartic_gaussian_purchase
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry)
    {rad:ℝ} (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds:∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (positive:∀ w:Vg,w≠0→0<met w w) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalWeakGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hsf hds fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨r,hr,tol,ht,fit,selected⟩:=
    FiniteGaussianChartRooms.original_weak_gaussian_sampling_entrance
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom fields.1 rawSmooth hd hsf hds
      solve.2.1 positive haar compact mass
  refine ⟨r,hr,tol,ht,fit,selected,?_⟩
  intro shapeOrder high
  exact elect_full_quartic_measured_terminal (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    j₀ basis₀ href imm solve hd hsf hds fields.1 chart charts tol ht tol shapeOrder ht high
    unitCutoff switch ranged outer layer firsts hn hz prices

/-- Retain the regular rotation and the four original energy identities
while buying its signed sampling book and its entire quartic history
at one tolerance. -/
theorem PreferredMeasuredGaussianProgram.first_quartic_gaussian_purchase
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  exact FiniteGaussianChartRooms.original_quartic_gaussian_purchase
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) (g:=g) (fields:=fields)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom hd hflag hsite solve positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
    unitCutoff switch ranged outer layer firsts hn hz prices

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- Use the preferred program's selected rotation for the weak Gaussian
book, the scalar prices, and the installation on every requested grade. -/
theorem PreferredMeasuredGaussianProgram.first_quoted_gaussian_purchase
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling,elected⟩ := FiniteGaussianChartRooms.original_weak_quartic_gaussian_purchase
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) (g:=g) (fields:=fields)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom hd hflag hsite solve positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
    unitCutoff switch ranged outer layer firsts hn hz prices
  have quoted:=sampling.with_material_quotes (rawSmooth:=rawSmooth) ht charts fields.1 hd hflag hsite
    solve.2.1 (fun _ _ k=>nativeSamplingUnitBall_compact k)
  exact ⟨r,hr,tol,ht,fit,quoted,elected⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- The selected parameter and Haar scalar also govern every later stage and layout. -/
theorem PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling,elected⟩ := FiniteGaussianChartRooms.original_weak_quartic_gaussian_purchase
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) (g:=g) (fields:=fields)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom hd hflag hsite solve positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
    unitCutoff switch ranged outer layer firsts hn hz prices
  have quoted:=sampling.with_all_stage_material_quotes (rawSmooth:=rawSmooth) ht charts fields.1 hd hflag hsite
    solve.2.1 (fun _ _ k=>nativeSamplingUnitBall_compact k)
  exact ⟨r,hr,tol,ht,fit,quoted,elected⟩


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
theorem OriginalFixedMomentSamplingAt.all_stage_quotes {r tol:ℝ}
    (sampling:OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol := by
  obtain ⟨orbits,recover,rank,book,δ,hδ,small,A,fit,paid,_,physical,hp,γ,hγ,scalar,hs,
    M,hM,law,quotes⟩:=sampling
  refine ⟨orbits,recover,rank,book,δ,hδ,small,A,fit,paid,physical,hp,γ,hγ,scalar,hs,M,hM,law,?_⟩
  intro m₁
  obtain ⟨quote,same,_⟩:=quotes m₁
  exact ⟨quote,same⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- The same elected parameter fixes the positive moment layouts and all later quartic requests. -/
theorem PreferredMeasuredGaussianProgram.first_fixed_moment_gaussian_purchase
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε
      (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Fin (4 * n)),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      ∀ shapeOrder:ℕ,1≤shapeOrder →
        OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
          j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tolerance hTol tolerance shapeOrder := by
  obtain ⟨E,V,B',opened,slab,smooth,normalized,comparison,live,old,hold,p,hp,
    regular,rotation,unit,reads,pair,stable,signs,complex,menus⟩ := program
  obtain ⟨rawRadius,κ,jets,total,geometry,hr,hκ,hjets,htotal,hgeometry,chartRooms,purchase⟩ := menus 1
  have outer:∀ i,tsupport (d i)⊆interior {x | ds i x=1}:=by
    intro i x hx
    have hχ:χ i x=1:=interior_subset ((layer i).1 hx)
    exact (layer i).2 (subset_tsupport (χ i) (show χ i x≠0 by simpa only [hχ] using (one_ne_zero : (1:ℝ)≠0)))
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,?_⟩
  obtain ⟨r,hr,tol,ht,fit,sampling⟩:=FiniteGaussianChartRooms.original_fixed_moment_quote_entrance
    (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies:=(fun _ _ k => nativeSamplingUnitBall k))
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields) (atlas:=atlas) (names:=names) (g:=g)
    charts href imm old regular 1 rawRadius κ jets total geometry hr.le hκ.le chartRooms
    geom fields.1 rawSmooth hd hflag hsite solve.2.1 positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
  refine ⟨r,hr,tol,ht,fit,sampling,?_⟩
  intro shapeOrder high
  exact elect_full_quartic_measured_terminal (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
    (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
    (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
    j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tol ht tol shapeOrder ht high
    unitCutoff switch ranged outer layer firsts hn hz prices


/-- The quartic installation with the actual full-rank windows on every
terminal run. The first width guard and the observed blocks are unchanged. -/
def OriginalQuarticGaussianInstallation
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (radius tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ) : Prop :=
    let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let outputPrice := completePacketOutputBound bCount ((2*n-1)-n)
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _ => 1)
      (baseField:=B) (spray:=spray) (parameter:=q) atlas chart j₀ basis₀
      (fun i x => (fields.2.1 i x).2) fields.1 rawSmooth hd hflag hsite solve.2.1 valid
      outputPrice (tolerance/4) (completePacketOutputBound_pos _ _).le (div_pos tolPos (by norm_num))
    0<early.choose ∧
    ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tolerance cap₂ ∧
      ∃ L α roomCap : ℝ,0<L ∧ 0<α ∧ 0<roomCap ∧ roomCap≤1 ∧ roomCap≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤roomCap → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
         quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ mc : ℝ,∃ mcPos : 0<mc,WeightMetricAllowance g atlas mc ∧ ∀ request : ℕ → ℝ,∀ req : ∀ j,0<request j,
        let initial := weightInitialAllowance request mc
        let hp := weightInitialAllowance_pos req mcPos
        let G := max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        ∃ collar : PrefixChartCollars atlas bCount,
        ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice : ℝ,∃ xp : 0<axisPrice,∃ initialPrice≥(2:ℝ),∃ upper lower : ℝ,∃ lp : 0<lower,
          ∃ stages>0,∃ column : ℝ,∃ cp : 0<column,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill : ℝ,∃ bp : 0≤bill,
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧ τ<early.choose ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((Hdebit ε (fun k:Fin bCount=>prefixRatio t k.castSucc) (prefixRatio t (Fin.last bCount)) (totalRatio τ t) held).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧
            FullRankQuarticWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ) (charge:=charge) (fund:=fund)
              j₀ basis₀ met eb chart laws bodies radius tolerance initial hp room positive L α
              axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

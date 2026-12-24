import CriticalEmbedding.Coefficients.NativeMeasuredTraceHaarRoom
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredStressTests

/-! Modular slice `NativeMeasuredAnchoredWeakQuotes` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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


/-- A coordinate direction fixes one prescribed-unit central stress. The
conversion factor bounds every covector on this same stress, including
polar forms evaluated at another point of this room. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.center_stress_test
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (same:N.metric y=met) (U:ℝ) (hU:0<U)
    (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
    ∃ v:Vg,v∈(N.row y).ker ∧ unitOn v ∧ ∃ a>0,a≤(max 1 ‖met.toContinuousLinearMap‖)*2*U ∧
      ∀ H:StrongDual ℝ Vg,H v=a*inner ℝ (nativeMeanGraphRead N P.graph P.coordinates y H) u := by
  let hy:=P.inDomain P.atCenter
  let coord:=(P.menu y P.atCenter).coordinates
  have nz:u≠0:=by intro zero;rw [zero,norm_zero] at unit;norm_num at unit
  obtain ⟨v,nv,dual⟩:=physical_right_kernel_read (hy:=hy) coord u nz
  let co:=originalChartTensorEquiv j₀ hx
  let a:=(Real.sqrt (stressMetricForm g x (co.symm (v:Vg)) (co.symm (v:Vg))))⁻¹
  obtain ⟨ha,ker,_,energy⟩:=actual_row_normalize_stress j₀ g x hx (N.row y) v v.property
    (fun zero=>nv (Subtype.ext zero))
  let q₀:=a • (v:Vg)
  have cost:‖q₀‖≤U:=unitPrice q₀ energy
  let w:=coord.symm u
  have bound:‖(w:Vg)‖≤2:=by
    have paid:=menu.coordinate_bound anchors hx stamp kernel frames y P.atCenter u
    simpa only [unit,mul_one] using paid
  have readOne:N.metric y (w:Vg) (v:Vg)=1:=by
    rw [dual,show coord w=u from coord.apply_symm_apply u,real_inner_self_eq_norm_sq,unit,one_pow]
  have scaled:N.metric y (w:Vg) q₀=a:=by
    change N.metric y (w:Vg) (a • (v:Vg))=a
    rw [map_smul,smul_eq_mul,readOne,mul_one]
  have upper:‖(N.metric y).toContinuousLinearMap‖≤max 1 ‖met.toContinuousLinearMap‖:=by
    rw [same];exact le_max_right _ _
  have cap:a≤(max 1 ‖met.toContinuousLinearMap‖)*2*U:=calc
    a=‖N.metric y (w:Vg) q₀‖:=by rw [scaled,Real.norm_eq_abs,abs_of_pos ha]
    _≤‖N.metric y (w:Vg)‖*‖q₀‖:=(N.metric y (w:Vg)).le_opNorm q₀
    _≤_:=mul_le_mul (((N.metric y).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul upper bound (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))) cost
      (norm_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num))
  refine ⟨q₀,ker,energy,a,ha,cap,?_⟩
  intro H
  have named:nativeMeanGraphRead N P.graph P.coordinates y H=coord (N.projectMean y hy H):=
    nativeMeanGraphRead_same N P.graph P.coordinates y hy (P.inGraph P.atCenter) H
  rw [named,←dual,projected_mean_kernel_read]
  exact H.map_smul a (v:Vg)

/-- When the same central stress sees every angular polarization with its
original sign, its full integrated column has norm controlled relative to
that reading. Only the unweighted reader perturbation enters the motion
test; the positive physical margin may be purchased later. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_coordinate_margin
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (same:N.metric y=met) (U V physical dR:ℝ) (hU:0<U) (hV:0≤V)
    (hp:0<physical) (hd:0≤dR) (unitPrice:∀ v:Vg,unitOn v → ‖v‖≤U)
    (z:Model) (hz:z∈P.window)
    (change:‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ v∈(N.row y).ker,unitOn v → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column v ∧ ‖column‖≤V*(column v)) :
    let cap:=(max 1 ‖met.toContinuousLinearMap‖)*2*U
    dR*V≤(2*cap)⁻¹ → ∀ u:CriticalEmbedding.E n,‖u‖=1 →
      ∃ j:Fin P.count,physical/(2*cap)≤ inner ℝ (P.vector z j) u := by
  intro cap movement u unit
  have capPos:0<cap:=mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hU
  obtain ⟨v,null,energy,a,ha,aCap,all⟩:=menu.center_stress_test anchors hx stamp kernel frames same
    U hU unitPrice u unit
  obtain ⟨j,measured,normed⟩:=selected v null energy
  let T:=(P.menu z hz).column j
  let R:=nativeMeanGraphRead N P.graph P.coordinates
  have pos:0<T v:=hp.trans_le measured
  have base:T v=a*inner ℝ (R y T) u:=all T
  have basePos:0< inner ℝ (R y T) u:=pos_of_mul_pos_right (show 0<a*inner ℝ (R y T) u by rw [←base];exact pos) ha.le
  have cash:T v/cap≤ inner ℝ (R y T) u:=(div_le_iff₀ capPos).2 <| by
    calc T v=a*inner ℝ (R y T) u:=base
         _≤cap*inner ℝ (R y T) u:=mul_le_mul_of_nonneg_right aCap basePos.le
         _=inner ℝ (R y T) u*cap:=mul_comm _ _
  have back:‖R y-R z‖≤dR:=by rw [norm_sub_rev];exact change
  have err:inner ℝ (R y T) u-inner ℝ (R z T) u≤T v/(2*cap):=calc
    _=inner ℝ ((R y-R z) T) u:=by rw [_root_.sub_apply,inner_sub_left]
    _≤‖(R y-R z) T‖*‖u‖:=real_inner_le_norm _ _
    _≤dR*(V*(T v)):=by
      rw [unit,mul_one]
      exact ((R y-R z).le_opNorm T).trans (mul_le_mul back normed (norm_nonneg T) hd)
    _=(dR*V)*(T v):=by ring
    _≤(2*cap)⁻¹*(T v):=mul_le_mul_of_nonneg_right movement pos.le
    _=T v/(2*cap):=by rw [div_eq_mul_inv,mul_comm]
  have split:T v/cap=T v/(2*cap)+T v/(2*cap):=by field_simp [ne_of_gt capPos] <;> ring
  have pay:physical/(2*cap)≤T v/(2*cap):=
    div_le_div_of_nonneg_right measured (mul_nonneg (by norm_num) capPos.le)
  have value:P.vector z j=R z T:=by
    change nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (P.sheetLaw j) (P.mark j z))=_
    rw [←P.menu_column z hz j]
  refine ⟨j,?_⟩
  rw [value]
  exact pay.trans (by linarith only [cash,split,err])

/-- The support window may be the entire purchased room when the
signed directions are tested against their central physical stresses. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_template_window
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (upper rawCost U V physical dR:ℝ) (hU:0<U) (hV:0≤V) (hp:0<physical) (hd:0≤dR)
    (unitPrice:∀ u:Vg,unitOn u → ‖u‖≤U) (my:N.metric y=met)
    («near»:∀ z∈P.window,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈P.window,‖N.frame z‖≤upper)
    (rawBound:∀ z∈P.window,‖P.templateRaw (menu.slots anchors hx stamp kernel frames) z‖≤rawCost)
    (reader:∀ z∈P.window,‖nativeMeanGraphRead N P.graph P.coordinates z-
      nativeMeanGraphRead N P.graph P.coordinates y‖≤dR)
    (selected:∀ z,∀ hz:z∈P.window,∀ u∈(N.row y).ker,unitOn u → ∃ j:Fin P.count,
      let column:=(P.menu z hz).column j
      physical≤column u ∧ ‖column‖≤V*(column u))
    (movement:dR*V≤(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))⁻¹) :
    ∃ W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost
      (physical/(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))),W.domain=P.window := by
  classical
  let slots:=menu.slots anchors hx stamp kernel frames
  have margin (z:Model) (hz:z∈P.window) :=
    menu.relative_coordinate_margin anchors hx stamp kernel frames my U V physical dR
      hU hV hp hd unitPrice z hz (reader z hz) (selected z hz) movement
  refine ⟨{domain:=P.window,opened:=P.openWindow,center:=P.atCenter,subset:=Subset.rfl,
    row_near:=«near»,frame_bound:=frame,regular:=P.templateRaw_smooth slots,cost:=rawBound,
    margin:=?_,hull:=?_,accept:=fun _ hz _ _ _ _=>hz},rfl⟩
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z hz a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count):=⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,by rw [real_inner_comm u (P.vector z j)];exact hj⟩

/-- This reader tolerance is purchased using the bare angular polarization
bound and the fixed reference metric. The integrated physical margin is
chosen after the terminal frame. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.relative_reader_threshold
    (U V K:ℝ) (hU:0<U) (hV:0≤V) (hK:0≤K) :
    ∃ osc>0,∀ η∈Icc 0 osc,
      ((‖met.symm.toContinuousLinearMap‖*K)*η)*V≤
        (2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))⁻¹ := by
  let cap:=(max 1 ‖met.toContinuousLinearMap‖)*2*U
  have hc:0<2*cap:=mul_pos (by norm_num)
    (mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hU)
  let rate:=(‖met.symm.toContinuousLinearMap‖*K)*V
  have hrate:0≤rate:=mul_nonneg (mul_nonneg (norm_nonneg _) hK) hV
  have den:0<1+rate:=by linarith only [hrate]
  refine ⟨(2*cap)⁻¹/(1+rate),div_pos (inv_pos.mpr hc) den,?_⟩
  intro η hη
  calc
    ((‖met.symm.toContinuousLinearMap‖*K)*η)*V=η*rate:=by dsimp only [rate];ring
    _≤η*(1+rate):=mul_le_mul_of_nonneg_left (by linarith only [hrate]) hη.1
    _≤(2*cap)⁻¹:=(le_div_iff₀ den).mp hη.2

/-- One reader tolerance works for every original unit stress in every
preferred chart on its purchased cutoff. -/
theorem original_relative_reader_price (b₀:Basis (Fin n) ℝ Model)
    (tensor:Vg≃ₗ[ℝ]SymmetricSquare Model) (chart₀:«ι»→M)
    (charts₀:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart₀ i))
    (metric:Vg≃L[ℝ]StrongDual ℝ Vg) (V K:ℝ) (hV:0≤V) (hK:0≤K) :
    ∃ U>0,(∀ i x,∀ hx:x∈(extChartAt IM (chart₀ i)).source,
      x∈originalCutoffBody atlas chart₀ i → ∀ v:Vg,
      let Q:=(originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q=1 → ‖v‖≤U) ∧ ∃ osc>0,∀ η∈Icc 0 osc,
      ((‖metric.symm.toContinuousLinearMap‖*K)*η)*V≤
        (2*((max 1 ‖metric.toContinuousLinearMap‖)*2*U))⁻¹ := by
  obtain ⟨S,compactS,_,_,_,unit⟩:=original_cutoff_unit_stress_compact
    (atlas:=atlas) (g:=g) b₀ tensor chart₀ charts₀
  obtain ⟨C,bounded⟩:=compactS.bddAbove_image continuous_norm.continuousOn
  have positive:0<max 1 C:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 C,positive,?_,?_⟩
  · intro i x hx mem v Q energy
    exact (bounded ⟨v,unit i x mem v energy,rfl⟩).trans (le_max_right _ _)
  · exact OriginalTerminalTemplates.Anchors.HaarMenu.relative_reader_threshold
      (met:=metric) (max 1 C) V K positive hV hK

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.raw_spatial_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    {Z:Set Model} (obs:Z⊆W.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S K price:ℝ)
    (hK:0≤K) (hp:0≤price) (all:book.WholeHaarPrice δ₁ upper J price angularScale)
    (rowPaid:WeightedJetBound J v Z N.row R) (derivativePaid:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound J v Z N.frame S)
    (inverse:∀ z∈Z,FullMeanReaderJetPrice met J K (N.row z)) :
    let host:=max (max anchors.stemBudget (max R R₁)) S
    let col:=(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*host)^J
    let reader:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
    WeightedJetBound J v Z (P.templateRaw (menu.slots anchors hx stamp kernel frames)) (max col (max reader 1)) := by
  intro host col reader
  obtain ⟨readerFee,columns⟩ := menu.spatial_prices_of_jet anchors hx stamp kernel frames
    nominal registered positive haar compact stress metric (obs.trans W.subset) v J R R₁ S K
    price upper hK hp all (fun z hz=>W.row_near z (obs hz)) (fun z hz=>W.frame_bound z (obs hz))
    rowPaid derivativePaid framePaid inverse
  exact P.templateRaw_weighted _ (obs.trans W.subset) v J col reader (fun j=>(columns j).1) readerFee

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The scalar is selected from the finite anchor layouts before the
iteration, its grade, and the reached material equation. The primitive
price subsequently applies to the actual Gaussian plans and measures. -/
theorem OriginalTerminalTemplates.Anchors.exists_physical_template_prices
    (Mraw margin:ℝ) (hM:0≤Mraw) (hm:0<margin) (keepFloor:Bool:=false) :
    ∃ scalar:ℝ,0<scalar ∧ ∀ (level m₀:ℕ) (slowPrice:anchors.Layout→ℝ),
      (∀ t,1≤slowPrice t) →
      let kernelGrade:=Checks.outputGrade (blockExponent level)
      let J:=quarticFeedbackBase m₀ (nativeGridFeedbackDepth n level) (0:Fin 2).castSucc+3
      ∃ unit:ℝ≥0,∀ (win:MixedPriceGeometry atlas) (centers:«ι»→Model) (s:{t:ℝ // 0<t})
        (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock),
        (blocks level).grade=kernelGrade → (blocks level).ε=blockExponent level/2048 →
      ∀ (metric₀:Reference.Draft.Metric n M) (initial:M→CriticalEmbedding.E (criticalDim n))
        (smoothInitial:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ initial)
        (μ₀:ℝ) (hμ:0<μ₀) (μone:μ₀≤1) (fine:ℝ) (hfine:0≤fine)
        (smallFine:2*fine≤blockExponent level/4096) (state:PhysicalIterationState (n:=n) (M:=M))
        (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
        PhysicalIterationStandard atlas centers s small blocks metric₀ initial ((s:ℝ)*μ₀) level state →
        2*(state.width*state.amplitude^(blocks level).ε)≤atlas.radius →
        let site:=physicalMixedSite atlas win centers s small (blocks level) metric₀ initial smoothInitial
          μ₀ hμ μone level fine hfine smallFine state phase wave
        let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude ^ blockExponent level),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ (i:«ι») (k:ℕ) (original:NormalMeanChart Vg k site.G (site.chart i) site.slope),
          original.stress=j₀ →
        ∀ (F₀:M→Target) (e₀:OpenPartialHomeomorph M Model) (σ₀:ℝ)
          (N₀:NormalMeanChart Vg qFrame F₀ e₀ σ₀) (y:Model)
          (P:MaterialHaarRoom (laws i) (bodies i) N₀ y)
          (x:M) (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
          (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
          {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
          (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper:ℝ)
          (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper Mraw margin),
          original.domain⊆W.domain → ∀ (bslow:{t:ℝ // 0<t}), (v:ℝ)≤bslow →
          WeightedJetBound J bslow original.domain (P.templateRaw (menu.slots anchors hx stamp kernel frames))
            (slowPrice ⟨i,menu.active⟩) →
        ∀ (angle:Type) [NormedAddCommGroup angle] [NormedSpace ℝ angle] [FiniteDimensional ℝ angle]
          [MeasurableSpace angle] [BorelSpace angle] (angularBody:Set angle)
          (A:(z:original.domain)→PhysicalMeanCover original z.val z.property angularBody)
          (family:SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
          (pol:∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)),
          P.FamilyReadings (menu.slots anchors hx stamp kernel frames) family →
          ForcingJet J v original.domain (original.domain ∩ site.obs i)
            (original.materialMeanDifference A (family.table pol) site.demand scalar 0) (unit:ℝ) ∧
          (∀ z:original.domain,z.val∈site.obs i→∀ j:Fin P.count,
            (A z).guard (family.labels z j).1=1 →
            let coefficient:=(A z).selected 0 scalar (original.readGlobalMeanTensor site.demand z.val)
              (family.labels z j).1 (family.labels z j).2
            if keepFloor then 1≤coefficient else 0<coefficient) ∧
          (unit:ℝ)≤(unit:ℝ)*site.δ^(-1:ℝ) := by
  classical
  obtain ⟨scalar,positive,stages⟩ :=
    SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates_with_floor atlas j₀
      anchors.TemplateLabels anchors.templateCount anchors.templateDim anchors.templateSlot
      (fun _=>Mraw) (fun _=>margin) (fun _=>hM) (fun _=>hm)
  refine ⟨scalar,positive,?_⟩
  intro level m₀ slowPrice slowOne kernelGrade J
  obtain ⟨unit,all⟩ := stages level m₀ slowPrice slowOne
  refine ⟨unit,?_⟩
  intro win centers s small blocks grade exponent metric₀ initial smoothInitial μ₀ hμ μone
    fine hfine smallFine state phase wave standard buffer site v i k original stress
    F₀ e₀ σ₀ N₀ y P x hx stamp kernel frames angularScale menu nominal upper W subset bslow fit price
    angle _ _ _ _ _ angularBody A family pol data
  let slots:=menu.slots anchors hx stamp kernel frames
  let t:anchors.Layout:=⟨i,menu.active⟩
  obtain ⟨forcing,strict,reserve⟩ := all t k (Fin P.count) slots angle angularBody win
    centers s small blocks grade exponent metric₀ initial smoothInitial μ₀ hμ μone
    fine hfine smallFine state phase wave standard buffer i original stress A family pol
    bslow fit (P.templateRaw slots) (W.regular.mono subset) (fun z hz=>W.cost z (subset hz))
    (fun j _ hj z hz=>price.2 j hj z hz) (fun z hz=>W.margin z (subset hz))
    (fun z _=>data.coordinate z) data.enumeration data.label data.column data.read data.mask data.guard
  refine ⟨forcing,?_,reserve⟩
  intro z hz j plateau
  have p := strict z hz (slots.symm j)
  have paid : 1≤(A z).selected 0 scalar (original.readGlobalMeanTensor site.demand z.val)
      (family.labels z j).1 (family.labels z j).2 := by
    simpa only [Equiv.apply_symm_apply] using p (by simpa only [Equiv.apply_symm_apply] using plateau)
  cases keepFloor
  · exact zero_lt_one.trans_le paid
  · exact paid

include hh rawSmooth in
/-- Every selected label can be tested against one reached nominal pair.
The stress witnessing membership may depend on the label. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_common_pair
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
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale) :
    menu.CommonPair anchors hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) := by
  intro j l
  obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
  obtain ⟨z₀,member,physical,_⟩ := hit
  refine ⟨z₀,member,?_⟩
  exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    (anchors.matched l z₀ member) v physical

include hh rawSmooth in
/-- A reached room uses the same sheet, source and Hessian as its early
template on the entire purchased window. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_gaussian_bounds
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
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale) {upper rawCost γ:ℝ}
    (W:menu.TemplateWindow anchors hx _ _ _
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y) upper rawCost γ)
    (domain:W.domain=P.window) (metric:N.metric=fun _=>met) (λ value:ℝ)
    (paid:book.GaussianBounds δ₁ upper λ value) : P.PolynomialGaussianBounds r λ value := by
  have registered:=menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  intro z hz j scale hscale θ d
  have here:z∈W.domain:=domain.symm ▸ hz
  exact menu.sheet_gaussian_bounds anchors hx _ _ _ _ registered upper λ value paid z
    (congrFun metric z) (W.row_near z here).le (W.frame_bound z here) j scale hscale θ d

include hh rawSmooth in
/-- At a reached slot the test point and its frozen anchor enter different
arguments of the paid tube. Uniform bounds for the nominated Haar laws
then apply to the actual finite subset and every direction in the real kernel. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_prices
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
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (strength₁ upper γ M₀:ℝ) (J:ℕ)
    (first:book.WholeHaarFloor δ₁ strength₁ upper γ) (all:book.WholeHaarPrice δ₁ upper J M₀)
    (stress:N.stress=j₀) (metric:N.metric y=met) (upperBound:‖N.frame y‖≤upper)
    (lowerBound:∀ u:ObsOut,strength₁⁻¹*‖u‖≤‖N.frame y u‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    (∀ v∈(N.row y).ker,unitOn v → ∃ j,γ≤(P.menu y P.atCenter).column j v) ∧
    ∀ j:Fin P.count,‖(P.menu y P.atCenter).column j‖≤M₀ ∧
      ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
        ‖iteratedFDeriv ℝ k (fz.jointColumn (registry:=book))
          (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
  let actualStamp := terminalMark (chart i) terminalWidth x
  let actualKernel : Set (Old x) := actualAngularKernel terminalWidth x
  have test (j:Fin P.count) (v:Vg)
      (hit:anchors.Hit (menu.index j).val N y x hx actualStamp actualKernel (seeds.basis a) v) :
      γ≤(P.menu y P.atCenter).column j v ∧ ‖(P.menu y P.atCenter).column j‖≤M₀ ∧
        ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
          ‖iteratedFDeriv ℝ k (fz.jointColumn (registry:=book))
            (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
    obtain ⟨z₀,member,physical,_⟩ := hit
    let l := (menu.index j).val
    let A := anchors.family i true l.1
    let live := anchors.matched l z₀ member
    let fixed := anchors.frozen l
    let stem := (fixed.mark,fixed.action)
    have move : _root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
      (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
    have real := OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physical
    have «near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁ := by
      rw [real]
      exact close
    have fits : ‖v-live.mark.2‖≤r := by
      obtain ⟨_,old,_,_,stampEq,price⟩ := physical
      simpa only [live,stampEq] using price.le
    have lower := first i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.frame y) upperBound lowerBound v fits
    have upperJet := all i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.frame y) upperBound
    have column := menu.joint_column anchors hx actualStamp actualKernel (seeds.basis a)
      j y P.atCenter stress metric
    rw [column]
    exact ⟨by simpa using lower,upperJet.1,upperJet.2⟩
  constructor
  · intro v null unit
    obtain ⟨j,hit⟩ := menu.hits v null unit
    exact ⟨j,(test j v hit).1⟩
  · intro j
    obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
    exact (test j v hit).2

include hh rawSmooth in
/-- Every angular sample of an active fixed cell retains positive energy in the
original two physical vectors. The weak covector is tested at the registered
live action, while the section point and its right vectors stay at the fixed
anchor. Both angular displacements and coefficients belong to that cell. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair_at_scales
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
    {issuedScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P issuedScale)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ amp∈Icc 0 r,∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) amp (r^2) := by
  intro amp ampRange j
  obtain ⟨v,_,_,live₀,member₀,physical₀,_⟩:=
    (menu.selected (menu.index j).val).mp (menu.index j).property
  let z₀:=live₀
  have member:=member₀
  have physical:=physical₀
  let l := (menu.index j).val
  let A := anchors.family i true l.1
  let live := anchors.matched l z₀ member
  let fixed := anchors.frozen l
  let stem := (fixed.mark,fixed.action)
  have move : _root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
    (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
  have real := OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physical
  have «near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁ := by
    rw [real]
    exact close
  let T:=book.template i true l.1
  let sample:=(stem,(N.row y,fderiv ℝ N.row y))
  let cell:=T.cell (A.index l.2)
  let src:=T.source (A.index l.2).val
  have hc:‖N.row y-(live.nominalJetPair book).1‖≤r:=by
    apply le_trans _ δsmall
    simpa only [←dist_eq_norm] using
      (le_max_left (_root_.Dist.dist (N.row y) (live.nominalJetPair book).1)
        (_root_.Dist.dist (fderiv ℝ N.row y) (live.nominalJetPair book).2)).trans «near»
  have hd':‖fderiv ℝ N.row y-(live.nominalJetPair book).2‖≤r:=by
    apply le_trans _ δsmall
    simpa only [←dist_eq_norm] using
      (le_max_right (_root_.Dist.dist (N.row y) (live.nominalJetPair book).1)
        (_root_.Dist.dist (fderiv ℝ N.row y) (live.nominalJetPair book).2)).trans «near»
  have rp:0<r:=T.positive
  intro t ht
  let pt:=(sample,cell.sectionPoint sample+amp • t)
  let cov:=metricRowCoefficient met (N.row y)
    (mixedStressCovector j₀ (src.chart (1,cell.angle pt)) (cell.right pt 0))
  have weak:=strong i true l.1 (A.index l.2) z₀ (A.inside l.2 member) stem
    (move.trans δsmall) (N.row y) hc (fderiv ℝ N.row y) hd' amp ampRange.1 ampRange.2 t ht
    z₀.val (by simpa only [dist_self] using rp.le)
  change r<‖nativeWeakOutputRead names (cov.comp live.action)‖ at weak
  have visible:=live.weak_read_at_registered book (seeds.basis a) physical.1 F₀ spare
    (N.frame y) phys cov
  let raw₀:=fixed.gaussianRaw book (amp • t,(sample,N.frame y))
  have first:r≤‖raw₀.2.2.2.1‖:=weak.le.trans visible
  change r^2≤‖raw₀.2.2.2.1‖^2+‖raw₀.2.2.2.2‖^2
  exact (pow_le_pow_left₀ rp.le first 2).trans (le_add_of_nonneg_right (sq_nonneg _))


include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_pair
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
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    {n₁ p₁:ℕ} (F₀:OldFrame n₁ p₁ qFrame)
    (spare:∀ k:Rnormal,F₀.kind (names.symm (.inr (.inr k)))≠.ordinary)
    (phys:∀ v:ObsOut,‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAt book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) (r^2) := by
  let all:=menu.reached_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    strong F₀ spare phys close
  exact all r ⟨(δpos.trans_le δsmall).le,le_rfl⟩

include hh rawSmooth in
/-- Use the actual measured ordered frame and its funded center norm identity. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair_at_scales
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
    {issuedScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P issuedScale)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (start:Local)
    (gain:let w₀:=funded i center start
          let V:=w₀.point ⁻¹' roomBase a
          let w:=workingShapeWindow w₀ V V
          let F₀:=actualFrame a i w
          ∀ v:ObsOut,‖N.frame y v‖=‖terminalHeldStrength F₀ w.C y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ amp∈Icc 0 r,∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) amp (r^2) := by
  let w₀:=funded i center start
  let V:=w₀.point ⁻¹' roomBase a
  let w:=workingShapeWindow w₀ V V
  let F₀:=actualFrame a i w
  have spare (k:Rnormal):F₀.kind (names.symm (.inr (.inr k)))≠.ordinary:=by
    have tag:=measured_polar_weak_kind «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors
      a (pull i) w.point k
    change F₀.kind (names.symm (.inr (.inr k)))=.spare at tag
    rw [tag]
    decide
  have domination (v:ObsOut):‖terminalNonordinaryProjection F₀ v‖≤‖N.frame y v‖:=by
    rw [gain v]
    exact terminalNonordinaryProjection_held_norm F₀ w.C y v
  exact menu.reached_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) anchors hx a charts center hy actual
    solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth strong F₀ spare domination close

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_physical_ground_pair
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
    {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P)
    (strong:∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names))
    (start:Local)
    (gain:let w₀:=funded i center start
          let V:=w₀.point ⁻¹' roomBase a
          let w:=workingShapeWindow w₀ V V
          let F₀:=actualFrame a i w
          ∀ v:ObsOut,‖N.frame y v‖=‖terminalHeldStrength F₀ w.C y v‖)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    ∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAt book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) (r^2) := by
  let all:=menu.reached_physical_ground_pair_at_scales (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    strong start gain close
  exact all r ⟨(δpos.trans_le δsmall).le,le_rfl⟩

include hh rawSmooth in
/-- Only the two physical right-hand vectors on the current center sheet
are tested by the first purchase. The Haar law and the frozen material
anchor are those of the current menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.reached_ground_prices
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
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
      (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P angularScale)
    (gain upper γ M₀:ℝ) (J:ℕ)
    (first:book.TestedHaarFloor δ₁ upper gain γ angularScale) (all:book.WholeHaarPrice δ₁ upper J M₀ angularScale)
    (stress:N.stress=j₀) (metric:N.metric y=met) (upperBound:‖N.frame y‖≤upper)
    (lowerBound:∀ j:Fin P.count,let fixed:=anchors.frozen (menu.index j).val
      fixed.GroundPairAtScale book (((fixed.mark,fixed.action),(N.row y,fderiv ℝ N.row y)),N.frame y) angularScale gain)
    (close:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)≤δ₁) :
    (∀ v∈(N.row y).ker,unitOn v → ∃ j,γ≤(P.menu y P.atCenter).column j v) ∧
    ∀ j:Fin P.count,‖(P.menu y P.atCenter).column j‖≤M₀ ∧
      ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
        ‖iteratedFDeriv ℝ k (fz.jointColumnAtScale (registry:=book) angularScale)
          (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
  let actualStamp := terminalMark (chart i) terminalWidth x
  let actualKernel : Set (Old x) := actualAngularKernel terminalWidth x
  have test (j:Fin P.count) (v:Vg)
      (hit:anchors.Hit (menu.index j).val N y x hx actualStamp actualKernel (seeds.basis a) v) :
      γ≤(P.menu y P.atCenter).column j v ∧ ‖(P.menu y P.atCenter).column j‖≤M₀ ∧
        ∀ k≤J,let fz:=anchors.frozen (menu.index j).val
          ‖iteratedFDeriv ℝ k (fz.jointColumnAtScale (registry:=book) angularScale)
            (((fz.mark,fz.action),(N.row y,fderiv ℝ N.row y)),N.frame y)‖≤M₀ := by
    obtain ⟨z₀,member,physical,_⟩ := hit
    let l := (menu.index j).val
    let A := anchors.family i true l.1
    let live := anchors.matched l z₀ member
    let fixed := anchors.frozen l
    let stem := (fixed.mark,fixed.action)
    have move : _root_.Dist.dist stem (live.mark,live.action)≤δ₁ :=
      (A.stem_near l.2 z₀ member).le.trans (by linarith only [δpos])
    have real := OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth live v physical
    have «near» : _root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁ := by
      rw [real]
      exact close
    have fits : ‖v-live.mark.2‖≤r := by
      obtain ⟨_,old,_,_,stampEq,price⟩ := physical
      simpa only [live,stampEq] using price.le
    have lower := first i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.onto y (P.inDomain P.atCenter)) (N.frame y) upperBound (lowerBound j) v fits
    have upperJet := all i true live stem move (N.row y) (fderiv ℝ N.row y) «near»
      (N.frame y) upperBound
    have column := menu.joint_column_at_scale anchors hx actualStamp actualKernel (seeds.basis a)
      j y P.atCenter stress metric
    rw [column]
    exact ⟨by simpa using lower,upperJet.1,upperJet.2⟩
  constructor
  · intro v null unit
    obtain ⟨j,hit⟩ := menu.hits v null unit
    exact ⟨j,(test j v hit).1⟩
  · intro j
    obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
    exact (test j v hit).2

/-- These constants are fixed using only the original finite material
rooms and the preferred cutoff charts. The row projection price and the
number of available layouts are independent of the reached state. -/
theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_uniform_scales (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ physical>0,∃ γ>0,
        A.CoordinateMargin physical γ ∧ book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical) ∧
        (∀ J:ℕ,∃ M₁>0,∀ scale∈Icc 0 r,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  classical
  have cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have data (i:«ι») := FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart)
    (fun l=>originalCutoffBody_compact atlas chart l (cut l))
    (fun l=>originalCutoffBody_source atlas chart l (cut l)) menus i geom smooth hf hd hsf hds solved
    names met positive eb
  obtain ⟨δ₀,hδ₀,small,M₀,hM₀,floorAt,jetsPaid⟩ :=
    book.whole_haar_bounds_before_strength hr positive (fun i=>(data i).2.2.1)
      (fun i=>(data i).2.2.2.1) haar compact mass framePrice
  obtain ⟨δG,hG,_,λ,hλ,gaussianValue,hValue,gaussianBounds,gaussianJets⟩:=
    book.whole_gaussian_prices_before_scale hr positive (fun i=>(data i).2.2.1)
      (fun i=>(data i).2.2.2.1) compact framePrice
  obtain ⟨δu,hu,_,uniform⟩:=book.whole_uniform_angular_haar_jets hr positive (fun i=>(data i).2.2.1)
    (fun i=>(data i).2.2.2.1) haar compact framePrice
  let target:=min δ₀ (min δu δG)
  obtain ⟨d₁,hd₁,«near»,reader⟩ := FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
    (bounded:=fun h x=>(fields.2.1 h x).2) (j:=j₀) g imm old href regular order rawRadius κ jets total geometry
    rawPos hk chart (originalCutoffBody atlas chart) (fun i=>originalCutoffBody_compact atlas chart i (cut i))
    (fun i=>originalCutoffBody_source atlas chart i (cut i)) menus geom smooth hf hd hsf hds solved
    names met positive eb target (lt_min hδ₀ (lt_min hu hG))
  have haarNear:d₁≤δ₀:=«near».trans (min_le_left _ _)
  have spaceNear:d₁≤δu:=«near».trans ((min_le_right _ _).trans (min_le_left _ _))
  have gaussianNear:d₁≤δG:=«near».trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A⟩ := book.has_anchors d₁ hd₁ (haarNear.trans small)
  refine ⟨d₁,hd₁,haarNear.trans small,A,?_,M₀,hM₀,?_,?_,λ,hλ,gaussianValue,hValue,
    book.whole_column_restrict gaussianNear gaussianBounds,?_⟩
  · intro order₁
    obtain ⟨K,hK,paidReader⟩ := reader order₁
    refine ⟨K,hK,?_⟩
    intro δread limit i w hw x labels frame nominal F close
    exact paidReader i w hw labels frame F (close.trans limit)
  · intro strength₁ hs
    obtain ⟨physical,hphysical,paid⟩:=floorAt strength₁ hs
    obtain ⟨γ,hγ,coordinate⟩:=A.coordinate_margin charts physical hphysical
    exact ⟨physical,hphysical,γ,hγ,coordinate,book.whole_column_restrict haarNear paid⟩
  · intro J
    obtain ⟨price,hp,atJ⟩:=uniform J
    exact ⟨price,hp,fun a ha=>book.whole_column_restrict spaceNear (atJ a ha)⟩
  · intro J
    obtain ⟨cost,hc,atJ⟩:=gaussianJets J
    exact ⟨cost,hc,book.whole_column_restrict gaussianNear atJ⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_before_strength (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ physical>0,∃ γ>0,
        A.CoordinateMargin physical γ ∧ book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical) ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨d₁,hd,small,A,readers,M₀,hM,floors,uniform,gaussian⟩:=
    book.original_anchored_gaussian_prices_uniform_scales hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass framePrice
  refine ⟨d₁,hd,small,A,readers,M₀,hM,floors,?_,gaussian⟩
  intro a ha J
  obtain ⟨p,hp,test⟩:=uniform J
  exact ⟨p,hp,test a ⟨ha.1.le,ha.2⟩⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices_all (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,floorAt,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_before_strength hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive
      haar compact mass framePrice
  obtain ⟨physical,hp,γ,hγ,coord,paid⟩:=floorAt strength₁ hs
  exact ⟨δ₁,hδ,small,A,physical,hp,γ,hγ,coord,readers,M₀,hM,paid,jets,gauss⟩

theorem OriginalTerminalTemplates.original_anchored_gaussian_prices (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ K>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        (∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁) ∧
        ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
          ∀ J,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨d,hd,small,A,physical,hphys,γ,hγ,coordinate,readers,M₀,hM,paid,jets,gauss⟩:=
    book.original_anchored_gaussian_prices_all hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass strength₁ framePrice hs
  obtain ⟨K,hK,reader⟩:=readers 0
  exact ⟨d,hd,small,A,physical,hphys,γ,hγ,coordinate,K,hK,reader d le_rfl,M₀,hM,paid,jets,gauss⟩

theorem OriginalTerminalTemplates.original_anchored_prices_before_scale (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
    (strength₁ framePrice:ℝ) (hs:0<strength₁) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ K>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K) ∧
      ∃ M₀>0,book.AngularHaarBounds δ₁ strength₁ framePrice M₀ physical ∧
        ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ M₁>0,book.AngularHaarJets δ₁ framePrice scale J M₁ := by
  obtain ⟨δ₁,hδ,hr₁,A,physical,hp,γ,hγ,margin,K,hK,reader,M₀,hM,bounds,jets,_⟩:=
    book.original_anchored_gaussian_prices hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass strength₁ framePrice hs
  exact ⟨δ₁,hδ,hr₁,A,physical,hp,γ,hγ,margin,K,hK,reader,M₀,hM,bounds,jets⟩

/- Fix one family of anchors, one radius, and the complete row and Gaussian
bounds before the reached state. Every later finite derivative order is
priced on that same closed neighborhood, including each smaller tolerance. -/
/-- Full reader and Gaussian bounds on one early tube. The two signed lower
bounds can use the eventual held strength without changing that tube. -/
def OriginalTerminalTemplates.Anchors.PrepaidGaussianBounds (framePrice:ℝ) : Prop :=
  (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
  ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
    (∀ held:ℝ,0<held → ∃ physical>0,book.WholeHaarFloor δ₁ held framePrice physical ∧
      ∃ γ>0,anchors.CoordinateMargin physical γ) ∧
    (∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁) ∧
    ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
      ∀ J:ℕ,∃ cost>0,book.GaussianJets δ₁ framePrice J cost

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The grade-zero forcing estimate for the selected scalar and one slow price. -/
def OriginalTerminalTemplates.Anchors.LayoutMaterialStageLaw
    (level J:ℕ) (scalar:ℝ) (slow:anchors.Layout→ℝ) (unit:ℝ≥0) (Mraw margin:ℝ) : Prop :=
  let kernelGrade:=Checks.outputGrade (blockExponent level)
  ∀ (win:MixedPriceGeometry atlas) (centers:«ι»→Model) (s:{t:ℝ // 0<t})
        (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock),
        (blocks level).grade=kernelGrade → (blocks level).ε=blockExponent level/2048 →
      ∀ (metric₀:Reference.Draft.Metric n M) (initial:M→CriticalEmbedding.E (criticalDim n))
        (smoothInitial:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ initial)
        (μ₀:ℝ) (hμ:0<μ₀) (μone:μ₀≤1) (fine:ℝ) (hfine:0≤fine)
        (smallFine:2*fine≤blockExponent level/4096) (state:PhysicalIterationState (n:=n) (M:=M))
        (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
        PhysicalIterationStandard atlas centers s small blocks metric₀ initial ((s:ℝ)*μ₀) level state →
        2*(state.width*state.amplitude^(blocks level).ε)≤atlas.radius →
        let site:=physicalMixedSite atlas win centers s small (blocks level) metric₀ initial smoothInitial
          μ₀ hμ μone level fine hfine smallFine state phase wave
        let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude ^ blockExponent level),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
        ∀ (i:«ι») (k:ℕ) (original:NormalMeanChart Vg k site.G (site.chart i) site.slope),
          original.stress=j₀ →
        ∀ (F₀:M→Target) (e₀:OpenPartialHomeomorph M Model) (σ₀:ℝ)
          (N₀:NormalMeanChart Vg qFrame F₀ e₀ σ₀) (y:Model)
          (P:MaterialHaarRoom (laws i) (bodies i) N₀ y)
          (x:M) (hx:x∈(extChartAt IM (chart i)).source) (stamp:HeldChartMark Model (n/20))
          (kernel:Set (Old x)) (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
          {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
          (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper:ℝ)
          (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper Mraw margin),
          original.domain⊆W.domain → ∀ (bslow:{t:ℝ // 0<t}), (v:ℝ)≤bslow →
          WeightedJetBound J bslow original.domain (P.templateRaw (menu.slots anchors hx stamp kernel frames))
            (slow ⟨i,menu.active⟩) →
        ∀ (angle:Type) [NormedAddCommGroup angle] [NormedSpace ℝ angle] [FiniteDimensional ℝ angle]
          [MeasurableSpace angle] [BorelSpace angle] (angularBody:Set angle)
          (A:(z:original.domain)→PhysicalMeanCover original z.val z.property angularBody)
          (family:SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
          (pol:∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)),
          P.FamilyReadings (menu.slots anchors hx stamp kernel frames) family →
          ForcingJet J v original.domain (original.domain ∩ site.obs i)
            (original.materialMeanDifference A (family.table pol) site.demand scalar 0) (unit:ℝ) ∧
          (∀ z:original.domain,z.val∈site.obs i→∀ j:Fin P.count,
            (A z).guard (family.labels z j).1=1 →
            let coefficient:=(A z).selected 0 scalar (original.readGlobalMeanTensor site.demand z.val)
              (family.labels z j).1 (family.labels z j).2
            1≤coefficient) ∧
          (unit:ℝ)≤(unit:ℝ)*site.δ^(-1:ℝ)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.MaterialStageLaw
    (level J:ℕ) (scalar slow:ℝ) (unit:ℝ≥0) (Mraw margin:ℝ) : Prop :=
  anchors.LayoutMaterialStageLaw level J scalar (fun _=>slow) unit Mraw margin

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
def OriginalTerminalTemplates.Anchors.AllStageMaterialLaw (Mraw margin scalar:ℝ) : Prop :=
  ∀ (level m₁:ℕ) (slow:anchors.Layout→ℝ), (∀ l,1≤slow l) →
    let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n level) (0:Fin 2).castSucc+3
    ∃ unit:ℝ≥0,anchors.LayoutMaterialStageLaw level J scalar slow unit Mraw margin

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
/-- The scalar, the sheet margin, and the joint prices in this quote all precede
the choice of held strength and the first correction state. -/
structure OriginalTerminalTemplates.Anchors.WeakMaterialQuote
    (tol physical γ scalar:ℝ) (m₁:ℕ) where
  M₀ : ℝ
  K₀ : ℝ
  K₁ : ℝ
  price : ℝ
  K : ℝ
  Kfast : ℝ
  η : ℝ
  pJ : ℝ
  λ : ℝ
  gaussianValue : ℝ
  jointFee : ℝ
  angularCap : ℝ
  unit : ℝ≥0
  numbers : 0<M₀ ∧ 0<K₀ ∧ 0<K₁ ∧ 0<price ∧ 0<K ∧ 0<Kfast ∧ 0<η ∧
    0<pJ ∧ 0<λ ∧ 0<gaussianValue ∧ 0<jointFee ∧ 0<angularCap
  margin_pos : 0<γ
  weak_source : ∀ i side R,(book.template i side R).WeakFloor (nativeWeakOutputRead names)
  floor : book.TestedHaarFloor δ₁ 3 (r^2) physical
  coordinate : anchors.CoordinateMargin physical γ
  value : book.WholeHaarPrice δ₁ 3 0 M₀
  one : book.WholeHaarPrice δ₁ 3 1 price
  value_reader : ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀
  first_reader : ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 δ₁ K₁
  jets_reader : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met (J+513) (δ₁/2) K
  fast : ∀ (trm:Scale) (i:«ι») (x:M),x∈originalCutoffBody atlas chart i →
        ∀ (t:ℝ) (frame:CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x),
          let w:=((extChartAt IM (chart i)) x,angleMark trm x,t)
          let T:=completeObservationMap names (Nrm x) frame
          let op:=nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          let first:=nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀
          ‖T.comp (op w)‖≤Kfast ∧ ‖((ContinuousLinearMap.compL ℝ Vg _ ObsOut) T).comp (first w)‖≤Kfast
  tolerance : η+tol≤δ₁/2
  movement : (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2
  jets : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    book.WholeHaarPrice δ₁ 3 J pJ
  gaussian : book.GaussianBounds δ₁ 3 λ gaussianValue
  joint : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    book.GaussianJets δ₁ 3 J jointFee
  angular : ∀ i,∀ l:anchors.Label i true,
    let a:=anchors.frozen l
    ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤angularCap
  material : let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
    let R:=max 1 (tol+Kfast+η)
    let host:=max (max anchors.stemBudget (max R R)) 2
    let slow:=max ((J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J)
      (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)) 1)
    anchors.MaterialStageLaw 0 J scalar slow unit (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2)


end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

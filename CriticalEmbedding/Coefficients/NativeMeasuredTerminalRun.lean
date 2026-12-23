import CriticalEmbedding.Coefficients.NativeMeasuredSignedNodes

/-! Modular slice `NativeMeasuredTerminalRun` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

local notation "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀


section TerminalRun

variable (schedule : Fin («D».beforePulse + 1) → ℝ)
  (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
    ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1)
      (fun k : Fin «D».beforePulse => prefixRatio schedule k.castSucc)
      (prefixRatio schedule (Fin.last «D».beforePulse)) (totalRatio τ schedule) strength).family A) A price η u)
  (chosenSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runOrd" t:arg => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation "runPulse" t:arg => prefixRatio t (Fin.last bCount)
local notation "runDebit" t:arg => Hdebit ε (runOrd t) (runPulse t) (totalRatio τ t) strength
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄
local notation "runTrajectory" => realize (n:=n) innerData runColumns (referenceGraph u physicalHeight s) width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

include hh in
/-- Read the signed spectral nodes in the correction states of the given
terminal run, using its original projection doors, starts and analytic budget. -/
theorem measured_signed_height_data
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
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol requireRank := by
  intro validCutoff rates allFees
  obtain ⟨_,runDoors,entrance,heightOk,first,analyticAt,_,_,_,_,savedCap,savedBound,_,starts,windows,atPolar⟩ := run
  have ready := original_refined_shape_states (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor blocks requestCaps initialCaps guard positive starts L α₀ tol cap₂ μpos μone guarded
    early heightOk entrance first analyticAt atPolar
  refine ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,fun a ha c => (atPolar a ha c).1,?_⟩
  exact refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance requireRank rankBought supports mass requestCaps guard positive starts L α₀ ready allFees

include hh in
/-- Preserve the initial normal frame of each funded center along the same
full-rank signed trajectory, with its original doors, cap and starts. -/
theorem MeasuredTerminalRunFor.full_rank_signed_iteration_with_initial_normals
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRunFor (keepNormals:=true) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true := by
  intro validCutoff rates allFees
  obtain ⟨_,runDoors,entrance,heightOk,first,analyticAt,_,_,_,_,savedCap,savedBound,_,starts,windows,atPolar⟩ := run
  have ready := original_refined_shape_states (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
    tensor blocks requestCaps initialCaps guard positive starts L α₀ tol cap₂ μpos μone guarded
    early heightOk entrance first analyticAt
    (fun a ha center => ⟨(atPolar a ha center).1.2,(atPolar a ha center).2⟩)
  refine ⟨runDoors,entrance,heightOk,first,savedCap,savedBound,starts,windows,fun a ha c => (atPolar a ha c).1,?_⟩
  exact refined_signed_iteration_data (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps guard positive starts L α₀ ready allFees

include hh in
/-- The first table, physical normal columns and complete quartic-order
source use the projection doors, amplitude and starts of this run. -/
theorem MeasuredQuarticTerminalRun.full_rank_quartic_iteration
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks paidGrade j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (run : MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entrance,heightData,first,savedCap,capBound,starts,windows,columns,signed⟩:=
    MeasuredTerminalRunFor.full_rank_signed_iteration_with_initial_normals
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
      (width:=width) (pulseWidth:=pulseWidth) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (names:=names) (rooms:=rooms) (charge:=charge) (fund:=fund) (τ:=τ)
      (blocks:=blocks) (terminalWidth:=terminalWidth)
      tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      chart charts law support r tol fits book allowance rankBought supports mass requestCaps initialCaps
      guard positive L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost
      fixedCost history componentCaps base μpos μone guarded early run.1 allFees
  have feedback:=MeasuredQuarticTerminalRun.feedback_for_doors (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive)
    (U:=U) (names:=names) (rooms:=rooms)
    tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
    columnCost fixedCost history componentCaps strength τ schedule A price η u pl chosenSeeds
    base width pulseWidth terminalWidth run runDoors
  refine ⟨runDoors,entrance,heightData,first,savedCap,capBound,starts,windows,columns,?_⟩
  exact OriginalRoomSignedIteration.at_feedback_order
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
    (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol paidGrade
    stageOrder signed feedback

include hh in
/-- The two original column bounds, installed first table, height and signed nodes are
returned for the same run, projection doors, starts and selected inner polar rooms. -/
theorem MeasuredTerminalRun.full_rank_signed_iteration_with_columns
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol true := by
  exact measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run

include hh in
theorem MeasuredTerminalRun.full_rank_signed_iteration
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ true := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,_,slot,member,serve⟩ :=
    measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance true (fun _ => rankBought) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  refine ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩

include hh in
theorem MeasuredTerminalRun.signed_iteration_with_height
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
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,_,slot,member,serve⟩ :=
    measured_signed_height_data (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance false (fun h => by cases h) supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  refine ⟨runDoors,entry,heightData,first,savedCap,capBound,starts,windows,slot,fun x => (member x).1,?_⟩
  intro centers
  obtain ⟨small,budget,paid,zero,same,table,atPoint⟩ := serve centers
  refine ⟨small,budget,paid,zero,same,table,?_⟩
  intro x
  obtain ⟨y,coord,hx,atState⟩ := atPoint x
  refine ⟨y,coord,hx,?_⟩
  intro stage state standard amp₀ entered low
  obtain ⟨analyticHere,nodes,_⟩ := atState stage state standard amp₀ entered low
  exact ⟨analyticHere,nodes⟩

include hh in
/-- Read the signed spectral nodes in the correction states of the given
terminal run, using its original projection doors, starts and analytic budget. -/
theorem MeasuredTerminalRun.signed_iteration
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
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (base : Scale) (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (run : MeasuredTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=requestCaps)
      (hα:=initialCaps) (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost
      history componentCaps strength τ schedule A price η u pl chosenSeeds base width pulseWidth terminalWidth) :
    let validCutoff (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i) tensor smooth rawSmooth hd hflag hsite
      solve.2.1 (materialBody chart i) (originalCutoffBody_compact atlas chart i (validCutoff i))
      (originalCutoffBody_source atlas chart i (validCutoff i))
    (∀ a∈rooms.centers,completePacketOutputBound bCount ((2*n-1)-n) *
      ((rates (rooms.chart a)).1*((terminalWidth:ℝ)+(terminalWidth:ℝ)/(pulseWidth:ℝ))+
       (terminalWidth:ℝ)*(chosenSeeds.framePrice href imm chart charts a)*(rates (rooms.chart a)).2)<tol/4) →
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,
        OriginalSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ := by
  intro validCutoff rates allFees
  obtain ⟨runDoors,_,_,_,savedCap,bound,starts,_,nodes⟩ := MeasuredTerminalRun.signed_iteration_with_height
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (schedule:=schedule) (pl:=pl) (chosenSeeds:=chosenSeeds)
    (width:=width) (pulseWidth:=pulseWidth)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms)
    (charge:=charge) (fund:=fund) (τ:=τ) (blocks:=blocks) (terminalWidth:=terminalWidth)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth chart charts
    law support r tol fits book allowance supports mass requestCaps initialCaps guard positive L α₀ cap₂
    axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps base
    μpos μone guarded early run allFees
  exact ⟨runDoors,savedCap,bound,starts,nodes⟩

/-- The receipts and quartic signed states of the selected doors and widths. -/
def FullRankQuarticRunAt
    (basis₀ : Basis (Fin n) ℝ Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive) ∧
      OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model → runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        OriginalRoomQuarticIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=runDoors) (spray:=spray) (q:=q)
          (seeds:=chosenSeeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
          (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
          tensor basis₀ metric coords chart law support r requestCaps guard positive starts L α₀ tol

include hh in
/-- The seeds and last width are chosen before the requested base. The
quartic state, its signed tests and all width receipts then use that base. -/
theorem PricedQuarticTerminalHistory.full_rank_quartic_windows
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
    (rankBought : originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (spray:=spray) (q:=q) (g:=g)
      (fields:=fields) tensor basis₀ chart tol)
    (supports : ∀ i u k,IsCompact (support i u k)) (mass : ∀ i u k,0<law i u k (support i u k))
    (requestCaps : ℕ→ℝ) (initialCaps : ∀ k,0<requestCaps k) (guard : ℝ) (positive : 0<guard)
    (L α₀ cap₂ axisCost initialCost : ℝ) (shapeOrder paidGrade : ℕ)
    (upper lower stageCost columnCost fixedCost : ℝ)
    (history : «ι»→HistoryPrices) (componentCaps : «ι»→FundedShapeCaps)
    (μpos : 0<A*totalRatio τ schedule) (μone : A*totalRatio τ schedule≤1)
    (guarded : guard≤cap₂) (early : OriginalTwoColumnSmoothing (q:=qFrame) g atlas tensor tol cap₂)
    (stageOrder:∀ j,firstMeasuredFeedbackOrder blocks paidGrade j=
      quarticFeedbackOrder (blocks.block (j+1)).grade (nativeGridFeedbackDepth n j))
    (source:PricedQuarticTerminalHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
      tensor basis₀ href imm solve hd hflag hsite smooth chart charts tol tol L α₀ axisCost initialCost
      shapeOrder paidGrade charge fund upper lower stageCost columnCost fixedCost history componentCaps
      strength τ schedule A price η u pl) :
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            tensor basis₀ metric coords chart law support r tol requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps := by
  obtain ⟨seeds₁,last,lastPos,buy⟩:=source
  refine ⟨seeds₁,last,lastPos,?_⟩
  intro requested pos
  obtain ⟨base,within,one,half,tables,widths,p,e,widthBounds,pulse,terminal,ratio,terminalLast,fees,run⟩:=
    buy requested pos
  refine ⟨base,within,one,half,tables,widths,p,e,widthBounds,pulse,terminal,ratio,terminalLast,run,?_⟩
  exact MeasuredQuarticTerminalRun.full_rank_quartic_iteration (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
    tensor basis₀ metric coords href solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    chart charts law support r tol fits book allowance rankBought supports mass requestCaps initialCaps
    guard positive L α₀ cap₂ axisCost initialCost shapeOrder paidGrade upper lower stageCost columnCost
    fixedCost history componentCaps base μpos μone guarded early stageOrder run fees

/-- The original seed, the full range of requested widths and the signed
quartic measurements on every such funded run. -/
def FullRankQuarticWindows
    (basis₀ : Basis (Fin n) ℝ Model) (metric:Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (coords:Basis (Fin n) ℝ Model) (chart:«ι»→M)
    (law:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Measure (NativeMarkSource 96 d))
    (support:(i:«ι»)→(roomShell basis₀ chart i)→∀ d,Set (NativeMarkSource 96 d))
    (r tol:ℝ) (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Scale) (p e:Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        tensor tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          FullRankQuarticRunAt (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            tensor basis₀ metric coords chart law support r tol requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

end TerminalRun

end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

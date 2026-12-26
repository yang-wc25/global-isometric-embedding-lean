import CriticalEmbedding.Coefficients.NativeMeasuredQuarticStageWindows

/-! Modular slice `NativeMeasuredPricedHistoryTail` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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



theorem OriginalQuarticShapePurchase.full_rank_gaussian_windows
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (radius tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ)
    (fit:tolerance≤radius)
    (sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) radius tolerance)
    (rangeχ:∀ h,range (χ h)⊆Icc 0 1) (marked:∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (purchase:OriginalQuarticShapePurchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
        (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
        (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
      j₀ basis₀ href imm solve hd hflag hsite fields.1 chart charts tolerance tolPos tolerance shapeOrder) :
    OriginalQuarticGaussianInstallation (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s)
      (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      href imm solve hd hflag hsite charts radius tolerance tolPos shapeOrder := by
  obtain ⟨orbit,recovery,rank,_⟩:=sampling
  obtain ⟨earlyPaid,cap₂,capPos,capOne,early,L,α,roomCap,hL,hα,hr,capUnit,under,buy⟩:=purchase
  refine ⟨earlyPaid,cap₂,capPos,capOne,early,L,α,roomCap,hL,hα,hr,capUnit,under,?_⟩
  intro room roomPos within comparison velocity
  obtain ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,atRequest⟩:=
    buy room roomPos within comparison velocity
  refine ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,?_⟩
  intro request req initial initialPos G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,atHeld⟩:=atRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held hHeld
  obtain ⟨axis,haxis,startPrice,hstart,upper,lower,lowerPos,stages,stagePos,column,columnPos,
    fund,fundPos,hist,fees,bill,billPos,atRatio⟩:=atHeld held hHeld
  refine ⟨axis,haxis,startPrice,hstart,upper,lower,lowerPos,stages,stagePos,column,columnPos,
    fund,fundPos,hist,fees,bill,billPos,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratioBound,earlyBound,t,ht,maxA,positiveA,amplitudeBound,fee,feePos,respond⟩:=
    atRatio ratioCap ratioPos (min amplitudeCap 1) (lt_min ampPos zero_lt_one)
  have maxOne:maxA≤1:=amplitudeBound.trans (min_le_right _ _)
  refine ⟨τ,hτ,ratioBound,earlyBound,t,ht,maxA,positiveA,amplitudeBound.trans (min_le_left _ _),
    maxOne,fee,feePos,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩:=respond A hA
  have ratioPos:0<totalRatio τ t:=by
    change 0<τ*(∏ i,t i)
    exact mul_pos hτ.1 (Finset.prod_pos fun i _=>(ht i).1)
  have ratioOne:totalRatio τ t≤1:=by
    change τ*(∏ i,t i)≤1
    exact (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun i _=>(ht i).1.le) (fun i _=>(ht i).2))).trans hτ.2
  have μpos:0<A*totalRatio τ t:=mul_pos hA.1 ratioPos
  have μone:A*totalRatio τ t≤1:=(mul_le_of_le_one_right hA.1.le ratioOne).trans (hA.2.le.trans maxOne)
  refine ⟨η,hη,u,pl,μpos,μone,?_⟩
  exact PricedQuarticTerminalHistory.full_rank_quartic_windows
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks:=blocks) (U:=collar) (rooms:=regions) (names:=names) (schedule:=t) (pl:=pl)
    (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    j₀ basis₀ met eb href solve (hmin.trans hHeld) rangeχ marked imm rad geom rot hd hflag hsite
    fields.1 chart charts laws bodies radius tolerance fit orbit recovery rank compact mass initial
    initialPos room roomPos L α cap₂ axis startPrice
    (max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)) G
    upper lower stages column bill hist fees μpos μone (within.trans under) early orders history

/-- Buy a full quartic terminal installation for the regular parameter
selected by the preferred Gaussian program. -/
theorem PreferredMeasuredGaussianProgram.quartic_gaussian_installation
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
        OriginalQuarticGaussianInstallation (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
          (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
          (bodies:=fun _ _ k => nativeSamplingUnitBall k) (names:=names) (atlas:=atlas)
          (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
          (lim:=lim) (χ:=χ) (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core)
          (copies:=copies) (fields:=fields) (spray:=live) (q:=p)
          href imm solve hd hflag hsite charts radius tolerance hTol shapeOrder := by
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,sampling,purchase⟩:=
    PreferredMeasuredGaussianProgram.first_quartic_gaussian_purchase
      (j₀:=j₀) (basis₀:=basis₀) (met:=met) (eb:=eb) (chart:=chart) (hh:=hh) (seed:=seed)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g:=g) (fields:=fields) positive href imm solve rad geom hd hflag hsite charts
      unitCutoff switch ranged layer firsts hn hz prices program
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,sampling,?_⟩
  intro shapeOrder high
  exact OriginalQuarticShapePurchase.full_rank_gaussian_windows
    (j₀:=j₀) (basis₀:=basis₀) (met:=met) (eb:=eb) (chart:=chart)
    (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k => nativeSamplingUnitBall k)
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) (g:=g) (fields:=fields)
    href imm solve hd hflag hsite charts r tol ht shapeOrder fit sampling ranged
    (fun k=>(layer k).1) rad geom rotation (fun _ _ k=>nativeSamplingUnitBall_compact k)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) (purchase shapeOrder high)

theorem OriginalTerminalTemplates.original_anchored_gaussian_stage_prices (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
      ∃ physical>0,book.WholeHaarFloor δ₁ strength₁ framePrice physical ∧
      ∃ γ>0,A.CoordinateMargin physical γ ∧
      (∀ J:ℕ,∃ K>0,∀ δread:ℝ,δread≤δ₁ → ∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met J δread K) ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
        (∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁) ∧
        ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ framePrice λ gaussianValue ∧
          ∀ J:ℕ,∃ cost>0,book.GaussianJets δ₁ framePrice J cost := by
  obtain ⟨δ₁,hδ,small,A,readers,M₀,hM,value,floorAt,jets,gauss⟩:=
    book.original_prepaid_gaussian_bounds hr charts href imm old regular order rawRadius κ jets
      total geometry rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass framePrice
  obtain ⟨physical,hphysical,floor,γ,hγ,coord⟩:=floorAt strength₁ hs
  exact ⟨δ₁,hδ,small,A,physical,hphysical,floor,γ,hγ,coord,readers,M₀,hM,value,jets,gauss⟩


theorem OriginalTerminalTemplates.original_anchored_prices (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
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
      ∃ physical>0,book.WholeHaarFloor δ₁ strength₁ framePrice physical ∧
      ∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ K>0,(∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K) ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ framePrice 0 M₀ ∧
        ∀ J:ℕ,∃ M₁>0,book.WholeHaarPrice δ₁ framePrice J M₁ := by
  obtain ⟨d,hd,small,A,physical,hphys,floor,γ,hγ,coordinate,readers,M₀,hM,paid,jets,_⟩:=
    book.original_anchored_gaussian_stage_prices hr charts href imm old regular order rawRadius κ jets total geometry
      rawPos hk menus geom smooth hf hd hsf hds solved positive haar compact mass strength₁ framePrice hs
  obtain ⟨K,hK,reader⟩:=readers 0
  exact ⟨d,hd,small,A,physical,hphys,floor,γ,hγ,coordinate,K,hK,reader d le_rfl,M₀,hM,paid,jets⟩

def OriginalTerminalTemplates.Anchors.QuarticMaterialInstallation
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ) : Prop :=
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
            anchors.QuarticMaterialWindows (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (A:=A) (price:=fee) (η:=η) (u:=u) (τ:=τ) (charge:=charge) (fund:=fund)
              tolerance initial hp room positive L α
              axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

/-- Use the signed windows bought for this particular installation to price all
positive stages of its actual Gaussian rooms. -/
theorem OriginalTerminalTemplates.Anchors.quartic_material_installation
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm:∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hd:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hflag:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (charts:∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tolerance:ℝ) (tolPos:0<tolerance) (shapeOrder:ℕ) (within:tolerance≤δ₁/8)
    (rangeχ:∀ h,range (χ h)⊆Icc 0 1) (marked:∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (positive:∀ v:Vg,v≠0→0<met v v) (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (purchased:OriginalQuarticGaussianInstallation (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
      (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s)
      (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      href imm solve hd hflag hsite charts r tolerance tolPos shapeOrder) :
    anchors.QuarticMaterialInstallation (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
      (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
      href imm solve hd hflag hsite charts tolerance tolPos shapeOrder := by
  obtain ⟨earlyPaid,cap₂,pos₂,one₂,early,L,α,roomCap,hL,hα,roomPos,roomOne,capBound,buy⟩:=
    purchased
  refine ⟨earlyPaid,cap₂,pos₂,one₂,early,L,α,roomCap,hL,hα,roomPos,roomOne,capBound,?_⟩
  intro room hroom small comparison velocity
  obtain ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,byRequest⟩:=
    buy room hroom small comparison velocity
  refine ⟨blocks,ordinary,high,orders,metricCap,metricPos,metricPaid,?_⟩
  intro request req initial initialPos G
  obtain ⟨collar,regions,charge,hcharge,minimum,hmin,byStrength⟩:=byRequest request req
  refine ⟨collar,regions,charge,hcharge,minimum,hmin,?_⟩
  intro held hheld
  obtain ⟨axis,xp,initialCost,initBound,upper,lower,hl,stages,hst,column,hc,
    fund,hfund,hist,fees,bill,bp,byCap⟩:=byStrength held hheld
  refine ⟨axis,xp,initialCost,initBound,upper,lower,hl,stages,hst,column,hc,
    fund,hfund,hist,fees,bill,bp,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,ratio,earlyBound,t,ht,maxA,positiveA,bounded,one,fee,hfee,respond⟩:=
    byCap ratioCap ratioPos amplitudeCap ampPos
  refine ⟨τ,hτ,ratio,earlyBound,t,ht,maxA,positiveA,bounded,one,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,μpos,μone,windows⟩:=respond A hA
  refine ⟨η,hη,u,pl,μpos,μone,?_⟩
  exact anchors.material_windows_of_full_rank (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=collar) (names:=names) (rooms:=regions) (schedule:=t) (pl:=pl)
    (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts solve (hmin.trans hheld) rangeχ marked imm rad geom rot hd hflag hsite fields.1
    L α hα positive isHaar compact mass cash tolerance tolPos within initial initialPos room
    hroom axis initialCost (max shapeOrder (physicalQuarticFeedbackOrder 0
      (nativeGridFeedbackDepth n 0)+1)) G upper lower stages column bill hist fees
    comparison velocity ordinary windows

/-- Select the terminal parameter once. Its signed book and anchors precede
all shape orders, requested widths and positive correction stages. -/
theorem PreferredMeasuredGaussianProgram.signed_material_installation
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
      ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=live)
        (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k=>volume) (fun _ _ k=>nativeSamplingUnitBall k) radius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
        tolerance≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧
        originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=live)
          (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k=>volume) (fun _ _ k=>nativeSamplingUnitBall k) radius ∧
        originalNominalKernelAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=live)
          (fields:=fields) j₀ basis₀ chart radius tolerance ∧
        originalFullRankAllowance (qFrame:=qFrame) (atlas:=atlas) (g:=g) (spray:=live)
          (fields:=fields) j₀ basis₀ chart tolerance ∧
        ∀ shapeOrder:ℕ,1≤shapeOrder →
          A.QuarticMaterialInstallation (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
            (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
            (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
            href imm solve hd hflag hsite charts tolerance hTol shapeOrder := by
  obtain ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,sampling,purchase⟩:=
    PreferredMeasuredGaussianProgram.quartic_gaussian_installation
      (j₀:=j₀) (basis₀:=basis₀) (met:=met) (eb:=eb) (chart:=chart) (hh:=hh) (seed:=seed)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      (g:=g) (fields:=fields) positive href imm solve rad geom hd hflag hsite charts
      unitCutoff switch ranged layer firsts hn hz prices program
  obtain ⟨orbit,recover,rank,book,δ₁,hδ,small,A,within,cash⟩:=sampling
  refine ⟨B',live,p,hp,regular,rotation,unit,reads,pair,complex,r,hr,tol,ht,fit,
    book,δ₁,hδ,small,A,within,cash,orbit,recover,rank,?_⟩
  intro shapeOrder high
  exact A.quartic_material_installation (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (h₇:=h₇) (height:=height)
    (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) (χ:=χ)
    href imm solve hd hflag hsite charts tol ht shapeOrder within ranged (fun i=>(layer i).1)
    rad geom rotation positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_compact k) (fun _ _ k=>nativeSamplingUnitBall_pos k volume)
    cash (purchase shapeOrder high)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
open scoped NNReal in
include hh rawSmooth in
/-- Choose the sampling radius and tolerance from the original material rooms.
All later finite reader orders use that same radius. The Gaussian table,
its spatial domain and its prices are selected together at the reached point. -/
theorem OriginalTerminalTemplates.first_gaussian_material_program
    (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
      (fields:=fields) j₀ basis₀ chart met eb laws bodies r) (hr:0<r)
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
    (href:ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (old:Parameter)
    (regular:OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      orderₚ radius₁ B imm q)
    (order:ℕ) (rawRadius κ jets total geometry:ℝ) (rawPos:0≤rawRadius) (hk:0≤κ)
    (menus:∀ sg:ℝ,sg=1 ∨ sg= -1 →
      FiniteGaussianChartRooms basis₀ «D» raw z m ρ sf θ d ds ε δ C code g j₀ chart
        (originalCutoffBody atlas chart)
        (fun i=>originalCutoffBody_source atlas chart i (by simpa only [←charts i] using atlas.supportCutoff i))
        orderₚ radius₁ B imm old q sg order rawRadius κ jets total geometry) :
    ∃ δ₁:ℝ,∃ δpos:0<δ₁,∃ δsmall:δ₁≤r,∃ A:book.Anchors δ₁ δpos δsmall,
      ∃ physical>0,book.WholeHaarFloor δ₁ strength 3 physical ∧
      ∃ γ>0,A.CoordinateMargin physical γ ∧
      ∃ M₀>0,book.WholeHaarPrice δ₁ 3 0 M₀ ∧
      ∃ K₀>0,∃ K₁>0,∃ price>0,book.WholeHaarPrice δ₁ 3 1 price ∧
      ∃ λ>0,∃ gaussianValue>0,book.GaussianBounds δ₁ 3 λ gaussianValue ∧
      ∃ scalar>0,∃ angularCap>0,
      let tol:=δ₁/8
      ∃ η>0,η+tol≤δ₁/2 ∧
        (‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ/2 ∧
      ∃ Kfast>0,∀ stage m₁:ℕ,
      let returns:=nativeGridFeedbackDepth n stage
      let J:=quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      ∃ K>0,∀ b:ℝ,0<b →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let R:=max 1 (tol+Kfast+η)
      let host:=max (max A.stemBudget (max R R)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*R)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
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
      ∀ (par:PhysicalFeedbackParameters n stage) (band loss:ℝ),
        (band=blockExponent stage ∨ band=blockExponent stage+2*par.β) → 0≤loss → loss≤2*par.η →
        let exponent:=band-2*par.β-2*loss
        let t:=(1+b)*Real.sqrt (state.amplitude^exponent)
        let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Vg qFrame Fbar e σ,
          AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
          N.stress=j₀ ∧ N.metric=(fun _=>met) ∧ N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window=Metric.ball y t ∧
            EqOn N.forcing source P.window ∧ Metric.closedBall y (2*t)⊆P.graph.domain ∧
            ∃ menu:A.HaarMenu hx (terminalMark (chart i) terminalWidth xm)
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P,
              Nonempty (menu.WindowReceipt A hx _ _ _ source) ∧
              ∃ W:menu.TemplateWindow A hx _ _ _ (old,fast) 3
                (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
                W.domain=P.window ∧ (∀ z,∀ hz:z∈W.domain,(P.menu z (W.subset hz)).Signed) ∧
                (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
                  WeightedJetBound J bslow Z (P.templateRaw (menu.slots A hx _ _ _)) slow) ∧
                P.PolynomialGaussianBounds P.samplingRadius λ gaussianValue ∧
                (∀ (bslow:{t:ℝ // 0<t}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  P.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max A.stemBudget (max R R)) 2))^J)) ∧
                ∀ (win:MixedPriceGeometry atlas) (slopePos:0<αt) (slopeOne:αt≤1)
                  (fine:ℝ) (finePos:0≤fine) (smallFine:2*fine≤blockExponent stage/4096)
                  (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
                  (blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  let site:=physicalMixedSite atlas win centers terminalWidth small (blocks.block stage) g Fout
                    smoothFout αt slopePos slopeOne stage fine finePos smallFine state phase wave
                  let v:{t:ℝ // 0<t}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                  P.PhysicalMeanPrice (menu.slots A hx _ _ _) site i J v scalar (unit:ℝ) := by
  classical
  obtain ⟨δ₁,hδ,small,A,physical,hphys,floor,γ,hγ,coord,readers,M₀,hM,value,haar,
    λ,hλ,gaussianValue,hg,gauss,gaussJets⟩ :=
    book.original_anchored_gaussian_stage_prices hr charts href imm old regular order
      rawRadius κ jets total geometry rawPos hk menus geom hw rawSmooth hd hsf hds solve.2.1
      positive isHaar compact mass strength 3 (lt_of_lt_of_le zero_lt_one hs)
  obtain ⟨K₀,hK₀,R₀⟩:=readers 0
  obtain ⟨K₁,hK₁,R₁⟩:=readers 1
  obtain ⟨price,hp,first⟩:=haar 1
  obtain ⟨scalar,hscalar,angularCap,hcap,osc,hOsc,margin,Kfast,hfast,buy⟩:=
    A.first_gaussian_material_and_coefficient_prices (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
      (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout positive
      isHaar compact mass physical γ M₀ K₀ K₁ price δ₁ hγ hM.le hK₁.le hp.le floor value first
      coord (R₀ δ₁ le_rfl) (R₁ δ₁ le_rfl) haar λ gaussianValue gauss gaussJets
  refine ⟨δ₁,hδ,small,A,physical,hphys,floor,γ,hγ,coord,M₀,hM,value,K₀,hK₀,K₁,hK₁,
    price,hp,first,λ,hλ,gaussianValue,hg,gauss,scalar,hscalar,angularCap,hcap,?_⟩
  intro tol
  let η:=min osc tol
  have ht:0<tol:=div_pos hδ (by norm_num)
  have hη:0<η:=lt_min hOsc ht
  have fit:η+tol≤δ₁/2:=by
    calc
      η+tol≤tol+tol:=add_le_add (min_le_right _ _) le_rfl
      _≤δ₁/2:=by dsimp only [tol]; linarith only [hδ]
  have coeffPos:0≤(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀):=
    mul_nonneg (mul_nonneg (norm_nonneg _) hK₁.le) (add_nonneg hp.le hM.le)
  refine ⟨η,hη,fit,(mul_le_mul_of_nonneg_left (min_le_left _ _) coeffPos).trans_lt margin,
    Kfast,hfast,?_⟩
  intro stage m₁ returns J
  have inside:δ₁/2≤δ₁:=half_le_self hδ.le
  obtain ⟨K,hK,pay⟩:=readers (J+513)
  exact ⟨K,hK,fun b hb=>buy stage m₁ K (δ₁/2) tol η b hη (min_le_left _ _) hb fit
    le_rfl inside (pay (δ₁/2) inside)⟩

include hh rawSmooth in
/-- A single first purchase of a reached chart produces the actual menu,
its exact labels, and a spatial neighborhood with the prepaid support
ball. The two-sided frame estimate is obtained from the initial normal
columns of this very start. -/
theorem OriginalTerminalTemplates.Anchors.reached_polar_support_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (physical γ M₀ K:ℝ) (hγ:0<γ)
    (first:book.WholeHaarFloor δ₁ strength 1 physical) (all:book.WholeHaarPrice δ₁ 1 0 M₀)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K)
    (metricPos:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (centers:«ι»→Model) (start:Local) (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x)) (small:(terminalWidth:ℝ)≤1)
    (y:Model) :
    let i:=rooms.chart a
    let center:=centers i
    let x:=(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)
    let w₀:=funded i center start
    let V:=w₀.point ⁻¹' roomBase a
    let w:=workingShapeWindow w₀ V V
    let frame:=actualFrame a i w
    let f₀:=nativePosition (Fout ∘ (pull i)) center terminalWidth
    let f₁:=nativePosition (Fbar ∘ (pull i)) center terminalWidth
    let actual:=fun z=>(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) z).comp
      (terminalHeldStrength frame w.C z)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start →
    ∀ innerY:y∈V,∀ hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target,
    let hx: x∈(extChartAt IM (chart i)).source := (extChartAt IM (chart i)).map_target hy
    ∀ (σ:ℝ) (N:NormalMeanChart Vg qFrame Fbar (native.chart i) σ), y∈N.domain →
    AffineMeasuredShapeChart j₀ Fbar (native.chart i) σ y actual N →
    N.stress=j₀ → N.metric y=met → ∀ demand:Model→StrongDual ℝ Vg,N.forcing=ᶠ[𝓝 y] demand →
    OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y →
    _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δ₁ →
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P,
      P.count≤∑ l:«ι»,Fintype.card (anchors.Label l true) ∧
      ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
        ∀ z∈W,(∀ j,‖P.vector z j‖≤‖met.symm.toContinuousLinearMap‖*K*M₀+γ/2) ∧
          (∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,γ/2≤ inner ℝ (P.vector z j) u) ∧
          Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  intro i center x w₀ V w frame f₀ f₁ actual native paid innerY hy hx σ N yN affine stress metric
    demand force hits «near»
  obtain ⟨_,frameBound,frameFloor⟩ := reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar hf hi small y paid innerY σ N yN affine
  obtain ⟨P,same,signed,⟨menu⟩⟩ := anchors.reached_material_haar_room
    (N:=N) (i:=i) (y:=y) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy rfl solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth metricPos stress (haar i) (compact i) (mass i)
    yN demand force hits («near».trans_le δsmall)
  refine ⟨P,same,signed,menu,menu.count_uniform anchors hx _ _ _,?_⟩
  exact menu.reached_support_window (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    rfl innerY strength 1 physical γ M₀ K hγ first all coordinate bought stress metric frameBound
    (fun t=>(frameFloor t).1) «near».le


include hh rawSmooth in
/-- First purchase of the complete finite-template raw window at the
reached physical slot. The margin between the actual frame norm and two
leaves an open perturbation tube for every later derivative order. -/
theorem OriginalTerminalTemplates.Anchors.reached_polar_template_room
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (physical γ M₀ K:ℝ) (hγ:0<γ)
    (first:book.WholeHaarFloor δ₁ strength 2 physical) (all:book.WholeHaarPrice δ₁ 2 0 M₀)
    (coordinate:anchors.CoordinateMargin physical γ)
    (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K)
    (metricPos:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (centers:«ι»→Model) (start:Local) (Fbar:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar)
    (hi:∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x)) (small:(terminalWidth:ℝ)≤1)
    (y:Model) :
    let i:=rooms.chart a
    let center:=centers i
    let x:=(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)
    let w₀:=funded i center start
    let V:=w₀.point ⁻¹' roomBase a
    let w:=workingShapeWindow w₀ V V
    let frame:=actualFrame a i w
    let f₀:=nativePosition (Fout ∘ (pull i)) center terminalWidth
    let f₁:=nativePosition (Fbar ∘ (pull i)) center terminalWidth
    let actual:=fun z=>(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) z).comp
      (terminalHeldStrength frame w.C z)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
      (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center start →
    ∀ innerY:y∈V,∀ hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target,
    let hx: x∈(extChartAt IM (chart i)).source := (extChartAt IM (chart i)).map_target hy
    ∀ (σ:ℝ) (N:NormalMeanChart Vg qFrame Fbar (native.chart i) σ), y∈N.domain →
    AffineMeasuredShapeChart j₀ Fbar (native.chart i) σ y actual N →
    N.stress=j₀ → N.metric y=met → ∀ demand:Model→StrongDual ℝ Vg,N.forcing=ᶠ[𝓝 y] demand →
    OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y →
    _root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δ₁ →
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) P,
      Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) ∧
      P.count≤∑ l:«ι»,Fintype.card (anchors.Label l true) ∧
      let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
      menu.CommonPair anchors hx _ _ _ nominal ∧
        Nonempty (menu.TemplateWindow anchors hx _ _ _ nominal 2
          (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) (γ/2)) := by
  intro i center x w₀ V w frame f₀ f₁ actual native paid innerY hy hx σ N yN affine stress metric
    demand force hits «near»
  obtain ⟨_,frameBound,frameFloor⟩ := reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar hf hi small y paid innerY σ N yN affine
  obtain ⟨P,same,signed,menu,receipt⟩ := anchors.reached_material_haar_room_with_window
    (N:=N) (i:=i) (y:=y) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx a charts center hy rfl solve hs rangeχ
    marked imm rad geom rot hd hflag hsite smooth metricPos stress (haar i) (compact i) (mass i)
    yN demand force hits («near».trans_le δsmall)
  refine ⟨P,same,signed,menu,receipt,menu.count_uniform anchors hx _ _ _,?_,?_⟩
  · exact menu.reached_common_pair (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
  · exact menu.reached_template_window (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      anchors hx a charts center hy rfl solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      rfl innerY strength 2 physical γ M₀ K hγ first all coordinate bought stress metric
      (frameBound.trans_lt (by norm_num)) (fun t=>(frameFloor t).1) «near»

end FirstAnchoredMenu


end FundedMeanColumns

end MeasuredNormalMean

end OriginalReferenceSampling


end OriginalFrozenTarget


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

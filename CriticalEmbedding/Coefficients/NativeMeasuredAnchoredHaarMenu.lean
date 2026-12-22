import CriticalEmbedding.Coefficients.NativeMeasuredTraceHaarRoom

/-! Modular slice `NativeMeasuredAnchoredHaarMenu` extracted from `NativeMeasuredSmoothedShape.lean`. -/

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

structure OriginalTerminalTemplates.Anchors.HaarMenu (P:MaterialHaarRoom (laws i) (bodies i) N y)
    (angularScale : ℝ := r) where
  active : Finset earlyLabel
  index : Fin P.count ≃ active
  order_eq : HEq index (Fintype.equivFin active).symm
  selected : ∀ l,l∈active ↔ ∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v
  hits : ∀ v∈(N.row y).ker,unitOn v → ∃ j,validLabel (index j).val v
  radius : P.samplingRadius=angularScale
  scale_le : angularScale≤r
  basis_eq : P.basis=eb
  sheet_eq : ∀ j,P.sheet j=fixedSheet (index j).val
  arity_eq : ∀ j,P.arity j=fixedArity (index j).val
  mark_eq : ∀ j,HEq (P.mark j) ((anchors.frozen (index j).val).haarMarkAtScale (registry:=book) (N:=N) angularScale)
  gaussian_eq : ∀ j z,N.metric z=met →
    let fz:=anchors.frozen (index j).val
    HEq ((P.original j).gaussianParameters z)
      (fun shift:NativeMarkSource 96 (fixedArity (index j).val)=>
        fz.gaussianRaw book (shift,frozen_mean_host N (fz.mark,fz.action) z))
  ratio_eq : ∀ j z,N.metric z=met →
    let fz:=anchors.frozen (index j).val
    HEq ((P.original j).ratioAtShift z) (fz.sheetRatioAtShift (registry:=book) (N:=N) z)
  pair_eq : ∀ j z,N.metric z=met →
    let fz:=anchors.frozen (index j).val
    HEq ((P.original j).physicalPairAtShift z) (fz.physicalPairAtShift (registry:=book) (N:=N) z)
  column_eq : ∀ j z,(N.primaryColumn z (P.sheetLaw j) (P.mark j z))=
    N.primaryColumn z
      (compactMaterialHaar (bodies i (fixedSheet (index j).val) (fixedArity (index j).val))
        (laws i (fixedSheet (index j).val) (fixedArity (index j).val)))
      (((anchors.frozen (index j).val).haarMarkAtScale (registry:=book) (N:=N) angularScale) z)
  coordinates_norm : ∀ u,‖P.coordinates.symm u‖=‖u‖
  center_projection : P.graph.coordinates=(N.row y).ker.orthogonalProjectionOnto
  inclusion_bound : ∀ z∈P.window,‖P.graph.inclusion z‖≤2

/-- Each active label retains a physical member of its original cell window.
The frozen and actual actions have their original, distinct roles. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.live_action
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (j:Fin P.count) :
    let l:=(menu.index j).val
    ∃ z:anchorHost l,∃ member:z∈(anchorFam l).window l.2,
      ((anchors.matched l z member).readsFrame book frames) ∧
      z.val.2=((anchors.matched l z member).registeredAction book frames).toContinuousLinearEquiv.toContinuousLinearMap ∧
      _root_.Dist.dist (anchors.frozen l).action z.val.2<δ₁ := by
  intro l
  obtain ⟨v,_,_,live,member,physical,_⟩:=(menu.selected l).mp (menu.index j).property
  have same:=(anchors.matched l live member).action_eq_registered book frames physical.1
  have moved:=(anchorFam l).stem_near l.2 live member
  refine ⟨live,member,physical.1,same,?_⟩
  exact (le_max_right (_root_.Dist.dist (anchors.frozen l).mark live.val.1)
    (_root_.Dist.dist (anchors.frozen l).action live.val.2)).trans_lt
    (moved.trans (by linarith only [δpos] : δ₁/3<δ₁))

/-- The inequalities defining precisely this first purchased support.
A later ball may be used when it actually fits the forcing domain, the
kernel graph and every stored cell radius. -/
structure OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (demand:Model→StrongDual ℝ Vg) where
  forcingDomain : Set Model
  open_forcing : IsOpen forcingDomain
  center : y∈forcingDomain
  forcing_eq : EqOn N.forcing demand forcingDomain
  direction : Fin P.count→Vg
  radius : Fin P.count→ℝ
  box : ∀ j,(anchors.frozen (menu.index j).val).Box book N y (direction j) (radius j)
  window_eq : P.window=(forcingDomain∩P.graph.domain)∩⋂ j:Fin P.count,Metric.ball y (radius j)

theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.contains_iff
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {demand:Model→StrongDual ℝ Vg}
    (paid:menu.WindowReceipt anchors hx stamp kernel frames demand) (B:Set Model) :
    B⊆P.window ↔ B⊆paid.forcingDomain ∧ B⊆P.graph.domain ∧ ∀ j,B⊆Metric.ball y (paid.radius j) := by
  rw [paid.window_eq]
  constructor
  · intro fit
    exact ⟨fun z hz=>(fit hz).1.1,fun z hz=>(fit hz).1.2,fun j z hz=>mem_iInter.mp (fit hz).2 j⟩
  · rintro ⟨force,graph,cells⟩ z hz
    exact ⟨⟨force hz,graph hz⟩,mem_iInter.mpr fun j=>cells j hz⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.closedBall
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {demand:Model→StrongDual ℝ Vg}
    (paid:menu.WindowReceipt anchors hx stamp kernel frames demand) (t:ℝ)
    (force:Metric.closedBall y t⊆paid.forcingDomain) (graph:Metric.closedBall y t⊆P.graph.domain)
    (cells:∀ j,t<paid.radius j) :
    Metric.closedBall y t⊆P.window :=
  (paid.contains_iff anchors hx stamp kernel frames _).mpr
    ⟨force,graph,fun j z hz=>(Metric.mem_closedBall.mp hz).trans_lt (cells j)⟩

theorem OriginalTerminalTemplates.Anchors.HaarMenu.count_le
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    (menu:anchors.HaarMenu hx stamp kernel frames P angularScale) : P.count≤Fintype.card earlyLabel := by
  classical
  calc
    P.count = Fintype.card (Fin P.count) := (Fintype.card_fin _).symm
    _ = Fintype.card menu.active := Fintype.card_congr menu.index
    _ = menu.active.card := Fintype.card_coe _
    _ ≤ Fintype.card earlyLabel := Finset.card_le_univ _

theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  let active : Finset earlyLabel := Finset.univ.filter fun l=>∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v
  have selected (l:earlyLabel) : l∈active ↔ ∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v := by
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨nullity,v₀,ker₀,unit₀⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names
    (N.row y) (N.onto y atN)
  obtain ⟨l₀,hit₀⟩ := select v₀ ker₀ unit₀
  letI : Nonempty active := ⟨⟨l₀,(selected l₀).mpr ⟨v₀,ker₀,unit₀,hit₀⟩⟩⟩
  let count := Fintype.card active
  let idx : Fin count ≃ active := (Fintype.equivFin active).symm
  have find (v:Vg) (ker:v∈(N.row y).ker) (unit:unitOn v) :
      ∃ j:Fin count,validLabel (idx j).val v := by
    obtain ⟨l,hit⟩ := select v ker unit
    let label:active := ⟨l,(selected l).mpr ⟨v,ker,unit,hit⟩⟩
    exact ⟨idx.symm label,by simpa only [Equiv.apply_symm_apply] using hit⟩
  choose direction rad box contains using fun j:Fin count =>
    cells (idx j).val ((selected (idx j).val).mp (idx j).property)
  have paid (j:Fin count) := (anchors.frozen (idx j).val).haar_gaussian_field_with_pair_at_scale (registry:=book) (N:=N)
    metricPos stressEq isHaar compact mass y (direction j) (rad j) (box j) angularScale positiveScale atMost
  let field (j:Fin count) := (paid j).2.1.choose
  let coordI : (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr
    exact (congrArg (fun k=>(N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (O∩graph.domain)∩⋂ j:Fin count,Metric.ball y (rad j)
  have opened : IsOpen W :=
    (openO.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _=>Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨atO,graph.center_mem⟩,mem_iInter.mpr fun j=>Metric.mem_ball_self (box j).1⟩
  have into (j:Fin count) : W⊆Metric.ball y (rad j) := fun _ h=>mem_iInter.mp h.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count,positiveCount:=Fintype.card_pos,sheet:=fun j=>fixedSheet (idx j).val,
      arity:=fun j=>fixedArity (idx j).val,mark:=fun j=>(anchors.frozen (idx j).val).haarMarkAtScale (registry:=book) (N:=N) angularScale,
      graph:=graph,coordinates:=coordI.toContinuousLinearEquiv,window:=W,openWindow:=opened,atCenter:=yc,
      basis:=eb,samplingRadius:=angularScale,radius_pos:=positiveScale,
      original:=fun j=>{anchor:=(field j).anchor,frequency:=(field j).frequency,
        angular:=(field j).angular,offset:=(field j).offset,offsetSmooth:=(field j).offsetSmooth.mono (into j),
        inside:=fun z hz t=>(field j).inside z (into j hz) t,
        realizes:=fun z hz t=>(field j).realizes z (into j hz) t},
      inGraph:=fun _ h=>h.1.2,inDomain:=fun _ h=>graphInside h.1.2,mass:=fun j=>(paid j).1,
      integrable:=fun z hz j=>((paid j).2.2.2 z (into j hz)).1,
      regular:=fun j=>(paid j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun z hz=>⟨⟨forceBody hz,graphBody hz⟩,mem_iInter.mpr fun j=>contains j hz⟩,
    fun _ hz=>hz.1.1,fun _ hz=>same hz.1.1,?_,?_⟩
  · apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
    intro v ker unit
    obtain ⟨j,live,within,_,d₁,checked⟩ := find v ker unit
    have charged := (anchors.frozen (idx j).val).haar_gaussian_field_and_ratio_at_scale (registry:=book) (N:=N)
      metricPos stressEq isHaar compact mass y v d₁ checked angularScale positiveScale atMost
    have signed := ((charged.2.2.2 y (Metric.mem_ball_self checked.1)).2 v (Metric.mem_ball_self checked.1)).2
    refine ⟨j,?_⟩
    rw [P.menu_column y P.atCenter]
    simpa using signed
  · let menu : anchors.HaarMenu hx stamp kernel frames P angularScale :=
      {active:=active,index:=idx,order_eq:=HEq.rfl,selected:=selected,hits:=find,radius:=rfl,scale_le:=atMost,
            basis_eq:=rfl,sheet_eq:=fun _=>rfl,arity_eq:=fun _=>rfl,mark_eq:=fun _=>HEq.rfl,
            gaussian_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.1 z hz)),
            ratio_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.1 z hz)),
            pair_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.2 z hz)),
            column_eq:=fun _ _=>rfl,coordinates_norm:=fun u=>coordI.symm.norm_map u,
            center_projection:=proj,inclusion_bound:=fun z hz=>inclusion z hz.1.2}
    exact ⟨menu,⟨{forcingDomain:=O,open_forcing:=openO,center:=atO,forcing_eq:=same,
      direction:=direction,radius:=rad,box:=box,window_eq:=rfl}⟩⟩

theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_covering_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand O B openO atO same
    forceBody graph graphInside proj inclusion graphBody select cells

/-- The labels are indexed before the row is reached. At the first
choice of a physical menu, select the active subset of these labels.
Multiple stress tests selecting one label read its identical frozen
angular function. No choice of a representative stress renames it. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_with_window
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  obtain ⟨O,same,openO,atO⟩ := mem_nhds_iff.mp force
  obtain ⟨graph,graphInside,proj,inclusion⟩ := exists_normalized_mean_kernel_graph N y atN
  have cells (l:earlyLabel) (selected:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ v:Vg,∃ s:ℝ,(anchors.frozen l).Box book N y v s ∧ (∅:Set Model)⊆Metric.ball y s := by
    obtain ⟨v,_,_,_,_,_,s,box⟩ := selected
    exact ⟨v,s,box,empty_subset _⟩
  obtain ⟨P,_,_,_,pay,signed,menu,receipt⟩ := anchors.material_haar_room_covering
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass atN demand O ∅
    openO atO same (empty_subset _) graph graphInside proj inclusion (empty_subset _) select cells
  exact ⟨P,pay,signed,menu,receipt⟩

/-- Select the actual finite Haar menu on a specified material ball.
Every active angular field is certified throughout the ball before it
enters the plan. Its graph is the supplied normalized kernel graph. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  have cells (l:earlyLabel) (sel:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ dir:Vg,∃ t:ℝ,(anchors.frozen l).Box book N y dir t ∧ Metric.ball y s⊆Metric.ball y t := by
    obtain ⟨v,_,_,hit⟩ := sel
    obtain ⟨live,mem,pair⟩ := registered l v hit
    refine ⟨live.val.1.2,s,anchors.frozen_box_on_ball l live mem N y s hs small (fit.trans graphInside) ?_,
      Subset.rfl⟩
    intro z hz
    change _root_.Dist.dist (N.row z,fderiv ℝ N.row z) ((anchors.matched l live mem).nominalJetPair book)≤r
    rw [pair]
    exact «near» z hz
  obtain ⟨P,gp,within,sub,forcing,signed,menu,receipt⟩ := anchors.material_haar_room_covering_at_scale
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass angularScale positiveScale atMost atN demand
    (Metric.ball y s) (Metric.ball y s) Metric.isOpen_ball (Metric.mem_ball_self hs) force
    Subset.rfl graph graphInside proj inclusion fit select cells
  exact ⟨P,gp,Subset.antisymm sub within,forcing,signed,menu,receipt⟩

theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_on_ball_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand s hs small force
    graph graphInside proj inclusion fit nominal «near» select registered

theorem OriginalTerminalTemplates.Anchors.material_haar_room
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (anchors.HaarMenu hx stamp kernel frames P) := by
  obtain ⟨P,same,signed,menu,_⟩ := anchors.material_haar_room_with_window (N:=N) hx stamp kernel frames
    metricPos stressEq isHaar compact mass atN demand force select
  exact ⟨P,same,signed,⟨menu⟩⟩

include hh rawSmooth in
/-- The reached material slot selects a subset of the early labels before constructing its Haar room. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_with_window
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
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  apply anchors.material_haar_room_with_window (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand force
  intro v null unit
  obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
  obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
  exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress «near»

include hh rawSmooth in
/-- Buy a reached room on the specified ball using the full measured pair
throughout it and the same original angular kernel at its center. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball_at_scale
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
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
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball_at_scale (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    angularScale positiveScale atMost atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball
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
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
/-- The prescribed forcing plateau and its purchased kernel graph define the first Haar room on the same ball. -/
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r)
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
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  have extend:t≤2*t:=by linarith only [ht]
  have atN:y∈N.domain:=graphInside (fit (Metric.mem_closedBall_self (ht.le.trans extend)))
  have hits := OriginalTrueKernelNodes.normal_mean_rooms_at
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    j₀ basis₀ met eb chart laws bodies r i x hx N y atN field stressEq metAt row jet nodes
  have inner:Metric.ball y t⊆Metric.closedBall y (2*t):=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall extend)
  exact anchors.reached_material_haar_room_on_ball_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale hscale.1 hscale.2 a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass
    atN demand t ht (extend.trans small) (fun z hz=>(force z (Metric.ball_subset_closedBall hz)).eq_of_nhds)
    graph graphInside proj inclusion (inner.trans fit) hits (fun z hz=>(«near» z (inner hz)).trans_le readCap)

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau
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
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) :=
  anchors.reached_first_room_of_plateau_at_scale (N:=N)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx r ⟨δpos.trans_le δsmall,le_rfl⟩ a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass field metAt row jet nodes
    demand t δread ht small readCap force graph fit graphInside proj inclusion «near»

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The initial amplitude is selected from the funded atlas, two row
bounds and the frame bounds. The same entry covers both displaced
bands, the kernel graph and the Taylor width of the physical atlas. -/
theorem FundedPolarChartCover.initial_gaussian_flight_threshold
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b:ℝ)
    (frameFirstNonneg:0≤frameFirst) (frameHighNonneg:0≤frameHigh)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512|+|rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∃ entry>0,entry≤1 ∧ ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) 0 state →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block 0).ε
      let u:=β*state.amplitude^(blockExponent 0/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target := by
  classical
  intro κ fee motion
  obtain ⟨gap,gapPos,geometry⟩:=rooms.native_interpolation_collars
  let α:ℝ:=blockExponent 0/1024
  let gain:=physicalFeedbackMargin 0-α-blockExponent 0/512
  let roomFee:=min (gap/4) ((1:ℝ)/4)
  have alphaPos:0<α:=div_pos (blockExponent_pos 0) (by norm_num)
  have gainPos:0<gain:=by
    dsimp only [gain,α,physicalFeedbackMargin]
    linarith only [blockExponent_pos 0]
  have roomPos:0<roomFee:=lt_min (div_pos gapPos (by norm_num)) (by norm_num)
  have motionPos:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have feeOne:1≤fee:=by
    dsimp only [fee]
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512),
      abs_nonneg rowHigh]
  have doublePos:0<2*b:=mul_pos (by norm_num) bPos
  have rowNonneg:0≤(2*b)*fee:=mul_nonneg doublePos.le (zero_le_one.trans feeOne)
  have frameNonneg:0≤(2*b)*(1+frameHigh):=
    mul_nonneg doublePos.le (add_nonneg zero_le_one frameHighNonneg)
  obtain ⟨atlasCap,atlasPos,atlasOne,taylor⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos 0) (by norm_num : 0<(2048:ℝ)))
  obtain ⟨frameCap,framePos,radii⟩:=feedback_flight_radius_cap 0 (2*b) frameFirst gap
    (min 1 η) doublePos frameFirstNonneg gapPos (lt_min zero_lt_one etaPos)
  let collarCap:=fixedSourceThreshold 1 α roomFee
  let rowCap:=fixedSourceThreshold ((2*b)*fee) gain (min motion 1)
  let highCap:=fixedSourceThreshold ((2*b)*(1+frameHigh)) gain (min 1 η)
  have pC:0<collarCap:=(fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) alphaPos roomPos).1
  have pR:0<rowCap:=(fixedSourceThreshold_spec rowNonneg gainPos (lt_min motionPos zero_lt_one)).1
  have pH:0<highCap:=(fixedSourceThreshold_spec frameNonneg gainPos (lt_min zero_lt_one etaPos)).1
  let entry:=min atlasCap (min collarCap (min rowCap (min frameCap highCap)))
  refine ⟨entry,lt_min atlasPos (lt_min pC (lt_min pR (lt_min framePos pH))),
    (min_le_left _ _).trans atlasOne,?_⟩
  intro blocks centers width small F₀ μ state standard exponent under β u
  have hAtlas:=under.trans (min_le_left _ _)
  have afterAtlas:=under.trans (min_le_right _ _)
  have hCollar:=afterAtlas.trans (min_le_left _ _)
  have afterCollar:=afterAtlas.trans (min_le_right _ _)
  have hRow:=afterCollar.trans (min_le_left _ _)
  have bothFrame:=afterCollar.trans (min_le_right _ _)
  have hFrame:=bothFrame.trans (min_le_left _ _)
  have hHigh:=bothFrame.trans (min_le_right _ _)
  have betaPos:0<β:=mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have betaOne:β≤1:=by
    dsimp only [β]
    apply (mul_le_of_le_one_right state.width_pos.le _).trans state.width_le_one
    rw [exponent]
    exact Real.rpow_le_one state.positive.le state.small.le (div_nonneg (blockExponent_pos 0).le (by norm_num))
  have uPos:0<u:=mul_pos betaPos (Real.rpow_pos_of_pos state.positive _)
  have fraction:state.amplitude^α≤roomFee:=by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1) state.positive le_rfl
      (blockExponent_pos 0) roomPos hCollar
  have internal:4*u≤β:=by
    have q:=mul_le_mul_of_nonneg_left (fraction.trans (min_le_right _ _)) betaPos.le
    change 4*(β*state.amplitude^α)≤β
    linarith only [q]
  have room:4*u≤gap:=by
    have q:β*state.amplitude^α≤gap/4:=
      (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) betaOne).trans
        (fraction.trans (min_le_left _ _))
    change 4*(β*state.amplitude^α)≤gap
    linarith only [q]
  have atlasWidth:2*β≤atlas.radius:=by
    dsimp only [β]
    rw [exponent]
    exact (taylor state.amplitude state.width state.positive hAtlas state.width_pos state.width_le_one).2.2
  refine ⟨uPos,internal,atlasWidth,?_⟩
  intro par z band d
  obtain ⟨_,_,_,_,rootPos,_,_,_,_,pay⟩:=native_flight_interpolation_window standard exponent par z band.floor
  have dPos:0<d:=mul_pos bPos rootPos
  have frame:=radii state.positive state.small.le hFrame band.floor
  have eqD:(2*b)*Real.sqrt (state.amplitude^z)=2*d:=by dsimp only [d];ring
  have rowFee:fee*((2*d)/u)≤min motion 1:=by
    calc fee*((2*d)/u)=((2*b)*fee)*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min motion 1:=pay _ rowNonneg _ (lt_min motionPos zero_lt_one) hRow
  have highFee:(1+frameHigh)*((2*d)/u)≤min 1 η:=by
    calc (1+frameHigh)*((2*d)/u)=((2*b)*(1+frameHigh))*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min 1 η:=pay _ frameNonneg _ (lt_min zero_lt_one etaPos) hHigh
  have inside:2*d≤u:=(div_le_one uPos).mp
    ((le_mul_of_one_le_left (div_nonneg (by positivity) uPos.le) feeOne).trans
      (rowFee.trans (min_le_right _ _)))
  refine ⟨dPos,inside,eqD ▸ frame.2.1,rowFee.trans (min_le_left _ _),
    eqD ▸ frame.2.2.2.trans (min_le_right _ _),highFee,?_⟩
  intro a ha i point native y hy
  obtain ⟨_,_,observations,full⟩:=geometry a ha centers width small
  exact ⟨full (4*u) room y hy,(full (4*u) room y hy).trans observations⟩

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The tests on a first state are made on the purchased atlas. Both feedback
bands use the same interpolation and observation collars. -/
def FundedPolarChartCover.InitialFlightAt
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b entry:ℝ) : Prop :=
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512|+|rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) 0 state →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block 0).ε
      let u:=β*state.amplitude^(blockExponent 0/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Buy the interpolation collar, the relative-frame entry and both physical
scales before the held curvature. The first standard state later uses this
entry on the actual installed map. -/
theorem FundedPolarChartCover.initial_affine_flight_purchase
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ valueCost firstCost K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost)
    (hf:0≤firstCost) (hk:0≤K) (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∃ entry>0,entry≤1 ∧ entry≤firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
        m₀ (J+513) L₀ a₀ bill low U₀ valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ := by
  obtain ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,fields⟩:=
    initial_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) a₀ L₀ bill low U₀ valueCost firstCost K hα hb hl hu hc hf hk
  obtain ⟨collar,collarPos,collarOne,across⟩:=rooms.initial_gaussian_flight_threshold (g:=g)
    J r₁ r₂ f₁ f₂ K limit η b f₁pos.le f₂pos.le limitPos etaPos bPos
  let frameEntry:=firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos
  have framePos:0<frameEntry:=(firstRelativeFrameEntry_spec n (criticalDim n) L₀ a₀ Λ b hα bPos).1
  refine ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,min collar frameEntry,
    lt_min collarPos framePos,(min_le_left _ _).trans collarOne,min_le_right _ _,?_,fields⟩
  intro κ fee motion blocks centers width small F₀ μ state standard exponent used
  exact across blocks centers width small F₀ μ state standard exponent (used.trans (min_le_left _ _))


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
theorem first_flight_field_slice {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (field:Model→X→L[ℝ]Y) (y:Model) (J:ℕ)
    (w u t:Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w) (C A η:ℝ)
    (smooth:ContDiffOn ℝ ∞ field (Metric.ball y (4*(u:ℝ))))
    (high:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) field C)
    (base:‖field y‖≤A) (hη:0<η) (fee:(1+C)*((t:ℝ)/(u:ℝ))≤η) :
    (∀z∈Metric.closedBall y (t:ℝ),‖field z-field y‖≤η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) field (A+η) := by
  have into:Metric.closedBall y (u:ℝ)⊆Metric.ball y (4*(u:ℝ)):=by
    intro z hz
    exact lt_of_le_of_lt (show _root_.Dist.dist z y≤(u:ℝ) from hz) (by linarith only [u.property])
  have fine:WeightedJetBound (max 1 J) w (Metric.closedBall y (u:ℝ)) field C:=
    ⟨high.1,fun k hk z hz=>high.2 k hk z (into hz)⟩
  have denom:0<1+C:=by linarith only [high.1]
  have paid:(1+C)*((t:ℝ)/(w:ℝ))≤η:=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left t.property.le u.property uw) denom.le).trans fee
  have last:(t:ℝ)≤η*(w:ℝ)/(1+C):=by
    apply (le_div_iff₀ denom).2
    apply (div_le_iff₀ w.property).mp
    calc
      (t:ℝ)*(1+C)/(w:ℝ)=(1+C)*((t:ℝ)/(w:ℝ)):=by ring
      _≤η:=paid
  exact (normal_row_price_on_refined_ball field y J w (u:ℝ) u.property C fine
    (fun z hz=>(smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (into hz))).differentiableAt (by simp))
    A η base hη).2 t (le_min tu (le_min (tu.trans uw) last))

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
/-- Apply the interpolation and affine prices on the original observed collar.
The first derivative is paid on the same displaced ball as both vector fields. -/
theorem first_flight_spatial_fields
    {X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (row:Model→X→L[ℝ]Y) (frame:Model→Y→L[ℝ]Z) (y:Model) (J:ℕ) (order:1≤J)
    (w u t:Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w)
    (moments:∀k:ℕ,((u:ℝ)/(w:ℝ))^(512+k)≤w)
    (r₁ r₂ f₂ A B η frameMotion:ℝ) (hη:0<η) (hFrame:0<frameMotion)
    (sr:ContDiffOn ℝ ∞ row (Metric.ball y (4*(u:ℝ))))
    (sf:ContDiffOn ℝ ∞ frame (Metric.ball y (4*(u:ℝ))))
    (low:WeightedJetBound 1 ⟨1,zero_lt_one⟩ (Metric.ball y (4*(u:ℝ))) row r₁)
    (high:WeightedJetBound (J+513) w (Metric.ball y (4*(u:ℝ))) row r₂)
    (frameHigh:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) frame f₂)
    (atRow:‖row y‖≤A) (atFirst:‖fderiv ℝ row y‖≤B) (atFrame:‖frame y‖≤1) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let R:=r₁*kernelGainConstant volume κ J+r₂*kernelTailConstant volume κ 512
    (1+|R|+|r₂|)*((t:ℝ)/(u:ℝ))≤η → (1+f₂)*((t:ℝ)/(u:ℝ))≤frameMotion →
    (∀z∈Metric.closedBall y (t:ℝ),‖row z-row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖fderiv ℝ row z-fderiv ℝ row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖frame z-frame y‖≤frameMotion) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) row (A+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ row) (B+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) frame (1+frameMotion) := by
  intro κ R fee frameFee
  have ratio:0≤(t:ℝ)/(u:ℝ):=div_nonneg t.property.le u.property.le
  have valueFee:1+r₂≤1+|R|+|r₂|:=by linarith only [abs_nonneg R,le_abs_self r₂]
  have firstFee:1+R≤1+|R|+|r₂|:=by linarith only [le_abs_self R,abs_nonneg r₂]
  have value:=first_flight_field_slice row y J w u t tu uw r₂ A η sr
    ⟨high.1,fun k hk=>high.2 k (by omega)⟩ atRow hη ((mul_le_mul_of_nonneg_right valueFee ratio).trans fee)
  have deriv:=normal_derivative_on_feedback_ball row y J order w u t tu moments r₁ B r₂ η hη sr
    (fun z hz=>by simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl z hz)
    low.1 atFirst high ((mul_le_mul_of_nonneg_right firstFee ratio).trans fee)
  have columns:=first_flight_field_slice frame y J w u t tu uw f₂ 1 frameMotion sf frameHigh atFrame hFrame frameFee
  exact ⟨value.1,deriv.1,columns.1,value.2,deriv.2,columns.2⟩


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The fixed-cap spatial receipt quantifies over every subsequent position and
terminal scale. It can be retained when the first block and initial map are selected. -/
def FundedPolarChartCover.FirstSpatialBand
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ:ℝ) : Prop :=
  ∀ (blocks:PhysicalTransferBlocks atlas) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width blocks.block g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Vg qFrame Fbar e σ),
      ‖actual y‖≤U₀ → ‖N.frame y‖≤1 → AffineMeasuredShapeChart j₀ Fbar e σ y actual N →
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤A → ‖fderiv ℝ N.row y‖≤B →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ),sampledFeedbackBand true par z₀ →
      let d:=2*(b*Real.sqrt (state.amplitude^z₀))
      let E:=Metric.closedBall y d
      let motion:=min η (min limit ((1/8)/(1+|K|)))
      let G₁:=Fbar ∘ (e.symm:Model→M)
      let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
      let row:=physicalMaterialShapeRow j₀ σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ hd:0<d,d≤limit ∧ E⊆atlas.observationSet centers width i∩e.target ∧
      (∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖l‖≤Λ ∧
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint)) ∧
      (∀z∈E,‖N.row z-N.row y‖≤motion) ∧
      (∀z∈E,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤motion) ∧
      (∀z∈E,‖N.frame z-N.frame y‖≤min 1 η) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.row (A+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E (fderiv ℝ N.row) (B+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.frame (1+min 1 η)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Evaluate the first purchase at the installed state. The two spatial fields,
the derivative, the slope and the entire interpolation collar all refer to the
same chart and the same affine correction. -/
theorem InitialAffineFlightPrices.on_first_band
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low U₀ A B K limit η b:ℝ)
    (rowLow rowHigh frameLow frameHigh Λ entry:ℝ)
    (prices:InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) L₀ a₀ bill low U₀ A B K rowLow rowHigh frameLow frameHigh Λ)
    (flight:rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry)
    (limitPos:0<limit) (etaPos:0<η) :
    ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ := by
  intro H nonneg
  obtain ⟨maxμ,posμ,pay⟩:=prices H nonneg
  refine ⟨maxμ,posμ,?_⟩
  intro blocks order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature actual N actualUpper frameUpper affine metric inverse atRow atFirst par z₀ band
    d E motion G₁ ref row
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ band.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ band
  have hd:0<d:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have fit:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=pay blocks.block 0 order grade enough centers width small μ hpμ cap
    g F smoothF state lowCheck source lowPaid βpos βone betaAtlas i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) target
    (fun z hz=>curvature z (target hz).1) y atO fit actual actualUpper N
    affine metric inverse atRow atFirst
  obtain ⟨smooth,imm⟩:=physical_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have subset:E⊆atlas.observationSet centers width i∩e.target:=
    (Metric.closedBall_subset_closedBall (du.trans (by linarith only [upos] : u≤4*u))).trans obs
  have first:1≤1+|rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
      rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512|+|rowHigh|:=by linarith only [abs_nonneg (rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
        rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512),abs_nonneg rowHigh]
  have unit:u≤1:=uβ.trans βone
  have dsmall:d≤limit:=calc
    d=(d/u)*u:=by field_simp [upos.ne']
    _≤d/u:=mul_le_of_le_one_right (div_nonneg hd.le upos.le) unit
    _≤_:=le_mul_of_one_le_left (div_nonneg hd.le upos.le) first
    _≤motion:=rowCost
    _≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hd,dsmall,subset,l,?_⟩
  exact first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨d,hd⟩
    du uβ moments rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
    rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
    ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost

theorem firstRoom_norm_le_shift {X:Type*} [NormedAddCommGroup X] (x y:X) :
    ‖x‖≤‖x-y‖+‖y‖ := by
  calc ‖x‖=‖x-y+y‖:=by rw [sub_add_cancel]
       _≤‖x-y‖+‖y‖:=norm_add_le _ _

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
include hh rawSmooth in
/-- Spend the first spatial-band receipt on the actual installed chart. The entry in
the receipt also governs the rank domain, forcing plateau, kernel graph and finite
Haar menu. The center retains its full held-gain identity. -/
theorem OriginalTerminalTemplates.Anchors.first_room_at_initial_entry_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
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
              (actualAngularKernel terminalWidth xm : Set (Old xm)) (seeds.basis a) P angularScale,
              Nonempty (menu.WindowReceipt anchors hx _ _ _ source) := by
  intro Kfast fastBill m₀ J K δread tol η b bill lowBound Λ entry H maxμ hη enough readCap bought
    fieldsPaid curve μpos μcap grade a ha centers start small state low order standard highOrder lowPaid
    enoughOrder exponent used i native e β σ Fn Din pair Fbar w₀ V w frame f₀ f₁ base strength₁
    moved actual field normals y hy xm hx atChart atPoint nodes old fast «near» par angle band t source
  let motionCap:=min η (min r ((1/8)/(1+|K|)))
  have capη:motionCap≤η:=min_le_left _ _
  have den:0<1+|K|:=add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have allowed:(1+|K|)*motionCap<(1:ℝ)/4:=by
    have le:motionCap≤(1/8)/(1+|K|):=(min_le_right _ _).trans (min_le_right _ _)
    have hit:motionCap*(1+|K|)≤1/8:=(le_div_iff₀ den).mp le
    rw [mul_comm]
    linarith only [hit]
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
  have hyTarget:y∈e.target:=by
    obtain ⟨gap,positiveGap,collars⟩:=rooms.native_interpolation_collars
    obtain ⟨_,_,inTarget,around⟩:=collars a ha centers terminalWidth small
    exact (inTarget (around 0 positiveGap.le y hy (Metric.mem_closedBall_self le_rfl))).2
  obtain ⟨N₀,domain,smoothSource,affine,atY,_,stress,metAt,val,deriv,_⟩ :=
    reached_normal_mean_chart_rank_domain_at_source_order (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=j₀) (blocks:=blocks)
      met positive eb a centers start small 0 state L α₀ low smoothFout order highOrder
      y hyTarget atCenter.1.1 v 1 r node
  have physical:=highOrder.native_source small
  obtain ⟨frameEq,frameUpper,frameGain⟩:=reached_polar_normal_frame_two_sided
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=j₀) a centers start Fbar physical.1 physical.2.1 small y normals hy σ N₀ atY affine
  have complete:=original_complete_first_pair_price_at (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=j₀)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw Kfast fastBill
    terminalWidth a (centers i) y hy
  have vBound:‖N₀.row y‖≤tol+Kfast:=by
    rw [val]
    exact (firstRoom_norm_le_shift _ old).trans (add_le_add (by simpa only [dist_eq_norm] using centerMove.le) complete.1)
  have dBound:‖fderiv ℝ N₀.row y‖≤tol+Kfast:=by
    rw [deriv]
    have dClose:= (le_max_right (_root_.Dist.dist (field y) old) (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt «near»
    exact (firstRoom_norm_le_shift _ fast).trans (add_le_add (by simpa only [dist_eq_norm] using dClose.le) complete.2)
  have atOne:FullMetricRowJetPrice met 1 K (N₀.row y):=by
    rw [val]
    exact ⟨atCenter.1.1,atCenter.1.2.1,atCenter.1.2.2.1,fun k hk=>atCenter.1.2.2.2 k (by omega)⟩
  obtain ⟨h₂,lim,body,_,move,moveJet,frameMove,rowFee,jetFee,frameFee⟩:=
    fieldsPaid blocks order grade enoughOrder centers terminalWidth small αt μpos μcap Fout smoothFout
      state low highOrder lowPaid standard exponent used a ha y hy
      (fun z hz=>curve i (centers i) z hz) actual N₀ (frameEq ▸ frameUpper) frameUpper affine
      met atOne vBound dBound par angle band
  have ht:0<t:=by linarith only [show 0<2*t from h₂]
  have nearAll (z:Model) (hz:z∈Metric.closedBall y (2*t)) :
      _root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (old,fast)<δread := by
    have step:_root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (N₀.row y,fderiv ℝ N₀.row y)≤η:=
      max_le (by simpa only [dist_eq_norm] using (move z hz).trans capη)
        (by simpa only [dist_eq_norm] using (moveJet z hz).trans capη)
    have mid:_root_.Dist.dist (N₀.row y,fderiv ℝ N₀.row y) (old,fast)<tol:=by
      simpa only [val,deriv] using «near»
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt step mid).trans_le enough)
  have atRow (z:Model) (hz:z∈Metric.closedBall y (2*t)) :=
    centerData (N₀.row z) (by
      rw [←dist_eq_norm]
      exact (le_max_left _ (_root_.Dist.dist (fderiv ℝ N₀.row z) fast)).trans (nearAll z hz).le)
  obtain ⟨N,domain',stress',met',row',frame',fit,agrees⟩ := N₀.forcingPlateau_rank_ball domain
    source smoothSource y t ht (fun z hz=>(body hz).2) (fun z hz=>(atRow z hz).1.1)
  have atN:y∈N.domain:=fit (Metric.mem_closedBall_self (by positivity))
  have ready:FullMetricRowJetPrice met (J+513) K (N.row y):=by simpa only [row',val] using atCenter.1
  obtain ⟨graph,graphDomain,projected,included,_⟩:=exists_normalized_mean_kernel_graph_quantitative N y atN
  have price:=normalized_mean_kernel_cost_of_metric_price N y atN met ready
  have fitGraph:Metric.closedBall y (2*t)⊆graph.domain:=by
    intro z hz
    rw [graphDomain]
    refine ⟨fit hz,?_⟩
    have motion:‖N.row z-N.row y‖≤motionCap:=by simpa only [row'] using move z hz
    have fee:nativeKernelRowCost (N.row y) (N.onto y atN)≤1+|K|:=price.trans (add_le_add le_rfl (le_abs_self K))
    exact (mul_le_mul fee motion (norm_nonneg _) den.le).trans_lt allowed
  have rv:N.row y=field y:=by simpa only [row'] using val
  have rd:fderiv ℝ N.row y=fderiv ℝ field y:=by simpa only [row'] using deriv
  obtain ⟨P,sameGraph,sameWindow,forceP,signed,menu,receipt⟩:=
    anchors.reached_first_room_of_plateau_at_scale (N:=N)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
      (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale hscale a charts (centers i) atChart atPoint
      solve hs rangeχ marked imm rad geom rot hd hsf hds hw positive (stress'.trans stress)
      (isHaar i) (compact i) (mass i) field (congrFun (met'.trans metAt) y) rv rd nodes source t
      δread ht lim readCap agrees graph fitGraph (by rw [graphDomain];exact inter_subset_left)
      projected included (fun z hz=>by simpa only [row'] using nearAll z hz)
  have budget:tol+Kfast+motionCap≤tol+Kfast+η:=add_le_add le_rfl capη
  have oneCap:1+min 1 η≤2:=by linarith only [min_le_left (1:ℝ) η]
  refine ⟨ht,N,?_,stress'.trans stress,met'.trans metAt,rv,rd,?_,lim,
    fun z hz=>⟨(body hz).1,fit hz⟩,agrees,?_,?_,?_,?_,?_,?_,?_,?_,P,sameWindow,forceP,signed,
    by simpa only [sameGraph] using fitGraph,menu,receipt⟩
  · obtain ⟨l,rows,frames⟩:=affine
    exact ⟨l,row'.trans rows,frame'.trans frames⟩
  · simpa only [domain',row'] using domain
  · intro z hz
    simpa only [row'] using And.intro (nearAll z hz) (atRow z hz)
  · rw [row']
    exact ⟨rowFee.1.trans budget,fun k hk z hz=>(rowFee.2 k hk z hz).trans budget⟩
  · rw [row']
    exact ⟨jetFee.1.trans budget,fun k hk z hz=>(jetFee.2 k hk z hz).trans budget⟩
  · intro z hz
    rw [row']
    exact ⟨(move z hz).trans capη,(moveJet z hz).trans capη⟩
  · intro z hz
    rw [frame']
    have change:=frameMove z hz
    refine ⟨change.trans (min_le_right _ _),(firstRoom_norm_le_shift _ (N₀.frame y)).trans
      ((add_le_add (change.trans (min_le_left _ _)) frameUpper).trans (by norm_num)),?_⟩
    intro v
    have diff:= (N₀.frame z-N₀.frame y).le_opNorm v
    have loss:=mul_le_mul_of_nonneg_right (change.trans (min_le_right _ _)) (norm_nonneg v)
    have step:=norm_sub_rev (N₀.frame z v) (N₀.frame y v)
    have tri:=firstRoom_norm_le_shift (N₀.frame y v) (N₀.frame z v)
    change ‖N₀.frame z v-N₀.frame y v‖≤_ at diff
    rw [sub_mul]
    linarith only [tri,step,diff,loss,(frameGain v).1]
  · simpa only [frame'] using frameEq
  · intro v
    simpa only [frame'] using (frameGain v).2
  · rw [frame']
    exact ⟨frameFee.1.trans oneCap,fun k hk z hz=>(frameFee.2 k hk z hz).trans oneCap⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

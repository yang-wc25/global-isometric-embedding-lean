import CriticalEmbedding.Coefficients.NativeElectionSignedHistory
import CriticalEmbedding.Coefficients.NativeMeasuredHaarRoomPayments
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges

/-!
# Actual Mixed Source & Reached Spatial Program (`NativeElectionActualMixedSource`)

Modular zero-blocker Section 1 (`section ActualMixedSource`) extracted from
`NativeElectionFlightSources.lean`, cleanly decoupled from `NativeMeasuredSmoothedShape`
onto the verified `NativeElectionSignedHistory` and `NativeSpatialSiteRoom`:
- `original_normal_mean_core_member`
- `OriginalNormalMeanState.original_prepared_spatial_tables`
- `OriginalNormalMeanState.original_spatial_tables_at_radius`
- `OriginalNormalMeanState.original_spatial_tables`
- `OriginalNormalMeanIteration.reached_spatial_program`
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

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
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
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
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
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
set_option maxHeartbeats 3200000 in
local notation "Fout" =>
  terminalInstalledMap
    (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => terminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)))
    (fun i x => terminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
          width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
      (paidHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength

section ActualMixedSource
open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace ℝ Sg] [FiniteDimensional ℝ Sg]
  (jt : Sg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (base : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (metric : Sg ≃L[ℝ] StrongDual ℝ Sg)
  (xy : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (chart : «ι» → M)
variable (law : (i : «ι») → (nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) →
    ∀ k, Measure (CriticalEmbedding.SignedPencils.P04.NativeMarkSource 96 k))
  (support : (i : «ι») → (nominalUnitChartCore base «D» raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) →
    ∀ k, Set (CriticalEmbedding.SignedPencils.P04.NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i)) (r : ℝ)
    (i : «ι») (x : M) (hx : x ∈ (extChartAt IM (chart i)).source)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Sg qFrame F e σ) (y : Model) (hy : y ∈ N.domain)
    (hits : OriginalNormalMeanRooms (width := width) (pulseWidth := pulseWidth) (names := names)
      (place := place) (doors := doors) (hh := hh) (g := g) (atlas := atlas) (terminalWidth := terminalWidth)
      (fields := fields) (spray := spray) jt base metric xy chart law support r i x hx N y) :
    x ∈ originalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [← preferred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain ⟨_, v, ker, unit⟩ := actual_full_row_unit_stress base «D» jt g x hx names (N.row y) (N.onto y hy)
  obtain ⟨old, _, _, _, signs⟩ := hits v ker unit
  obtain ⟨R, wR, _⟩ := signs 1 (Or.inl rfl)
  obtain ⟨p, _, _, foot, a, t, _, _, _, _, eq⟩ := R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj = extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same ▸ foot

variable (fund cap τ : ℝ)
local notation "obsState" r:arg a:arg centers:arg start:arg small:arg stage:arg state:arg x:arg hx:arg y:arg =>
  OriginalNormalMeanState (hh := hh) (seed := seed) (place := place) (doors := doors) (spray := spray) (q := q)
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (seeds := seeds) (rawSmooth := rawSmooth)
    (core := core) (copies := copies) (U := U) (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geom.window i))
    (gpos : ∀ v : Sg, v ≠ 0 → 0 < metric v v)
    (haar : ∀ i w k, (law i w k).IsAddHaarMeasure) (compact : ∀ i w k, IsCompact (support i w k))
    (mass : ∀ i w k, 0 < law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι» → Model) (start : Local) (small : (terminalWidth : ℝ) ≤ 1)
    (stage : ℕ) (state : PhysicalIterationState (n := n) (M := M)) (x : M)
    (hx : x ∈ (extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a) + (terminalWidth : ℝ) • y = atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout) (slopePos : 0 < αt) (slopeOne : αt ≤ 1)
    (fine : ℝ) (hn : 0 ≤ fine) (hf : 2 * fine ≤ blockExponent stage / 4096)
    (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y = x ∧ y ∈ N.domain ∧ N.stress = jt ∧ N.metric = (fun _ => metric) ∧
      y ∈ CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y, P.samplingRadius = r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.PreparedSpatialTables (site := site) (i := i) := by
  intro i site forcing
  obtain ⟨N, mat, hy, stress, met, _, _, _, hits, pay⟩ := reached
  have old := original_normal_mean_core_member (width := width) (pulseWidth := pulseWidth) (names := names)
    (place := place) (doors := doors) (hh := hh) (g := g) (atlas := atlas) (terminalWidth := terminalWidth)
    (fields := fields) (spray := spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y ∈ CenteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm ▸ buys i old)
  have coord : centers i + (terminalWidth : ℝ) • y = extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain ⟨P, atRadius, same, sign⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius (names := names)
    (atlas := atlas) (g := g) (fields := fields) (spray := spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i + (terminalWidth : ℝ) • t)
    forcing x hx coord pay
  refine ⟨N, mat, hy, stress, met, useSite, P, atRadius, same, sign, ?_⟩
  exact P.prepare_spatial_tables (site := site) (i := i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geom.window i))
    (gpos : ∀ v : Sg, v ≠ 0 → 0 < metric v v)
    (haar : ∀ i w k, (law i w k).IsAddHaarMeasure) (compact : ∀ i w k, IsCompact (support i w k))
    (mass : ∀ i w k, 0 < law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι» → Model) (start : Local) (small : (terminalWidth : ℝ) ≤ 1)
    (stage : ℕ) (state : PhysicalIterationState (n := n) (M := M)) (x : M)
    (hx : x ∈ (extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a) + (terminalWidth : ℝ) • y = atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout) (slopePos : 0 < αt) (slopeOne : αt ≤ 1)
    (fine : ℝ) (hn : 0 ≤ fine) (hf : 2 * fine ≤ blockExponent stage / 4096)
    (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y = x ∧ y ∈ N.domain ∧ N.stress = jt ∧ N.metric = (fun _ => metric) ∧
      y ∈ CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y, P.samplingRadius = r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site := site) (i := i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by
  obtain ⟨N, mat, hy, stress, met, inside, P, radius, same, sign, source⟩ :=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh := hh) (seed := seed) (place := place)
      (doors := doors) (spray := spray) (q := q) (width := width) (pulseWidth := pulseWidth) (names := names)
      (rooms := rooms) (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
      (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks) (g := g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N, mat, hy, stress, met, inside, P, radius, same, sign,
    P.tables_of_prepared (site := _) (i := rooms.chart a) _ _ source⟩

/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geom.window i))
    (gpos : ∀ v : Sg, v ≠ 0 → 0 < metric v v)
    (haar : ∀ i w k, (law i w k).IsAddHaarMeasure) (compact : ∀ i w k, IsCompact (support i w k))
    (mass : ∀ i w k, 0 < law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι» → Model) (start : Local) (small : (terminalWidth : ℝ) ≤ 1)
    (stage : ℕ) (state : PhysicalIterationState (n := n) (M := M)) (x : M)
    (hx : x ∈ (extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a) + (terminalWidth : ℝ) • y = atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout) (slopePos : 0 < αt) (slopeOne : αt ≤ 1)
    (fine : ℝ) (hn : 0 ≤ fine) (hf : 2 * fine ≤ blockExponent stage / 4096)
    (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y = x ∧ y ∈ N.domain ∧ N.stress = jt ∧ N.metric = (fun _ => metric) ∧
      y ∈ CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y, EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site := site) (i := i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by
  obtain ⟨N, mat, hy, stress, met, inside, P, _, same, sign, source⟩ :=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh := hh) (seed := seed) (place := place)
      (doors := doors) (spray := spray) (q := q) (width := width) (pulseWidth := pulseWidth) (names := names)
      (rooms := rooms) (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
      (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks) (g := g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N, mat, hy, stress, met, inside, P, same, sign, source⟩

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency true in
/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geom.window i))
    (gpos : ∀ v : Sg, v ≠ 0 → 0 < metric v v) (haar : ∀ i w k, (law i w k).IsAddHaarMeasure)
    (compact : ∀ i w k, IsCompact (support i w k)) (mass : ∀ i w k, 0 < law i w k (support i w k))
    (r : ℝ) (request : ℕ → ℝ) (room : ℝ) (posRoom : 0 < room) (starts : «ι» → Model → Local) (L₀ α₀ : ℝ)
    (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ Fout) (slopePos : 0 < αt) (slopeOne : αt ≤ 1)
    (iteration : OriginalNormalMeanIteration (hh := hh) (seed := seed) (place := place) (doors := doors)
      (spray := spray) (q := q) (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
      (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
      (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks)
      jt base metric xy chart law support r request room posRoom starts L₀ α₀) :
    ∃ slot : M → M, (∀ x, slot x ∈ rooms.centers) ∧ ∀ centers : «ι» → Model,
    ∃ small : (terminalWidth : ℝ) ≤ 1, ∃ budget : ℕ → ℝ,
      (∀ k, 0 < budget k ∧ budget k ≤ request k) ∧ budget 0 = request 0 ∧
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom ∧
      ∀ stage (state : PhysicalIterationState (n := n) (M := M)),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth : ℝ) * αt) stage state →
        state.amplitude ≤ installedQuarticAmplitude atlas blocks request room posRoom →
        state.amplitude ≤ finiteExitCap atlas blocks budget room posRoom stage →
        ‖state.low atlas centers terminalWidth‖ ≤ room →
        ∀ (fine : ℝ) (hn : 0 ≤ fine) (hf : 2 * fine ≤ blockExponent stage / 4096)
          (phase : «ι» → (ℕ ⊕ ℕ) → Model → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
        (∀ _ : M, PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state) ∧
        Nonempty (∀ x : M, OriginalSpatialSiteRoom (h := qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  obtain ⟨slot, retained, each⟩ := iteration
  refine ⟨slot, retained, ?_⟩
  intro centers
  obtain ⟨small, budget, positive, zero, amplitude, reference, read⟩ := each centers
  refine ⟨small, budget, positive, zero, amplitude, reference, ?_⟩
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
      Nonempty (OriginalSpatialSiteRoom (h := qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain ⟨y, atPoint, hx, test⟩ := read x
    obtain ⟨analytic, reached⟩ := test stage state standard admitted entry low
    obtain ⟨N, mat, hy, tensor, met, _, P, sample, demand, _, prep⟩ :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh := hh) (seed := seed) (place := place)
        (doors := doors) (spray := spray) (q := q) (width := width) (pulseWidth := pulseWidth) (names := names)
        (rooms := rooms) (seeds := seeds) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
        (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (blocks := blocks) (g := g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    obtain ⟨a, ha, sub, signed, source, ⟨W⟩⟩ := prep
    exact ⟨analytic, ⟨{
      center := y, normal := N, material := mat, inside := hy, tensor_eq := tensor, metric_eq := met,
      packet := P, sample_eq := sample, forcing := demand, radius := a, positive := ha, subset := sub, signed := signed,
      source := source, haar := fun j => haar i (P.sheet j) (P.arity j),
      compact := fun j => compact i (P.sheet j) (P.arity j), ground := W }⟩⟩
  exact ⟨fun x => (localRooms x).1, ⟨fun x => (localRooms x).2.some⟩⟩

end ActualMixedSource

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

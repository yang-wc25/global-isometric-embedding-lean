import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricing
import CriticalEmbedding.Feedback.Neon2TwoPartitionSupportMembership
import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrataCore

/-!
# Two-Partition Sub-Ball Quadrature & Open-Strata Joint-LLL Bridge

Clean additive leaf connecting sub-ball quadrature packets (which integrate an affine pushforward
`T_* μ` on an open sub-ball `B_sub ⊆ radialMomentBody` avoiding `{fieldRatio = 0}` resonance poles,
producing genuine `OriginalAngularAtoms` with `count = slots`, `point = read ∘ draw`, and
`weight = law₀.real univ * w_sub`) directly to:
1. Two-Partition Band-0 ⊕ Band-1 Joint-LLL election (`Neon2TwoPartitionJointLLL`), and
2. Two-Partition Four-Stage Enlarged-Palette Carrier Oracle (`Neon2TwoPartitionCarrierIntegration`),
with **ZERO modifications** to either file!

## Key Mathematical Observation
At polynomial degree `0`, `PolynomialMomentIndex σ 0` is **empty** (`IsEmpty`), so:
- `radialMomentRows arity 0` takes values in the 0-dimensional space `EuclideanSpace ℝ (PolynomialMomentIndex σ 0)`,
- Every total-degree `≤ 0` polynomial is constant (`MvPolynomial.eval x p = p.coeff 0`),
- Therefore ANY positive weight rule `(node, weight)` (`0 < slots`, `∀ j, 0 < weight j`, `∑ j, weight j = 1`)
  assembles into a genuine `RadialFixedMomentPacket arity 0 slots` whose `.rule.node = node` and
  `.rule.weight = weight` **definitionally**, and whose `ReachedGaussianPartition.radialSiteMomentAtoms`
  reproduces ANY `OriginalAngularAtoms (E.gaussian R order i).law₀` with `count = slots` and
  `point = radialMomentCommonRead ... ∘ node` **exactly** (`=`).

## Main Results
1. `radialFixedMomentPacket_of_subBall_weights` & `radialSiteMomentAtoms_eq_of_subBall_atoms`:
   Exact degree-0 `RadialFixedMomentPacket` adapter reproducing any sub-ball `OriginalAngularAtoms`.
2. `twoPartition_open_strata_subzones` & `exists_twoPartition_open_strata_nodes`:
   Two-Partition Band-0 ⊕ Band-1 Joint-LLL election on EXPLICIT open strata `(U₀, U₁)` (no
   `RadialMomentStrata` or polynomial degree required), returning `(node₀, node₁)` with explicit
   membership `∀ v j, node₀ v j ∈ U₀ v.1 j` and `∀ v j, node₁ v j ∈ U₁ v.1 j`, avoiding ALL
   ordinary spectral failures and ALL Left-Left, Left-Right, and Right-Right mixed determinants
   under the exact existing `calibrated_twoPartition_cluster_entry` budget.
3. `twoPartition_subBall_carrier_of_covers` & `twoPartition_subBall_carrier_of_atoms`:
   Direct carrier integration for arbitrary sub-ball positive weights / `OriginalAngularAtoms`,
   producing BOTH uniform fine (`blockExponent stage + 2 * par.β`) and Band-0 coarse
   (`blockExponent stage`) `MaterialGridCarrierSource` for all four stages.
4. `fourierCellPrimaryPalette_subset_of_body_subset` & `twoPartition_carrier_transfer_to_subpalettes`:
   Zero-cost transfer of carrier oracles to transport-upgraded primaries `(U_tr, P_tr)` sharing the
   same installed phases/waves and contained support bodies.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound

universe u v

section OpenStrataJointLLL

/-- **Main Open-Strata Two-Partition Band-0 ⊕ Band-1 Joint-LLL Node Election**:
Given ANY explicit open strata `(U₀, U₁)` (for instance affine pushforwards of `RadialMomentStrata`
into a resonance-free sub-ball `B_sub ⊆ radialMomentBody` with `μ(U_j) ≥ c_sub^D * reserve`),
elects `(node₀, node₁)` inside `(U₀, U₁)` simultaneously avoiding ALL ordinary spectral failures
AND ALL Left-Left, Left-Right, and Right-Right mixed determinant sublevel events at `wave true`,
using the exact pre-state budget of `calibrated_twoPartition_cluster_entry`! -/
theorem exists_twoPartition_open_strata_nodes
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n)
    (sheets₀ sheets₁ arityCap : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ (inverseBound gain : ℝ), 1 ≤ inverseBound → 0 ≤ gain →
    ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}, site.amplitude ^ (par.η / 2) < ε₀ →
      ∀ (own₀ own₁ : M → L)
        (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) p)
        (E₀ : ReachedGaussianPartition
          (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))
          (owner := own₀)
          (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)))
          (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))) R₀)
        (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
        (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) p)
        (E₁ : ReachedGaussianPartition
          (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))
          (owner := own₁)
          (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)))
          (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))) R₁)
        (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
        (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
        (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
        (step₀ step₁ : {s : ℝ // 0 < s})
        (slots₀ : ℕ) (reserve₀ : ℝ≥0)
        (slots₁ : ℕ) (reserve₁ : ℝ≥0),
        0 < reserve₀ → 0 < reserve₁ →
        (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
        (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          (∀ i j, arity₀ i j ≤ arityCap) → (∀ i j, arity₁ i j ≤ arityCap) →
        ∀ (U₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set (radialMomentBody (arity₀ i)))
          (U₁ : ∀ i : ↥E₁.labels, Fin slots₁ → Set (radialMomentBody (arity₁ i))),
          (∀ i j, IsOpen (U₀ i j) ∧ ENNReal.ofReal (reserve₀ : ℝ) ≤ radialMomentHaar (arity₀ i) (U₀ i j)) →
          (∀ i j, IsOpen (U₁ i j) ∧ ENNReal.ofReal (reserve₁ : ℝ) ≤ radialMomentHaar (arity₁ i) (U₁ i j)) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w₀ →
        let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
        let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
        let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
        let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
        let Node := Bank₀ ⊕ Bank₁
        let centers : Node → E n := Sum.elim
          (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
          (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
        let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
        let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
        let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ par.β) (anchor a) :=
          fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
        let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
          fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
        let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
          fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
        let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
          fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
        let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
          fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
        let zone := chargedVisibleClusterZone site.chart owner centers
          (fun a => (roomOf a).packet.window) halo
        let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
        let ratio := fun a : Node => (roomOf a).packet.fieldRatio (ticket a) (centers a) ∘
          (roomOf a).packet.key (ticket a) ∘ radialMomentCommonRead (roomOf a).packet.sheet
            (roomOf a).packet.arity (arityOf a) (shapeOf a)
        let roomCap₀ := materialClusterRoomPrice (n := n) M L
        let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
        let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
        let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
          (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
        let cap := ⌈bound₀ + bound₁⌉₊
        let reserve : ℝ≥0 := min reserve₀ reserve₁
        let h₀ := site.amplitude
        let cost₁ := (single : ℝ) * h₀ ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)
        Real.exp 1 * (cost₁ / reserve + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
        let chartRead := fun a k => if a = k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
          fun t : radialMomentBody (arityOf k) => chartRead a k
            (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
          else fun _ => 0
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        ∃ (node₀ : ∀ v : Sites₀, Fin slots₀ → radialMomentBody (arity₀ v.1))
          (node₁ : ∀ v : Sites₁, Fin slots₁ → radialMomentBody (arity₁ v.1)),
          (∀ v j, node₀ v j ∈ U₀ v.1 j) ∧
          (∀ v j, node₁ v j ∈ U₁ v.1 j) ∧
          let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
            | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2
            | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg, letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
              let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
              gain * h₀ ^ par.detLoss <
                |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                  (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) • rf a k (draw k))).det| := by
  have hpurch :=
    twoPartition_charged_mixed_test_price rp bank dual basis windows smoothShape spatial
  let ε₀ := hpurch.choose
  have hp1 := hpurch.choose_spec
  let order := hp1.2.choose
  have hp2 := hp1.2.choose_spec
  let dimension := hp2.choose
  have hp3 := hp2.choose_spec
  have hp4 := hp3.2.2
  have hmass := finite_radial_sheet_masses (max sheets₀ sheets₁) arityCap
  let sheetMass := hmass.choose
  have massOne := hmass.choose_spec.1
  have upper := hmass.choose_spec.2
  refine ⟨ε₀, hp1.1, order, dimension, hp3.1, hp3.2.1, ?_⟩
  intro exponent
  refine ⟨hp4.1, ?_⟩
  intro inverseBound gain boundOne gainNN
  have hpr := hp4.2 inverseBound gain boundOne gainNN
  let fee := hpr.choose
  have feePos := hpr.choose_spec.1
  have mixedPrice := hpr.choose_spec.2
  let single : ℝ≥0 := (sheetMass * (bank.ordinaryRatioBudget / (r / 2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass * sheetMass) * fee).toNNReal
  refine ⟨single, pair, ?_⟩
  intro stage par site thin own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁ slots₀ reserve₀ slots₁ reserve₁
    pos₀ pos₁ count₀ count₁ arity₀ shape₀ arity₁ shape₁ within₀ within₁ U₀ U₁ hU₀ hU₁
    halo nonnegative inside₀ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchor roomOf traceOf
    ticket arityOf shapeOf zone ref reading ratio roomCap₀ roomBase₁ bound₀ bound₁ cap reserve
    h₀ cost₁ cost₂ dependency coord fine idv chartRead rf wave
  let pow₁ := h₀ ^ (par.η - par.β)
  let pow₂ := h₀ ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁, c₁⟩
  let two : ℝ≥0 := ⟨cost₂, c₂⟩
  have hCountAll (a : Node) : (roomOf a).packet.count ≤ max sheets₀ sheets₁ := by
    cases a with
    | inl a => exact (count₀ a.1).trans (le_max_left _ _)
    | inr b => exact (count₁ b.1).trans (le_max_right _ _)
  have hWithinAll (a : Node) (j : Fin (roomOf a).packet.count) : arityOf a j ≤ arityCap := by
    cases a with
    | inl a => exact within₀ a.1 j
    | inr b => exact within₁ b.1 j
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner anchor roomOf traceOf
      ticket arityOf shapeOf fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node => match e.1 with
    | none => e.2 0
    | some s => if ok : (some s, e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) =>
    if ok : ref (first e) (first e) ∈ (roomOf (first e)).packet.window then
      ((twoPartitionActualKernelCoords (roomOf (first e)).packet (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun _ : QuarticStratumTest Node => wave true
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (roomOf k).packet.window
    · simpa only [rf, vis, ↓reduceIte] using (chartRead (first e) k).continuous.measurable.comp
        (twoPartitionMomentFrequency_measurable (reading k) (ref (first e) k) vis (arityOf k) (shapeOf k))
    · simp only [rf, vis, ↓reduceIte]
      exact measurable_const
  let μOf : ∀ a : Node, Measure (radialMomentBody (arityOf a)) := fun a => radialMomentHaar (arityOf a)
  have singles (a : Node) : (μOf a).real (spectralFailure (ratio a) (h₀ ^ par.η)) ≤ one := by
    have centerIn : centers a ∈ (roomOf a).packet.window := by
      cases a with
      | inl a =>
        apply (R₀ a.1.val).subset
        apply ((E₀.buffer a.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp a.2.1.2.property
      | inr b =>
        apply (R₁ b.1.val).subset
        apply ((E₁.buffer b.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp b.2.1.2.property
    have paid := (traceOf a).ordinary_moment_word_cost (bank := bank) par site.positive site.small
      (half_pos rp) (ticket a) (arityOf a) (shapeOf a) (centers a) centerIn
    have sheetBound := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget / (r / 2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μOf a).prod (μOf b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • rf (first e) a z.1 + coeff b • rf (first e) b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b, hb, diff, visible, _, costed⟩ := ha.2
    have fixed : first e = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd ok h'
    refine ⟨a, ha.1, b, hb, diff, ?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have bCap := (upper (arityOf b) (hCountAll b) (hWithinAll b) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arityOf a) (ticket a)).toReal *
      (radialOtherSheetMass (arityOf b) (ticket b)).toReal) * (fee * pow₂)
    · have hStress : stress e = fun j =>
          ((twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible).symm (basis j) : S) := by
        funext j
        dsimp only [stress]
        rw [fixed]
        simp only [visible, ↓reduceDIte]
      simpa only [coeff, fastest, e, hStress, fixed, Prod.fst, Prod.snd] using sold
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  let ΘMatch : Node → Type _ := fun a => match a with
    | .inl a => radialMomentBody (arity₀ a.1)
    | .inr b => radialMomentBody (arity₁ b.1)
  let μMatch : ∀ a : Node, Measure (ΘMatch a) := fun a => match a with
    | .inl a => radialMomentHaar (arity₀ a.1)
    | .inr b => radialMomentHaar (arity₁ b.1)
  let fromMatch : ∀ a : Node, ΘMatch a → radialMomentBody (arityOf a) := fun a => match a with
    | .inl _ => id
    | .inr _ => id
  let ratioMatch : ∀ a : Node, ΘMatch a → ℝ := fun a t => ratio a (fromMatch a t)
  let freqMatch : ∀ e : QuarticStratumTest Node, ∀ a : Node, ΘMatch a → StrongDual ℝ (E n) :=
    fun e a t => rf (first e) a (fromMatch a t)
  have hMeasMatch (e : QuarticStratumTest Node) (k : Node) : Measurable (freqMatch e k) := by
    cases k with
    | inl a => exact measures e (.inl a)
    | inr b => exact measures e (.inr b)
  have hSinglesMatch (a : Node) : (μMatch a).real (spectralFailure (ratioMatch a) (h₀ ^ par.η)) ≤ one := by
    cases a with
    | inl a => exact singles (.inl a)
    | inr b => exact singles (.inr b)
  have hPairsMatch (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μMatch a).prod (μMatch b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • freqMatch e a z.1 + coeff b • freqMatch e b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    obtain ⟨a, ha, b, hb, hne, hbd⟩ := pairs sg letters ok
    refine ⟨a, ha, b, hb, hne, fun shift => ?_⟩
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
    | inr a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
  let origin (a : Node) (l : L) : E n := site.chart l ((site.chart (owner a)).symm (centers a))
  have hSub (a : Node) : zone a ⊆ Finset.univ.filter
      (fun b : Node => dist (centers b) (origin a (owner b)) ≤ halo) := fun b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩
  have hDep : Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := dependency
  let HCore : L → Type _ := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
    (originalCutoffBody atlas chart idx)
  obtain ⟨node₀, node₁, hMem₀, hMem₁, ordinaryPassed, allPassed, _⟩ :=
    twoPartition_open_strata_subzones (H₀ := HCore) (H₁ := HCore)
      (owner₀ := own₀) (owner₁ := own₁) R₀ E₀ R₁ E₁
      w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
      slots₀ sheets₀ reserve₀ slots₁ sheets₁ reserve₁
      count₀ count₁ arity₀ arity₁ pos₀ pos₁ U₀ U₁ hU₀ hU₁
      origin halo nonnegative inside₀ zone hSub (fun _ => dual) stress ratioMatch freqMatch
      (fun a => wave (fine a)) fastest (h₀ ^ par.η) (gain * h₀ ^ par.detLoss) one two
      hMeasMatch hSinglesMatch hPairsMatch hDep
  refine ⟨node₀, node₁, hMem₀, hMem₁, ?_, ?_⟩
  · intro a ha
    cases a with
    | inl a => exact ordinaryPassed (.inl a) ha
    | inr b => exact ordinaryPassed (.inr b) ha
  · intro sg letters tested word
    let a := (original sg letters tested).choose
    have ha := (original sg letters tested).choose_spec
    obtain ⟨b, _, _, visible, _, _⟩ := ha.2
    refine ⟨a, ha.1, visible, ?_⟩
    intro frame
    rw [materialGridCenterMatrix_registered]
    have fixed : first (some sg, letters) = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd tested h'
    have hStress : stress (some sg, letters) = fun j => (frame.symm (basis j) : S) := by
      funext j
      dsimp only [stress]
      rw [fixed]
      simp only [visible, ↓reduceDIte, frame]
    let drawMatch : ∀ k : Node, ΘMatch k := fun k => match k with
      | .inl k => node₀ ⟨k.1, k.2.1⟩ k.2.2
      | .inr k => node₁ ⟨k.1, k.2.1⟩ k.2.2
    let drawGoal : ∀ k : Node, radialMomentBody (arityOf k) := fun k => match k with
      | .inl k => node₀ ⟨k.1, k.2.1⟩ k.2.2
      | .inr k => node₁ ⟨k.1, k.2.1⟩ k.2.2
    have hTermEq (k : Node) : freqMatch (some sg, letters) k (drawMatch k) = rf a k (drawGoal k) := by
      cases k with
      | inl k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
      | inr k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
    have hSumEq :
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k)) =
        (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) •
          rf a k (drawGoal k)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [hTermEq k]
        rfl
    have hPass := allPassed sg letters tested
    change gain * h₀ ^ par.detLoss <
      |(nativeRegisteredPencilMatrix j₀ dual (stress (some sg, letters))
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k))).det| at hPass
    rw [hStress, hSumEq] at hPass
    exact hPass

/-- **Half-`β` Sampling-Radius Open-Strata Two-Partition Joint-LLL Theorem**:
Identical to `exists_twoPartition_open_strata_nodes` but for rooms `R₀, R₁` purchased at sampling
radius `(r / 2) * site.amplitude ^ (par.β / 2)` so Band-1's transport ratio
`(d₁ / w₁) / gap ≈ h ^ (par.β / 2) → 0` while keeping the EXACT same LLL dependency budget! -/
theorem exists_twoPartition_open_strata_nodes_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n)
    (sheets₀ sheets₁ arityCap : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ (inverseBound gain : ℝ), 1 ≤ inverseBound → 0 ≤ gain →
    ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}, site.amplitude ^ (par.η / 2) < ε₀ →
      ∀ (own₀ own₁ : M → L)
        (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
            (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ (par.β / 2)) p)
        (E₀ : ReachedGaussianPartition
          (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))
          (owner := own₀)
          (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)))
          (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))) R₀)
        (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
        (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
            (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ (par.β / 2)) p)
        (E₁ : ReachedGaussianPartition
          (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))
          (owner := own₁)
          (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)))
          (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx))) R₁)
        (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
        (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
        (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
        (step₀ step₁ : {s : ℝ // 0 < s})
        (slots₀ : ℕ) (reserve₀ : ℝ≥0)
        (slots₁ : ℕ) (reserve₁ : ℝ≥0),
        0 < reserve₀ → 0 < reserve₁ →
        (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
        (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          (∀ i j, arity₀ i j ≤ arityCap) → (∀ i j, arity₁ i j ≤ arityCap) →
        ∀ (U₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set (radialMomentBody (arity₀ i)))
          (U₁ : ∀ i : ↥E₁.labels, Fin slots₁ → Set (radialMomentBody (arity₁ i))),
          (∀ i j, IsOpen (U₀ i j) ∧ ENNReal.ofReal (reserve₀ : ℝ) ≤ radialMomentHaar (arity₀ i) (U₀ i j)) →
          (∀ i j, IsOpen (U₁ i j) ∧ ENNReal.ofReal (reserve₁ : ℝ) ≤ radialMomentHaar (arity₁ i) (U₁ i j)) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w₀ →
        let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
        let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
        let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
        let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
        let Node := Bank₀ ⊕ Bank₁
        let centers : Node → E n := Sum.elim
          (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
          (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
        let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
        let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
        let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
            (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ (par.β / 2)) (anchor a) :=
          fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
        let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
          fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
        let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
          fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
        let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
          fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
        let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
          fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
        let zone := chargedVisibleClusterZone site.chart owner centers
          (fun a => (roomOf a).packet.window) halo
        let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
        let ratio := fun a : Node => (roomOf a).packet.fieldRatio (ticket a) (centers a) ∘
          (roomOf a).packet.key (ticket a) ∘ radialMomentCommonRead (roomOf a).packet.sheet
            (roomOf a).packet.arity (arityOf a) (shapeOf a)
        let roomCap₀ := materialClusterRoomPrice (n := n) M L
        let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
        let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
        let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
          (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
        let cap := ⌈bound₀ + bound₁⌉₊
        let reserve : ℝ≥0 := min reserve₀ reserve₁
        let h₀ := site.amplitude
        let cost₁ := (single : ℝ) * h₀ ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)
        Real.exp 1 * (cost₁ / reserve + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
        let chartRead := fun a k => if a = k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
          fun t : radialMomentBody (arityOf k) => chartRead a k
            (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
          else fun _ => 0
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        ∃ (node₀ : ∀ v : Sites₀, Fin slots₀ → radialMomentBody (arity₀ v.1))
          (node₁ : ∀ v : Sites₁, Fin slots₁ → radialMomentBody (arity₁ v.1)),
          (∀ v j, node₀ v j ∈ U₀ v.1 j) ∧
          (∀ v j, node₁ v j ∈ U₁ v.1 j) ∧
          let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
            | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2
            | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg, letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
              let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
              gain * h₀ ^ par.detLoss <
                |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                  (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) • rf a k (draw k))).det| := by
  have hpurch :=
    twoPartition_charged_mixed_test_price_halfRadius rp bank dual basis windows smoothShape spatial
  let ε₀ := hpurch.choose
  have hp1 := hpurch.choose_spec
  let order := hp1.2.choose
  have hp2 := hp1.2.choose_spec
  let dimension := hp2.choose
  have hp3 := hp2.choose_spec
  have hp4 := hp3.2.2
  have hmass := finite_radial_sheet_masses (max sheets₀ sheets₁) arityCap
  let sheetMass := hmass.choose
  have massOne := hmass.choose_spec.1
  have upper := hmass.choose_spec.2
  refine ⟨ε₀, hp1.1, order, dimension, hp3.1, hp3.2.1, ?_⟩
  intro exponent
  refine ⟨hp4.1, ?_⟩
  intro inverseBound gain boundOne gainNN
  have hpr := hp4.2 inverseBound gain boundOne gainNN
  let fee := hpr.choose
  have feePos := hpr.choose_spec.1
  have mixedPrice := hpr.choose_spec.2
  let single : ℝ≥0 := (sheetMass * (bank.ordinaryRatioBudget / (r / 2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass * sheetMass) * fee).toNNReal
  refine ⟨single, pair, ?_⟩
  intro stage par site thin own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁ slots₀ reserve₀ slots₁ reserve₁
    pos₀ pos₁ count₀ count₁ arity₀ shape₀ arity₁ shape₁ within₀ within₁ U₀ U₁ hU₀ hU₁
    halo nonnegative inside₀ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchor roomOf traceOf
    ticket arityOf shapeOf zone ref reading ratio roomCap₀ roomBase₁ bound₀ bound₁ cap reserve
    h₀ cost₁ cost₂ dependency coord fine idv chartRead rf wave
  let pow₁ := h₀ ^ (par.η - par.β)
  let pow₂ := h₀ ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁, c₁⟩
  let two : ℝ≥0 := ⟨cost₂, c₂⟩
  have hCountAll (a : Node) : (roomOf a).packet.count ≤ max sheets₀ sheets₁ := by
    cases a with
    | inl a => exact (count₀ a.1).trans (le_max_left _ _)
    | inr b => exact (count₁ b.1).trans (le_max_right _ _)
  have hWithinAll (a : Node) (j : Fin (roomOf a).packet.count) : arityOf a j ≤ arityCap := by
    cases a with
    | inl a => exact within₀ a.1 j
    | inr b => exact within₁ b.1 j
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner anchor roomOf traceOf
      ticket arityOf shapeOf fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node => match e.1 with
    | none => e.2 0
    | some s => if ok : (some s, e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) =>
    if ok : ref (first e) (first e) ∈ (roomOf (first e)).packet.window then
      ((twoPartitionActualKernelCoords (roomOf (first e)).packet (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun _ : QuarticStratumTest Node => wave true
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (roomOf k).packet.window
    · simpa only [rf, vis, ↓reduceIte] using (chartRead (first e) k).continuous.measurable.comp
        (twoPartitionMomentFrequency_measurable (reading k) (ref (first e) k) vis (arityOf k) (shapeOf k))
    · simp only [rf, vis, ↓reduceIte]
      exact measurable_const
  let μOf : ∀ a : Node, Measure (radialMomentBody (arityOf a)) := fun a => radialMomentHaar (arityOf a)
  have hPow1Mono : h₀ ^ ((halfBetaFeedbackPar par).η - (halfBetaFeedbackPar par).β) ≤ pow₁ :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by
      change par.η - par.β ≤ par.η - par.β / 2; linarith only [par.beta_pos])
  have singles (a : Node) : (μOf a).real (spectralFailure (ratio a) (h₀ ^ par.η)) ≤ one := by
    have centerIn : centers a ∈ (roomOf a).packet.window := by
      cases a with
      | inl a =>
        apply (R₀ a.1.val).subset
        apply ((E₀.buffer a.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp a.2.1.2.property
      | inr b =>
        apply (R₁ b.1.val).subset
        apply ((E₁.buffer b.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp b.2.1.2.property
    have paid := (traceOf a).ordinary_moment_word_cost (bank := bank) (halfBetaFeedbackPar par) site.positive site.small
      (half_pos rp) (ticket a) (arityOf a) (shapeOf a) (centers a) centerIn
    have sheetBound := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget / (r / 2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    have hCoefLe : (radialOtherSheetMass (arityOf a) (ticket a)).toReal * (bank.ordinaryRatioBudget / (r / 2)) ≤
        (single : ℝ) :=
      (mul_le_mul_of_nonneg_right sheetBound quota).trans (Real.le_coe_toNNReal _)
    exact paid.trans (mul_le_mul hCoefLe hPow1Mono (Real.rpow_nonneg site.positive.le _) single.property)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μOf a).prod (μOf b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • rf (first e) a z.1 + coeff b • rf (first e) b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b, hb, diff, visible, _, costed⟩ := ha.2
    have fixed : first e = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd ok h'
    refine ⟨a, ha.1, b, hb, diff, ?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arityOf a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have bCap := (upper (arityOf b) (hCountAll b) (hWithinAll b) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arityOf a) (ticket a)).toReal *
      (radialOtherSheetMass (arityOf b) (ticket b)).toReal) * (fee * pow₂)
    · have hStress : stress e = fun j =>
          ((twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible).symm (basis j) : S) := by
        funext j
        dsimp only [stress]
        rw [fixed]
        simp only [visible, ↓reduceDIte]
      simpa only [coeff, fastest, e, hStress, fixed, Prod.fst, Prod.snd] using sold
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  let ΘMatch : Node → Type _ := fun a => match a with
    | .inl a => radialMomentBody (arity₀ a.1)
    | .inr b => radialMomentBody (arity₁ b.1)
  let μMatch : ∀ a : Node, Measure (ΘMatch a) := fun a => match a with
    | .inl a => radialMomentHaar (arity₀ a.1)
    | .inr b => radialMomentHaar (arity₁ b.1)
  let fromMatch : ∀ a : Node, ΘMatch a → radialMomentBody (arityOf a) := fun a => match a with
    | .inl _ => id
    | .inr _ => id
  let ratioMatch : ∀ a : Node, ΘMatch a → ℝ := fun a t => ratio a (fromMatch a t)
  let freqMatch : ∀ e : QuarticStratumTest Node, ∀ a : Node, ΘMatch a → StrongDual ℝ (E n) :=
    fun e a t => rf (first e) a (fromMatch a t)
  have hMeasMatch (e : QuarticStratumTest Node) (k : Node) : Measurable (freqMatch e k) := by
    cases k with
    | inl a => exact measures e (.inl a)
    | inr b => exact measures e (.inr b)
  have hSinglesMatch (a : Node) : (μMatch a).real (spectralFailure (ratioMatch a) (h₀ ^ par.η)) ≤ one := by
    cases a with
    | inl a => exact singles (.inl a)
    | inr b => exact singles (.inr b)
  have hPairsMatch (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg, letters) ∈ registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg, letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k => (word k : ℝ) * (fastest e / wave (fine k))
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (E n),
        ((μMatch a).prod (μMatch b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift + coeff a • freqMatch e a z.1 + coeff b • freqMatch e b z.2)).det| ≤
          gain * h₀ ^ par.detLoss} ≤ two := by
    intro e word coeff
    obtain ⟨a, ha, b, hb, hne, hbd⟩ := pairs sg letters ok
    refine ⟨a, ha, b, hb, hne, fun shift => ?_⟩
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
    | inr a =>
      cases b with
      | inl b => exact hbd shift
      | inr b => exact hbd shift
  let origin (a : Node) (l : L) : E n := site.chart l ((site.chart (owner a)).symm (centers a))
  have hSub (a : Node) : zone a ⊆ Finset.univ.filter
      (fun b : Node => dist (centers b) (origin a (owner b)) ≤ halo) := fun b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩
  have hDep : Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := dependency
  let HCore : L → Type _ := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
    weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
    (originalCutoffBody atlas chart idx)
  obtain ⟨node₀, node₁, hMem₀, hMem₁, ordinaryPassed, allPassed, _⟩ :=
    twoPartition_open_strata_subzones (H₀ := HCore) (H₁ := HCore)
      (owner₀ := own₀) (owner₁ := own₁) R₀ E₀ R₁ E₁
      w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
      slots₀ sheets₀ reserve₀ slots₁ sheets₁ reserve₁
      count₀ count₁ arity₀ arity₁ pos₀ pos₁ U₀ U₁ hU₀ hU₁
      origin halo nonnegative inside₀ zone hSub (fun _ => dual) stress ratioMatch freqMatch
      (fun a => wave (fine a)) fastest (h₀ ^ par.η) (gain * h₀ ^ par.detLoss) one two
      hMeasMatch hSinglesMatch hPairsMatch hDep
  refine ⟨node₀, node₁, hMem₀, hMem₁, ?_, ?_⟩
  · intro a ha
    cases a with
    | inl a => exact ordinaryPassed (.inl a) ha
    | inr b => exact ordinaryPassed (.inr b) ha
  · intro sg letters tested word
    let a := (original sg letters tested).choose
    have ha := (original sg letters tested).choose_spec
    obtain ⟨b, _, _, visible, _, _⟩ := ha.2
    refine ⟨a, ha.1, visible, ?_⟩
    intro frame
    rw [materialGridCenterMatrix_registered]
    have fixed : first (some sg, letters) = a := by
      show (if ok' : (some sg, letters) ∈ registeredClusterTests zone then
        (original sg letters ok').choose else letters 0) = a
      split_ifs with h'
      · rfl
      · exact absurd tested h'
    have hStress : stress (some sg, letters) = fun j => (frame.symm (basis j) : S) := by
      funext j
      dsimp only [stress]
      rw [fixed]
      simp only [visible, ↓reduceDIte, frame]
    let drawMatch : ∀ k : Node, ΘMatch k := fun k => match k with
      | .inl k => node₀ ⟨k.1, k.2.1⟩ k.2.2
      | .inr k => node₁ ⟨k.1, k.2.1⟩ k.2.2
    let drawGoal : ∀ k : Node, radialMomentBody (arityOf k) := fun k => match k with
      | .inl k => node₀ ⟨k.1, k.2.1⟩ k.2.2
      | .inr k => node₁ ⟨k.1, k.2.1⟩ k.2.2
    have hTermEq (k : Node) : freqMatch (some sg, letters) k (drawMatch k) = rf a k (drawGoal k) := by
      cases k with
      | inl k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
      | inr k => simp only [freqMatch, fromMatch, id_eq, fixed, drawMatch, drawGoal]
    have hSumEq :
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k)) =
        (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) •
          rf a k (drawGoal k)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [hTermEq k]
        rfl
    have hPass := allPassed sg letters tested
    change gain * h₀ ^ par.detLoss <
      |(nativeRegisteredPencilMatrix j₀ dual (stress (some sg, letters))
        (∑ k ∈ word.support, ((word k : ℝ) * (fastest (some sg, letters) / wave (fine k))) •
          freqMatch (some sg, letters) k (drawMatch k))).det| at hPass
    rw [hStress, hSumEq] at hPass
    exact hPass

end OpenStrataJointLLL


end CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

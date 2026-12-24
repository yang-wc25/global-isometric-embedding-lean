import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricing

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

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
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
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
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

universe u v

/-! ## Section 1: Arbitrary-Halo Room & Lattice Count (`enlarged_cluster_grid_count_any_halo`) -/

/-! ## Section 4: Main Two-Partition Band-0 ⊕ Band-1 Joint-LLL Packet Election -/

section TwoPartitionPacketElection

/-- **Main Two-Partition Band-0 ⊕ Band-1 Joint-LLL Packet Election Theorem**:
Generalizes `OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets` to TWO
INDEPENDENT Gaussian partitions `(R₀, E₀, w₀)` (Band 0, requiring `halo ≤ w₀`) and
`(R₁, E₁, w₁)` (Band 1, arbitrary `0 ≤ halo`, NO `halo ≤ w₁` needed!), with independent
`(degree₀, slots₀, reserve₀)` and `(degree₁, slots₁, reserve₁)`, jointly electing
`packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀` AND
`packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁` avoiding ALL
ordinary ratio failures AND ALL Left-Left, Left-Right, and Right-Right mixed determinant
sublevel events (`gain * h₀ ^ par.detLoss < |det|`)! -/
theorem exists_twoPartition_charged_mixed_grid_packets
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
    0 < exponent ∧
    ∀ (inverseBound gain : ℝ) (_boundOne : 1 ≤ inverseBound) (_gainNN : 0 ≤ gain),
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
        (degree₀ slots₀ : ℕ) (reserve₀ : ℝ≥0)
        (degree₁ slots₁ : ℕ) (reserve₁ : ℝ≥0),
        0 < reserve₀ → 0 < reserve₁ →
        (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
        (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          (∀ i j, arity₀ i j ≤ arityCap) → (∀ i j, arity₁ i j ≤ arityCap) →
          (∀ i, RadialMomentStrata (arity₀ i) degree₀ slots₀ reserve₀) →
          (∀ i, RadialMomentStrata (arity₁ i) degree₁ slots₁ reserve₁) →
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
        ∃ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
          (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
          let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
            | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
            | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg, letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
              let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
              gain * h₀ ^ par.detLoss <
                |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                  (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀, thinPos, order, dimension, orderPos, dimPos, positive, price⟩ :=
    twoPartition_charged_mixed_test_price rp bank dual basis windows smoothShape spatial
  obtain ⟨sheetMass, massOne, upper⟩ := finite_radial_sheet_masses (max sheets₀ sheets₁) arityCap
  refine ⟨ε₀, thinPos, order, dimension, orderPos, dimPos, positive, ?_⟩
  intro inverseBound gain boundOne gainNN
  obtain ⟨fee, feePos, mixedPrice⟩ := price inverseBound gain boundOne gainNN
  let single : ℝ≥0 := (sheetMass * (bank.ordinaryRatioBudget / (r / 2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass * sheetMass) * fee).toNNReal
  refine ⟨single, pair, ?_⟩
  intro stage par site thin own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁
    w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁ degree₀ slots₀ reserve₀ degree₁ slots₁ reserve₁
    pos₀ pos₁ count₀ count₁ arity₀ shape₀ arity₁ shape₁ within₀ within₁ strata₀ strata₁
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
  obtain ⟨packets₀, packets₁, ordinaryPassed, allPassed, _⟩ :=
    twoPartition_registered_radial_moment_subzones (H₀ := HCore) (H₁ := HCore)
      (owner₀ := own₀) (owner₁ := own₁) R₀ E₀ R₁ E₁
      w₀ bumps₀ widths₀ w₁ bumps₁ widths₁ step₀ step₁
      degree₀ slots₀ sheets₀ reserve₀ degree₁ slots₁ sheets₁ reserve₁
      count₀ count₁ arity₀ arity₁ pos₀ pos₁ strata₀ strata₁
      origin halo nonnegative inside₀ zone hSub (fun _ => dual) stress ratioMatch freqMatch
      (fun a => wave (fine a)) fastest (h₀ ^ par.η) (gain * h₀ ^ par.detLoss) one two
      hMeasMatch hSinglesMatch hPairsMatch hDep
  refine ⟨packets₀, packets₁, ?_, ?_⟩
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
      | .inl k => (packets₀ ⟨k.1, k.2.1⟩).rule.node k.2.2
      | .inr k => (packets₁ ⟨k.1, k.2.1⟩).rule.node k.2.2
    let drawGoal : ∀ k : Node, radialMomentBody (arityOf k) := fun k => match k with
      | .inl k => (packets₀ ⟨k.1, k.2.1⟩).rule.node k.2.2
      | .inr k => (packets₁ ⟨k.1, k.2.1⟩).rule.node k.2.2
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

end TwoPartitionPacketElection

/-! ## Section 5: Pre-State Two-Partition Sampling Entry (`exists_twoPartition_sampling_entry`) -/

section TwoPartitionSamplingEntry

/-- **Two-Partition Band-0 ⊕ Band-1 Sampling Entry**:
Pays `Real.exp 1 * p * (4 * 82 * cap^4 + 1) < 1` for Band 0 (`w₀ = 33 * h^(e/2 - e/640) / 128`,
`step₀ = d₀ * h^par.β`) ⊕ Band 1 (`w₁ = d₀ = √(h^e)`, `step₁ = d₁ * h^par.β = d₀ * h^(2*par.β)`)
under the **EXACT EXISTING `par` GAP** `12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`!
Notice how `halo / d₀ = span * h^(-par.β)` and `16 * d₀ / step₁ = 16 * h^(-2*par.β)` multiply to
`O(h^(-3*n*par.β))` with exact cancellation of `d₀`. -/
theorem exists_twoPartition_sampling_entry {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (c : ℝ) (dv roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span ordinary mixed : ℝ≥0)
    (gap : 12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) (c * par.η - 2 * (dv : ℝ) * par.β)) :
    let e := blockExponent stage
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let p := (ordinary : ℝ) * h ^ (par.η - par.β) +
        (mixed : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)
      0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * p *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro e
  let tags₀ : ℕ := roomCap₀ * sheets₀ * slots₀
  let tags₁ : ℕ := roomBase₁ * sheets₁ * slots₁
  let shapes : ℕ := Fintype.card (Option (Fin 4 → Fin 3))
  let C₀ : ℝ≥0 := (tags₀ : ℝ≥0) * (2 * span + 5) ^ n
  let C₁ : ℝ≥0 := (tags₁ : ℝ≥0) * (2 * ((n : ℝ≥0) + 1) * (span + 16) + 5) ^ n * 37 ^ n
  let C : ℝ≥0 := C₀ + C₁ + 1
  let dep : ℝ≥0 := 4 * (shapes : ℝ≥0) * C ^ 4
  let weight : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos _).le⟩
  obtain ⟨cap₀, pos, small, paid⟩ :=
    exists_sampling_power_cap par c dv gap (weight * ordinary) (weight * mixed) dep
  have gain : 0 < e / 640 - par.β := by
    have bounds := par.fine_width
    have ep := blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds, ep]
  let flight := fixedSourceThreshold (128 * (span : ℝ)) (e / 640 - par.β) 33
  have bought := fixedSourceThreshold_spec (show 0 ≤ 128 * (span : ℝ) by positivity)
    gain (by norm_num : (0 : ℝ) < 33)
  refine ⟨min cap₀ flight, lt_min pos bought.1, (min_le_left _ _).trans small.le, ?_⟩
  intro h hp under halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap p
  have h1 : h ≤ 1 := (under.trans (min_le_left _ _)).trans small.le
  have first := bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128 * (span : ℝ)) (by positivity) le_rfl
  have absorb : h ^ (e / 640 - par.β) * (128 * (span : ℝ)) ≤ 33 := by
    simpa only [mul_one, one_mul, pow_one] using first
  have partialPow : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have haloSmall : halo ≤ w₀ := by
    dsimp only [halo, w₀]
    rw [partialPow]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e / 2 - e / 640))]
  have hHaloNN : 0 ≤ halo := mul_nonneg span.property (Real.rpow_nonneg hp.le _)
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₁Eq : d₁ = h ^ (e / 2 + par.β) := by
    dsimp only [d₁]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
  have hd₀Pos : 0 < d₀ := hd₀Eq ▸ Real.rpow_pos_of_pos hp _
  have hd₁Pos : 0 < d₁ := hd₁Eq ▸ Real.rpow_pos_of_pos hp _
  have hStep₀Eq : step₀ = h ^ (e / 2 + par.β) := by
    dsimp only [step₀]
    rw [hd₀Eq, ← Real.rpow_add hp]
  have hStep₁Eq : step₁ = h ^ (e / 2 + 2 * par.β) := by
    dsimp only [step₁]
    rw [hd₁Eq, ← Real.rpow_add hp]; congr 1; ring
  have hStep₀Pos : 0 < step₀ := mul_pos hd₀Pos (Real.rpow_pos_of_pos hp _)
  have hStep₁Pos : 0 < step₁ := mul_pos hd₁Pos (Real.rpow_pos_of_pos hp _)
  let A₁ : ℝ := h ^ (-par.β)
  let A₂ : ℝ := h ^ (-(2 * par.β))
  let A : ℝ := h ^ (-(par.β + par.β + par.β))
  have hA₁One : 1 ≤ A₁ := by
    simpa only [A₁, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -par.β ≤ 0 by linarith only [par.beta_pos])
  have hA₂One : 1 ≤ A₂ := by
    simpa only [A₂, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(2 * par.β) ≤ 0 by linarith only [par.beta_pos])
  have hAOne : 1 ≤ A := by
    simpa only [A, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β + par.β + par.β) ≤ 0 by linarith only [par.beta_pos])
  have hA₂LeA : A₂ ≤ A := Real.rpow_le_rpow_of_exponent_ge hp h1
    (by linarith only [par.beta_pos])
  have hAMul : A₁ * A₂ = A := by
    dsimp only [A₁, A₂, A]
    rw [← Real.rpow_add hp]; congr 1; ring
  have hRatio₀ : halo / step₀ = (span : ℝ) * A₂ := by
    dsimp only [halo, A₂]
    rw [hStep₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₀ : bound₀ ≤ (C₀ : ℝ) * A ^ n := by
    have hBase : 2 * (halo / step₀) + 5 ≤ (2 * (span : ℝ) + 5) * A := by
      rw [hRatio₀]
      nlinarith only [hA₂LeA, hAOne, span.property]
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (halo / step₀) + 5) hBase n
    rw [mul_pow] at hPow
    dsimp only [bound₀, C₀, tags₀]
    push_cast
    calc
      (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (halo / step₀) + 5) ^ n
          ≤ (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * ((2 * (span : ℝ) + 5) ^ n * A ^ n) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = (roomCap₀ : ℝ) * (sheets₀ : ℝ) * (slots₀ : ℝ) * (2 * (span : ℝ) + 5) ^ n * A ^ n := by ring
  have hRatio₁a : halo / d₀ = (span : ℝ) * A₁ := by
    dsimp only [halo, A₁]
    rw [hd₀Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hRatio₁b : 16 * d₀ / step₁ = 16 * A₂ := by
    dsimp only [A₂]
    rw [hd₀Eq, hStep₁Eq, mul_div_assoc, ← Real.rpow_sub hp]
    congr 2; ring
  have hBound₁ : bound₁ ≤ (C₁ : ℝ) * A ^ n := by
    have hF1 : 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5 ≤
        (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) * A₁ := by
      rw [hRatio₁a]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith only [hA₁One, hn1, span.property]
    have hF2 : 2 * (16 * d₀ / step₁) + 5 ≤ 37 * A₂ := by
      rw [hRatio₁b]
      nlinarith only [hA₂One]
    have hP1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) hF1 n
    have hP2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (16 * d₀ / step₁) + 5) hF2 n
    rw [mul_pow] at hP1 hP2
    have hProd := mul_le_mul hP1 hP2 (by positivity) (by positivity)
    have hApow : A₁ ^ n * A₂ ^ n = A ^ n := by rw [← mul_pow, hAMul]
    dsimp only [bound₁, C₁, tags₁]
    push_cast
    calc
      (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n
          = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
              ((2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n) := by ring
      _ ≤ (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (((2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * A₁ ^ n) * (37 ^ n * A₂ ^ n)) :=
          mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * (A₁ ^ n * A₂ ^ n) := by ring
      _ = (roomBase₁ : ℝ) * (sheets₁ : ℝ) * (slots₁ : ℝ) *
            (2 * ((n : ℝ) + 1) * ((span : ℝ) + 16) + 5) ^ n * 37 ^ n * A ^ n := by rw [hApow]
  have hSumNN : 0 ≤ bound₀ + bound₁ := by dsimp only [bound₀, bound₁]; positivity
  have hAn : 1 ≤ A ^ n := one_le_pow₀ hAOne
  have hCapLe : (cap : ℝ) ≤ (C : ℝ) * A ^ n := by
    have hCeil : (cap : ℝ) ≤ bound₀ + bound₁ + 1 := (Nat.ceil_lt_add_one hSumNN).le
    have hCcast : (C : ℝ) = (C₀ : ℝ) + (C₁ : ℝ) + 1 := by dsimp only [C]; push_cast; ring
    rw [hCcast]
    linarith only [hCeil, hBound₀, hBound₁, hAn]
  have coarse : (A ^ n) ^ 4 ≤ (A ^ n) ^ 12 := pow_le_pow_right₀ hAn (by norm_num)
  have power : (A ^ n) ^ 12 = h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have neighbor : ((4 * (shapes * cap ^ 4) : ℕ) : ℝ) ≤
      (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    have lift := pow_le_pow_left₀ (Nat.cast_nonneg cap) hCapLe 4
    rw [mul_pow] at lift
    have lift12 := lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _))
    rw [power] at lift12
    have hmul := mul_le_mul_of_nonneg_left lift12 (show (0 : ℝ) ≤ 4 * (shapes : ℝ) by positivity)
    dsimp only [dep]
    push_cast at hmul ⊢
    linarith only [hmul]
  refine ⟨hHaloNN, haloSmall, hd₀Pos, hd₁Pos, hStep₀Pos, hStep₁Pos, ?_⟩
  have pNN : 0 ≤ p := add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve := paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1 * p *
      (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) ≤ 1 / 4 := by
    calc
      _ = (((weight * ordinary : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
          ((weight * mixed : ℝ≥0) : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)) *
          (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) := by
        have hw : (weight : ℝ) = Real.exp 1 := rfl
        dsimp only [p]
        rw [NNReal.coe_mul weight ordinary, NNReal.coe_mul weight mixed, hw]
        ring
      _ ≤ 1 / 4 := reserve
  apply lt_of_le_of_lt _ (by norm_num : (1 / 4 : ℝ) < 1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le pNN)).trans spend
  simpa only [add_comm] using add_le_add neighbor (le_refl (1 : ℝ))

/-- **Calibrated Two-Partition Cluster Entry (matching `calibrated_quartic_cluster_entry`)**:
Combines `calibratedSpatialMomentGaussianSeedCosts` parameter invariance, `h ^ (par.η / 2) < ε₀`,
and `exists_twoPartition_sampling_entry` with `reserve := min reserve₀ reserve₁`, ready to plug
directly into `exists_twoPartition_charged_mixed_grid_packets`! -/
theorem calibrated_twoPartition_cluster_entry
    {n codim₁ : ℕ} {M : Type u} {L : Type v} {S : Type} {JIdx F₁ : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [Fintype JIdx] [DecidableEq JIdx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis JIdx ℝ (StrongDual ℝ (E n))) (normal : Basis JIdx ℝ F₁)
    (atlas : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry atlas)
    (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v})
    (ε₀ : ℝ) (thin : 0 < ε₀)
    (roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ : ℕ)
    (span single pair reserve₀ reserve₁ : ℝ≥0) (pos₀ : 0 < reserve₀) (pos₁ : 0 < reserve₁) :
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let start := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates start
    let reserve : ℝ≥0 := min reserve₀ reserve₁
    (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes
        dim power mass intensity shape frequency
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates actual = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w₀ := 33 * h ^ (e / 2 - e / 640) / 128
      let d₀ := Real.sqrt (h ^ e)
      let d₁ := Real.sqrt (h ^ (e + 2 * par.β))
      let step₀ := d₀ * h ^ par.β
      let step₁ := d₁ * h ^ par.β
      let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
      let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
        (2 * (16 * d₀ / step₁) + 5) ^ n
      let cap := ⌈bound₀ + bound₁⌉₊
      let cost₁ := (single : ℝ) * h ^ (par.η - par.β)
      let cost₂ := (pair : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β)
      h ^ (par.η / 2) < ε₀ ∧ 0 < reserve ∧ 0 ≤ halo ∧ halo ≤ w₀ ∧ 0 < d₀ ∧ 0 < d₁ ∧ 0 < step₀ ∧ 0 < step₁ ∧
        Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro dim power start par reserve
  have calibrated := original_calibrated_spatial_moment_window (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap := calibrated.2.2.2.2 ()
  obtain ⟨cluster, pos, unit, buy⟩ := exists_twoPartition_sampling_entry par exponent dᵥ
    roomCap₀ sheets₀ slots₀ roomBase₁ sheets₁ slots₁ span (single / reserve) (pair / reserve ^ 2) gap
  obtain ⟨tube, good, _, atTube⟩ := exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_, min cluster tube, lt_min pos good, (min_le_left _ _).trans unit, ?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _ => rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w₀ d₀ d₁ step₀ step₁ bound₀ bound₁ cap cost₁ cost₂
    obtain ⟨nonneg, width, hd₀, hd₁, hs₀, hs₁, ok⟩ := buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1, lt_min pos₀ pos₁,
      nonneg, width, hd₀, hd₁, hs₀, hs₁, ?_⟩
    have hEq : cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2 =
        ((single / reserve : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
        ((pair / reserve ^ 2 : ℝ≥0) : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β) := by
      dsimp only [cost₁, cost₂]
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_pow]
      ring
    rw [hEq]
    exact ok

end TwoPartitionSamplingEntry


end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

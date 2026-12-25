import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrataCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
import CriticalEmbedding.Feedback.Neon2TwoPartitionSupportMembership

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

/-! ## Section 1: Degree-0 `RadialFixedMomentPacket` & `OriginalAngularAtoms` Sub-Ball Adapter -/

/-! ## Section 3: Sub-Ball Positive-Weight & Arbitrary-`OriginalAngularAtoms` Carrier Integration -/

section SubBallCarrierIntegration

/-- **Explicit-Cover Sub-Ball Carrier Oracle**:
Plugs ANY sub-ball positive weight rules `(node₀, weight₀)` and `(node₁, weight₁)` avoiding the
mixed determinant tests directly into `twoPartition_carrier_from_joint_packets_of_covers` at
`degree₀ = 0, degree₁ = 0` — ZERO `RadialFixedMomentPacket` needed from the caller! -/
theorem twoPartition_subBall_carrier_of_covers
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : CriticalEmbedding.Coefficients.RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ₀ : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε δ₀ Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {windows : MixedPriceGeometry atlas}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ : Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (J stage : ℕ) (orderPos : 1 ≤ J) (par : PhysicalFeedbackParameters n stage)
    (Cdet : {t : ℝ // 0 < t}) (α₀ : {t : ℝ // 0 < t}) (L₀ Rrow Krow value freqFee : ℝ)
    (hVal : 0 ≤ value) (hFreqFee : 0 ≤ freqFee) (hRrow : 0 ≤ Rrow) (hKrow : 0 ≤ Krow)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let T : ℝ := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    let Btrans : ℝ := twoPartitionTransitionPrice atlas windows
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∃ gain : ℝ, 0 < gain ∧
      let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
      let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
      let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
      ∃ entry > (0 : ℝ), entry ≤ 1 ∧
      ∀ (c : L → E n) (s : {u : ℝ // 0 < u}) (small : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
        (g₁ : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
        (regular : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
        (μ low : ℝ) (hμ : 0 < μ) (one : μ ≤ 1) (state : PhysicalIterationState (n := n) (M := M)),
        (PhysicalAnalyticState atlas c s blocks g₁ F μ L₀ α₀ low stage state ∧
          ∀ i z, z ∈ atlas.observationSet c s i →
            ∀ j : ℕ, 2 ≤ j → j ≤ J →
              (state.width * state.amplitude ^ (blocks stage).ε) ^ (j - 1) *
                ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks stage).grade
                  (state.width * state.amplitude ^ (blocks stage).ε) μ F state.position
                  (originalTransferDemand g₁ (installedPosition F state.position ((s : ℝ) * μ))
                    ((s : ℝ) * μ) state.amplitude) i) z‖ ≤ 1) →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s : ℝ) * μ) stage state →
        (blocks stage).ε = blockExponent stage / 2048 →
        state.amplitude ≤ entry →
      ∀ (ph : L → (ℕ ⊕ ℕ) → E n → ℝ) (wv : L → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (a_rad : ℝ) (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
            a_rad p)
          (E₀ : ReachedGaussianPartition
            (H := fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))
            (owner := own₀)
            (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx)))
            (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))) R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
            a_rad p)
          (E₁ : ReachedGaussianPartition
            (H := fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))
            (owner := own₁)
            (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx)))
            (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))) R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (order₀ p₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀) (C₀ : ℝ)
          (order₁ p₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁) (C₁ : ℝ)
          (step₀ step₁ : {u : ℝ // 0 < u})
          (w₀ w₁ : {u : ℝ // 0 < u}),
          (w₀ : ℝ) = 33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
          (w₁ : ℝ) ≤ (w₀ : ℝ) →
          E₀.PhysicalBumps R₀ w₀ → (∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val) →
          E₁.PhysicalBumps R₁ w₁ →
          (coarseWin₁ : ∀ j : ↥E₁.labels,
            Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
            (site.chart (own₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
              site.window (own₁ j.val)) →
          ∀ (rate₀ rate₁ : ℝ),
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds a_rad rate₀ value) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds a_rad rate₁ value) →
          (∀ i : ↥E₀.labels, ∀ Z ⊆ (R₀ i.val).packet.window, (R₀ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₁.labels, ∀ Z ⊆ (R₁ i.val).packet.window, (R₁ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R₀ i.val).normal met J (R₀ i.val).packet.window w₀ Rrow Krow) →
          (∀ i : ↥E₁.labels, PurchasedNormalRowBounds (R₁ i.val).normal met J (R₁ i.val).packet.window w₀ Rrow Krow) →
          (∀ o : L, tsupport (atlas.part o) ⊆ windows.window o) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
          let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
          let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
          let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
          let Node := Bank₀ ⊕ Bank₁
          let centers : Node → E n := Sum.elim
            (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
            (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
          let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun k => own₁ k.1.val)
          let anchorM : Node → M := Sum.elim (fun a => a.1.val) (fun k => k.1.val)
          let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
            a_rad (anchorM a) :=
            fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
          let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
            fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
          let ticketOf : ∀ a : Node, Fin (roomOf a).packet.count :=
            fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
          let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
            fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
          let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
            fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
          let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
          let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticketOf a)
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
          let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
            fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
          let chartRead := fun a k => if a = k then idv else
            if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
          let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
            fun t : radialMomentBody (arityOf k) => chartRead a k
              (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
            else fun _ => 0
          let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
          let waveB := fun t : Bool => if t then state.amplitude ^ (blockExponent stage + 2 * par.β)
            else state.amplitude ^ blockExponent stage
          let cmpA := (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose
          let halo := twoPartitionEnlargedSpan n cmpA C_hit *
            state.amplitude ^ (blockExponent stage / 2 - par.β)
          let R_hit := C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)
          let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
          ∀ (node₀ : ∀ v : Sites₀, Fin slots₀ → radialMomentBody (arity₀ v.1))
            (weight₀ : ∀ v : Sites₀, Fin slots₀ → ℝ)
            (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
            (node₁ : ∀ v : Sites₁, Fin slots₁ → radialMomentBody (arity₁ v.1))
            (weight₁ : ∀ v : Sites₁, Fin slots₁ → ℝ)
            (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1),
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2
              | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
              (some sg, letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
                let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
                gain * state.amplitude ^ par.detLoss <
                  |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                    (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|) →
            ∀ (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
              let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let d₁ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
              let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
              let packets₀ := fun v : Sites₀ =>
                radialFixedMomentPacket_of_subBall_weights hslots₀ (node₀ v) (weight₀ v) (hpos₀ v) (htot₀ v)
              let packets₁ := fun v : Sites₁ =>
                radialFixedMomentPacket_of_subBall_weights hslots₁ (node₁ v) (weight₁ v) (hpos₁ v) (htot₁ v)
              let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
              let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
              let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
              let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
              let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
              let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
                fun k => Finsupp.single (.inr k.val) 1⟩
              let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
              let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
              let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
              let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
              let ticket₀ : Bank₀ ≃ Fin U₀.weight.count :=
                { toFun := fun a => Fintype.equivFin lay₀ ⟨⟨a.1, Fintype.equivFin (E₀.chargedGridIndex R₀ a.1 step₀) a.2.1⟩, 0, a.2.2⟩
                  invFun := fun l =>
                    let q := (Fintype.equivFin lay₀).symm l
                    ⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩
                  left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₀).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₀.chargedGridIndex R₀ q.1.1 step₀) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; simp [index₀]
                    simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
              let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
                { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (E₁.chargedGridIndex R₁ a.1 step₁) a.2.1⟩, 0, a.2.2⟩
                  invFun := fun l =>
                    let q := (Fintype.equivFin lay₁).symm l
                    ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
                  left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₁).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₁.chargedGridIndex R₁ q.1.1 step₁) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; simp [index₁]
                    simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
              ∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
                (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
                (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val),
                let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
                let phase := twoPartitionPhaseRegister src₀ phase₁ other
                let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
                let installed := site.withMaterialPhases phase waves
                ∀ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
                  E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ →
                  E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ →
                  (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))) →
                  (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))) →
                  (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a)) ∧ ‖(src₀ a).frequency‖ ≤ value) →
                  (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k)) ∧ ‖(src₁ k).frequency‖ ≤ value) →
                  ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
                    (physicalGridSourceBody atlas c s origins d₀ o idx).Nonempty →
                    2 * materialGridRadius n d₀ ≤ atlas.radius →
                    let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let center := nativeGridCenter (origins o) d₀ idx
                    ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
                      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                      let Δ := state.amplitude ^ par.detLoss / (Cdet : ℝ)
                      Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                        (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
                      (m.support ⊆ pal₀ →
                        Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                          (materialGridRadius n d₀) (blockExponent stage) Δ)) := by
  intro T Btrans C_hit
  have hPack :=
    twoPartition_carrier_from_joint_packets_of_covers rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  apply Exists.elim hPack; intro A hP1
  apply Exists.elim hP1.2; intro P_row hP2
  apply Exists.elim hP2.2; intro gain hP3
  apply Exists.elim hP3.2; intro entry hP4
  have hCore := hP4.2.2
  refine ⟨A, hP1.1, P_row, hP2.1, gain, hP3.1, ?_⟩
  intro cost rates budget
  refine ⟨entry, hP4.1, hP4.2.1, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    a_rad own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ slots₀ hslots₀ C₀ order₁ p₁ slots₁ hslots₁ C₁
    step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    rate₀ rate₁ early₀ early₁ joint₀ joint₁ rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone
    node₀ weight₀ hpos₀ htot₀ node₁ weight₁ hpos₁ htot₁ draw hAvoid other later d₀ d₁
    index₀ index₁ packets₀ packets₁
  exact hCore c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv
    a_rad own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ 0 slots₀ C₀ order₁ p₁ 0 slots₁ C₁
    step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    rate₀ rate₁ early₀ early₁ joint₀ joint₁ rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁
    packets₀ packets₁ hAvoid other later

/-- **End-to-End Sub-Ball `OriginalAngularAtoms` Carrier Oracle**:
Accepts ANY `OriginalAngularAtoms` families `(atoms₀, atoms₁)` whose points are
`radialMomentCommonRead ... ∘ node₀` and `radialMomentCommonRead ... ∘ node₁` (where `(node₀, node₁)`
avoid the mixed determinant tests — e.g. from `exists_twoPartition_open_strata_nodes`!), with
**ZERO `RadialFixedMomentPacket` required**, and directly delivers `(phase, cover₀, cover₁)` plus
BOTH uniform fine (`blockExponent stage + 2 * par.β`) and Band-0 coarse (`blockExponent stage`)
`MaterialGridCarrierSource` for `U₀ = originalSiteLatticeWeight atoms₀ ...` and
`P₀ = originalSiteLatticeWeight atoms₁ ...`! -/
theorem twoPartition_subBall_carrier_of_atoms
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : CriticalEmbedding.Coefficients.RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ₀ : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε δ₀ Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {windows : MixedPriceGeometry atlas}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ : Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (J stage : ℕ) (orderPos : 1 ≤ J) (par : PhysicalFeedbackParameters n stage)
    (Cdet : {t : ℝ // 0 < t}) (α₀ : {t : ℝ // 0 < t}) (L₀ Rrow Krow value freqFee : ℝ)
    (hVal : 0 ≤ value) (hFreqFee : 0 ≤ freqFee) (hRrow : 0 ≤ Rrow) (hKrow : 0 ≤ Krow)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let T : ℝ := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    let Btrans : ℝ := twoPartitionTransitionPrice atlas windows
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∃ gain : ℝ, 0 < gain ∧
      let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
      let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
      let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
      ∃ entry > (0 : ℝ), entry ≤ 1 ∧
      ∀ (c : L → E n) (s : {u : ℝ // 0 < u}) (small : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
        (g₁ : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
        (regular : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
        (μ low : ℝ) (hμ : 0 < μ) (one : μ ≤ 1) (state : PhysicalIterationState (n := n) (M := M)),
        (PhysicalAnalyticState atlas c s blocks g₁ F μ L₀ α₀ low stage state ∧
          ∀ i z, z ∈ atlas.observationSet c s i →
            ∀ j : ℕ, 2 ≤ j → j ≤ J →
              (state.width * state.amplitude ^ (blocks stage).ε) ^ (j - 1) *
                ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks stage).grade
                  (state.width * state.amplitude ^ (blocks stage).ε) μ F state.position
                  (originalTransferDemand g₁ (installedPosition F state.position ((s : ℝ) * μ))
                    ((s : ℝ) * μ) state.amplitude) i) z‖ ≤ 1) →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s : ℝ) * μ) stage state →
        (blocks stage).ε = blockExponent stage / 2048 →
        state.amplitude ≤ entry →
      ∀ (ph : L → (ℕ ⊕ ℕ) → E n → ℝ) (wv : L → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₀ : ReachedGaussianPartition
            (H := fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))
            (owner := own₀)
            (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx)))
            (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))) R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₁ : ReachedGaussianPartition
            (H := fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))
            (owner := own₁)
            (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx)))
            (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
              (originalCutoffBody atlas chart idx))) R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (order₀ p₀ N₀ sheets₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀) (C₀ : ℝ)
          (order₁ p₁ N₁ sheets₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁) (C₁ : ℝ)
          (step₀ step₁ : {u : ℝ // 0 < u}),
          (step₀ : ℝ) = Real.sqrt (state.amplitude ^ blockExponent stage) * state.amplitude ^ par.β →
          (step₁ : ℝ) = Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)) * state.amplitude ^ par.β →
        ∀ (w₀ w₁ : {u : ℝ // 0 < u}),
          (w₀ : ℝ) = 33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
          (w₁ : ℝ) ≤ (w₀ : ℝ) →
          Real.sqrt (state.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ) →
          Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ) →
          E₀.PhysicalBumps R₀ w₀ → (∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val) →
          E₁.PhysicalBumps R₁ w₁ →
          (coarseWin₁ : ∀ j : ↥E₁.labels,
            Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
            (site.chart (own₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
              site.window (own₁ j.val)) →
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
          (∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n) →
          (∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n) →
          ∀ (rate₀ rate₁ : ℝ), 0 < rate₀ → 0 < rate₁ →
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₀ value) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₁ value) →
          (∀ i : ↥E₀.labels, ∀ Z ⊆ (R₀ i.val).packet.window, (R₀ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₁.labels, ∀ Z ⊆ (R₁ i.val).packet.window, (R₁ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R₀ i.val).normal met J (R₀ i.val).packet.window w₀ Rrow Krow) →
          (∀ i : ↥E₁.labels, PurchasedNormalRowBounds (R₁ i.val).normal met J (R₁ i.val).packet.window w₀ Rrow Krow) →
          (∀ i a, E₀.admitsBand R₀ order₀ par (blockExponent stage) state.amplitude i a) →
          (∀ i a, E₁.admitsBand R₁ order₁ par (blockExponent stage + 2 * par.β) state.amplitude i a) →
          (∀ o : L, tsupport (atlas.part o) ⊆ windows.window o) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
          let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
          let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
          let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
          let Node := Bank₀ ⊕ Bank₁
          let centers : Node → E n := Sum.elim
            (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
            (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
          let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun k => own₁ k.1.val)
          let anchorM : Node → M := Sum.elim (fun a => a.1.val) (fun k => k.1.val)
          let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) (anchorM a) :=
            fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
          let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
            fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
          let ticketOf : ∀ a : Node, Fin (roomOf a).packet.count :=
            fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
          let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
            fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
          let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
            fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
          let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
          let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticketOf a)
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
          let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
            fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
          let chartRead := fun a k => if a = k then idv else
            if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
          let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
            fun t : radialMomentBody (arityOf k) => chartRead a k
              (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
            else fun _ => 0
          let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
          let waveB := fun t : Bool => if t then state.amplitude ^ (blockExponent stage + 2 * par.β)
            else state.amplitude ^ blockExponent stage
          let cmpA := (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose
          let halo := twoPartitionEnlargedSpan n cmpA C_hit *
            state.amplitude ^ (blockExponent stage / 2 - par.β)
          let R_hit := C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)
          let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
          let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
          let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
          ∀ (node₀ : ∀ v : Sites₀, Fin slots₀ → radialMomentBody (arity₀ v.1))
            (node₁ : ∀ v : Sites₁, Fin slots₁ → radialMomentBody (arity₁ v.1))
            (atoms₀ : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀)) →
              OriginalAngularAtoms (E₀.gaussian R₀ order₀ i).law₀)
            (atoms₁ : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
              OriginalAngularAtoms (E₁.gaussian R₁ order₁ i).law₀)
            (hCount₀ : ∀ i l, (atoms₀ i l).count = slots₀)
            (hCount₁ : ∀ i l, (atoms₁ i l).count = slots₁)
            (hPoint₀ : ∀ i l (j : Fin slots₀), (atoms₀ i l).point (Fin.cast (hCount₀ i l).symm j) =
              radialMomentCommonRead (R₀ i.val).packet.sheet (R₀ i.val).packet.arity (arity₀ i) (shape₀ i)
                (node₀ ⟨i, index₀ i l⟩ j))
            (hPoint₁ : ∀ i l (j : Fin slots₁), (atoms₁ i l).point (Fin.cast (hCount₁ i l).symm j) =
              radialMomentCommonRead (R₁ i.val).packet.sheet (R₁ i.val).packet.arity (arity₁ i) (shape₁ i)
                (node₁ ⟨i, index₁ i l⟩ j)),
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2
              | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
              (some sg, letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
                let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
                gain * state.amplitude ^ par.detLoss <
                  |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                    (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|) →
            ∀ (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
              let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let d₁ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
              let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
              let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
              let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
                fun k => Finsupp.single (.inr k.val) 1⟩
              ∃ (phase : (ℕ ⊕ ℕ) → M → ℝ),
                let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
                let installed := site.withMaterialPhases phase waves
                ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
                  ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
                    (physicalGridSourceBody atlas c s origins d₀ o idx).Nonempty →
                    2 * materialGridRadius n d₀ ≤ atlas.radius →
                    let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let center := nativeGridCenter (origins o) d₀ idx
                    ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
                      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                      let Δ := state.amplitude ^ par.detLoss / (Cdet : ℝ)
                      Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                        (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
                      (m.support ⊆ pal₀ →
                        Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                          (materialGridRadius n d₀) (blockExponent stage) Δ)) := by
  intro T Btrans C_hit
  have hPack :=
    twoPartition_carrier_from_joint_packets rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  apply Exists.elim hPack; intro A hP1
  apply Exists.elim hP1.2; intro P_row hP2
  apply Exists.elim hP2.2; intro gain hP3
  apply Exists.elim hP3.2; intro entry hP4
  have hCore := hP4.2.2
  refine ⟨A, hP1.1, P_row, hP2.1, gain, hP3.1, ?_⟩
  intro cost rates budget
  refine ⟨entry, hP4.1, hP4.2.1, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ N₀ sheets₀ slots₀ hslots₀ C₀
    order₁ p₁ N₁ sheets₁ slots₁ hslots₁ C₁ step₀ step₁ spacing₀ spacing₁
    w₀ w₁ width₀ hwLe within₀ within₁ bumps₀ wide₀ bumps₁ coarseWin₁
    count₀ count₁ cut₀ cut₁ rate₀ rate₁ hRate₀ hRate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ adm₀ adm₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone index₀ index₁
    node₀ node₁ atoms₀ atoms₁ hCount₀ hCount₁ hPoint₀ hPoint₁ draw hAvoid other later d₀ d₁ prim₀ prim₁
  let HCore : L → Type _ := fun idx => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
    weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
    (originalCutoffBody atlas chart idx)
  have hPack₀ (v : Sites₀) :
      ∃ P : RadialFixedMomentPacket (arity₀ v.1) 0 slots₀,
        P.rule.node = node₀ v ∧
        E₀.radialSiteMomentAtoms R₀ order₀ v.1 (arity₀ v.1) (shape₀ v.1) P =
          atoms₀ v.1 (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀) v.2) := by
    refine radialSiteMomentAtoms_eq_of_subBall_atoms (Hh := HCore) R₀ E₀ order₀ v.1 (arity₀ v.1) (shape₀ v.1)
      hslots₀ (node₀ v) (atoms₀ v.1 (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀) v.2))
      (hCount₀ v.1 _) (fun j => ?_)
    have hIdx : index₀ v.1 (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀) v.2) = v.2 :=
      (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀)).symm_apply_apply v.2
    exact (hPoint₀ v.1 (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀) v.2) j).trans
      (congrArg (fun x => radialMomentCommonRead (R₀ v.1.val).packet.sheet (R₀ v.1.val).packet.arity (arity₀ v.1) (shape₀ v.1) (node₀ ⟨v.1, x⟩ j)) hIdx)
  have hPack₁ (v : Sites₁) :
      ∃ P : RadialFixedMomentPacket (arity₁ v.1) 0 slots₁,
        P.rule.node = node₁ v ∧
        E₁.radialSiteMomentAtoms R₁ order₁ v.1 (arity₁ v.1) (shape₁ v.1) P =
          atoms₁ v.1 (Fintype.equivFin (E₁.chargedGridIndex R₁ v.1 step₁) v.2) := by
    refine radialSiteMomentAtoms_eq_of_subBall_atoms (Hh := HCore) R₁ E₁ order₁ v.1 (arity₁ v.1) (shape₁ v.1)
      hslots₁ (node₁ v) (atoms₁ v.1 (Fintype.equivFin (E₁.chargedGridIndex R₁ v.1 step₁) v.2))
      (hCount₁ v.1 _) (fun j => ?_)
    have hIdx : index₁ v.1 (Fintype.equivFin (E₁.chargedGridIndex R₁ v.1 step₁) v.2) = v.2 :=
      (Fintype.equivFin (E₁.chargedGridIndex R₁ v.1 step₁)).symm_apply_apply v.2
    exact (hPoint₁ v.1 (Fintype.equivFin (E₁.chargedGridIndex R₁ v.1 step₁) v.2) j).trans
      (congrArg (fun x => radialMomentCommonRead (R₁ v.1.val).packet.sheet (R₁ v.1.val).packet.arity (arity₁ v.1) (shape₁ v.1) (node₁ ⟨v.1, x⟩ j)) hIdx)
  choose packets₀ hNode₀ hAt₀ using hPack₀
  choose packets₁ hNode₁ hAt₁ using hPack₁
  have hDrawEq (a : Node) :
      (match a with
        | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
        | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2) = draw a := by
    cases a with
    | inl a => exact congrFun (hNode₀ ⟨a.1, a.2.1⟩) a.2.2
    | inr b => exact congrFun (hNode₁ ⟨b.1, b.2.1⟩) b.2.2
  have hAvoid' :
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
        (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
          let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
          gain * state.amplitude ^ par.detLoss <
            |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
              (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) •
                rf a k (match k with
                  | .inl k => (packets₀ ⟨k.1, k.2.1⟩).rule.node k.2.2
                  | .inr k => (packets₁ ⟨k.1, k.2.1⟩).rule.node k.2.2))).det| := by
    intro sg letters hTest
    simpa only [hDrawEq] using hAvoid sg letters hTest
  have hRes := hCore c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ N₀ sheets₀ 0 slots₀ C₀
    order₁ p₁ N₁ sheets₁ 0 slots₁ C₁ step₀ step₁ spacing₀ spacing₁
    w₀ w₁ width₀ hwLe within₀ within₁ bumps₀ wide₀ bumps₁ coarseWin₁
    count₀ count₁ cut₀ cut₁ rate₀ rate₁ hRate₀ hRate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ adm₀ adm₁ carried arity₀ shape₀ arity₁ shape₁
    packets₀ packets₁ hAvoid' other later
  have hAtomsEq₀ :
      (fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)) = atoms₀ := by
    funext i l
    exact (hAt₀ ⟨i, index₀ i l⟩).trans
      (congrArg (atoms₀ i) ((Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).apply_symm_apply l))
  have hAtomsEq₁ :
      (fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)) = atoms₁ := by
    funext i l
    exact (hAt₁ ⟨i, index₁ i l⟩).trans
      (congrArg (atoms₁ i) ((Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).apply_symm_apply l))
  let Goal (at₀ : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀)) →
        OriginalAngularAtoms (E₀.gaussian R₀ order₀ i).law₀)
      (at₁ : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
        OriginalAngularAtoms (E₁.gaussian R₁ order₁ i).law₀) : Prop :=
    let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight at₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight at₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
      fun k => Finsupp.single (.inr k.val) 1⟩
    ∃ (phase : (ℕ ⊕ ℕ) → M → ℝ),
      let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
      let installed := site.withMaterialPhases phase waves
      ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
        ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
          (physicalGridSourceBody atlas c s origins d₀ o idx).Nonempty →
          2 * materialGridRadius n d₀ ≤ atlas.radius →
          let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
          let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
          let center := nativeGridCenter (origins o) d₀ idx
          ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
            (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            let Δ := state.amplitude ^ par.detLoss / (Cdet : ℝ)
            Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget
              J o m center (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
            (m.support ⊆ pal₀ →
              Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget
                J o m center (materialGridRadius n d₀) (blockExponent stage) Δ))
  exact Eq.mp (congrArg₂ Goal hAtomsEq₀ hAtomsEq₁) hRes

end SubBallCarrierIntegration

end CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

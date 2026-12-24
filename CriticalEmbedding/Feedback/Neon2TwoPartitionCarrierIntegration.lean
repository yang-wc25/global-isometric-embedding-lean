import CriticalEmbedding.Feedback.Neon2TwoPartitionJointPackets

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

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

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
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

section FourStageCarrierOracle

/-- **End-to-End Two-Partition Carrier Oracle from Joint-LLL Packets (Enlarged 1-Hop / 2-Hop Windows)**:
Convenience existential wrapper around `twoPartition_carrier_from_joint_packets_of_covers` that builds
`(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` internally via `charged_sitewise_native_velocities_with_center_radius`. -/
theorem twoPartition_carrier_from_joint_packets
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ₀ : ℝ}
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
      ∃ entry > 0, entry ≤ 1 ∧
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
          (order₀ p₀ N₀ sheets₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
          (order₁ p₁ N₁ sheets₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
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
          ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
            (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
              | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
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
              let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
              let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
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
  classical
  intro T Btrans C_hit
  obtain ⟨A, hA, P₀, hP, gain, hGain, entry, hEpos, hEone, hCore⟩ :=
    twoPartition_carrier_from_joint_packets_of_covers rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  refine ⟨A, hA, P₀, hP, gain, hGain, entry, hEpos, hEone, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ N₀ sheets₀ degree₀ slots₀ C₀
    order₁ p₁ N₁ sheets₁ degree₁ slots₁ C₁ step₀ step₁ spacing₀ spacing₁
    w₀ w₁ width₀ hwLe within₀ within₁ bumps₀ wide₀ bumps₁ coarseWin₁
    count₀ count₁ cut₀ cut₁ rate₀ rate₁ hRate₀ hRate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ adm₀ adm₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone
    packets₀ packets₁ draw hAvoid other later d₀ d₁ index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀
  have hAmp1 : state.amplitude ≤ 1 := hAmp.trans hEone
  obtain ⟨rawCov₀, _, _, src₀, layoutRaw₀, smallBody₀, rows₀⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ order₀ p₀ N₀ sheets₀ slots₀ C₀ par
      (Or.inl rfl) hAmp1 step₀ spacing₀ w₀ within₀ bumps₀ small count₀ cut₀ rate₀ value hRate₀
      early₀ adm₀ atoms₀ (fun _ _ => le_rfl) other later
  obtain ⟨rawCov₁, _, _, src₁, layoutRaw₁, smallBody₁, rows₁⟩ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ order₁ p₁ N₁ sheets₁ slots₁ C₁ par
      (Or.inr rfl) hAmp1 step₁ spacing₁ w₁ within₁ bumps₁ small count₁ cut₁ rate₁ value hRate₁
      early₁ adm₁ atoms₁ (fun _ _ => le_rfl) other later
  let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
  let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
  let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
  let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
  have hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
  let phase := twoPartitionPhaseRegister src₀ phase₁ other
  let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
  let installed := site.withMaterialPhases phase waves
  let cover₀ : MixedPrimaryCover installed U₀ :=
    ⟨rawCov₀.source, rawCov₀.body, rawCov₀.primary, rawCov₀.closed, rawCov₀.realBody, rawCov₀.imagBody,
      rawCov₀.label, rawCov₀.countRate, rawCov₀.loss, rawCov₀.count⟩
  let cover₁ : MixedPrimaryCover installed P₀ :=
    ⟨rawCov₁.source, rawCov₁.body, fun k => .inr k.val, rawCov₁.closed, rawCov₁.realBody, rawCov₁.imagBody,
      fun _ => Or.inl rfl, rawCov₁.countRate, rawCov₁.loss, rawCov₁.count⟩
  refine ⟨phase, cover₀, cover₁, ?_⟩
  have hSmall₀ (u : Fin U₀.weight.count) :
      cover₀.body u ⊆ Metric.closedBall (src₀ u).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) := by
    rw [(rows₀ u).2.2.1]; exact smallBody₀ u
  have hSmall₁ (k : Fin P₀.weight.count) :
      cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) := by
    rw [(rows₁ k).2.2.1]; exact smallBody₁ k
  exact hCore c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv
    ((r / 2) * state.amplitude ^ par.β) own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁
    step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ rate₀ rate₁ early₀ early₁
    joint₀ joint₁ rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁ packets₀ packets₁ hAvoid
    other later src₀ src₁ hSrc₁ cover₀ cover₁ layoutRaw₀ layoutRaw₁ hSmall₀ hSmall₁
    (fun u => ⟨(rows₀ u).2.2.1, (rows₀ u).2.2.2.2.1⟩)
    (fun k => ⟨(rows₁ k).2.2.1, (rows₁ k).2.2.2.2.1⟩)

/-- **Simultaneous Four-Stage Carrier Corollary**:
Given a coarse Band-0 carrier oracle (`exp₀` at arbitrary high order `J₀`, e.g. `max order_t (J₂ + 3 + depth)`)
and a uniform fine carrier oracle (`exp₀ + 2 * β` at order `J₁`, covering ALL words in `pal₀ ∪ pal₁`
including pure-left words in Stage 2!), simultaneously supplies `MaterialGridCarrierSource` for ALL FOUR
two-scale quartic stages:
- Stage `0` (`selectedReturnWordSet pal₀ 2 mask f₀`) at **`exp₀`**,
- Stage `1` (`selectedReturnWordSet pal₀ 3 mask f₁`) at **`exp₀`**,
- Cross-stage `R` (`selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask fR`) at **`exp₀ + 2 * β`**,
- Stage `2` `U_4` (`selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask f₂`) at **`exp₀ + 2 * β`**!
Polymorphic in `pal₀, pal₁` so it supports both standard `nativeGridPaletteWindow` and enlarged 1-hop / 2-hop palettes. -/
theorem twoPartition_all_four_stages_carrier_sources
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates₀ rates₁ : MixedInverseRates) (budget₀ budget₁ : MaterialGridKernelCosts) (J₀ J₁ : ℕ)
    (o : L) (center : E n) (rad exp₀ β Δ₀ Δ₁ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ)) (mask : Set (E n))
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁))
    (f₀ f₁ fR f₂ : E n → E n → E n → ((ℕ ⊕ ℕ) →₀ ℤ) →₀ ℂ) :
    (∀ m ∈ selectedReturnWordSet pal₀ 2 mask f₀, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet pal₀ 3 mask f₁, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask fR, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask f₂, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2

/-- **Driven-Closure Four-Stage Carrier Dispatcher (`live_L` + `live_both`, Order Ladder `J₀/J₁/J_R/J₂ ≤ J_max`,
Kernel-Stabilized `rawRates`)**:
Turns ONE `(oracleCoarse, oracleFine)` pair at `(rates, budget, J_max)` directly into the exact four
stage-specific carrier oracles consumed by `Neon2TwoBandDrivenClosure.physicalQuarticPacketSolve_of_twoBand_enlarged_driven`:
- `hstable`: `MaterialGridKernelCosts.rates basis rawRates = rawRates`,
- Stage `0` (`G₀`): `live_L`, `rawRates`, `budget`, order `J₀`, exponent `exp₀`, degree `2`,
- Stage `1` (`G₁`): `live_L`, `rawRates`, `budget`, order `J₁`, exponent `exp₀`, degree `3`,
- Cross-Stage (`A_R`): `live_both`, `rawRates`, `budget`, order `J_R`, exponent `exp₀ + 2 * β`, degree `3`,
- Stage `2` (`G₂`): `live_both`, `rawRates`, `budget`, order `J₂`, exponent `exp₀ + 2 * β`, degree `4`! -/
theorem twoPartition_four_stage_driven_oracles
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (φ_L φ_both : (ℕ ⊕ ℕ) → M → ℝ) (w_L w_both : (ℕ ⊕ ℕ) → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    (J_max J₀ J₁ J_R J₂ : ℕ) (hJ₀ : J₀ ≤ J_max) (hJ₁ : J₁ ≤ J_max) (hJ_R : J_R ≤ J_max) (hJ₂ : J₂ ≤ J_max)
    (o : L) (center : E n) (rad exp₀ β Δ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ))
    (hLeftAgree : ∀ l ∈ pal₀, φ_both l = φ_L l ∧ w_both l = w_L l)
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad exp₀ Δ))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad (exp₀ + 2 * β) Δ)) :
    let rawRates := MaterialGridKernelCosts.rates basis rates
    let live_L := site.withMaterialPhases φ_L w_L
    let live_both := site.withMaterialPhases φ_both w_both
    MaterialGridKernelCosts.rates basis rawRates = rawRates ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 2 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₀ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₁ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J_R o m center rad (exp₀ + 2 * β) Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J₂ o m center rad (exp₀ + 2 * β) Δ)) := by
  refine ⟨materialGridKernelCosts_rates_idempotent basis rates, ?_, ?_, ?_, ?_⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₀ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₁ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_lower_order hJ_R (materialGridCarrierSource_kernelRates src)⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS hM h2
    exact ⟨materialGridCarrierSource_lower_order hJ₂ (materialGridCarrierSource_kernelRates src)⟩

end FourStageCarrierOracle


end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrata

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
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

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
  classical
  intro T Btrans C_hit
  obtain ⟨A, hA, P_row, hP, gain, hGain, entry, hEpos, hEone, hCore⟩ :=
    twoPartition_carrier_from_joint_packets_of_covers rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  refine ⟨A, hA, P_row, hP, gain, hGain, entry, hEpos, hEone, ?_⟩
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
  classical
  intro T Btrans C_hit
  obtain ⟨A, hA, P_row, hP, gain, hGain, entry, hEpos, hEone, hCore⟩ :=
    twoPartition_carrier_from_joint_packets rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  refine ⟨A, hA, P_row, hP, gain, hGain, entry, hEpos, hEone, ?_⟩
  let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
  let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P_row * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
  let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ N₀ sheets₀ slots₀ hslots₀ C₀
    order₁ p₁ N₁ sheets₁ slots₁ hslots₁ C₁ step₀ step₁ spacing₀ spacing₁
    w₀ w₁ width₀ hwLe within₀ within₁ bumps₀ wide₀ bumps₁ coarseWin₁
    count₀ count₁ cut₀ cut₁ rate₀ rate₁ hRate₀ hRate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ adm₀ adm₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone index₀ index₁
    node₀ node₁ atoms₀ atoms₁ hCount₀ hCount₁ hPoint₀ hPoint₁ draw hAvoid other later d₀ d₁ prim₀ prim₁
  have hPack₀ (v : Sites₀) :
      ∃ P : RadialFixedMomentPacket (arity₀ v.1) 0 slots₀,
        P.rule.node = node₀ v ∧
        E₀.radialSiteMomentAtoms R₀ order₀ v.1 (arity₀ v.1) (shape₀ v.1) P =
          atoms₀ v.1 (Fintype.equivFin (E₀.chargedGridIndex R₀ v.1 step₀) v.2) := by
    refine radialSiteMomentAtoms_eq_of_subBall_atoms R₀ E₀ order₀ v.1 (arity₀ v.1) (shape₀ v.1)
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
    refine radialSiteMomentAtoms_eq_of_subBall_atoms R₁ E₁ order₁ v.1 (arity₁ v.1) (shape₁ v.1)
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

/-! ## Section 4: Transport-Primary Palette Inclusion & Carrier Transfer -/

section TransportPaletteTransfer

/-- General palette inclusion under primary-preserving body inclusion: transfers carrier oracles
directly to transport-upgraded primaries `(U_tr, P_tr)` sharing the same installed site! -/
theorem fourierCellPrimaryPalette_subset_of_body_subset
    {n : ℕ} {L M κ : Type*} [Fintype L] [DecidableEq L] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite κ L n M)
    {U_tr U₀ : MixedPhysicalWeight κ n M}
    (cover_tr : MixedPrimaryCover installed U_tr)
    (cover₀ : MixedPrimaryCover installed U₀)
    (φ : Fin U_tr.weight.count → Fin U₀.weight.count)
    (hPrim : ∀ a, cover_tr.primary a = cover₀.primary (φ a))
    (hBody : ∀ a, (installed.chart (cover_tr.source a)).symm '' cover_tr.body a ⊆
      (installed.chart (cover₀.source (φ a))).symm '' cover₀.body (φ a))
    (o : L) (O : Set (E n)) :
    fourierCellPrimaryPalette installed U_tr cover_tr o O ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o O := by
  classical
  intro l hl
  unfold fourierCellPrimaryPalette at hl ⊢
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨_, z, hz, hHit⟩ := Finset.mem_filter.mp ha
  rw [hPrim a]
  exact Finset.mem_image.mpr ⟨φ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hBody a hHit⟩, rfl⟩

/-- Same-count special case of `fourierCellPrimaryPalette_subset_of_body_subset` when transport
upgrading preserves every letter's `(source, primary)` and shrinks/keeps `body`. -/
theorem fourierCellPrimaryPalette_subset_of_same_count_body_subset
    {n : ℕ} {L M κ : Type*} [Fintype L] [DecidableEq L] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite κ L n M)
    {U_tr U₀ : MixedPhysicalWeight κ n M}
    (cover_tr : MixedPrimaryCover installed U_tr)
    (cover₀ : MixedPrimaryCover installed U₀)
    (hCount : U_tr.weight.count = U₀.weight.count)
    (hSource : ∀ a, cover_tr.source a = cover₀.source (Fin.cast hCount a))
    (hPrim : ∀ a, cover_tr.primary a = cover₀.primary (Fin.cast hCount a))
    (hBody : ∀ a, cover_tr.body a ⊆ cover₀.body (Fin.cast hCount a))
    (o : L) (O : Set (E n)) :
    fourierCellPrimaryPalette installed U_tr cover_tr o O ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o O := by
  refine fourierCellPrimaryPalette_subset_of_body_subset installed cover_tr cover₀ (Fin.cast hCount) hPrim ?_ o O
  intro a
  rw [hSource a]
  exact Set.image_mono (hBody a)

/-- Zero-cost transfer of a two-partition `(oracleFine, oracleCoarse)` pair to any sub-palettes
`(pal₀' ⊆ pal₀, pal₁' ⊆ pal₁)`, ready to feed into `twoPartition_four_stage_driven_oracles`. -/
theorem twoPartition_carrier_transfer_to_subpalettes
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J : ℕ)
    (o : L) (center : E n) (rad exp₀ β Δ : ℝ)
    (pal₀ pal₁ pal₀' pal₁' : Finset (ℕ ⊕ ℕ))
    (hSub₀ : pal₀' ⊆ pal₀) (hSub₁ : pal₁' ⊆ pal₁)
    (hOracle : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad (exp₀ + 2 * β) Δ) ∧
      (m.support ⊆ pal₀ →
        Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp₀ Δ))) :
    (∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀' → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp₀ Δ)) ∧
    (∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀' ∪ pal₁' → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad (exp₀ + 2 * β) Δ)) := by
  refine ⟨?_, ?_⟩
  · intro m hS hM h2
    have hL : m.support ⊆ pal₀ := hS.trans hSub₀
    exact (hOracle m (hL.trans Finset.subset_union_left) hM h2).2 hL
  · intro m hS hM h2
    exact (hOracle m (hS.trans (Finset.union_subset_union hSub₀ hSub₁)) hM h2).1

end TransportPaletteTransfer

/-! ## Section 5: Enlarged-Window Solving-Ball Membership & Affine Phase Germ Companion -/

section SolvingBallMembership

private theorem subBall_cover_primary_eq_inl {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1) (a : Fin U.weight.count) :
    cover.primary a = Sum.inl a.val := by
  rcases cover.label a with hpos | hneg
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary a)) (hpos.symm.trans (named a))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    simp [Ne.symm hne] at h1
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary a)) (hneg.symm.trans (named a))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_cases heq : Sum.inl a.val = cover.primary a
    · simp [heq] at h1
    · simp [heq] at h1

private theorem subBall_cover_primary_eq_inr {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site P)
    (named : ∀ k, P.label k = Finsupp.single (Sum.inr k.val) 1) (k : Fin P.weight.count) :
    cover.primary k = Sum.inr k.val := by
  rcases cover.label k with hpos | hneg
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary k)) (hpos.symm.trans (named k))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    simp [Ne.symm hne] at h1
  · have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (cover.primary k)) (hneg.symm.trans (named k))
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_cases heq : Sum.inr k.val = cover.primary k
    · simp [heq] at h1
    · simp [heq] at h1

/-- **Enlarged-Window Solving-Ball Membership & Affine Phase Germ Companion**:
For every active letter `l ∈ m.support` (`m.support ⊆ pal₀ ∪ pal₁` on `twoPartitionEnlargedWindow`)
and every point `z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)`,
exposes:
- `z ∈ (site.chart o).target`,
- for Band-0 (`l = .inl u`): `(site.chart o).symm z ∈ (src₀ u).chart.source`,
  `(site.chart o).symm z ∈ site.window (src₀ u).source`,
  `(src₀ u).chart ((site.chart o).symm z) ∈ (src₀ u).body`,
  `(src₀ u).chart ((site.chart o).symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ))`,
  and exact affine phase germ `installed.phase o l =ᶠ[𝓝 z] fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center)`;
- for Band-1 (`l = .inr k`): `(site.chart o).symm z ∈ (src₁ k).chart.source`,
  `(site.chart o).symm z ∈ site.window (src₁ k).source`,
  `(src₁ k).chart ((site.chart o).symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ))`,
  and exact affine phase germ `installed.phase o l =ᶠ[𝓝 z] fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)`.

Directly discharges the germ-agreement premise of `materialGridCarrierSource_congr_germ` when
transporting carriers onto a shared global `rim.affine` phase register! -/
theorem twoPartition_enlarged_support_membership
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
      (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
      (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U₀.weight.count → ↥E₀.labels)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P₀.weight.count → ↥E₁.labels)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ) :
    let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
    let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
    ∀ (cover₀ : MixedPrimaryCover installed U₀)
      (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
      (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
      (cover₁ : MixedPrimaryCover installed P₀)
      (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
      (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
      (δ A : ℝ), 1 ≤ A →
      ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A →
      (∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ),
        (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ →
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) →
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        2 * materialGridRadius n b ≤ site.atlas.radius →
      let obs := site.chart o
      let O := twoPartitionEnlargedWindow site origins b o idx R_hit
      let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o O
      let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o O
      let c := nativeGridCenter (origins o) b idx
      ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
        ∀ z ∈ Metric.closedBall c (materialGridRadius n b),
          z ∈ obs.target ∧
          ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
              obs.symm z ∈ (src₀ u).chart.source ∧
              obs.symm z ∈ site.window (src₀ u).source ∧
              (src₀ u).chart (obs.symm z) ∈ (src₀ u).body ∧
              (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ)) ∧
              (installed.phase o l =ᶠ[𝓝 z]
                fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center))) ∨
            (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
              obs.symm z ∈ (src₁ k).chart.source ∧
              obs.symm z ∈ site.window (src₁ k).source ∧
              (src₁ k).chart (obs.symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ)) ∧
              (installed.phase o l =ᶠ[𝓝 z]
                fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center)))) := by
  classical
  intro phase₁ installed cover₀ layout₀ named₀ cover₁ layout₁ named₁ δ A hA compare carried
    origins b o idx R_hit collar mesh liveCell observation obs O pal₀ pal₁ c m hSupp l hl z hz
  have seen : z ∈ site.obs o := physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
  have visible : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  refine ⟨visible, ?_⟩
  rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
  · left
    change l ∈ ((Finset.univ : Finset (Fin U₀.weight.count)).filter (fun u =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₀.source u)).symm '' cover₀.body u)).image cover₀.primary at hl₀
    obtain ⟨u, hu, eqn⟩ := Finset.mem_image.mp hl₀
    rw [subBall_cover_primary_eq_inl cover₀ named₀ u] at eqn
    subst l
    obtain ⟨inSource, inBody, inWinOwner, germ, v, hv, nearV⟩ := twoPartition_left_enlarged_support_anchor R₀ E₀
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₀ src₀ geom₀ room₀ layout₀
      w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit collar mesh u (Finset.mem_filter.mp hu).2
      liveCell observation z hz
    obtain ⟨srcEq, _, supported⟩ := layout₀.2 u
    obtain ⟨ge, matched, cov, frequency, inMat⟩ := layout₀.1 u
    have inWinSrc : obs.symm z ∈ site.window (src₀ u).source := by
      rw [srcEq]; exact inWinOwner
    let i := room₀ u
    let own := site.chart (owner₀ i.val)
    have vTarget : v ∈ own.target := by
      have access := (src₀ u).target (inMat hv)
      simpa only [own, i, FixedGaussianMaterial.chart, srcEq] using access
    have support : own.symm v ∈ tsupport (E₀.amplitude R₀ i) :=
      supported ⟨v, hv, by simp only [own, i, FixedGaussianMaterial.chart, srcEq]⟩
    obtain ⟨_, _, inner, _, _, supports, _⟩ := bumps₀
    have used : own.symm v ∈ tsupport (materialPhysicalBump own (R₀ i.val).center w₀) := by
      rw [← supports i, ← materialSquareAmplitude_tsupport E₀.amplitudeBase i]
      exact support
    have four : dist v (R₀ i.val).center ≤ 4 * (w₀ : ℝ) := by
      have h4 := (materialPhysicalBump_support_read own (R₀ i.val).center w₀
        ((inner i).trans inter_subset_right) used).2
      rwa [own.right_inv vTarget] at h4
    have inEight : (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ i.val).center (8 * (w₀ : ℝ)) := by
      apply Metric.mem_closedBall.mpr
      have tri := dist_triangle ((src₀ u).chart (obs.symm z)) v (R₀ i.val).center
      linarith only [tri, nearV, four, mesh]
    have hEqPhase : installed.phase o (.inl u.val) = (src₀ u).extension.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inl u.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos u.isLt]
    have hGerm : installed.phase o (.inl u.val) =ᶠ[𝓝 z]
        fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center) := by
      rw [hEqPhase]
      simpa only [FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
    exact ⟨u, rfl, inSource, inWinSrc, inBody, inEight, hGerm⟩
  · right
    change l ∈ ((Finset.univ : Finset (Fin P₀.weight.count)).filter (fun k =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₁.source k)).symm '' cover₁.body k)).image cover₁.primary at hl₁
    obtain ⟨k, hk, eqn⟩ := Finset.mem_image.mp hl₁
    rw [subBall_cover_primary_eq_inr cover₁ named₁ k] at eqn
    subst l
    obtain ⟨inSource, inWide, inWinOwner, germ, _⟩ := twoPartition_right_letter_support_anchor R₁ E₁
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₁ src₁ geom₁ room₁ layout₁
      w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit collar mesh k
      (Finset.mem_filter.mp hk).2 liveCell observation z hz
    obtain ⟨ge, matched, cov, frequency, _⟩ := layout₁.1 k
    have inWinSrc : obs.symm z ∈ site.window (src₁ k).source := by
      rw [hSrc₁ k]; exact inWinOwner
    let j := room₁ k
    let wideBody := Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ))
    have wideTarget : wideBody ⊆ (src₁ k).chart.target := by
      have hsub := ((coarseWin₁ j).1.trans (R₁ j.val).packet.inDomain).trans (R₁ j.val).normal.inside
      simpa only [FixedGaussianMaterial.chart, hSrc₁ k] using hsub
    let ext := extendMaterialPhase (wideGaussianLocalPhase (src₁ k) wideBody (isCompact_closedBall _ _) wideTarget)
    have hEqPhase : installed.phase o (.inr k.val) = ext.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inr k.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos k.isLt, phase₁, twoPartitionWideBand1Phase, ext, wideBody, j]
    have hGerm : installed.phase o (.inr k.val) =ᶠ[𝓝 z]
        fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center) := by
      rw [hEqPhase]
      simpa only [ext, wideBody, j, FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
    exact ⟨k, rfl, inSource, inWinSrc, inWide, hGerm⟩

/-- Pre-state threshold wrapper for `twoPartition_enlarged_support_membership`: discharges `collar`
and `mesh` automatically from a single pre-state amplitude cap `entry > 0` depending only on
`(atlas, windows, par, C_cell_0, C_cell_1)`! -/
theorem twoPartition_enlarged_support_membership_of_span_entry
    {n stage : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ entry > 0, entry ≤ 1 ∧
      ∀ {h₀ h₁ : ℕ} {H₀ H₁ : L → Type*} {S : Type}
        [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
        (hCmpSite : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩
          (original_charged_chart_displacement_near atlas windows).choose
          (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose)
        (siteSmall : (site.scale : ℝ) ≤ 1)
        (hAmp : site.amplitude ≤ entry)
        {owner₀ owner₁ : M → L}
        {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
        {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
        {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
        {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
        {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
        (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
          (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
        (E₀ : ReachedGaussianPartition R₀)
        (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
          (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
        (E₁ : ReachedGaussianPartition R₁)
        {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
        (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
        (room₀ : Fin U₀.weight.count → ↥E₀.labels)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
        (room₁ : Fin P₀.weight.count → ↥E₁.labels)
        (w₀ w₁ : {t : ℝ // 0 < t})
        (width₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
        (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
        (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
        (bumps₁ : E₁.PhysicalBumps R₁ w₁)
        (coarseWin₁ : ∀ j : ↥E₁.labels,
          Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
          (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
            site.window (owner₁ j.val))
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
        (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ),
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∀ (cover₀ : MixedPrimaryCover installed U₀)
          (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
          (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
          (cover₁ : MixedPrimaryCover installed P₀)
          (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
          (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
          (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
          (origins : L → E n) (o : L) (idx : Fin n → ℤ),
          let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let R_hit := C_hit * site.amplitude ^ (blockExponent stage / 2 - par.β)
          (physicalGridSourceBody site.atlas site.center site.scale origins d₀ o idx).Nonempty →
          2 * materialGridRadius n d₀ ≤ site.atlas.radius →
          let obs := site.chart o
          let O := twoPartitionEnlargedWindow site origins d₀ o idx R_hit
          let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o O
          let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o O
          let c := nativeGridCenter (origins o) d₀ idx
          ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
            ∀ z ∈ Metric.closedBall c (materialGridRadius n d₀),
              z ∈ obs.target ∧
              ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
                  obs.symm z ∈ (src₀ u).chart.source ∧
                  obs.symm z ∈ site.window (src₀ u).source ∧
                  (src₀ u).chart (obs.symm z) ∈ (src₀ u).body ∧
                  (src₀ u).chart (obs.symm z) ∈ Metric.closedBall (R₀ (room₀ u).val).center (8 * (w₀ : ℝ)) ∧
                  (installed.phase o l =ᶠ[𝓝 z]
                    fun y => (src₀ u).frequency ((src₀ u).chart (obs.symm y) - (src₀ u).center))) ∨
                (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
                  obs.symm z ∈ (src₁ k).chart.source ∧
                  obs.symm z ∈ site.window (src₁ k).source ∧
                  (src₁ k).chart (obs.symm z) ∈ Metric.closedBall (R₁ (room₁ k).val).center (8 * (w₀ : ℝ)) ∧
                  (installed.phase o l =ᶠ[𝓝 z]
                    fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center)))) := by
  classical
  intro C_hit
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  let cmp := original_charged_chart_displacement_near atlas windows
  let δc := cmp.choose
  have hδc : 0 < δc := cmp.choose_spec.1
  let Ac := cmp.choose_spec.2.choose
  have hAc : 1 ≤ Ac := cmp.choose_spec.2.choose_spec.1
  obtain ⟨entry, hPos, hOne, hPaid⟩ := exists_enlarged_lattice_reference_entry_with_span par Ac δc 0 1 C_hit
    hAc hδc le_rfl one_pos hC_hit
  refine ⟨entry, hPos, hOne, ?_⟩
  intro h₀ h₁ H₀ H₁ S _ _ _ site hCmpSite siteSmall hAmp owner₀ owner₁ tensor metric
    laws₀ bodies₀ r₀ laws₁ bodies₁ r₁ R₀ E₀ R₁ E₁ U₀ P₀ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves phase₁ installed
    cover₀ layout₀ named₀ cover₁ layout₁ named₁ carried origins o idx d₀ R_hit liveCell observation
  have hBase := hPaid site.amplitude site.positive hAmp (site.scale : ℝ) site.scale.property.le siteSmall
    (blockExponent stage) (blockExponent stage) (Or.inl rfl) (Or.inl rfl)
  exact twoPartition_enlarged_support_membership R₀ E₀ R₁ E₁ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ named₀
    cover₁ layout₁ named₁ δc Ac hAc hCmpSite carried origins d₀ o idx R_hit
    hBase.2.2.1 (by rw [width₀]; exact hBase.2.2.2.1) liveCell observation

end SolvingBallMembership


end CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

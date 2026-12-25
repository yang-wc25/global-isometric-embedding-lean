import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricingFreq
import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierRates
import CriticalEmbedding.Feedback.Neon2TwoPartitionVisibility
import CriticalEmbedding.Feedback.Neon2TwoPartitionPaidJointDrift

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
set_option warn.classDefReducibility false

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
open CriticalEmbedding.Coefficients (RetainedSite)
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
open scoped AtlasParameterInstances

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
  Fintype.equivFin
  physicalLatticeSite
  physicalMaterialShapeRow

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

/-! ## Section 4: End-to-End Two-Partition Four-Stage Carrier Oracle -/

section FourStageCarrierOracle

private theorem chargedGridPhaseData_at_ticket
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (order : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (i : ↥E₀.labels) (pick : E₀.chargedGridIndex R i step)
    (s : Fin (atoms i (Fintype.equivFin (E₀.chargedGridIndex R i step) pick)).count) :
    let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms q.1 q.2).count
    let tkt : Fin (Fintype.card lay) :=
      Fintype.equivFin lay ⟨⟨i, Fintype.equivFin (E₀.chargedGridIndex R i step) pick⟩, 0, s⟩
    E₀.chargedGridPhaseData R order step d atoms tkt =
      ⟨owner i.val, physicalLatticeSite (step : ℝ) pick.2.val,
        (((E₀.gaussian R order i).menu pick.1).mark
          ((atoms i (Fintype.equivFin (E₀.chargedGridIndex R i step) pick)).point s)
          (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency⟩ := by
  intro lay tkt
  have h1 : E₀.chargedGridPhaseData R order step d atoms tkt =
      E₀.chargedGridPhaseAt R order step d atoms
        ⟨⟨i, Fintype.equivFin (E₀.chargedGridIndex R i step) pick⟩, 0, s⟩ := by
    unfold ReachedGaussianPartition.chargedGridPhaseData
    exact congrArg (E₀.chargedGridPhaseAt R order step d atoms) ((Fintype.equivFin lay).symm_apply_apply _)
  let θ := (atoms i (Fintype.equivFin (E₀.chargedGridIndex R i step) pick)).point s
  have h2 : E₀.chargedGridPhaseAt R order step d atoms
        ⟨⟨i, Fintype.equivFin (E₀.chargedGridIndex R i step) pick⟩, 0, s⟩ =
      ⟨owner i.val, physicalLatticeSite (step : ℝ) pick.2.val,
        (((E₀.gaussian R order i).menu pick.1).mark θ
          (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency⟩ := by
    unfold ReachedGaussianPartition.chargedGridPhaseAt
    dsimp only
    let fpick : E₀.chargedGridIndex R i step → L × E n × StrongDual ℝ (E n) := fun p =>
      ⟨owner i.val, physicalLatticeSite (step : ℝ) p.2.val,
        (((E₀.gaussian R order i).menu p.1).mark θ (d, physicalLatticeSite (step : ℝ) p.2.val)).frequency⟩
    exact congrArg fpick ((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm_apply_apply pick)
  exact h1.trans h2

private theorem fin_equivFin_sigma_val_congr {α : Type*} [Fintype α] {f g : α → ℕ}
    (h : f = g) (q : α) (j : Fin 1) (s : Fin (g q)) :
    (Fintype.equivFin (Σ x : α, Fin 1 × Fin (g x)) ⟨q, j, s⟩).val =
    (Fintype.equivFin (Σ x : α, Fin 1 × Fin (f x)) ⟨q, j, Fin.cast (congrFun h.symm q) s⟩).val := by
  subst h; rfl

private theorem apply_of_fin_sigma_val_eq {α β : Type*} [Fintype α] {f g : α → ℕ}
    (h : f = g) (F : Fin (Fintype.card (Σ x : α, Fin 1 × Fin (f x))) → β)
    (q : α) (j : Fin 1) (s : Fin (g q))
    (u : Fin (Fintype.card (Σ x : α, Fin 1 × Fin (f x))))
    (hVal : u.val = (Fintype.equivFin (Σ x : α, Fin 1 × Fin (g x)) ⟨q, j, s⟩).val) :
    F u = F (Fintype.equivFin (Σ x : α, Fin 1 × Fin (f x)) ⟨q, j, Fin.cast (congrFun h.symm q) s⟩) :=
  congrArg F (Fin.ext (hVal.trans (fin_equivFin_sigma_val_congr h q j s)))

private theorem norm_sub_of_comp_id_le {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {w u v : StrongDual ℝ E₁} {a b c : ℝ} (hw : w = u)
    (h : ‖u.comp (ContinuousLinearMap.id ℝ E₁) - v.comp (ContinuousLinearMap.id ℝ E₁)‖ ≤
      a * ‖ContinuousLinearMap.id ℝ E₁‖ + b * ‖ContinuousLinearMap.id ℝ E₁ - ContinuousLinearMap.id ℝ E₁‖)
    (hc : a * ‖ContinuousLinearMap.id ℝ E₁‖ ≤ c) :
    ‖w - v‖ ≤ c := by
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, sub_self, norm_zero, mul_zero, add_zero] at h
  rw [hw]
  exact h.trans hc

private theorem chargedVisibleClusterZone_congr {n : ℕ} {L M Node : Type*}
    [Fintype Node] [DecidableEq Node] [TopologicalSpace M]
    (chart : L → OpenPartialHomeomorph M (E n)) (owner : Node → L) (centers : Node → E n)
    {win₁ win₂ : Node → Set (E n)} {h₁ h₂ : ℝ} (hw : win₁ = win₂) (hh : h₁ = h₂) :
    chargedVisibleClusterZone chart owner centers win₁ h₁ =
    chargedVisibleClusterZone chart owner centers win₂ h₂ := by
  subst hw; subst hh; rfl

private theorem det_eq_of_room_eq
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ p : M, OriginalSpatialSiteRoom (h := h) site (owner p) tensor metric
      (laws (owner p)) (bodies (owner p)) r p}
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    {p₁ p₂ : M} (hp : p₁ = p₂) {y₁ y₂ : E n} (hy : y₁ = y₂)
    (hv₁ : y₁ ∈ (R p₁).packet.window) (hv₂ : y₂ ∈ (R p₂).packet.window)
    (ξ : StrongDual ℝ (E n)) :
    (materialGridCenterMatrix tensor dual basis ((R p₁).normal.row y₁)
      (twoPartitionActualKernelCoords (R p₁).packet y₁ hv₁) ξ).det =
    (materialGridCenterMatrix tensor dual basis ((R p₂).normal.row y₂)
      (twoPartitionActualKernelCoords (R p₂).packet y₂ hv₂) ξ).det := by
  subst hp; subst hy; rfl

/-- **Explicit-Cover End-to-End Two-Partition Carrier Oracle (Enlarged 1-Hop / 2-Hop Windows)**:
Given explicit `(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` and ONE joint Band-0 ⊕ Band-1 draw
`(packets₀, packets₁)` avoiding all `registeredClusterTests zone` determinant failures (as elected by
`Neon2TwoPartitionJointLLL.exists_twoPartition_charged_mixed_grid_packets`), produces BOTH:
1. Uniform fine (`x = blockExponent stage + 2 * par.β`) `MaterialGridCarrierSource` for EVERY word
   `m` supported in the enlarged union palette `pal₀ ∪ pal₁` (covering `nativeGridPaletteWindow`,
   1-hop / 2-hop Band-0 `C_cell_0 * d₀ * h^(-par.β)`, and 1-hop Band-1 `C_cell_1 * d₀`), AND
2. Band-0 coarse (`x = blockExponent stage`) `MaterialGridCarrierSource` for EVERY pure-left word
   `m` supported in `pal₀`! -/
theorem twoPartition_carrier_from_joint_packets_of_covers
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
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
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
        let HCore : L → Type _ := fun idx => nominalUnitChartCore (f := f) basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
          weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)
        ∀ (a_rad : ℝ) (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
            (constRadialLaw HCore (own₀ p)) (constRadialBody HCore (own₀ p)) a_rad p)
          (E₀ : ReachedGaussianPartition (H := HCore) (owner := own₀)
            (law := constRadialLaw HCore) (body := constRadialBody HCore) R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
            (constRadialLaw HCore (own₁ p)) (constRadialBody HCore (own₁ p)) a_rad p)
          (E₁ : ReachedGaussianPartition (H := HCore) (owner := own₁)
            (law := constRadialLaw HCore) (body := constRadialBody HCore) R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (order₀ p₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
          (order₁ p₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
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
            (constRadialLaw HCore (owner a)) (constRadialBody HCore (owner a)) a_rad (anchorM a) :=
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
              let index₀ := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))) =>
                (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm l
              let index₁ := fun (i : ↥E₁.labels) (l : Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))) =>
                (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm l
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
                  left_inv := fun ⟨i, p, s⟩ => by
                    dsimp only [index₀]
                    rw [Equiv.symm_apply_apply]
                    dsimp only
                    rw [Equiv.symm_apply_apply]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₀).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₀.chargedGridIndex R₀ q.1.1 step₀) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; dsimp only [index₀]; rw [Equiv.apply_symm_apply]; rfl
                    simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
              let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
                { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (E₁.chargedGridIndex R₁ a.1 step₁) a.2.1⟩, 0, a.2.2⟩
                  invFun := fun l =>
                    let q := (Fintype.equivFin lay₁).symm l
                    ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
                  left_inv := fun ⟨i, p, s⟩ => by
                    dsimp only [index₁]
                    rw [Equiv.symm_apply_apply]
                    dsimp only
                    rw [Equiv.symm_apply_apply]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₁).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₁.chargedGridIndex R₁ q.1.1 step₁) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; dsimp only [index₁]; rw [Equiv.apply_symm_apply]; rfl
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
                      Nonempty (MaterialGridCarrierSource (q := qFrame) installed j₀ dual basis rates budget J o m center
                        (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
                      (m.support ⊆ pal₀ →
                        Nonempty (MaterialGridCarrierSource (q := qFrame) installed j₀ dual basis rates budget J o m center
                          (materialGridRadius n d₀) (blockExponent stage) Δ)) := by
  intro T Btrans C_hit
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have hPaid0 := twoPartition_grid_carrier_from_paid_rows
    j₀ met dual basis atlas windows J 4 qFrame stage orderPos par Cdet α₀ L₀ Rrow Krow (value + 1) (by linarith only [hVal])
  apply Exists.elim hPaid0; intro A hPaid1
  have hA := hPaid1.1
  apply Exists.elim hPaid1.2; intro P₀ hPaid2
  have hP := hPaid2.1
  have carrierFromPaid := hPaid2.2
  let capDet : ℝ := 4 * (value * Btrans) + 1
  have hDet0 := twoPartition_grid_det_from_first_center (h := qFrame) j₀ met dual basis atlas windows capDet
  apply Exists.elim hDet0; intro chartFee hDet1
  have hChartFee := hDet1.1
  apply Exists.elim hDet1.2; intro rowFee hDet2
  have hRowFee := hDet2.1
  have detTransfer := hDet2.2
  let cmp := original_charged_chart_displacement_near atlas windows
  let δc := cmp.choose
  have hδc : 0 < δc := cmp.choose_spec.1
  let Ac := cmp.choose_spec.2.choose
  have hAc : 1 ≤ Ac := cmp.choose_spec.2.choose_spec.1
  have hAcNN : 0 ≤ Ac := zero_le_one.trans hAc
  have hCmp : ChargedAtlasComparisonNear atlas windows δc Ac := cmp.choose_spec.2.choose_spec.2
  have hBtrans : 1 ≤ Btrans := (twoPartitionTransitionPrice_spec atlas windows).1
  have hBtransNN : 0 ≤ Btrans := zero_le_one.trans hBtrans
  let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
  let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
  let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
  let frac : ℝ := (budget.spectralFraction j₀ dual basis rates : ℝ)
  have hFracPos : 0 < frac := (budget.spectralFraction j₀ dual basis rates).property
  let driftFee : ℝ := Krow * Rrow + 4 * (freqFee * Btrans + value * Btrans ^ 3) + 1
  have hDriftNN : 0 ≤ driftFee := by dsimp only [driftFee]; positivity
  let tol : ℝ := min 1 (min (1 / (Cdet : ℝ)) (frac / (Cdet : ℝ)))
  have hTolPos : 0 < tol := lt_min one_pos (lt_min (div_pos one_pos Cdet.property) (div_pos hFracPos Cdet.property))
  let spanVal : ℝ := twoPartitionEnlargedSpan n Ac C_hit
  have hSpanValNN : 0 ≤ spanVal := by dsimp only [spanVal, twoPartitionEnlargedSpan]; positivity
  have hSpanEntry := exists_enlarged_lattice_reference_entry_with_span par Ac δc driftFee tol C_hit
    hAc hδc hDriftNN hTolPos hC_hit
  let eSpan := hSpanEntry.choose
  have hESpanPos : 0 < eSpan := hSpanEntry.choose_spec.1
  have hESpanOne : eSpan ≤ 1 := hSpanEntry.choose_spec.2.1
  have hTransferEntry := exists_registered_cluster_transfer_entry par spanVal driftFee tol 1 hSpanValNN hDriftNN hTolPos one_pos
  let eTrans := hTransferEntry.choose
  have hETransPos : 0 < eTrans := hTransferEntry.choose_spec.1
  let eRow := originalChargedGridRowCap par Cdet
  have hERowPos : 0 < eRow := (originalChargedGridRowCap_spec par Cdet).1
  let gain : ℝ := rowFee * (chartFee * (2 / (Cdet : ℝ)) + 2 / (Cdet : ℝ))
  have hGainPos : 0 < gain := by
    have h1 : 0 < chartFee := zero_lt_one.trans_le hChartFee
    have h2 : 0 < rowFee := zero_lt_one.trans_le hRowFee
    have h3 : 0 < (Cdet : ℝ) := Cdet.property
    dsimp only [gain]; positivity
  refine ⟨A, hA, P₀, hP, gain, hGainPos, ?_⟩
  intro _ _ _
  refine ⟨min (min eSpan eRow) eTrans,
    lt_min (lt_min hESpanPos hERowPos) hETransPos,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hESpanOne, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site HCore
    a_rad own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ degree₀ slots₀ C₀
    order₁ p₁ degree₁ slots₁ C₁ step₀ step₁
    w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    rate₀ rate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone
    packets₀ packets₁ draw hAvoid other later d₀ d₁ index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀
    lay₀ lay₁ room₀ room₁ ticket₀ ticket₁ src₀ src₁ hSrc₁ phase₁ phase waves installed
    cover₀ cover₁ layout₀ layout₁ smallBody₀ smallBody₁ srcInfo₀ srcInfo₁
    origins o idx occupied seen pal₀ pal₁ center m hSupp hMass hTwo Δ
  have hAmpSpan : state.amplitude ≤ eSpan := (hAmp.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hAmpRow : state.amplitude ≤ eRow := (hAmp.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hAmpTrans : state.amplitude ≤ eTrans := hAmp.trans (min_le_right _ _)
  have hRhitNN : 0 ≤ R_hit := mul_nonneg hC_hit (Real.rpow_nonneg state.positive.le _)
  have hHaloNN : 0 ≤ halo := mul_nonneg hSpanValNN (Real.rpow_nonneg state.positive.le _)
  have hHaloRatioNN : 0 ≤ halo / (w₀ : ℝ) := div_nonneg hHaloNN w₀.property.le
  have hVis := twoPartition_visible_radial_cell_words_of_covers (H₀ := HCore) (H₁ := HCore)
    (owner₀ := own₀) (owner₁ := own₁) R₀ E₀ R₁ E₁
    order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁
    par step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    small arity₀ shape₀ arity₁ shape₁ Ac δc driftFee tol C_cell_0 C_cell_1
    hAc hδc hDriftNN hTolPos hC0 hC1 hCmp carried hAmpSpan
  have hWords := hVis.2.2 packets₀ packets₁ other later src₀ src₁ hSrc₁
    cover₀ cover₁ layout₀ layout₁ smallBody₀ smallBody₁ (fun u => (srcInfo₀ u).1) (fun k => (srcInfo₁ k).1)
  apply Exists.elim (hWords origins o idx occupied seen m hSupp hMass); intro mNode hmNode
  have hMapEq := hmNode.1
  have hNodeMem := hmNode.2.1
  have hHitNode := hmNode.2.2.1
  have hZoneEq : chargedVisibleClusterZone site.chart owner centers
      (Sum.elim (fun a => (R₀ a.1.val).packet.window) (fun k => (R₁ k.1.val).packet.window))
      (twoPartitionEnlargedSpan n Ac C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)) = zone :=
    chargedVisibleClusterZone_congr site.chart owner centers
      (funext fun x => by cases x <;> rfl) rfl
  have hZoneNode : ∀ a ∈ mNode.support, ∀ k ∈ mNode.support, k ∈ zone a :=
    fun a ha k hk => congrFun hZoneEq a ▸ hmNode.2.2.2.1 a ha k hk
  have hReg := hmNode.2.2.2.2
  apply Exists.elim (hReg hTwo); intro sg hsg
  apply Exists.elim hsg; intro ℓ hℓ
  have hTested := hℓ.1
  have hWordEq := hℓ.2.1
  have hDetAvoid := hAvoid sg ℓ (congrArg registeredClusterTests hZoneEq ▸ hTested)
  rw [hWordEq] at hDetAvoid
  apply Exists.elim hDetAvoid; intro a ha1
  have haNode := ha1.1
  apply Exists.elim ha1.2; intro visibleA hDetStrict
  let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
  let anchor : Fin U₀.weight.count ⊕ Fin P₀.weight.count := match a with
    | .inl a₀ => .inl (ticket₀ a₀)
    | .inr a₁ => .inr (ticket₁ a₁)
  have hHitAnchor : match anchor with
      | .inl u => ∃ z ∈ twoPartitionEnlargedWindow site origins d₀ o idx R_hit,
          (site.chart o).symm z ∈ (site.chart (cover₀.source u)).symm '' cover₀.body u
      | .inr k => ∃ z ∈ twoPartitionEnlargedWindow site origins d₀ o idx R_hit,
          (site.chart o).symm z ∈ (site.chart (cover₁.source k)).symm '' cover₁.body k := by
    cases a with
    | inl a₀ => exact hHitNode (.inl a₀) haNode
    | inr a₁ => exact hHitNode (.inr a₁) haNode
  have hPaidSpan := hSpanEntry.choose_spec.2.2 state.amplitude state.positive hAmpSpan (s : ℝ) s.property.le small
  have hBase := hPaidSpan (blockExponent stage) (blockExponent stage) (Or.inl rfl) (Or.inl rfl)
  have hCollar : (s : ℝ) * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) ≤ δc := hBase.2.2.1
  have hMesh : Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) := by rw [width₀]; exact hBase.2.2.2.1
  have hBoundGeom₀ (u : Fin U₀.weight.count) :
      ‖(E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ u).2.2‖ ≤ value := by
    rw [← (layout₀.1 u).2.2.2.1]; exact (srcInfo₀ u).2
  have hBoundGeom₁ (k : Fin P₀.weight.count) :
      ‖(E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ k).2.2‖ ≤ value := by
    rw [← (layout₁.1 k).2.2.2.1]; exact (srcInfo₁ k).2
  have hΔReserve : state.amplitude ^ par.detLoss ≤ (Cdet : ℝ) * Δ := by
    dsimp only [Δ]; rw [mul_div_cancel₀ _ Cdet.property.ne']
  have hRoom₀Ticket (a₀ : Bank₀) : room₀ (ticket₀ a₀) = a₀.1 :=
    congrArg (fun q : lay₀ => q.1.1) ((Fintype.equivFin lay₀).symm_apply_apply _)
  have hRoom₁Ticket (a₁ : Bank₁) : room₁ (ticket₁ a₁) = a₁.1 :=
    congrArg (fun q : lay₁ => q.1.1) ((Fintype.equivFin lay₁).symm_apply_apply _)
  let chosenChartOf : Fin U₀.weight.count ⊕ Fin P₀.weight.count →
      Σ i : L, NormalMeanChart S qFrame site.G (site.chart i) site.slope :=
    Sum.elim
      (fun u : Fin U₀.weight.count => ⟨own₀ (room₀ u).val, wholePacketChart (site := site) (R₀ (room₀ u).val).normal⟩)
      (fun k : Fin P₀.weight.count => ⟨own₁ (room₁ k).val, wholePacketChart (site := site) (R₁ (room₁ k).val).normal⟩)
  let chosenChart := chosenChartOf anchor
  let ownIdx : L := chosenChart.1
  have hOwnEq : ownIdx = owner a := by
    cases a with
    | inl a₀ =>
      exact congrArg (fun i : ↥E₀.labels => own₀ i.val) (hRoom₀Ticket a₀)
    | inr a₁ =>
      exact congrArg (fun i : ↥E₁.labels => own₁ i.val) (hRoom₁Ticket a₁)
  let N_anc : NormalMeanChart S qFrame site.G (site.chart ownIdx) site.slope := chosenChart.2
  let winOfAnc : Fin U₀.weight.count ⊕ Fin P₀.weight.count → Set (E n)
    | .inl u => (R₀ (room₀ u).val).packet.window
    | .inr k => (R₁ (room₁ k).val).packet.window
  let ctrOfAnc : Fin U₀.weight.count ⊕ Fin P₀.weight.count → E n
    | .inl u => (R₀ (room₀ u).val).center
    | .inr k => (R₁ (room₁ k).val).center
  let coordOfAnc : ∀ x : Fin U₀.weight.count ⊕ Fin P₀.weight.count,
      ∀ z, z ∈ winOfAnc x → ((chosenChartOf x).2.row z).ker ≃ₗᵢ[ℝ] E n
    | .inl u, z, hz => twoPartitionActualKernelCoords (R₀ (room₀ u).val).packet z hz
    | .inr k, z, hz => twoPartitionActualKernelCoords (R₁ (room₁ k).val).packet z hz
  have hRowAnchor : PurchasedNormalRowBounds N_anc met J (winOfAnc anchor) w₀ Rrow Krow := by
    cases a with
    | inl a₀ => exact rowBd₀ (room₀ (ticket₀ a₀))
    | inr a₁ => exact rowBd₁ (room₁ (ticket₁ a₁))
  let obs := site.chart o
  let back : E n → E n := (site.chart ownIdx : M → E n) ∘ (obs.symm : E n → M)
  let frame := N_anc.frame ∘ back
  let ident := fun _ : E n => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
  let row := physicalMaterialShapeRow j₀ site.slope (site.G ∘ (obs.symm : E n → M)) frame ident center
  let ξ := twoPartitionObservedFrequency site.chart
    (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀)
    (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) other obs center
  have hSuppBound : ∀ l ∈ m.support, match l with | .inl j => j < U₀.weight.count | .inr k => k < P₀.weight.count := by
    intro l hl
    rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
    · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
      subst l; exact u.isLt
    · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
      rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
      subst l; exact k.isLt
  have hJetsAll := twoPartition_closed_ball_phase_jets
    (H₀ := HCore) (H₁ := HCore) (owner₀ := own₀) (owner₁ := own₁)
    (laws₀ := constRadialLaw HCore) (bodies₀ := constRadialBody HCore)
    (laws₁ := constRadialLaw HCore) (bodies₁ := constRadialBody HCore)
    R₀ E₀ R₁ E₁ src₀
    (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ src₁
    (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ (fun _ => rfl)
    cover₁ layout₁ (fun _ => rfl) δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh occupied seen
    J value hBoundGeom₀ hBoundGeom₁ m hSupp
  have hNomNormOf (xVal : ℝ) (hFastX : ∀ l ∈ m.support, state.amplitude ^ xVal ≤ waves l) :
      ‖∑ l ∈ m.support, ((m l : ℝ) * (state.amplitude ^ xVal / waves l)) • ξ l‖ ≤ (4 : ℝ) * (value * T) := by
    have hCtrIn : center ∈ Metric.closedBall center (materialGridRadius n d₀) :=
      Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    have hTnn : 0 ≤ T := zero_le_one.trans (atlas.integerPacketTransitionCost_spec windows.window windows.closed windows.inside J).1
    have hPosW : 0 < state.amplitude ^ xVal := Real.rpow_pos_of_pos state.positive _
    apply (norm_sum_le _ _).trans
    calc
      ∑ l ∈ m.support, ‖((m l : ℝ) * (state.amplitude ^ xVal / waves l)) • ξ l‖
          ≤ ∑ l ∈ m.support, |(m l : ℝ)| * (value * T) := by
        apply Finset.sum_le_sum
        intro l hl
        have hfl := hFastX l hl
        have hpos := hPosW.trans_le hfl
        have hrat := (div_le_one hpos).mpr hfl
        have hξl : ‖ξ l‖ ≤ value * T := by
          have hξeq := ((hJetsAll l hl).2 center hCtrIn).1
          dsimp only at hξeq
          dsimp only [ξ]
          rw [← hξeq]
          have hb := ((hJetsAll l hl).2 center hCtrIn).2 1 le_rfl (by omega)
          have hTsite : site.atlas.integerPacketTransitionCost site.window site.closed site.inside J = T := rfl
          rw [norm_iteratedFDeriv_one, pow_one, hTsite] at hb
          exact hb
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hPosW.le hpos.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hrat) hξl (norm_nonneg _) (abs_nonneg _)
      _ = (∑ l ∈ m.support, |(m l : ℝ)|) * (value * T) := (Finset.sum_mul ..).symm
      _ ≤ (4 : ℝ) * (value * T) := mul_le_mul_of_nonneg_right hMass (mul_nonneg hVal hTnn)
  have hSeenCenter : center ∈ site.obs o :=
    physicalGrid_closedBall_observed site origins d₀ o idx occupied seen
      (Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le)
  have hTgtCenter : center ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff o) _ _ hSeenCenter
  have hCut0NN : 0 ≤ Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg d₀.property.le (div_nonneg (by norm_num) (Real.rpow_nonneg state.positive.le _)))
  have hCut1NN : 0 ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg d₁.property.le (div_nonneg (by norm_num) (Real.rpow_nonneg state.positive.le _)))
  have hRowInfo : obs.symm center ∈ site.window ownIdx ∧
      back center ∈ Metric.closedBall (ctrOfAnc anchor) (8 * (w₀ : ℝ)) ∧
      ctrOfAnc anchor ∈ Metric.closedBall (ctrOfAnc anchor) (8 * (w₀ : ℝ)) ∧
      centers a ∈ Metric.closedBall (ctrOfAnc anchor) (8 * (w₀ : ℝ)) ∧
      Metric.closedBall (ctrOfAnc anchor) (8 * (w₀ : ℝ)) ⊆ winOfAnc anchor ∧
      dist (back center) (centers a) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
        Sum.elim
          (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
          (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) a := by
    have hCtrIn : center ∈ Metric.closedBall center (materialGridRadius n d₀) :=
      Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    have hLegNN : 0 ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) :=
      mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
    cases a with
    | inl a₀ =>
      have hce : (src₀ (ticket₀ a₀)).center = centers (.inl a₀) :=
        (srcInfo₀ (ticket₀ a₀)).1.trans (congrArg (fun x => centers (.inl x)) (ticket₀.symm_apply_apply a₀))
      have hLat := twoPartition_left_enlarged_lattice_letter_at (Hh := HCore) (owner₀ := own₀)
        (laws := constRadialLaw HCore) (bodies := constRadialBody HCore) R₀ E₀ phase waves
        cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
        w₀ bumps₀ wide₀ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
        (ticket₀ a₀) hHitAnchor occupied seen center hCtrIn
        (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
        (smallBody₀ (ticket₀ a₀))
        (by rw [(layout₀.1 (ticket₀ a₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ a₀))
      have hBackEq : back center = (site.chart (own₀ (room₀ (ticket₀ a₀)).val)) ((site.chart o).symm center) := rfl
      have hRoomBall : back center ∈ Metric.closedBall (R₀ (room₀ (ticket₀ a₀)).val).center (8 * (w₀ : ℝ)) := by
        apply Metric.mem_closedBall.mpr
        have h1 := hLat.toRoom
        rw [hBackEq]
        linarith only [h1, hMesh]
      have hCtr8 : centers (.inl a₀) ∈ Metric.closedBall (R₀ (room₀ (ticket₀ a₀)).val).center (8 * (w₀ : ℝ)) := by
        have hDistCtr : dist (back center) (centers (.inl a₀)) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
            Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) := by
          simpa only [hce, hBackEq] using hLat.toLattice
        have h1 := hLat.toRoom
        have htri := dist_triangle (centers (.inl a₀)) (back center) (R₀ (room₀ (ticket₀ a₀)).val).center
        rw [dist_comm (centers (.inl a₀)) (back center)] at htri
        rw [hBackEq] at htri hDistCtr
        have hSpanLe : Ac * (Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) +
            Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase.2.1.trans (by rw [width₀]; exact hBase.1)
        apply Metric.mem_closedBall.mpr
        nlinarith only [htri, h1, hDistCtr, hSpanLe, hAc, hLegNN, hCut0NN]
      refine ⟨hLat.ownerWindow, hRoomBall, Metric.mem_closedBall_self (mul_nonneg (by norm_num) w₀.property.le), hCtr8,
        fun q hq => (R₀ (room₀ (ticket₀ a₀)).val).subset ((E₀.buffer (room₀ (ticket₀ a₀)).val).2
          (Metric.closedBall_subset_closedBall (wide₀ _) hq)).1,
        by simpa only [hce, hBackEq, Sum.elim_inl] using hLat.toLattice⟩
    | inr a₁ =>
      have hce : (src₁ (ticket₁ a₁)).center = centers (.inr a₁) :=
        (srcInfo₁ (ticket₁ a₁)).1.trans (congrArg (fun x => centers (.inr x)) (ticket₁.symm_apply_apply a₁))
      have hLat := twoPartition_right_lattice_letter_at (Hh := HCore) (owner₁ := own₁)
        (laws := constRadialLaw HCore) (bodies := constRadialBody HCore) R₁ E₁ phase waves
        cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
        w₀ w₁ hwLe bumps₁ coarseWin₁ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
        (ticket₁ a₁) hHitAnchor occupied seen center hCtrIn
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))
        (smallBody₁ (ticket₁ a₁))
        (by rw [(layout₁.1 (ticket₁ a₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ a₁))
      have hBackEq : back center = (site.chart (own₁ (room₁ (ticket₁ a₁)).val)) ((site.chart o).symm center) := rfl
      have hRoomBall : back center ∈ Metric.closedBall (R₁ (room₁ (ticket₁ a₁)).val).center (8 * (w₀ : ℝ)) := by
        apply Metric.mem_closedBall.mpr
        have h1 := hLat.toRoom
        rw [hBackEq]
        linarith only [h1, hMesh]
      have hBase1 := hPaidSpan (blockExponent stage + 2 * par.β) (blockExponent stage + 2 * par.β)
        (Or.inr rfl) (Or.inr rfl)
      have hCtr8 : centers (.inr a₁) ∈ Metric.closedBall (R₁ (room₁ (ticket₁ a₁)).val).center (8 * (w₀ : ℝ)) := by
        have hDistCtr : dist (back center) (centers (.inr a₁)) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
            Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) := by
          simpa only [hce, hBackEq] using hLat.toLattice
        have h1 := hLat.toRoom
        have htri := dist_triangle (centers (.inr a₁)) (back center) (R₁ (room₁ (ticket₁ a₁)).val).center
        rw [dist_comm (centers (.inr a₁)) (back center)] at htri
        rw [hBackEq] at htri hDistCtr
        have hSpanLe : Ac * (Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) +
            Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase1.2.1.trans (by rw [width₀]; exact hBase1.1)
        apply Metric.mem_closedBall.mpr
        nlinarith only [htri, h1, hDistCtr, hSpanLe, hAc, hLegNN, hCut1NN]
      refine ⟨hLat.ownerWindow, hRoomBall, Metric.mem_closedBall_self (mul_nonneg (by norm_num) w₀.property.le), hCtr8,
        (coarseWin₁ (room₁ (ticket₁ a₁))).1,
        by simpa only [hce, hBackEq, Sum.elim_inr] using hLat.toLattice⟩
  have hNStress : N_anc.stress = j₀ := by
    cases a with
    | inl a₀ => exact (R₀ (room₀ (ticket₀ a₀)).val).tensor_eq
    | inr a₁ => exact (R₁ (room₁ (ticket₁ a₁)).val).tensor_eq
  have hWinDom : winOfAnc anchor ⊆ N_anc.domain := by
    cases a with
    | inl a₀ => exact (R₀ (room₀ (ticket₀ a₀)).val).packet.inDomain
    | inr a₁ => exact (R₁ (room₁ (ticket₁ a₁)).val).packet.inDomain
  have hRegG : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u : E (criticalDim n) => (site.scale : ℝ)⁻¹ • u) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hRowOnto : Function.Surjective row := by
    apply Exists.elim (measured_row_in_observer_chart (M := M) j₀ Btrans)
    intro _ hMeas1
    exact (hMeas1.2 (h := qFrame) site.G hRegG obs (site.chart ownIdx)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart ownIdx) (site.center ownIdx) site.scale)
      site.slope N_anc hNStress center hTgtCenter (site.inside ownIdx hRowInfo.1)
      (hWinDom (hRowInfo.2.2.2.2.1 hRowInfo.2.1))).2.2.1
  have hDimKer : Module.finrank ℝ row.ker = n := by
    have hOldDim : Module.finrank ℝ (N_anc.row (centers a)).ker = n := by
      cases a with
      | inl a₀ =>
        have hWinA : centers (.inl a₀) ∈ (R₀ (room₀ (ticket₀ a₀)).val).packet.window :=
          hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact ((R₀ (room₀ (ticket₀ a₀)).val).packet.menu (centers (.inl a₀)) hWinA).coordinates.toLinearEquiv.finrank_eq.trans
          finrank_euclideanSpace_fin
      | inr a₁ =>
        have hWinA : centers (.inr a₁) ∈ (R₁ (room₁ (ticket₁ a₁)).val).packet.window :=
          hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact ((R₁ (room₁ (ticket₁ a₁)).val).packet.menu (centers (.inr a₁)) hWinA).coordinates.toLinearEquiv.finrank_eq.trans
          finrank_euclideanSpace_fin
    have hNOnto := N_anc.onto (centers a) (hWinDom (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1))
    have hR1 := row.toLinearMap.finrank_range_add_finrank_ker
    have hR2 := (N_anc.row (centers a)).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hRowOnto, finrank_top] at hR1
    rw [LinearMap.range_eq_top.mpr hNOnto, finrank_top] at hR2
    omega
  let gridBasis : row.ker ≃ₗᵢ[ℝ] E n :=
    ((stdOrthonormalBasis ℝ row.ker).reindex (finCongr hDimKer)).repr
  let cutA : ℝ := Sum.elim
    (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
    (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) a
  have hPairDrift (k : Node) (hk : k ∈ mNode.support) :
      ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) ∧
      ‖rf a k (draw k)‖ ≤ value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
    have hInZone : k ∈ zone a := hZoneNode a haNode k hk
    have hVisAK : ref a k ∈ (roomOf k).packet.window := (Finset.mem_filter.mp hInZone).2.2.1
    have hDistRef : dist (centers k) (ref a k) ≤ halo := (Finset.mem_filter.mp hInZone).2.2.2
    have hSrcAK : (site.chart (owner a)).symm (centers a) ∈ (site.chart (owner k)).source :=
      (Finset.mem_filter.mp hInZone).2.1
    have hCtrIn : center ∈ Metric.closedBall center (materialGridRadius n d₀) :=
      Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    let leg := Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit)
    have hLegNN : 0 ≤ leg := mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
    let cutK : ℝ := Sum.elim
      (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
      (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) k
    let rcOf : Node → E n := Sum.elim (fun u => (R₀ u.1.val).center) (fun u => (R₁ u.1.val).center)
    have hLatOf (u : Node) (hu : u ∈ mNode.support) :
        ChargedLatticeLetterAt site (owner u) (rcOf u) (centers u) (w₀ : ℝ) leg
          (Sum.elim (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
            (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) u)
          (obs.symm center) ∧
        centers u ∈ Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ∧
        ((site.chart (owner u)).symm '' Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ⊆ site.window (owner u) ∧
          Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner u)).target) := by
      cases u with
      | inl u₀ =>
        have hr : room₀ (ticket₀ u₀) = u₀.1 := hRoom₀Ticket u₀
        have hce : (src₀ (ticket₀ u₀)).center = centers (.inl u₀) :=
          (srcInfo₀ (ticket₀ u₀)).1.trans (congrArg (fun x => centers (.inl x)) (ticket₀.symm_apply_apply u₀))
        have hLat := twoPartition_left_enlarged_lattice_letter_at (Hh := HCore) (owner₀ := own₀)
          (laws := constRadialLaw HCore) (bodies := constRadialBody HCore) R₀ E₀ phase waves
          cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
          w₀ bumps₀ wide₀ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
          (ticket₀ u₀) (hHitNode (.inl u₀) hu) occupied seen center hCtrIn
          (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
          (smallBody₀ (ticket₀ u₀))
          (by rw [(layout₀.1 (ticket₀ u₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ u₀))
        have hCtrEq : (R₀ (room₀ (ticket₀ u₀)).val).center = (R₀ u₀.1.val).center :=
          congrArg (fun i : ↥E₀.labels => (R₀ i.val).center) hr
        have hLat' : ChargedLatticeLetterAt site (owner (.inl u₀)) (rcOf (.inl u₀)) (centers (.inl u₀)) (w₀ : ℝ) leg
            (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) (obs.symm center) := by
          simpa only [hr, hCtrEq, hce, owner, rcOf, Sum.elim_inl, leg, obs] using hLat
        have hSpanLe : Ac * (leg + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) +
            leg + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase.2.1.trans (by rw [width₀]; exact hBase.1)
        have hCtr8 : centers (.inl u₀) ∈ Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) := by
          have htri := dist_triangle (centers (.inl u₀)) ((site.chart (owner (.inl u₀))) (obs.symm center)) (rcOf (.inl u₀))
          rw [dist_comm (centers (.inl u₀)) ((site.chart (owner (.inl u₀))) (obs.symm center))] at htri
          have h1 := hLat'.toRoom; have h2 := hLat'.toLattice
          have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) := hCut0NN
          apply Metric.mem_closedBall.mpr
          nlinarith only [htri, h1, h2, hSpanLe, hAc, hLegNN, hCutNN]
        have hWin8 : (site.chart (owner (.inl u₀))).symm '' Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) ⊆
            site.window (owner (.inl u₀)) := by
          rintro _ ⟨q, hq, rfl⟩
          have hK := Metric.closedBall_subset_closedBall (wide₀ u₀.1) hq
          exact (interior_subset ((R₀ u₀.1.val).source (subset_closure ((E₀.buffer u₀.1.val).2 hK).1))).2
        have hTgt8 : Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner (.inl u₀))).target :=
          fun q hq => ((E₀.buffer u₀.1.val).2 (Metric.closedBall_subset_closedBall (wide₀ u₀.1) hq)).2
        exact ⟨hLat', hCtr8, hWin8, hTgt8⟩
      | inr u₁ =>
        have hr : room₁ (ticket₁ u₁) = u₁.1 := hRoom₁Ticket u₁
        have hce : (src₁ (ticket₁ u₁)).center = centers (.inr u₁) :=
          (srcInfo₁ (ticket₁ u₁)).1.trans (congrArg (fun x => centers (.inr x)) (ticket₁.symm_apply_apply u₁))
        have hLat := twoPartition_right_lattice_letter_at (Hh := HCore) (owner₁ := own₁)
          (laws := constRadialLaw HCore) (bodies := constRadialBody HCore) R₁ E₁ phase waves
          cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
          w₀ w₁ hwLe bumps₁ coarseWin₁ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
          (ticket₁ u₁) (hHitNode (.inr u₁) hu) occupied seen center hCtrIn
          (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))
          (smallBody₁ (ticket₁ u₁))
          (by rw [(layout₁.1 (ticket₁ u₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ u₁))
        have hCtrEq : (R₁ (room₁ (ticket₁ u₁)).val).center = (R₁ u₁.1.val).center :=
          congrArg (fun i : ↥E₁.labels => (R₁ i.val).center) hr
        have hLat' : ChargedLatticeLetterAt site (owner (.inr u₁)) (rcOf (.inr u₁)) (centers (.inr u₁)) (w₀ : ℝ) leg
            (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) (obs.symm center) := by
          simpa only [hr, hCtrEq, hce, owner, rcOf, Sum.elim_inr, leg, obs] using hLat
        have hBase1 := hPaidSpan (blockExponent stage + 2 * par.β) (blockExponent stage + 2 * par.β) (Or.inr rfl) (Or.inr rfl)
        have hSpanLe : Ac * (leg + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) +
            leg + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase1.2.1.trans (by rw [width₀]; exact hBase1.1)
        have hCtr8 : centers (.inr u₁) ∈ Metric.closedBall (rcOf (.inr u₁)) (8 * (w₀ : ℝ)) := by
          have htri := dist_triangle (centers (.inr u₁)) ((site.chart (owner (.inr u₁))) (obs.symm center)) (rcOf (.inr u₁))
          rw [dist_comm (centers (.inr u₁)) ((site.chart (owner (.inr u₁))) (obs.symm center))] at htri
          have h1 := hLat'.toRoom; have h2 := hLat'.toLattice
          have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) := hCut1NN
          apply Metric.mem_closedBall.mpr
          nlinarith only [htri, h1, h2, hSpanLe, hAc, hLegNN, hCutNN]
        have hTgt8 : Metric.closedBall (rcOf (.inr u₁)) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner (.inr u₁))).target :=
          ((coarseWin₁ u₁.1).1.trans (R₁ u₁.1.val).packet.inDomain).trans (R₁ u₁.1.val).normal.inside
        exact ⟨hLat', hCtr8, (coarseWin₁ u₁.1).2, hTgt8⟩
    obtain ⟨hLatA, hCtr8A, hWin8A⟩ := hLatOf a haNode
    obtain ⟨hLatK, _, hWin8K⟩ := hLatOf k hk
    have hBtransEq : twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ = Btrans := rfl
    have hCollarA : (site.scale : ℝ) * (leg + cutA) ≤ δc := by
      cases a
      · exact (hPaidSpan _ _ (Or.inl rfl) (Or.inl rfl)).2.2.2.2.1
      · exact (hPaidSpan _ _ (Or.inr rfl) (Or.inr rfl)).2.2.2.2.1
    have hFitAK : Ac * (leg + cutA) + leg ≤ 4 * (w₀ : ℝ) := by
      cases a
      · rw [width₀]; exact (hPaidSpan _ _ (Or.inl rfl) (Or.inl rfl)).2.2.2.2.2.1
      · rw [width₀]; exact (hPaidSpan _ _ (Or.inr rfl) (Or.inr rfl)).2.2.2.2.2.1
    have hJac := twoPartition_reference_jacobians site o (owner a) (owner k) center hSeenCenter
      hLatA hLatK hCtr8A hWin8A hWin8K hMesh hAcNN hCmp hCollarA hFitAK
    have hWinA_ref : (site.chart (owner a)).symm (centers a) ∈ site.window (owner a) :=
      hWin8A.1 ⟨centers a, hCtr8A, rfl⟩
    have hWinK_ref : (site.chart (owner a)).symm (centers a) ∈ site.window (owner k) := by
      have hIn8K := (hLatA.common_reference hLatK hAcNN hCmp hCollarA hFitAK).2.1
      have hmem := hWin8K.1 ⟨(site.chart (owner k)) ((site.chart (owner a)).symm (centers a)), hIn8K, rfl⟩
      rwa [(site.chart (owner k)).left_inv hSrcAK] at hmem
    have hPull := twoPartitionCoordPullback_apply_and_symm_norm site (owner a) (owner k) (centers a)
      (hWin8A.2 hCtr8A) hSrcAK hWinA_ref hWinK_ref
    have hChartReadEq (η : StrongDual ℝ (E n)) :
        chartRead a k η = η.comp (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)) := by
      by_cases hak : a = k
      · subst hak
        have hId : fderiv ℝ (((site.chart (owner a) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a) =
            ContinuousLinearMap.id ℝ (E n) := by
          have hEv : ((site.chart (owner a) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M)) =ᶠ[𝓝 (centers a)] id := by
            filter_upwards [(site.chart (owner a)).open_target.mem_nhds (hWin8A.2 hCtr8A)] with v hv
            exact (site.chart (owner a)).right_inv hv
          rw [hEv.fderiv_eq, fderiv_id]
        rw [hId, ContinuousLinearMap.comp_id]
        simp only [chartRead, ite_true, idv, ContinuousLinearEquiv.refl_apply]
      · dsimp only [chartRead, coord]
        rw [if_neg hak, if_pos (hPull.2.trans_eq hBtransEq)]
        exact hPull.1 η
    have hRfEq : rf a k (draw k) =
        (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)).comp
          (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)) := by
      simp only [rf, if_pos hVisAK]
      exact hChartReadEq _
    let Cdir := fderiv ℝ (((site.chart (owner k) : M → E n) ∘ (obs.symm : E n → M))) center
    let Zdir := (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)).comp
      (fderiv ℝ (((site.chart (owner a) : M → E n) ∘ (obs.symm : E n → M))) center)
    have hCompRf : (rf a k (draw k)).comp (fderiv ℝ back center) =
        (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)).comp Zdir := by
      rw [hRfEq]
      have hBackEq : back = (site.chart (owner a) : M → E n) ∘ (obs.symm : E n → M) := by
        dsimp only [back]; rw [hOwnEq]
      rw [hBackEq]
      ext u; rfl
    have hRefBound : ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖ + value * ‖Cdir - Zdir‖ := by
      rw [hCompRf]
      cases k with
      | inl k₀ =>
        have hRefSpec := ((reading (.inl k₀)).reference (ref a (.inl k₀)) hVisAK).2.2.2
          (materialChartPart (site.chart (own₀ k₀.1.val)) (E₀.part k₀.1))
          (E₀.charts k₀.1).1 (E₀.charts k₀.1).2.1 (E₀.charts k₀.1).2.2.1
          order₀ (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
          (d₀ : ℝ) w₀ 1 le_rfl rate₀ value freqFee (early₀ k₀.1) (joint₀ k₀.1) (centers (.inl k₀))
          ((E₀.buffer k₀.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp k₀.2.1.2.property)).1
          Cdir Zdir
        have hLt₀ : (ticket₀ k₀).val < Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
            Fin 1 × Fin (atoms₀ q.1 q.2).count) := (ticket₀ k₀).isLt
        have hData₀ :=
          (apply_of_fin_sigma_val_eq (f := fun q => (atoms₀ q.1 q.2).count) (g := fun _ => slots₀) rfl
              (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀)
              ⟨k₀.1, Fintype.equivFin (E₀.chargedGridIndex R₀ k₀.1 step₀) k₀.2.1⟩ 0 k₀.2.2
              ⟨(ticket₀ k₀).val, hLt₀⟩ rfl).trans
          ((chargedGridPhaseData_at_ticket R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀ k₀.1 k₀.2.1 k₀.2.2).trans
          (congrArg (fun p => (own₀ k₀.1.val, centers (.inl k₀),
            (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
              (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1)
                ((packets₀ ⟨k₀.1, p⟩).rule.node k₀.2.2))
              ((d₀ : ℝ), centers (.inl k₀))).frequency))
            ((Fintype.equivFin (E₀.chargedGridIndex R₀ k₀.1 step₀)).symm_apply_apply k₀.2.1)))
        have hXiEq : ξ (encode (.inl k₀)) =
            (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
              (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
              ((d₀ : ℝ), centers (.inl k₀))).frequency.comp Cdir := by
          dsimp only [ξ, twoPartitionObservedFrequency, encode, Sum.elim_inl]
          exact (dif_pos hLt₀).trans
            (congrArg (fun d : L × E n × StrongDual ℝ (E n) =>
              d.2.2.comp (fderiv ℝ ((site.chart d.1 : M → E n) ∘ (obs.symm : E n → M)) center)) hData₀)
        rw [hXiEq]
        exact hRefSpec
      | inr k₁ =>
        have hRefSpec := ((reading (.inr k₁)).reference (ref a (.inr k₁)) hVisAK).2.2.2
          (materialChartPart (site.chart (own₁ k₁.1.val)) (E₁.part k₁.1))
          (E₁.charts k₁.1).1 (E₁.charts k₁.1).2.1 (E₁.charts k₁.1).2.2.1
          order₁ (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
          (d₁ : ℝ) w₀ 1 le_rfl rate₁ value freqFee (early₁ k₁.1) (joint₁ k₁.1) (centers (.inr k₁))
          ((E₁.buffer k₁.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp k₁.2.1.2.property)).1
          Cdir Zdir
        have hLt₁ : (ticket₁ k₁).val < Fintype.card (Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
            Fin 1 × Fin (atoms₁ q.1 q.2).count) := (ticket₁ k₁).isLt
        have hData₁ :=
          (apply_of_fin_sigma_val_eq (f := fun q => (atoms₁ q.1 q.2).count) (g := fun _ => slots₁) rfl
              (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁)
              ⟨k₁.1, Fintype.equivFin (E₁.chargedGridIndex R₁ k₁.1 step₁) k₁.2.1⟩ 0 k₁.2.2
              ⟨(ticket₁ k₁).val, hLt₁⟩ rfl).trans
          ((chargedGridPhaseData_at_ticket R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁ k₁.1 k₁.2.1 k₁.2.2).trans
          (congrArg (fun p => (own₁ k₁.1.val, centers (.inr k₁),
            (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
              (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1)
                ((packets₁ ⟨k₁.1, p⟩).rule.node k₁.2.2))
              ((d₁ : ℝ), centers (.inr k₁))).frequency))
            ((Fintype.equivFin (E₁.chargedGridIndex R₁ k₁.1 step₁)).symm_apply_apply k₁.2.1)))
        have hXiEq : ξ (encode (.inr k₁)) =
            (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
              (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
              ((d₁ : ℝ), centers (.inr k₁))).frequency.comp Cdir := by
          dsimp only [ξ, twoPartitionObservedFrequency, encode, Sum.elim_inr]
          exact (dif_pos hLt₁).trans
            (congrArg (fun d : L × E n × StrongDual ℝ (E n) =>
              d.2.2.comp (fderiv ℝ ((site.chart d.1 : M → E n) ∘ (obs.symm : E n → M)) center)) hData₁)
        rw [hXiEq]
        exact hRefSpec
    have hLegCutLeHalo : leg + cutA ≤ halo := by
      have h1 : Ac * (leg + cutA) + leg + cutK ≤ halo := by
        cases a <;> cases k
        · exact (hPaidSpan _ _ (Or.inl rfl) (Or.inl rfl)).2.1
        · exact (hPaidSpan _ _ (Or.inl rfl) (Or.inr rfl)).2.1
        · exact (hPaidSpan _ _ (Or.inr rfl) (Or.inl rfl)).2.1
        · exact (hPaidSpan _ _ (Or.inr rfl) (Or.inr rfl)).2.1
      have hCutANN : 0 ≤ cutA := by cases a <;> [exact hCut0NN; exact hCut1NN]
      have hCutKNN : 0 ≤ cutK := by cases k <;> [exact hCut0NN; exact hCut1NN]
      nlinarith only [h1, hAc, hLegNN, hCutANN, hCutKNN]
    have hW0Le1 : (w₀ : ℝ) ≤ 1 := by
      rw [width₀]
      have p := Real.rpow_le_one state.positive.le state.small.le
        (show 0 ≤ blockExponent stage / 2 - blockExponent stage / 640 by linarith only [blockExponent_pos stage])
      linarith only [p]
    have hHaloLeRatio : halo ≤ halo / (w₀ : ℝ) :=
      (le_div_iff₀ w₀.property).mpr (mul_le_of_le_one_right hHaloNN hW0Le1)
    have hDrift : ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
      have h1 : (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖ ≤
          freqFee * Btrans * (halo / (w₀ : ℝ)) := by
        have hC : ‖Cdir‖ ≤ Btrans := hJac.2.1
        have hdist : freqFee / (w₀ : ℝ) * dist (centers k) (ref a k) ≤ freqFee * (halo / (w₀ : ℝ)) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDistRef hFreqFee) w₀.property.le
        calc
          (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖
              ≤ (freqFee * (halo / (w₀ : ℝ))) * Btrans :=
            mul_le_mul hdist hC (norm_nonneg _) (mul_nonneg hFreqFee hHaloRatioNN)
          _ = freqFee * Btrans * (halo / (w₀ : ℝ)) := by ring
      have h2 : value * ‖Cdir - Zdir‖ ≤ value * Btrans ^ 3 * (halo / (w₀ : ℝ)) := by
        have hCZ : ‖Cdir - Zdir‖ ≤ Btrans ^ 3 * (leg + cutA) := hJac.2.2.1
        calc
          value * ‖Cdir - Zdir‖ ≤ value * (Btrans ^ 3 * (leg + cutA)) :=
            mul_le_mul_of_nonneg_left hCZ hVal
          _ ≤ value * (Btrans ^ 3 * (halo / (w₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLegCutLeHalo.trans hHaloLeRatio)
              (pow_nonneg hBtransNN 3)) hVal
          _ = value * Btrans ^ 3 * (halo / (w₀ : ℝ)) := by ring
      linarith only [hRefBound, h1, h2]
    have hCrossNorm : ‖fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)‖ ≤ Btrans := by
      have h1 := twoPartition_transition_bound site (owner k) (owner a) 1 le_rfl (by decide)
        (centers a) (hWin8A.2 hCtr8A) (Or.inr hWinK_ref) (Or.inr hWinA_ref)
      rw [norm_iteratedFDeriv_one, pow_one, hBtransEq] at h1
      exact h1
    have hFreqAtNorm : ‖twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)‖ ≤
        value + freqFee * (halo / (w₀ : ℝ)) := by
      let freqAtK : StrongDual ℝ (E n) := Sum.elim
        (fun k₀ => (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2)
        (fun k₁ => (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2) k
      have hRawDiff : ‖freqAtK -
          twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)‖ ≤
          freqFee * (halo / (w₀ : ℝ)) := by
        cases k with
        | inl k₀ =>
          have hData₀ :=
            (apply_of_fin_sigma_val_eq (f := fun q => (atoms₀ q.1 q.2).count) (g := fun _ => slots₀) rfl
                (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀)
                ⟨k₀.1, Fintype.equivFin (E₀.chargedGridIndex R₀ k₀.1 step₀) k₀.2.1⟩ 0 k₀.2.2
                (ticket₀ k₀) rfl).trans
            ((chargedGridPhaseData_at_ticket R₀ E₀ order₀ step₀ (d₀ : ℝ) atoms₀ k₀.1 k₀.2.1 k₀.2.2).trans
            (congrArg (fun p => (own₀ k₀.1.val, centers (.inl k₀),
              (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
                (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1)
                  ((packets₀ ⟨k₀.1, p⟩).rule.node k₀.2.2))
                ((d₀ : ℝ), centers (.inl k₀))).frequency))
              ((Fintype.equivFin (E₀.chargedGridIndex R₀ k₀.1 step₀)).symm_apply_apply k₀.2.1)))
          have hFreq₀ : freqAtK =
              (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
                (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
                ((d₀ : ℝ), centers (.inl k₀))).frequency := congrArg (fun p => p.2.2) hData₀
          have hSpecId := ((reading (.inl k₀)).reference (ref a (.inl k₀)) hVisAK).2.2.2
            (materialChartPart (site.chart (own₀ k₀.1.val)) (E₀.part k₀.1))
            (E₀.charts k₀.1).1 (E₀.charts k₀.1).2.1 (E₀.charts k₀.1).2.2.1
            order₀ (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
            (d₀ : ℝ) w₀ 1 le_rfl rate₀ value freqFee (early₀ k₀.1) (joint₀ k₀.1) (centers (.inl k₀))
            ((E₀.buffer k₀.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp k₀.2.1.2.property)).1
            (ContinuousLinearMap.id ℝ (E n)) (ContinuousLinearMap.id ℝ (E n))
          have hid : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hle : freqFee / (w₀ : ℝ) * dist (centers (.inl k₀)) (ref a (.inl k₀)) * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤
              freqFee * (halo / (w₀ : ℝ)) := by
            calc
              _ ≤ (freqFee / (w₀ : ℝ) * halo) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hDistRef (div_nonneg hFreqFee w₀.property.le)) hid
                  (norm_nonneg _) (mul_nonneg (div_nonneg hFreqFee w₀.property.le) hHaloNN)
              _ = freqFee * (halo / (w₀ : ℝ)) := by ring
          exact norm_sub_of_comp_id_le hFreq₀ hSpecId hle
        | inr k₁ =>
          have hData₁ :=
            (apply_of_fin_sigma_val_eq (f := fun q => (atoms₁ q.1 q.2).count) (g := fun _ => slots₁) rfl
                (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁)
                ⟨k₁.1, Fintype.equivFin (E₁.chargedGridIndex R₁ k₁.1 step₁) k₁.2.1⟩ 0 k₁.2.2
                (ticket₁ k₁) rfl).trans
            ((chargedGridPhaseData_at_ticket R₁ E₁ order₁ step₁ (d₁ : ℝ) atoms₁ k₁.1 k₁.2.1 k₁.2.2).trans
            (congrArg (fun p => (own₁ k₁.1.val, centers (.inr k₁),
              (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
                (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1)
                  ((packets₁ ⟨k₁.1, p⟩).rule.node k₁.2.2))
                ((d₁ : ℝ), centers (.inr k₁))).frequency))
              ((Fintype.equivFin (E₁.chargedGridIndex R₁ k₁.1 step₁)).symm_apply_apply k₁.2.1)))
          have hFreq₁ : freqAtK =
              (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
                (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
                ((d₁ : ℝ), centers (.inr k₁))).frequency := congrArg (fun p => p.2.2) hData₁
          have hSpecId := ((reading (.inr k₁)).reference (ref a (.inr k₁)) hVisAK).2.2.2
            (materialChartPart (site.chart (own₁ k₁.1.val)) (E₁.part k₁.1))
            (E₁.charts k₁.1).1 (E₁.charts k₁.1).2.1 (E₁.charts k₁.1).2.2.1
            order₁ (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
            (d₁ : ℝ) w₀ 1 le_rfl rate₁ value freqFee (early₁ k₁.1) (joint₁ k₁.1) (centers (.inr k₁))
            ((E₁.buffer k₁.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp k₁.2.1.2.property)).1
            (ContinuousLinearMap.id ℝ (E n)) (ContinuousLinearMap.id ℝ (E n))
          have hid : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hle : freqFee / (w₀ : ℝ) * dist (centers (.inr k₁)) (ref a (.inr k₁)) * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤
              freqFee * (halo / (w₀ : ℝ)) := by
            calc
              _ ≤ (freqFee / (w₀ : ℝ) * halo) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hDistRef (div_nonneg hFreqFee w₀.property.le)) hid
                  (norm_nonneg _) (mul_nonneg (div_nonneg hFreqFee w₀.property.le) hHaloNN)
              _ = freqFee * (halo / (w₀ : ℝ)) := by ring
          exact norm_sub_of_comp_id_le hFreq₁ hSpecId hle
      have hSiteNorm : ‖freqAtK‖ ≤ value := by
        cases k with
        | inl k₀ => exact hBoundGeom₀ (ticket₀ k₀)
        | inr k₁ => exact hBoundGeom₁ (ticket₁ k₁)
      have hTri := norm_sub_le freqAtK
          (freqAtK -
          twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k))
      rw [sub_sub_cancel] at hTri
      linarith only [hTri, hSiteNorm, hRawDiff]
    have hRfNorm : ‖rf a k (draw k)‖ ≤ value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
      rw [hRfEq]
      have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hFreqAtNorm hCrossNorm (norm_nonneg _) (add_nonneg hVal (mul_nonneg hFreqFee hHaloRatioNN)))
      have hB3 : 0 ≤ value * Btrans ^ 3 * (halo / (w₀ : ℝ)) :=
        mul_nonneg (mul_nonneg hVal (pow_nonneg hBtransNN 3)) hHaloRatioNN
      linarith only [h1, hB3]
    exact ⟨hDrift, hRfNorm⟩
  have hEncInj : Injective encode := by
    rintro (a' | a') (b' | b') h
    · exact congrArg Sum.inl (ticket₀.injective (Fin.ext (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ticket₁.injective (Fin.ext (Sum.inr.inj h)))
  have hSupportImg : mNode.support.image encode = m.support := by
    ext l
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact (hNodeMem k hk).1
    · intro hl
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        have hEncU : encode (.inl (ticket₀.symm u)) = .inl u.val :=
          congrArg (fun x : Fin U₀.weight.count => Sum.inl x.val) (ticket₀.apply_symm_apply u)
        refine ⟨.inl (ticket₀.symm u), ?_, hEncU.trans eqn⟩
        rw [Finsupp.mem_support_iff]
        have hval : mNode (.inl (ticket₀.symm u)) = m (.inl u.val) :=
          (Finsupp.mapDomain_apply_of_injective hEncInj mNode (Sum.inl (ticket₀.symm u))).symm.trans
            ((congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (encode (.inl (ticket₀.symm u)))) hMapEq).trans
              (congrArg m hEncU))
        rw [hval, eqn]; exact Finsupp.mem_support_iff.mp hl
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) u] at eqn
        have hEncU : encode (.inr (ticket₁.symm u)) = .inr u.val :=
          congrArg (fun x : Fin P₀.weight.count => Sum.inr x.val) (ticket₁.apply_symm_apply u)
        refine ⟨.inr (ticket₁.symm u), ?_, hEncU.trans eqn⟩
        rw [Finsupp.mem_support_iff]
        have hval : mNode (.inr (ticket₁.symm u)) = m (.inr u.val) :=
          (Finsupp.mapDomain_apply_of_injective hEncInj mNode (Sum.inr (ticket₁.symm u))).symm.trans
            ((congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (encode (.inr (ticket₁.symm u)))) hMapEq).trans
              (congrArg m hEncU))
        rw [hval, eqn]; exact Finsupp.mem_support_iff.mp hl
  have hWaveMatch (k : Node) : waves (encode k) = waveB (fine k) := by
    cases k with
    | inl k₀ =>
      simp only [waves, twoPartitionWaveRegister, encode, Sum.elim_inl, if_pos (ticket₀ k₀).isLt,
        waveB, fine, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, d₀, Real.sq_sqrt (Real.rpow_nonneg state.positive.le _)]
    | inr k₁ =>
      simp only [waves, twoPartitionWaveRegister, encode, Sum.elim_inr, if_pos (ticket₁ k₁).isLt,
        waveB, fine, Sum.elim_inr, ↓reduceIte, d₁, Real.sq_sqrt (Real.rpow_nonneg state.positive.le _)]
  have hMassNode : (∑ k ∈ mNode.support, |(mNode k : ℝ)|) ≤ 4 := by
    have hSumEq : (∑ k ∈ mNode.support, |(mNode k : ℝ)|) = ∑ l ∈ m.support, |(m l : ℝ)| := by
      rw [← hSupportImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      exact Finset.sum_congr rfl fun k hk => congrArg (fun z : ℤ => |(z : ℝ)|) (hNodeMem k hk).2
    rw [hSumEq]; exact hMass
  have hDetPow : (state.amplitude ^ (2 * par.β)) ^ n * state.amplitude ^ par.η =
      state.amplitude ^ par.detLoss := by
    rw [← Real.rpow_mul_natCast state.positive.le, ← Real.rpow_add state.positive]
    congr 1; unfold PhysicalFeedbackParameters.detLoss; ring
  have hSmallDrift : driftFee * (halo / (w₀ : ℝ)) ≤ tol * state.amplitude ^ par.detLoss := by
    have hTr := (hTransferEntry.choose_spec.2.2 state.amplitude state.positive hAmpTrans).2 halo hHaloNN le_rfl
    rw [← width₀, mul_assoc, hDetPow] at hTr
    exact hTr
  have hDetPowLe1 : state.amplitude ^ par.detLoss ≤ 1 :=
    Real.rpow_le_one state.positive.le state.small.le
      (add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le))
  have hTge1 : 1 ≤ T := (atlas.integerPacketTransitionCost_spec windows.window windows.closed windows.inside J).1
  let legA : ℝ := Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit)
  have hLegANN : 0 ≤ legA := mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
  have hLegCutLeHalo : legA + cutA ≤ halo := by
    have h1 : Ac * (legA + cutA) + legA + cutA ≤ halo := by
      cases a
      · exact (hPaidSpan _ _ (Or.inl rfl) (Or.inl rfl)).2.1
      · exact (hPaidSpan _ _ (Or.inr rfl) (Or.inr rfl)).2.1
    have hCutANN : 0 ≤ cutA := by cases a <;> [exact hCut0NN; exact hCut1NN]
    nlinarith only [h1, hAc, hLegANN, hCutANN]
  have hW0Le1 : (w₀ : ℝ) ≤ 1 := by
    rw [width₀]
    have p := Real.rpow_le_one state.positive.le state.small.le
      (show 0 ≤ blockExponent stage / 2 - blockExponent stage / 640 by linarith only [blockExponent_pos stage])
    linarith only [p]
  have hJointPaid := twoPartition_paid_joint_drift (legA + cutA) (Krow * Rrow)
    (freqFee * Btrans + value * Btrans ^ 3) (w₀ : ℝ) halo
    (state.amplitude ^ par.detLoss) (Cdet : ℝ) frac
    (mul_nonneg hKrow hRrow) w₀.property hW0Le1 hHaloNN hLegCutLeHalo
    (Real.rpow_nonneg state.positive.le _) hDetPowLe1
    (by simpa only [driftFee, tol] using hSmallDrift)
  have hMotionNN : 0 ≤ (Krow * Rrow) * (legA + cutA) := by
    have hCutANN : 0 ≤ cutA := by cases a <;> [exact hCut0NN; exact hCut1NN]
    exact mul_nonneg (mul_nonneg hKrow hRrow) (add_nonneg hLegANN hCutANN)
  have hCoeffNN : 0 ≤ 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (add_nonneg (mul_nonneg hFreqFee hBtransNN)
        (mul_nonneg hVal (pow_nonneg hBtransNN 3))) hHaloRatioNN)
  have hClosePayOne : 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) ≤ 1 :=
    (le_add_of_nonneg_left hMotionNN).trans hJointPaid.1
  have hClosePayFrac : 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) ≤ frac * Δ :=
    (le_add_of_nonneg_left hMotionNN).trans hJointPaid.2.2
  have hMotionLeDelta : Krow * (Rrow * (legA + cutA)) ≤ Δ := by
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right hCoeffNN).trans hJointPaid.2.1
  have hMotionLe1 : Krow * (Rrow * (legA + cutA)) ≤ 1 := by
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right hCoeffNN).trans hJointPaid.1
  have hRefAA : ref a a = centers a := by
    dsimp only [ref]
    have hTgtA : centers a ∈ (site.chart (owner a)).target := by
      cases a with
      | inl a₀ =>
        have hr : room₀ (ticket₀ a₀) = a₀.1 := hRoom₀Ticket a₀
        have hWinA : centers (.inl a₀) ∈ (R₀ a₀.1.val).packet.window :=
          congrArg (fun i : ↥E₀.labels => (R₀ i.val).packet.window) hr ▸ (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)
        exact (R₀ a₀.1.val).normal.inside ((R₀ a₀.1.val).packet.inDomain hWinA)
      | inr a₁ =>
        have hr : room₁ (ticket₁ a₁) = a₁.1 := hRoom₁Ticket a₁
        have hWinA : centers (.inr a₁) ∈ (R₁ a₁.1.val).packet.window :=
          congrArg (fun i : ↥E₁.labels => (R₁ i.val).packet.window) hr ▸ (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)
        exact (R₁ a₁.1.val).normal.inside ((R₁ a₁.1.val).packet.inDomain hWinA)
    exact (site.chart (owner a)).right_inv hTgtA
  have hMakeCarrier (useFine : Bool)
      (hFastestNode : ∀ k ∈ mNode.support, waveB useFine ≤ waveB (fine k))
      (hFastestWord : ∀ l ∈ m.support, state.amplitude ^ (if useFine then blockExponent stage + 2 * par.β else blockExponent stage) ≤ waves l)
      (hStrictUse : gain * state.amplitude ^ par.detLoss <
        |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
          (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k))).det|) :
      Nonempty (MaterialGridCarrierSource (q := qFrame) installed j₀ dual basis rates budget J o m center
        (materialGridRadius n d₀) (if useFine then blockExponent stage + 2 * par.β else blockExponent stage) Δ) := by
    let xUse := if useFine then blockExponent stage + 2 * par.β else blockExponent stage
    have hxBand : xUse = blockExponent stage ∨ xUse = blockExponent stage + 2 * par.β := by
      cases useFine <;> simp [xUse]
    have hWaveEqX : waveB useFine = state.amplitude ^ xUse := by
      cases useFine <;> rfl
    have hWavePos : 0 < waveB useFine := by
      rw [hWaveEqX]; exact Real.rpow_pos_of_pos state.positive _
    let nomUse : StrongDual ℝ (E n) :=
      ∑ l ∈ m.support, ((m l : ℝ) * (state.amplitude ^ xUse / waves l)) • ξ l
    let ξ_tested : StrongDual ℝ (E n) :=
      ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k)
    let ξ_pulled : StrongDual ℝ (E n) := ξ_tested.comp (fderiv ℝ back center)
    have hNomEqNode : nomUse =
        ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • ξ (encode k) := by
      dsimp only [nomUse]
      rw [← hSupportImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmk : (m (encode k) : ℝ) = (mNode k : ℝ) := congrArg (Int.cast : ℤ → ℝ) (hNodeMem k hk).2.symm
      rw [hmk, hWaveEqX, hWaveMatch k]
    have hPulledEqNode : ξ_pulled =
        ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) •
          (rf a k (draw k)).comp (fderiv ℝ back center) := by
      dsimp only [ξ_pulled, ξ_tested]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply]
    have hDriftTermNN : 0 ≤ (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg hFreqFee hBtransNN) (mul_nonneg hVal (pow_nonneg hBtransNN 3))) hHaloRatioNN
    have hNomSubPulled : ‖nomUse - ξ_pulled‖ ≤ 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by
      rw [hNomEqNode, hPulledEqNode]
      exact material_word_reference_difference mNode 4 (waveB useFine) (fun k => waveB (fine k))
        (fun k => ξ (encode k)) (fun k => (rf a k (draw k)).comp (fderiv ℝ back center))
        ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)))
        hWavePos hFastestNode hMassNode hDriftTermNN (fun k hk => (hPairDrift k hk).1)
    have hCloseFrac : ‖nomUse - ξ_pulled‖ ≤ frac * Δ :=
      hNomSubPulled.trans hClosePayFrac
    have hCloseOne : ‖nomUse - ξ_pulled‖ ≤ 1 :=
      hNomSubPulled.trans hClosePayOne
    have hNomNorm : ‖nomUse‖ ≤ (4 : ℝ) * (value * T) := hNomNormOf xUse hFastestWord
    have hPulledCap : ‖ξ_pulled‖ ≤ (4 : ℝ) * ((value + 1) * T) := by
      have htri : ‖ξ_pulled‖ ≤ ‖nomUse‖ + ‖nomUse - ξ_pulled‖ := by
        have h1 := norm_sub_le nomUse (nomUse - ξ_pulled)
        simpa only [sub_sub_cancel] using h1
      nlinarith only [htri, hNomNorm, hCloseOne, hTge1]
    have hTestedCap : ‖ξ_tested‖ ≤ capDet := by
      dsimp only [ξ_tested]
      apply (norm_sum_le _ _).trans
      calc
        ∑ k ∈ mNode.support, ‖((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k)‖
            ≤ ∑ k ∈ mNode.support, |(mNode k : ℝ)| *
                (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hfl := hFastestNode k hk
          have hpos := hWavePos.trans_le hfl
          have hrat : waveB useFine / waveB (fine k) ≤ 1 := (div_le_one hpos).mpr hfl
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hWavePos.le hpos.le)]
          exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hrat) (hPairDrift k hk).2
            (norm_nonneg _) (abs_nonneg _)
        _ = (∑ k ∈ mNode.support, |(mNode k : ℝ)|) *
              (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) :=
          (Finset.sum_mul ..).symm
        _ ≤ 4 * (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hMassNode (add_nonneg (mul_nonneg hVal hBtransNN) hDriftTermNN)
        _ = 4 * (value * Btrans) + 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by ring
        _ ≤ capDet := by
          dsimp only [capDet]
          linarith only [hClosePayOne]
    have hDonorDet : rowFee * (chartFee * (2 * Δ) + Krow * (Rrow * (legA + cutA)) + ‖ξ_tested - ξ_tested‖) ≤
        |(materialGridCenterMatrix j₀ dual basis (N_anc.row (centers a))
          (coordOfAnc anchor (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)) ξ_tested).det| := by
      have hLHS : rowFee * (chartFee * (2 * Δ) + Krow * (Rrow * (legA + cutA)) + ‖ξ_tested - ξ_tested‖) ≤
          gain * state.amplitude ^ par.detLoss := by
        rw [sub_self, norm_zero, add_zero]
        have hΔpos : 0 ≤ Δ := div_nonneg (Real.rpow_nonneg state.positive.le _) Cdet.property.le
        have hGainEq : gain * state.amplitude ^ par.detLoss = rowFee * (chartFee * (2 * Δ) + 2 * Δ) := by
          dsimp only [gain, Δ]; ring
        rw [hGainEq]
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hRowFee)
        linarith only [hMotionLeDelta, hΔpos]
      have hStrictEq : gain * state.amplitude ^ par.detLoss <
          |(materialGridCenterMatrix j₀ dual basis (N_anc.row (centers a))
            (coordOfAnc anchor (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)) ξ_tested).det| := by
        cases a with
        | inl a₀ =>
          have hr : room₀ (ticket₀ a₀) = a₀.1 := hRoom₀Ticket a₀
          have hDetEq := det_eq_of_room_eq (R := R₀) dual basis (congrArg Subtype.val hr.symm) hRefAA
            visibleA (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1) ξ_tested
          exact hStrictUse.trans_eq (congrArg abs hDetEq)
        | inr a₁ =>
          have hr : room₁ (ticket₁ a₁) = a₁.1 := hRoom₁Ticket a₁
          have hDetEq := det_eq_of_room_eq (R := R₁) dual basis (congrArg Subtype.val hr.symm) hRefAA
            visibleA (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1) ξ_tested
          exact hStrictUse.trans_eq (congrArg abs hDetEq)
      exact hLHS.trans hStrictEq.le
    have hDetAtCenter : 2 * Δ ≤ |(materialGridCenterMatrix j₀ dual basis row gridBasis ξ_pulled).det| := by
      exact detTransfer site rfl rfl o ownIdx N_anc
        (ctrOfAnc anchor)
        (centers a) center (w₀ : ℝ) (legA + cutA)
        (winOfAnc anchor)
        hNStress hSeenCenter hRowInfo.1 hRowInfo.2.2.2.2.1 hWinDom hRowInfo.2.2.2.1 hRowInfo.2.1
        hRowInfo.2.2.2.2.2 w₀ Rrow Krow J w₀.property hRowAnchor hMotionLe1
        (coordOfAnc anchor (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1))
        gridBasis ξ_tested ξ_tested hTestedCap hTestedCap Δ hDonorDet
    have hPaid := carrierFromPaid c s small blocks g₁ F regular μ low hμ one state source std exp hAmpRow
      ph wv own₀ own₁ HCore HCore (constRadialLaw HCore) (constRadialBody HCore) a_rad
      (constRadialLaw HCore) (constRadialBody HCore) a_rad R₀ E₀ R₁ E₁ U₀ P₀ src₀
      (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ src₁
      (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ w₀ w₁ width₀ hwLe
      bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other later cover₀ layout₀ (fun _ => rfl)
      cover₁ layout₁ (fun _ => rfl) (fun u => (hBoundGeom₀ u).trans (by linarith))
      (fun k => (hBoundGeom₁ k).trans (by linarith)) δc Ac hAc hCmp carried origins d₀ o idx R_hit
      hCollar hMesh occupied seen anchor hHitAnchor w₀ w₀.property (by linarith [w₀.property])
      hRowAnchor m hSupp hMass xUse hxBand hFastestWord Δ hΔReserve ξ_pulled hPulledCap hCloseFrac
      gridBasis hDetAtCenter
    apply Exists.elim hPaid.2; intro data _
    exact ⟨data⟩
  have hWordBC := twoPartition_word_band_and_coeff par state.positive state.small.le later m hSuppBound
  have hWordFine := hWordBC.1
  have hWordCoarse := hWordBC.2
  refine ⟨?_, ?_⟩
  · refine hMakeCarrier true ?_ (fun l hl => (hWordFine l hl).1) hDetStrict
    intro k _
    cases k with
    | inl _ =>
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    | inr _ => exact le_rfl
  · intro hSuppLeft
    have hAllLeftWord : ∀ l ∈ m.support, l.isLeft := by
      intro l hl
      obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp (hSuppLeft hl)
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
      subst l; rfl
    have hAllLeftNode : ∀ k ∈ mNode.support, fine k = false := by
      intro k hk
      cases k with
      | inl _ => rfl
      | inr k₁ =>
        have hBad := hAllLeftWord (encode (.inr k₁)) (hNodeMem (.inr k₁) hk).1
        simp [encode] at hBad
    have hStrictCoarse : gain * state.amplitude ^ par.detLoss <
        |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
          (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k))).det| := by
      let cPow : ℝ := state.amplitude ^ (2 * par.β)
      have hcPos : 0 < cPow := Real.rpow_pos_of_pos state.positive _
      have hcLe1 : cPow ≤ 1 := Real.rpow_le_one state.positive.le state.small.le (by linarith only [par.beta_pos])
      have hVecEq :
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k)) =
          cPow • (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hAllLeftNode k hk, smul_smul]
        congr 1
        dsimp only [waveB, cPow]
        simp only [Bool.false_eq_true, ↓reduceIte, div_self (Real.rpow_pos_of_pos state.positive _).ne', mul_one]
        have hdiv : state.amplitude ^ (blockExponent stage + 2 * par.β) / state.amplitude ^ blockExponent stage =
            state.amplitude ^ (2 * par.β) := by
          rw [← Real.rpow_sub state.positive]; congr 1; ring
        rw [hdiv, mul_comm]
      have hDetScale :
          |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
            (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
            (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det| ≤
          |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
            (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
            (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k))).det| := by
        rw [hVecEq, materialGridCenterMatrix_smul_det, abs_mul, abs_pow, abs_of_pos hcPos]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hcPos.le hcLe1)
      exact hDetStrict.trans_le hDetScale
    refine hMakeCarrier false ?_ (fun l hl => (hWordCoarse hAllLeftWord l hl).1) hStrictCoarse
    intro k hk
    rw [hAllLeftNode k hk]


end FourStageCarrierOracle

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

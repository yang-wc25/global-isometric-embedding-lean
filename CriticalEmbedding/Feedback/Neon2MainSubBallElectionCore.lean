import CriticalEmbedding.Feedback.Neon2MainSubBallEnlargedCovers
import CriticalEmbedding.Feedback.Neon2MainSubBallPacketSelection

/-!
# Decoupled Two-Band Sub-Ball Election Core (`Neon2MainSubBallElectionCore`)

Zero-`cbk`, opaque-`Hh` core extracted from `Neon2MainSubBallElectionBridge.lean` so
Joint-LLL open-strata election, packet selection, enlarged W2 cover + `rim.affine`
carrier transfer, and `SpectralSeparated` extraction compile in seconds with zero
`nominalUnitChartCore` / `Fintype.equivFin` unification blowup.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal Pointwise

namespace CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
open CriticalEmbedding.Feedback.Neon2MainSubBallPacketSelection
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

universe uM uL

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] Fintype.equivFin physicalLatticeSite primaryCutoffBody

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section ElectionCore

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  {Hh : L → Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

omit [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [Fintype L] [DecidableEq L] in
/-- Every node `a` whose center lies inside `(roomOf a).packet.window ⊆ (site.chart (owner a)).target`
belongs to its own `chargedVisibleClusterZone` whenever `0 ≤ halo`. -/
theorem self_mem_chargedVisibleClusterZone
    {Key : Type*} [Fintype Key]
    (charts : L → OpenPartialHomeomorph M X) (owner : Key → L)
    (centers : Key → X) (windows : Key → Set X) {halo : ℝ} (hHalo : 0 ≤ halo)
    (a : Key) (hWin : centers a ∈ windows a) (hTgt : centers a ∈ (charts (owner a)).target) :
    a ∈ chargedVisibleClusterZone charts owner centers windows halo a := by
  unfold chargedVisibleClusterZone
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, (charts (owner a)).map_target hTgt, ?_, ?_⟩
  · rw [(charts (owner a)).right_inv hTgt]; exact hWin
  · rw [(charts (owner a)).right_inv hTgt, dist_self]; exact hHalo

/-- Zero-`cbk` core chaining Joint-LLL open-strata election, sub-ball packet selection,
`build_twoBand_enlarged_covers_and_rim_carriers`, and `SpectralSeparated` extraction on an
opaque mark type `Hh : L → Type*`. -/
theorem elect_twoBand_subBall_packets_and_carriers
    {q : ℕ} (hMne : Nonempty M)
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (rates_W2 : MixedInverseRates) (budget_W2 : MaterialGridKernelCosts) (J_car stage : ℕ)
    (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (hSiteSmall : (site.scale : ℝ) ≤ 1)
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (constRadialLaw Hh (own₀ xm)) (constRadialBody Hh (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (constRadialLaw Hh (own₁ xm)) (constRadialBody Hh (own₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (sheets₀ deg₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀)
    (sheets₁ deg₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (hCntPos₀ : ∀ i : ↥E₀.labels, 0 < (R₀ i.val).packet.count)
    (hCntPos₁ : ∀ i : ↥E₁.labels, 0 < (R₁ i.val).packet.count)
    (hCntLe₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (hCntLe₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (step₀ step₁ : Pos)
    (hStep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (w₀ w₁ : Pos)
    (hWithin₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (hWithin₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (hBumps₀ : E₀.PhysicalBumps R₀ w₀) (hWide₀ : ∀ i : ↥E₀.labels, 4 * (w₀ : ℝ) ≤ E₀.width i.val)
    (hBumps₁ : E₁.PhysicalBumps R₁ w₁) (hWide₁ : ∀ i : ↥E₁.labels, 4 * (w₁ : ℝ) ≤ E₁.width i.val)
    (hCoarseWin₁ : ∀ j : ↥E₁.labels,
      closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (own₁ j.val)).symm '' closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own₁ j.val))
    (hStepFit₀ : ∀ i : ↥E₀.labels, Real.sqrt (n : ℝ) * (step₀ : ℝ) ≤ E₀.width i.val)
    (hStepFit₁ : ∀ i : ↥E₁.labels, Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ E₁.width i.val)
    (hCut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (hCut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ rate₁ value₁ : ℝ) (hRate₀ : 0 < rate₀) (hRate₁ : 0 < rate₁)
    (hEarly₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds r₀ rate₀ value₀)
    (hEarly₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds r₁ rate₁ value₁)
    (hAdm₀ : ∀ i a, E₀.admitsBand R₀ 0 par (blockExponent stage) site.amplitude i a)
    (hAdm₁ : ∀ i a, E₁.admitsBand R₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity₀ i))
    (t₁ : ∀ j : ↥E₁.labels, radialMomentAmbient (arity₁ j))
    (ρ_sub₀ ρ_sub₁ : ℝ)
    (U_sub₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set (Set.Elem (radialMomentBody (arity₀ i))))
    (U_sub₁ : ∀ j : ↥E₁.labels, Fin slots₁ → Set (Set.Elem (radialMomentBody (arity₁ j))))
    (hPosM₀ : ∀ i s, (0 : ℝ≥0∞) < radialMomentHaar (arity₀ i) (U_sub₀ i s))
    (hPosM₁ : ∀ j s, (0 : ℝ≥0∞) < radialMomentHaar (arity₁ j) (U_sub₁ j s))
    (hPull₀ : ∀ (i : ↥E₀.labels) (node : Fin slots₀ → Set.Elem (radialMomentBody (arity₀ i))),
      (∀ s : Fin slots₀, node s ∈ U_sub₀ i s) →
      ∃ pack : RadialFixedMomentPacket (arity₀ i) deg₀ slots₀,
        ∀ s : Fin slots₀, (node s).val = t₀ i + ρ_sub₀ • (pack.rule.node s).val)
    (hPull₁ : ∀ (j : ↥E₁.labels) (node : Fin slots₁ → Set.Elem (radialMomentBody (arity₁ j))),
      (∀ s : Fin slots₁, node s ∈ U_sub₁ j s) →
      ∃ pack : RadialFixedMomentPacket (arity₁ j) deg₁ slots₁,
        ∀ s : Fin slots₁, (node s).val = t₁ j + ρ_sub₁ • (pack.rule.node s).val)
    (other : Reg → M → ℝ) (later : Reg → ℝ)
    (O_cell : L → (Fin n → ℤ) → Set X) (c_cell : L → (Fin n → ℤ) → X) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (Live : L → (Fin n → ℤ) → Prop)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
    (node₁ : ∀ v : (Σ j : ↥E₁.labels, E₁.chargedGridIndex R₁ j step₁), Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
    (hNodeIn₀ : ∀ v s, node₀ v s ∈ U_sub₀ v.1 s)
    (hNodeIn₁ : ∀ v s, node₁ v s ∈ U_sub₁ v.1 s)
    (hW2ForWeights :
      ∀ (weight₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → ℝ)
        (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
        (weight₁ : ∀ v : (Σ j : ↥E₁.labels, E₁.chargedGridIndex R₁ j step₁), Fin slots₁ → ℝ)
        (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1),
        ∀ (src₀ : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count → FixedGaussianMaterial site)
          (src₁ : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count → FixedGaussianMaterial site)
          (hSrc₁ : ∀ k, (src₁ k).source = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val),
          let instW2 := site.withMaterialPhases
            (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
            (twoPartitionWaveRegister
              (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
              (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
              (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later)
          ∀ (cover₀ : MixedPrimaryCover instW2 (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀))
            (cover₁ : MixedPrimaryCover instW2 (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁)),
            E₀.ChargedBufferedLayout R₀ cover₀ src₀
              (E₀.chargedGridPhaseData R₀ 0 step₀ (ecD site (blockExponent stage) : ℝ) (ecAtoms R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀))
              (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)) →
            E₁.ChargedBufferedLayout R₁ cover₁ src₁
              (E₁.chargedGridPhaseData R₁ 0 step₁ (ecD site (blockExponent stage + 2 * par.β) : ℝ) (ecAtoms R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁))
              (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) →
            (∀ a, cover₀.body a ⊆ closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage) : ℝ) * (2 / site.amplitude ^ par.β)))) →
            (∀ k, cover₁.body k ⊆ closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage + 2 * par.β) : ℝ) * (2 / site.amplitude ^ par.β)))) →
            (∀ a, (src₀ a).center = physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) a).2.val ∧ ‖(src₀ a).frequency‖ ≤ value₀) →
            (∀ k, (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val ∧ ‖(src₁ k).frequency‖ ≤ value₁) →
            ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
              let pal₀ := fourierCellPrimaryPalette instW2 (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀) cover₀ o (O_cell o idx)
              let pal₁ := fourierCellPrimaryPalette instW2 (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁) cover₁ o (O_cell o idx)
              (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates_W2 budget_W2 J_car o m
                  (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
                (m.support ⊆ pal₀ →
                  Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates_W2 budget_W2 J_car o m
                    (c_cell o idx) r_cell (blockExponent stage) Δ))) ∧
              (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
                ∀ z ∈ closedBall (c_cell o idx) r_cell,
                  z ∈ (site.chart o).target ∧
                  ((∃ u : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count, l = .inl u.val ∧
                      (site.chart o).symm z ∈ site.window (src₀ u).source ∧
                      (instW2.phase o l =ᶠ[𝓝 z]
                        fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
                    (∃ k : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count, l = .inr k.val ∧
                      (site.chart o).symm z ∈ site.window (src₁ k).source ∧
                      (instW2.phase o l =ᶠ[𝓝 z]
                        fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)))))) :
    let lay₀ := ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R₀ i step₀) slots₀
    let lay₁ := ecLay (↥E₁.labels) (fun j => E₁.chargedGridIndex R₁ j step₁) slots₁
    let room₀ := ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
    let room₁ := ecRoom (G := fun j => E₁.chargedGridIndex R₁ j step₁) (slots := slots₁)
    let pick₀ := ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
    let pick₁ := ecPick (G := fun j => E₁.chargedGridIndex R₁ j step₁) (slots := slots₁)
    let slot₀ := ecSlot (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
    let slot₁ := ecSlot (G := fun j => E₁.chargedGridIndex R₁ j step₁) (slots := slots₁)
    let d₀ := ecD site (blockExponent stage)
    let d₁ := ecD site (blockExponent stage + 2 * par.β)
    ∃ (pack₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), RadialFixedMomentPacket (arity₀ v.1) deg₀ slots₀)
      (pack₁ : ∀ v : (Σ j : ↥E₁.labels, E₁.chargedGridIndex R₁ j step₁), RadialFixedMomentPacket (arity₁ v.1) deg₁ slots₁)
      (pack_def₀ : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity₀ i) deg₀ slots₀)
      (pack_def₁ : ∀ j : ↥E₁.labels, RadialFixedMomentPacket (arity₁ j) deg₁ slots₁)
      (hPos₀ : 0 < Fintype.card lay₀) (hPos₁ : 0 < Fintype.card lay₁)
      (src₀ : Fin (Fintype.card lay₀) → FixedGaussianMaterial site)
      (src₁ : Fin (Fintype.card lay₁) → FixedGaussianMaterial site),
      (∀ v s, (node₀ v s).val = t₀ v.1 + ρ_sub₀ • ((pack₀ v).rule.node s).val) ∧
      (∀ v s, (node₁ v s).val = t₁ v.1 + ρ_sub₁ • ((pack₁ v).rule.node s).val) ∧
      (∀ u : Fin (Fintype.card lay₀),
        (src₀ u).source = own₀ (room₀ u).val ∧
        (src₀ u).center = physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∧
        (src₀ u).frequency =
          ((R₀ (room₀ u).val).packet.original (pick₀ u).1).frequency
            (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val,
             ((R₀ (room₀ u).val).packet.original (pick₀ u).1).offset (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val) +
               (R₀ (room₀ u).val).packet.samplingRadius •
                 ((R₀ (room₀ u).val).packet.key (pick₀ u).1
                   (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                     (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))).val) ∧
        ecPhi rim hPos₀ src₀ (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ v : Fin (Fintype.card lay₁),
        (src₁ v).source = own₁ (room₁ v).val ∧
        (src₁ v).center = physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val ∧
        (src₁ v).frequency =
          ((R₁ (room₁ v).val).packet.original (pick₁ v).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val,
             ((R₁ (room₁ v).val).packet.original (pick₁ v).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val) +
               (R₁ (room₁ v).val).packet.samplingRadius •
                 ((R₁ (room₁ v).val).packet.key (pick₁ v).1
                   (radialMomentCommonRead (R₁ (room₁ v).val).packet.sheet (R₁ (room₁ v).val).packet.arity
                     (arity₁ (room₁ v)) (shape₁ (room₁ v)) (node₁ ⟨room₁ v, pick₁ v⟩ (slot₁ v)))).val) ∧
        ecPhi rim hPos₁ src₁ (.inl v.val) = rimAffineOfMat rim (src₁ v)) ∧
      (∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover (ecLiveL site rim d₀ hPos₀ src₀) U_tr)
        (cover_tr_1 : MixedPrimaryCover (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin (Fintype.card lay₀))
        (_hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (room₀ (emb₀ u)).val)
        (_hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (_hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin (Fintype.card lay₁))
        (_hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (room₁ (emb₁ v)).val)
        (_hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (_hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          let pal_tr_0_L := fourierCellPrimaryPalette (ecLiveL site rim d₀ hPos₀ src₀) U_tr cover_tr_0 o (O_cell o idx)
          let pal_tr_0_B := fourierCellPrimaryPalette (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) U_tr cover_tr_0_both o (O_cell o idx)
          let pal_tr_1_B := fourierCellPrimaryPalette (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) P_tr cover_tr_1 o (O_cell o idx)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveL site rim d₀ hPos₀ src₀) j₀ dual basis rates_W2 budget_W2 J_car o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) j₀ dual basis rates_W2 budget_W2 J_car o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) := by
  intro lay₀ lay₁ room₀ room₁ pick₀ pick₁ slot₀ slot₁ d₀ d₁
  refine (radialSubBall_select_packets
      (Site := fun i : ↥E₀.labels => E₀.chargedGridIndex R₀ i step₀)
      (counts := fun i : ↥E₀.labels => (R₀ i.val).packet.count)
      arity₀ deg₀ slots₀ t₀ ρ_sub₀ U_sub₀ hPosM₀ hPull₀ node₀ hNodeIn₀).elim fun pack₀ hP0_1 =>
    hP0_1.elim fun pack_def₀ hP0_2 => hP0_2.elim fun hPack₀ _ => ?_
  clear hP0_1 hP0_2
  refine (radialSubBall_select_packets
      (Site := fun j : ↥E₁.labels => E₁.chargedGridIndex R₁ j step₁)
      (counts := fun j : ↥E₁.labels => (R₁ j.val).packet.count)
      arity₁ deg₁ slots₁ t₁ ρ_sub₁ U_sub₁ hPosM₁ hPull₁ node₁ hNodeIn₁).elim fun pack₁ hP1_1 =>
    hP1_1.elim fun pack_def₁ hP1_2 => hP1_2.elim fun hPack₁ _ => ?_
  clear hP1_1 hP1_2
  let weight₀ := fun v => (pack₀ v).rule.weight
  let weight₁ := fun v => (pack₁ v).rule.weight
  refine (build_twoBand_enlarged_covers_and_rim_carriers (q := q) (H₀ := Hh) (H₁ := Hh)
      hMne site rim j₀ dual basis
      rates_W2 budget_W2 J_car stage par Δ hSiteSmall R₀ E₀ R₁ E₁
      sheets₀ slots₀ hslots₀ sheets₁ slots₁ hslots₁ step₀ step₁ hStep₀ hStep₁
      w₀ w₁ hWithin₀ hWithin₁ hBumps₀ hWide₀ hBumps₁ hWide₁ hCoarseWin₁
      hStepFit₀ hStepFit₁ hCntPos₀ hCntPos₁ hCntLe₀ hCntLe₁ hCut₀ hCut₁
      rate₀ value₀ rate₁ value₁ hRate₀ hRate₁ hEarly₀ hEarly₁ hAdm₀ hAdm₁
      arity₀ shape₀ arity₁ shape₁ node₀ weight₀ (fun v j => (pack₀ v).rule.positive j)
      (fun v => (pack₀ v).rule.total) node₁ weight₁ (fun v j => (pack₁ v).rule.positive j)
      (fun v => (pack₁ v).rule.total) other later O_cell c_cell r_cell hrCell Live
      (hW2ForWeights weight₀ (fun v j => (pack₀ v).rule.positive j) (fun v => (pack₀ v).rule.total)
        weight₁ (fun v j => (pack₁ v).rule.positive j) (fun v => (pack₁ v).rule.total))).elim fun hPos₀ hEC1 =>
    hEC1.elim fun hPos₁ hEC2 => hEC2.elim fun src₀ hEC3 => hEC3.elim fun src₁ hEC4 =>
    hEC4.elim fun hSrcMatch₀ hEC5 => hEC5.elim fun hSrcMatch₁ hCarrierTransfer => ?_
  clear hEC1 hEC2 hEC3 hEC4 hEC5
  exact ⟨pack₀, pack₁, pack_def₀, pack_def₁, hPos₀, hPos₁, src₀, src₁,
    hPack₀, hPack₁, hSrcMatch₀, hSrcMatch₁, hCarrierTransfer⟩

end ElectionCore

end CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge

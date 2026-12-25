import CriticalEmbedding.Feedback.Neon2MainSubBallRawGeometry

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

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
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

universe uM uL

section EnlargedCoversAndRimCarriers

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

attribute [local irreducible] Fintype.equivFin physicalLatticeSite primaryCutoffBody

omit [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] in
private lemma ec_freq_step1 {Hh : L → Type*}
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos) (d : ℝ)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1)
    (u : Fin (Fintype.card (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots))) :
    E₀.chargedGridPhaseData R 0 step d (ecAtoms R E₀ hslots step arity shape node weight hpos htot) u =
      E₀.chargedGridPhaseAt R 0 step d (ecAtoms R E₀ hslots step arity shape node weight hpos htot)
        ((Fintype.equivFin (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots)).symm u) := by
  unfold ReachedGaussianPartition.chargedGridPhaseData
  refine congrArg (E₀.chargedGridPhaseAt R 0 step d (ecAtoms R E₀ hslots step arity shape node weight hpos htot)) ?_
  rfl

omit [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] in
private lemma ec_freq_step2 {Hh : L → Type*}
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos) (d : ℝ)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1)
    (u : Fin (Fintype.card (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots))) :
    (E₀.chargedGridPhaseAt R 0 step d (ecAtoms R E₀ hslots step arity shape node weight hpos htot)
        ((Fintype.equivFin (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots)).symm u)).2.2 =
      (((E₀.gaussian R 0 (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)).menu
          (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).mark
        (radialMomentCommonRead
          (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.sheet
          (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.arity
          (arity (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
          (shape (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
          (node ⟨ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u,
            ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u⟩
            (ecSlot (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)))
        (d, physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val)).frequency := by
  let atoms := ecAtoms R E₀ hslots step arity shape node weight hpos htot
  let e : ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots :=
    (Fintype.equivFin (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots)).symm u
  let i := e.1.1
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm e.1.2
  let θ := radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
    (arity i) (shape i) (node ⟨i, pick⟩ e.2.2)
  have hPt : (atoms e.1.1 e.1.2).point e.2.2 = θ := rfl
  change (((E₀.gaussian R 0 i).menu pick.1).mark ((atoms e.1.1 e.1.2).point e.2.2)
    (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency =
    (((E₀.gaussian R 0 i).menu pick.1).mark θ (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency
  exact congrArg (fun a => (((E₀.gaussian R 0 i).menu pick.1).mark a
    (d, physicalLatticeSite (step : ℝ) pick.2.val)).frequency) hPt

omit [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] in
private lemma ec_freq_step3 {Hh : L → Type*}
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (step : Pos) (d : ℝ)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (u : Fin (Fintype.card (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots))) :
    (((E₀.gaussian R 0 (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)).menu
        (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).mark
      (radialMomentCommonRead
        (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.sheet
        (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.arity
        (arity (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
        (shape (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
        (node ⟨ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u,
          ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u⟩
          (ecSlot (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)))
      (d, physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val)).frequency =
      ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.original
          (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).frequency
        (physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val,
         ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.original
             (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).offset
           (physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val) +
           (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.samplingRadius •
             ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.key
                 (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1
               (radialMomentCommonRead
                 (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.sheet
                 (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.arity
                 (arity (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
                 (shape (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
                 (node ⟨ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u,
                   ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u⟩
                   (ecSlot (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)))).val) := by
  have hAct : physicalLatticeSite (step : ℝ)
      (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val ∈
      (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).active :=
    ((E₀.buffer _).2.trans inter_subset_left)
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp
        (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.property)
  exact room_gaussian_menu_frequency_eq (Hh := Hh) (laws := constRadialLaw Hh) (bodies := constRadialBody Hh)
    R E₀ 0
    (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)
    (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1
    _ d hAct

omit [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] in
private lemma ec_freq_of_ecAtoms {Hh : L → Type*}
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos) (d : ℝ)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1)
    (u : Fin (Fintype.card (ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R i step) slots))) :
    (E₀.chargedGridPhaseData R 0 step d (ecAtoms R E₀ hslots step arity shape node weight hpos htot) u).2.2 =
      ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.original
          (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).frequency
        (physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val,
         ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.original
             (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1).offset
           (physicalLatticeSite (step : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).2.val) +
           (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.samplingRadius •
             ((R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.key
                 (ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).1
               (radialMomentCommonRead
                 (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.sheet
                 (R (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u).val).packet.arity
                 (arity (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
                 (shape (ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u))
                 (node ⟨ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u,
                   ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u⟩
                   (ecSlot (G := fun i => E₀.chargedGridIndex R i step) (slots := slots) u)))).val) :=
  ((congrArg (fun p => p.2.2)
    (ec_freq_step1 R E₀ hslots step d arity shape node weight hpos htot u)).trans
      (ec_freq_step2 R E₀ hslots step d arity shape node weight hpos htot u)).trans
    (ec_freq_step3 R E₀ step d arity shape node u)

/-- **Enlarged W2 Covers + Totalized `rim.affine` Registers + One-Call Carrier Transfer**:
Given elected sub-ball nodes `(node₀, node₁)` and positive weights `(wt₀, wt₁)` (zero `cbk`!):
1. Builds dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)` via
   `charged_sitewise_native_velocities_with_center_radius` at `order = 0, p = 0, N = 0, C = 0`;
2. Enlarges BOTH covers with the universal maximal compact transport bodies
   `extraBody₀ a = closedBall c_i (4 * w₀) ∩ closedBall (src₀ a).center cut_rad₀` and
   `extraBody₁ k = closedBall c_j (4 * w₁) ∩ closedBall (src₁ k).center cut_rad₁` via Layer 3A
   `enlarge_chargedBufferedCover_for_transport`;
3. Defines totalized `rim.affine` registers `(φ_L, tune_L, keyOwner_L, keyCenter_L, keyScale_L)`
   and `(φ_R, tune_R, keyOwner_R, keyCenter_R, keyScale_R)` matching every mode's exact
   `R.packet.original` frequency and open-buffer phase (`rimAffineOfMat_eqOn_open_of_window`);
4. Transfers ANY W2 enlarged-cover carrier oracle (`hOracleCov`) + solving-ball affine germ
   guarantee (`hGermCov`) directly onto ANY transport primaries `(U_tr, P_tr, cover_tr_0, cover_tr_1)`
   on `live_L` (Band-0 coarse `e`) and `live_both` (two-band uniform fine `e + 2 * β`)! -/
theorem build_twoBand_enlarged_covers_and_rim_carriers
    {q : ℕ} (hMne : Nonempty M)
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J stage : ℕ)
    (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (hSiteSmall : (site.scale : ℝ) ≤ 1)
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (constRadialLaw H₀ (own₀ xm)) (constRadialBody H₀ (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (constRadialLaw H₁ (own₁ xm)) (constRadialBody H₁ (own₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (sheets₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀)
    (sheets₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁)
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
    (hCntPos₀ : ∀ i : ↥E₀.labels, 0 < (R₀ i.val).packet.count)
    (hCntPos₁ : ∀ i : ↥E₁.labels, 0 < (R₁ i.val).packet.count)
    (hCntLe₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (hCntLe₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (hCut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (hCut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ rate₁ value₁ : ℝ) (hRate₀ : 0 < rate₀) (hRate₁ : 0 < rate₁)
    (hEarly₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds r₀ rate₀ value₀)
    (hEarly₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds r₁ rate₁ value₁)
    (hAdm₀ : ∀ i a, E₀.admitsBand R₀ 0 par (blockExponent stage) site.amplitude i a)
    (hAdm₁ : ∀ i a, E₁.admitsBand R₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → radialMomentBody (arity₀ v.1))
    (weight₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → ℝ)
    (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
    (node₁ : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁), Fin slots₁ → radialMomentBody (arity₁ v.1))
    (weight₁ : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁), Fin slots₁ → ℝ)
    (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1)
    (other : Reg → M → ℝ) (later : Reg → ℝ)
    (O_cell : L → (Fin n → ℤ) → Set X) (c_cell : L → (Fin n → ℤ) → X) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (Live : L → (Fin n → ℤ) → Prop)
    (hW2All :
      ∀ (src₀ : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count → FixedGaussianMaterial site)
        (src₁ : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val),
        ∀ (cover₀ : MixedPrimaryCover
            (site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later))
            (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀))
          (cover₁ : MixedPrimaryCover
            (site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later))
            (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁)),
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
            let instW2 := site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later)
            let pal₀ := fourierCellPrimaryPalette instW2 (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀) cover₀ o (O_cell o idx)
            let pal₁ := fourierCellPrimaryPalette instW2 (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁) cover₁ o (O_cell o idx)
            (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
              (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
              Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
                (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
              (m.support ⊆ pal₀ →
                Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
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
    ∃ (hPos₀ : 0 < (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count)
      (hPos₁ : 0 < (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count)
      (src₀ : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count → FixedGaussianMaterial site)
      (src₁ : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count → FixedGaussianMaterial site),
      -- Exact source, center & frequency match for every Band-0 and Band-1 slot
      (∀ u : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count,
        (src₀ u).source = own₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val ∧
        (src₀ u).center = physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val ∧
        (src₀ u).frequency =
          ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.original
              (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1).frequency
            (physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val,
             ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.original
                 (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1).offset
               (physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val) +
               (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.samplingRadius •
                 ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.key
                     (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1
                   (radialMomentCommonRead
                     (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.sheet
                     (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.arity
                     (arity₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u))
                     (shape₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u))
                     (node₀ ⟨ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u,
                       ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u⟩
                       (ecSlot (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u)))).val) ∧
        ecPhi rim hPos₀ src₀ (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ k : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count,
        (src₁ k).source = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val ∧
        (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val ∧
        (src₁ k).frequency =
          ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.original
              (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val,
             ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.original
                 (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1).offset
               (physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val) +
               (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.samplingRadius •
                 ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.key
                     (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1
                   (radialMomentCommonRead
                     (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.sheet
                     (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.arity
                     (arity₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k))
                     (shape₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k))
                     (node₁ ⟨ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k,
                       ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k⟩
                       (ecSlot (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k)))).val) ∧
        ecPhi rim hPos₁ src₁ (.inl k.val) = rimAffineOfMat rim (src₁ k)) ∧
      -- One-call carrier transfer for ANY transport primaries `(U_tr, P_tr)` inside the universal compact bodies
      (∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) U_tr)
        (cover_tr_1 : MixedPrimaryCover (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count)
        (hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) (emb₀ u)).val)
        (hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage) : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count)
        (hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) (emb₁ v)).val)
        (hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage + 2 * par.β) : ℝ) * (2 / site.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          let pal_tr_0_L := fourierCellPrimaryPalette (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) U_tr cover_tr_0 o (O_cell o idx)
          let pal_tr_0_B := fourierCellPrimaryPalette (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) U_tr cover_tr_0_both o (O_cell o idx)
          let pal_tr_1_B := fourierCellPrimaryPalette (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) P_tr cover_tr_1 o (O_cell o idx)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) := by
  let d₀ : Pos := ecD site (blockExponent stage)
  let d₁ : Pos := ecD site (blockExponent stage + 2 * par.β)
  let atoms₀ := ecAtoms R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
  let atoms₁ := ecAtoms R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
  let prim₀ := fun i => E₀.chargedGridPrimary R₀ 0 0 0 par (Or.inl rfl) i d₀ step₀
  let prim₁ := fun i => E₁.chargedGridPrimary R₁ 0 0 0 par (Or.inr rfl) i d₁ step₁
  let U₀ : Weight := ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
  let P₀ : Weight := ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
  let lay₀ := ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R₀ i step₀) slots₀
  let lay₁ := ecLay (↥E₁.labels) (fun i => E₁.chargedGridIndex R₁ i step₁) slots₁
  let room₀ := ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let room₁ := ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  let pick₀ := ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let pick₁ := ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  let slot₀ := ecSlot (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let slot₁ := ecSlot (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  -- 1. Prove `0 < U₀.weight.count` and `0 < P₀.weight.count` from `Nonempty M`
  have hPos₀ : 0 < U₀.weight.count := hMne.elim fun x₀ => by
    have hCov := E₀.covers x₀
    let i₀ : ↥E₀.labels := ⟨hCov.choose, hCov.choose_spec.1⟩
    have hLat := physicalLatticeSites_closedBall_nonempty (R₀ i₀.val).center step₀ (hStepFit₀ i₀)
    have hNe : Nonempty (E₀.chargedGridIndex R₀ i₀ step₀) := ⟨(⟨0, hCntPos₀ i₀⟩, ⟨hLat.choose, hLat.choose_spec⟩)⟩
    have hCardPos : 0 < Fintype.card (E₀.chargedGridIndex R₀ i₀ step₀) := Fintype.card_pos
    have hLayNe : Nonempty lay₀ := ⟨⟨⟨i₀, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₀⟩⟩⟩
    exact @Fintype.card_pos lay₀ _ hLayNe
  have hPos₁ : 0 < P₀.weight.count := hMne.elim fun x₀ => by
    have hCov := E₁.covers x₀
    let i₁ : ↥E₁.labels := ⟨hCov.choose, hCov.choose_spec.1⟩
    have hLat := physicalLatticeSites_closedBall_nonempty (R₁ i₁.val).center step₁ (hStepFit₁ i₁)
    have hNe : Nonempty (E₁.chargedGridIndex R₁ i₁ step₁) := ⟨(⟨0, hCntPos₁ i₁⟩, ⟨hLat.choose, hLat.choose_spec⟩)⟩
    have hCardPos : 0 < Fintype.card (E₁.chargedGridIndex R₁ i₁ step₁) := Fintype.card_pos
    have hLayNe : Nonempty lay₁ := ⟨⟨⟨i₁, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₁⟩⟩⟩
    exact @Fintype.card_pos lay₁ _ hLayNe
  -- 2. Construct dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)`
  have hRaw0 :=
    ecRawBandGeometry site R₀ E₀ par (Or.inl rfl) sheets₀ hslots₀ step₀ hStep₀
      w₀ hWithin₀ hBumps₀ hSiteSmall hCntLe₀ hCut₀
      rate₀ value₀ hRate₀ hEarly₀ hAdm₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀ other later
  let rawCov₀ := hRaw0.choose
  let src₀ := hRaw0.choose_spec.choose
  have hRaw0Spec := hRaw0.choose_spec.choose_spec
  have layoutRaw₀ := hRaw0Spec.1
  have smallBody₀ := hRaw0Spec.2.1
  have rows₀ := hRaw0Spec.2.2
  let U₁_raw : Weight := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
  have hRaw1 :=
    ecRawBandGeometry site R₁ E₁ par (Or.inr rfl) sheets₁ hslots₁ step₁ hStep₁
      w₁ hWithin₁ hBumps₁ hSiteSmall hCntLe₁ hCut₁
      rate₁ value₁ hRate₁ hEarly₁ hAdm₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁ other later
  let rawCov₁ := hRaw1.choose
  let src₁ := hRaw1.choose_spec.choose
  have hRaw1Spec := hRaw1.choose_spec.choose_spec
  have layoutRaw₁ := hRaw1Spec.1
  have smallBody₁ := hRaw1Spec.2.1
  have rows₁ := hRaw1Spec.2.2
  have hSrc₁Std : ∀ k, (src₁ k).source = own₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁Std
  let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
  let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
  let instW2 := site.withMaterialPhases phaseW2 wavesW2
  -- 3. Enlarge BOTH covers via Layer 3A with the universal maximal compact transport bodies
  let cutRad₀ : ℝ := Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))
  let cutRad₁ : ℝ := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β))
  let extraBody₀ (a : Fin U₀.weight.count) : Set X :=
    closedBall (R₀ (room₀ a).val).center (4 * (w₀ : ℝ)) ∩ closedBall (src₀ a).center cutRad₀
  let extraBody₁ (k : Fin P₀.weight.count) : Set X :=
    closedBall (R₁ (room₁ k).val).center (4 * (w₁ : ℝ)) ∩ closedBall (src₁ k).center cutRad₁
  have hLab₀ : ∀ a : Fin U₀.weight.count, U₀.label a = Finsupp.single (.inl a.val) 1 := fun _ => rfl
  have hEn₀ :=
    enlarge_chargedBufferedCover_for_transport (site := site) (installed := instW2) (fun _ => rfl) R₀ E₀ w₀ hBumps₀ hWide₀
      (U_std := U₀) (U_tgt := U₀) rfl (fun a => .inl a.val) hLab₀
      rawCov₀ src₀ (E₀.chargedGridPhaseData R₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ layoutRaw₀
      cutRad₀ smallBody₀
      extraBody₀ (fun a => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  let cover_en₀ : MixedPrimaryCover instW2 U₀ := hEn₀.choose
  have hEn₀Spec := hEn₀.choose_spec
  have layout_en₀ := hEn₀Spec.1
  have hSmall_en₀ := hEn₀Spec.2.1
  have hSrc_en₀ := hEn₀Spec.2.2.1
  have hPrim_en₀ := hEn₀Spec.2.2.2.1
  have hExtra_en₀ := hEn₀Spec.2.2.2.2
  have hLab₁ : ∀ k : Fin P₀.weight.count, P₀.label k = Finsupp.single (.inr k.val) 1 := fun _ => rfl
  have hEn₁ :=
    enlarge_chargedBufferedCover_for_transport (site := site) (installed := instW2) (fun _ => rfl) R₁ E₁ w₁ hBumps₁ hWide₁
      (U_std := U₁_raw) (U_tgt := P₀) rfl (fun k => .inr k.val) hLab₁
      rawCov₁ src₁ (E₁.chargedGridPhaseData R₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ layoutRaw₁
      cutRad₁ smallBody₁
      extraBody₁ (fun k => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  let cover_en₁ : MixedPrimaryCover instW2 P₀ := hEn₁.choose
  have hEn₁Spec := hEn₁.choose_spec
  have layout_en₁ := hEn₁Spec.1
  have hSmall_en₁ := hEn₁Spec.2.1
  have hSrc_en₁ := hEn₁Spec.2.2.1
  have hPrim_en₁ := hEn₁Spec.2.2.2.1
  have hExtra_en₁ := hEn₁Spec.2.2.2.2
  -- 4. Instantiate W2 carrier oracle + solving-ball affine germs on `(cover_en₀, cover_en₁)`
  have hW2Inst := hW2All src₀ src₁ hSrc₁Std cover_en₀ cover_en₁ layout_en₀ layout_en₁
    hSmall_en₀ hSmall_en₁
    (fun a => ⟨(rows₀ a).2.2.1, (rows₀ a).2.2.2.2⟩)
    (fun k => ⟨(rows₁ k).2.2.1, (rows₁ k).2.2.2.2⟩)
  -- 5. Exact frequency equality for every `src₀ u` and `src₁ k`
  have hFreq₀ (u : Fin U₀.weight.count) :=
    (layoutRaw₀.1 u).2.2.2.1.trans
      (ec_freq_of_ecAtoms R₀ E₀ hslots₀ step₀ (d₀ : ℝ) arity₀ shape₀ node₀ weight₀ hpos₀ htot₀ u)
  have hFreq₁ (k : Fin P₀.weight.count) :=
    (layoutRaw₁.1 k).2.2.2.1.trans
      (ec_freq_of_ecAtoms R₁ E₁ hslots₁ step₁ (d₁ : ℝ) arity₁ shape₁ node₁ weight₁ hpos₁ htot₁ k)
  refine ⟨hPos₀, hPos₁, src₀, src₁, ?_⟩
  constructor
  · intro u
    refine ⟨(layoutRaw₀.2 u).1, (rows₀ u).2.2.1, hFreq₀ u, ?_⟩
    simp only [ecPhi, Sum.elim_inl, id_eq, idxClamp_lt hPos₀ u]
  · constructor
    · intro k
      refine ⟨hSrc₁Std k, (rows₁ k).2.2.1, hFreq₁ k, ?_⟩
      simp only [ecPhi, Sum.elim_inl, id_eq, idxClamp_lt hPos₁ k]
    · exact enlarged_covers_rim_transfer (q := q) site rim j₀ dual basis rates budget J stage par Δ
          w₀ w₁ d₀ d₁ other later U₀ P₀ hPos₀ hPos₁ src₀ src₁ phase₁
          (fun a => own₀ (room₀ a).val) (fun k => own₁ (room₁ k).val)
          (fun a => (R₀ (room₀ a).val).center) (fun k => (R₁ (room₁ k).val).center)
          cover_en₀ cover_en₁
          (fun a => (hSrc_en₀ a).trans (rows₀ a).1) hPrim_en₀ hExtra_en₀
          (fun k => (hSrc_en₁ k).trans (rows₁ k).1) hPrim_en₁ hExtra_en₁
          Live O_cell c_cell r_cell hrCell hW2Inst

end EnlargedCoversAndRimCarriers

end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

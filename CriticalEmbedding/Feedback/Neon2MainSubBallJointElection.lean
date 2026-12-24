import CriticalEmbedding.Feedback.Neon2MainSubBallEnlargedCovers
import CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrataCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionSupportMembership
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainTransportSubBall
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap

/-!
# Sub-Ball Joint Election, Enlarged Covers, `rim.affine` Carriers & Totalized Key Conditioning (`Neon2MainSubBallJointElection`)

Module 3C-1 on the unconditional `Neon2UnconditionalMain` critical path. Cleanly decomposes the
two-band sub-ball election and carrier/conditioning wiring into five focused, low-heartbeat lemmas:

1. **`room_admitsBand_of_window_ball`**:
   Proves `E₀.admitsBand R order par x site.amplitude i a` for any partition `E₀` with
   `E₀.width = fun xm => (R xm).radius / 2` on a window-ball room family (covers both Band 0 `R`
   and Band 1 `R_shrunk` from `exists_reached_gaussian_partition_with_small_cover`).
2. **`physicalLatticeSites_closedBall_nonempty`** & **`room_gaussian_menu_frequency_eq`**:
   Proves lattice-site nonemptiness whenever `√n * step ≤ rad`, and identifies `(E₀.gaussian R 0 i).menu`
   frequencies with `(R i.val).packet.original` frequencies on `(R i.val).active`.
3. **`room_resonanceFree_subBall_and_openStrata`**:
   Combines `radialRoom_transport_matrix_and_lip_of_trace` + MVT on `ball c t_room` +
   `room_sheet_failure_bound_on_unitBall` + `exists_uniform_sheet_subBall_constants` +
   `subBall_exponent_reserve` + `subBall_pushforward_radialMomentStrata` to produce per-room
   resonance-free sub-ball centers `t₀`, open sub-ball strata `U_sub` with Haar measure
   `≥ (c_sub_min / 2) ^ D_max * reserve * h ^ (par.β / 4)`, and exact degree-`deg` pullback packets!
4. **`build_twoBand_enlarged_covers_and_rim_carriers`**:
   Given elected sub-ball nodes `(node₀, node₁)` and pulled-back weights `(wt₀, wt₁)`, builds dummy
   standard covers via `charged_sitewise_native_velocities_with_center_radius`, enlarges them with
   the universal maximal compact transport bodies via `enlarge_chargedBufferedCover_for_transport`,
   constructs totalized `rim.affine` registers `(φ_L, tune_L, ...)` & `(φ_R, tune_R, ...)`, and
   provides a one-call carrier transfer (`transport_twoBand_carriers_on_rim_affine`) onto ANY
   transport primaries `(U_tr, P_tr, cover_tr_0, cover_tr_1)`!
5. **`twoBand_totalized_keySlotConditioning_of_subBall_nodes`**:
   Discharges `∀ key : Reg, KeySlotConditioningWitness ...` on BOTH `live_L` and `live_both` from
   Joint-LLL spectral separation via `keySlotConditioningWitness_of_radialRoom`,
   `totalize_left_keySlotConditioning`, and `totalize_twoBand_keySlotConditioning`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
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
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 2: Per-Room Resonance-Free Sub-Ball Center & Open Sub-Ball Strata -/

section PerRoomSubBallStrata

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n

private theorem mvt_dist_le_of_weightedJet1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {c : X} {t_room : ℝ} {w_big : Pos} {B : ℝ}
    (hSm : ContDiffOn ℝ ∞ f (ball c t_room))
    (hJet : WeightedJetBound 1 w_big (ball c t_room) f B)
    {z : X} (hz : z ∈ ball c t_room) (ht : 0 < t_room) :
    dist (f z) (f c) ≤ (B / (w_big : ℝ)) * t_room := by
  have hc : c ∈ ball c t_room := mem_ball_self ht
  have hDiff : ∀ y ∈ ball c t_room, DifferentiableAt ℝ f y := fun y hy =>
    (hSm.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hDerBd : ∀ y ∈ ball c t_room, ‖fderiv ℝ f y‖ ≤ B / (w_big : ℝ) := fun y hy => by
    have h1 := hJet.2 1 le_rfl y hy
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    exact (le_div_iff₀ w_big.property).mpr (by simpa only [mul_comm] using h1)
  have hMvt := (convex_ball c t_room).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hDiff y hy).differentiableWithinAt) hDerBd hc hz
  rw [dist_eq_norm]
  exact hMvt.trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hz))
    (div_nonneg hJet.1 w_big.property.le))

/-- **Per-Room Resonance-Free Sub-Ball Center & Open Sub-Ball Strata**:
Given uniform `cbk` ratio/transport bounds and Stage-B/C sub-ball constants `(c_sep_min, c_sep_max,
c_sub_min, c_gap_min)`, constructs for ANY room `R` with `OriginalRadialRoomTrace`:
1. `t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity`,
2. Resonance-free gap `c_gap_min * a` on ALL of `ball c t_room × (t₀ + c_sub_min • radialMomentBody arity)`
   (covering the entire open angular neighborhood `Ω_ang` of `room_subBall_ang_open_nbhd`!),
3. Open sub-ball strata `U_sub : Fin slots → Set (radialMomentBody arity)` pushed forward at
   `ρ_sub = (c_sub_min / 2) * h ^ γ` with Haar measure at least
   `ENNReal.ofReal ((c_sub_min / 2) ^ D_max * reserve * h ^ (par.β / 4))`, AND
4. Exact degree-`deg` pullback: any `node` inside `U_sub` equals `t₀ + ρ_sub • pack.rule.node` for
   a genuine `pack : RadialFixedMomentPacket arity deg slots`! -/
theorem room_resonanceFree_subBall_and_openStrata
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
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ} (ha : 0 < a)
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    {sheetsCap arityCap : ℕ}
    (hCntLe : R.packet.count ≤ sheetsCap) (hArityLe : ∀ j, arity j ≤ arityCap)
    {M_H_mat L_ratio I_row M_minus c_U M_U : ℝ} {ord : ℕ}
    (hLrNN : 0 ≤ L_ratio) (hMpos : 0 < M_minus) (hBord : 0 < bank.ordinaryRatioBudget)
    (hinv : ∀ z ∈ R.packet.window, FullMetricRowJetPrice (R.normal.metric z) ord I_row (R.normal.row z))
    (hStageA :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ∀ i' l' : Fin n, ‖(α • cell.hessian (w, cell.sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions Out, z₁ ∈ T.window k → z₂ ∈ T.window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall cell.d, ∀ t₂ ∈ nativeSamplingUnitBall cell.d,
              let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio j₀ met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
                  (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
               nativePhysicalRatio j₀ met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
                  (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))))
    (hStageB :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
              let G := α • phaseRowGram pair.1 pair.2
              spectralMinus ((G 0 1).im) G.det.re < 0 ∧
              M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
              (∀ v : EuclideanSpace ℂ (Fin 2),
                c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
              Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    {B_res : ℕ}
    {t_room : ℝ} (htRoom : 0 < t_room) (hBallWin : ball R.center t_room ⊆ R.packet.window)
    {w_big : Pos} {R_row₂ : ℝ}
    (hRowJet1 : WeightedJetBound 1 w_big (ball R.center t_room) R.normal.row R_row₂)
    (hDRowJet1 : WeightedJetBound 1 w_big (ball R.center t_room) (fderiv ℝ R.normal.row) R_row₂)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {deg slots : ℕ} {reserve : ℝ} (hresPos : 0 < reserve)
    (hStrata : RadialMomentStrata arity deg slots reserve)
    (hSepMax1 :
      (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose_spec.choose * a ≤ 1)
    (hLzCap :
      let c_sep_min := (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose
      (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room ≤ (c_sep_min * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) :
    let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
      hBord hMpos hLrNN
    let c_sub_min := hUnif.choose_spec.choose_spec.choose
    let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
    let D_max : ℕ := sheetsCap * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
    let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
    let c_sub_eff : ℝ := c_sub_min / 2
    let ρ_sub : ℝ := c_sub_eff * site.amplitude ^ γ
    ∃ (t₀ : radialMomentAmbient arity) (U_sub : Fin slots → Set (radialMomentBody arity)),
      t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity ∧
      (∀ j : Fin R.packet.count, ∀ z ∈ ball R.center t_room, ∀ u ∈ radialMomentBody arity,
        ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
          let field := R.packet.original j
          let hj : arity j + 1 = R.packet.arity j := (congrFun hShape j).symm
          let θ_val : NativeMarkSource 96 (R.packet.arity j) := castMarkSource hj (t₀ j + c_sub_min • u j)
          let p := (z, field.offset z + a • θ_val)
          let pair := nativePhysicalPair R.normal.stress (R.normal.metric z) R.packet.basis
            (R.normal.row z) (fderiv ℝ R.normal.row z)
            (field.frequency p) (field.angular.right p) (field.angular.left p)
          let Z := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p)) pair.1
          c_gap_min * a ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
            ((v₁ : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)|) ∧
      (∀ s : Fin slots, IsOpen (U_sub s) ∧
        ENNReal.ofReal ((c_sub_eff ^ D_max * reserve) * site.amplitude ^ (par.β / 4)) ≤
          radialMomentHaar arity (U_sub s)) ∧
      (∀ node : Fin slots → radialMomentBody arity, (∀ s, node s ∈ U_sub s) →
        ∃ pack : RadialFixedMomentPacket arity deg slots,
          ∀ s, (node s).val = t₀ + ρ_sub • (pack.rule.node s).val) := by
  classical
  let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
    hBord hMpos hLrNN
  let c_sep_min := hUnif.choose
  let c_sep_max := hUnif.choose_spec.choose
  let c_sub_min := hUnif.choose_spec.choose_spec.choose
  let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
  have hUnifSpec := hUnif.choose_spec.choose_spec.choose_spec.choose_spec
  have hcSubPos : 0 < c_sub_min := hUnifSpec.2.2.1
  have hcSubHalf : c_sub_min ≤ 1 / 2 := hUnifSpec.2.2.2.1
  let D_max : ℕ := sheetsCap * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
  let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
  let c_sub_eff : ℝ := c_sub_min / 2
  let ρ_sub : ℝ := c_sub_eff * site.amplitude ^ γ
  have hcEffPos : 0 < c_sub_eff := half_pos hcSubPos
  have hcEffHalf : c_sub_eff ≤ 1 / 2 := by linarith only [hcSubHalf]
  have hSubExp := subBall_exponent_reserve par D_max hcEffPos hcEffHalf site.positive site.small
  have hρPos : 0 < ρ_sub := hSubExp.2.1.1
  have hρHalf : ρ_sub ≤ 1 / 2 := hSubExp.2.1.2
  have hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_max :=
    radialMomentAmbient_finrank_le arity hCntLe hArityLe
  have hRowSm : ContDiffOn ℝ ∞ R.normal.row (ball R.center t_room) :=
    R.normal.rowSmooth.mono (hBallWin.trans R.packet.inDomain)
  have hDRowSm : ContDiffOn ℝ ∞ (fderiv ℝ R.normal.row) (ball R.center t_room) :=
    (R.normal.rowSmooth.fderiv_of_isOpen R.normal.openDomain (m := ∞) (by simp)).mono
      (hBallWin.trans R.packet.inDomain)
  have hMat (j : Fin R.packet.count) :=
    radialRoom_transport_matrix_and_lip_of_trace cbk hr bank R trace hLrNN hinv hStageA hStageB j
  let castJ (j : Fin R.packet.count) (θ : NativeMarkSource 96 (arity j + 1)) :
      NativeMarkSource 96 (R.packet.arity j) := castMarkSource (congrFun hShape j).symm θ
  let pairOf (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) :=
    let field := R.packet.original j
    let q := (p.1, field.offset p.1 + R.packet.samplingRadius • castJ j p.2)
    let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) R.packet.basis
      (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
      (field.frequency q) (field.angular.right q) (field.angular.left q)
    sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian q)) pair.1
  let plusFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    spectralPlus (gramCross (pairOf j p)) (gramDet (pairOf j p))
  let minusFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    spectralMinus (gramCross (pairOf j p)) (gramDet (pairOf j p))
  let ratioFn (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1)) : ℝ :=
    plusFn j p / |minusFn j p|
  have hθOf (j : Fin R.packet.count) (u : NativeMarkSource 96 (arity j + 1))
      (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      castJ j u ∈ nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j) (R.packet.arity j) := by
    dsimp only [castJ]
    generalize hje : (congrFun hShape j).symm = hj
    cases hj; exact hu
  have hRatioEq (j : Fin R.packet.count) (z' : E n) (hz' : z' ∈ R.packet.window)
      (u : NativeMarkSource 96 (arity j + 1))
      (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      ratioFn j (z', u) = R.packet.fieldRatio j z' ⟨castJ j u, hθOf j u hu⟩ :=
    ((hMat j).1 z' hz' ⟨castJ j u, hθOf j u hu⟩).2.2.2.1.symm
  have hFail (j : Fin R.packet.count) (ε₀ : ℝ) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
      compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity j)))
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
        (spectralFailure (fun u => ratioFn j (R.center, u.val)) ε₀) ≤
        ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
    have h1 := room_sheet_failure_bound_on_unitBall cbk hr bank R trace arity hShape j
      R.center (hBallWin (mem_ball_self htRoom)) ε₀ hε0 hε1
    have hFunEq : (fun u : nativeRadialBody (nativeSamplingUnitBall (arity j)) => ratioFn j (R.center, u.val)) =
        (fun u : nativeRadialBody (nativeSamplingUnitBall (arity j)) =>
          R.packet.fieldRatio j R.center ⟨castJ j u.val, hθOf j u.val u.property⟩) :=
      funext fun u => hRatioEq j R.center (hBallWin (mem_ball_self htRoom)) u.val u.property
    rw [hFunEq]; exact h1
  have hModel (j : Fin R.packet.count) (p : E n × NativeMarkSource 96 (arity j + 1))
      (hp : p ∈ ball R.center t_room ×ˢ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      minusFn j p < 0 ∧ M_minus ≤ |minusFn j p| ∧ ratioFn j p = plusFn j p / |minusFn j p| := by
    have hM := (hMat j).1 p.1 (hBallWin hp.1) ⟨castJ j p.2, hθOf j p.2 hp.2⟩
    exact ⟨hM.2.1, hM.2.2.1, rfl⟩
  have hLip (j : Fin R.packet.count) (z' : E n) (hz' : z' ∈ ball R.center t_room)
      (θ₀ : NativeMarkSource 96 (arity j + 1))
      (hθ₀ : θ₀ ∈ (1 / 2 : ℝ) • nativeRadialBody (nativeSamplingUnitBall (arity j)))
      (θ' : NativeMarkSource 96 (arity j + 1))
      (hθ' : θ' ∈ nativeRadialBody (nativeSamplingUnitBall (arity j))) :
      |ratioFn j (z', θ') - ratioFn j (R.center, θ₀)| ≤
        (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room + L_ratio * a * dist θ' θ₀ := by
    have hG := nativeRadialBody_unitBall_geometry (arity j)
    have hθ₀In : θ₀ ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)) := by
      rcases hθ₀ with ⟨u, hu, rfl⟩
      have h0 : (0 : NativeMarkSource 96 (arity j + 1)) ∈ nativeRadialBody (nativeSamplingUnitBall (arity j)) :=
        interior_subset hG.2.2.1
      have hConv := hG.2.1 hu h0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_zero, add_zero] using hConv
    rw [hRatioEq j z' (hBallWin hz') θ' hθ', hRatioEq j R.center (hBallWin (mem_ball_self htRoom)) θ₀ hθ₀In]
    have hDistEq : dist (castJ j θ') (castJ j θ₀) = dist θ' θ₀ := by
      dsimp only [castJ]; generalize hje : (congrFun hShape j).symm = hj; cases hj; rfl
    have hL := (hMat j).2 z' (hBallWin hz') R.center (hBallWin (mem_ball_self htRoom))
      ⟨castJ j θ', hθOf j θ' hθ'⟩ ⟨castJ j θ₀, hθOf j θ₀ hθ₀In⟩
    have hM1 := mvt_dist_le_of_weightedJet1 hRowSm hRowJet1 hz' htRoom
    have hM2 := mvt_dist_le_of_weightedJet1 hDRowSm hDRowJet1 hz' htRoom
    have hMax : max (dist (R.normal.row z') (R.normal.row R.center))
        (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) ≤ (R_row₂ / (w_big : ℝ)) * t_room :=
      max_le hM1 hM2
    calc
      |R.packet.fieldRatio j z' ⟨castJ j θ', hθOf j θ' hθ'⟩ -
          R.packet.fieldRatio j R.center ⟨castJ j θ₀, hθOf j θ₀ hθ₀In⟩|
          ≤ L_ratio * (max (dist (R.normal.row z') (R.normal.row R.center))
              (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) +
              R.packet.samplingRadius * dist (castJ j θ') (castJ j θ₀)) := hL
      _ = L_ratio * (max (dist (R.normal.row z') (R.normal.row R.center))
            (dist (fderiv ℝ R.normal.row z') (fderiv ℝ R.normal.row R.center)) + a * dist θ' θ₀) := by
          rw [R.sample_eq, hDistEq]
      _ ≤ L_ratio * ((R_row₂ / (w_big : ℝ)) * t_room + a * dist θ' θ₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hMax le_rfl) hLrNN
      _ = (L_ratio * (R_row₂ / (w_big : ℝ))) * t_room + L_ratio * a * dist θ' θ₀ := by ring
  obtain ⟨t₀, ht₀Mem, ht₀Res⟩ := hUnifSpec.2.2.2.2.2 R.packet.count arity hArityLe R.center
    t_room a htRoom ha hSepMax1 ratioFn plusFn minusFn (L_ratio * (R_row₂ / (w_big : ℝ)))
    hFail hModel hLip hLzCap
  have hResAll := (ht₀Res c_sub_min hcSubPos le_rfl).2
  obtain ⟨U_sub, hUopenMeas, hUpull⟩ :=
    subBall_pushforward_radialMomentStrata arity hresPos hStrata ht₀Mem hρPos hρHalf
  refine ⟨t₀, U_sub, ht₀Mem, ?_, fun s => ⟨(hUopenMeas s).1, ?_⟩, fun node hNode => ?_⟩
  · intro j z' hz' u hu u₁ hu₁ v₁ hv₁
    have hGap := (hResAll j z' hz' u hu u₁ hu₁ v₁ hv₁).1
    simpa only [plusFn, minusFn, pairOf, castJ, R.sample_eq] using hGap
  · have hPow := hSubExp.2.2.2.2 (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe
    have hScale : (c_sub_eff ^ D_max * reserve) * site.amplitude ^ (par.β / 4) ≤
        ρ_sub ^ Module.finrank ℝ (radialMomentAmbient arity) * reserve := by
      have h1 := mul_le_mul_of_nonneg_right hPow hresPos.le
      linarith only [h1]
    exact (ENNReal.ofReal_le_ofReal hScale).trans (hUopenMeas s).2
  · obtain ⟨pack, hEq⟩ := hUpull node hNode
    exact ⟨pack, fun s => congrArg Subtype.val (hEq s)⟩

end PerRoomSubBallStrata

/-! ## Section 4: Totalized Two-Band `KeySlotConditioningWitness` from Sub-Ball Nodes -/

section TotalizedTwoBandConditioning

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n

/-- Discharges `∀ key : Reg, KeySlotConditioningWitness ...` on BOTH `live_L` and `live_both`
from Joint-LLL spectral separation on `(node₀, node₁)` via `keySlotConditioningWitness_of_radialRoom`,
`totalize_left_keySlotConditioning`, and `totalize_twoBand_keySlotConditioning`! -/
theorem twoBand_totalized_keySlotConditioning_of_subBall_nodes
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
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (ord : ℕ) (wPos : Pos) {t_row : ℝ} (hWle2t : (wPos : ℝ) ≤ 2 * t_row)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hcG : 0 < cG)
    {own₀ own₁ : M → L} {a_rad : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₀ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => nativeSamplingUnitBall k)) a_rad xm)
    (E₀ : ReachedGaussianPartition
      (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))
      (owner := own₀)
      (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx)))
      (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))) R₀)
    (trace₀ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ xm) true)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₁ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => nativeSamplingUnitBall k)) a_rad xm)
    (E₁ : ReachedGaussianPartition
      (H := fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))
      (owner := own₁)
      (law := constRadialLaw (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx)))
      (body := constRadialBody (fun idx => nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
        (originalCutoffBody atlas chart idx))) R₁)
    (trace₁ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ xm) true)
    (hRowBd₀ : ∀ xm, PurchasedNormalRowBounds (R₀ xm).normal (registeredStressCoordinateMetric n) ord
      (R₀ xm).packet.window t_row B_row I_row)
    (hRowBd₁ : ∀ xm, PurchasedNormalRowBounds (R₁ xm).normal (registeredStressCoordinateMetric n) ord
      (R₁ xm).packet.window t_row B_row I_row)
    (hWinObs₀ : ∀ xm, (R₀ xm).packet.window ⊆ site.obs (own₀ xm))
    (hWinObs₁ : ∀ xm, (R₁ xm).packet.window ⊆ site.obs (own₁ xm))
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ k ≤ ord, ∀ z ∈ site.obs o,
      (wPos : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hStageA :
      let Out := E (criticalDim n - n)
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left))
    (hStageB :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w_pt.2.1 w_pt.2.2 ξ (cell.right pt) (cell.left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp)
    {count₀ count₁ : ℕ} (hPos₀ : 0 < count₀) (hPos₁ : 0 < count₁)
    (room₀ : Fin count₀ → ↥E₀.labels) (sheet₀ : Fin count₀ → Fin (R₀ (room₀ ·).val).packet.count)
    (ctr₀ : Fin count₀ → X) (d₀ : Pos)
    (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (node₀ : ∀ u : Fin count₀, radialMomentBody (arity₀ (room₀ u)))
    (src₀ : Fin count₀ → FixedGaussianMaterial site)
    (hSrc₀ : ∀ u, (src₀ u).source = own₀ (room₀ u).val ∧ (src₀ u).center = ctr₀ u ∧
      (src₀ u).frequency =
        ((R₀ (room₀ u).val).packet.original (sheet₀ u)).frequency
          (ctr₀ u, ((R₀ (room₀ u).val).packet.original (sheet₀ u)).offset (ctr₀ u) +
            (R₀ (room₀ u).val).packet.samplingRadius •
              ((R₀ (room₀ u).val).packet.key (sheet₀ u)
                (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                  (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ u))).val))
    (hBallWin₀ : ∀ u, closedBall (ctr₀ u) ((wPos : ℝ) / 2) ⊆ (R₀ (room₀ u).val).packet.window)
    (hSep₀ : ∀ u,
      Endpoint.SpectralSeparated
        ((R₀ (room₀ u).val).packet.fieldRatio (sheet₀ u) (ctr₀ u)
          ((R₀ (room₀ u).val).packet.key (sheet₀ u)
            (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
              (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ u))))
        (site.amplitude ^ par.η))
    (room₁ : Fin count₁ → ↥E₁.labels) (sheet₁ : Fin count₁ → Fin (R₁ (room₁ ·).val).packet.count)
    (ctr₁ : Fin count₁ → X) (d₁ : Pos)
    (hd₁Eq : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (node₁ : ∀ k : Fin count₁, radialMomentBody (arity₁ (room₁ k)))
    (src₁ : Fin count₁ → FixedGaussianMaterial site)
    (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val ∧ (src₁ k).center = ctr₁ k ∧
      (src₁ k).frequency =
        ((R₁ (room₁ k).val).packet.original (sheet₁ k)).frequency
          (ctr₁ k, ((R₁ (room₁ k).val).packet.original (sheet₁ k)).offset (ctr₁ k) +
            (R₁ (room₁ k).val).packet.samplingRadius •
              ((R₁ (room₁ k).val).packet.key (sheet₁ k)
                (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                  (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ k))).val))
    (hBallWin₁ : ∀ k, closedBall (ctr₁ k) ((wPos : ℝ) / 2) ⊆ (R₁ (room₁ k).val).packet.window)
    (hSep₁ : ∀ k,
      Endpoint.SpectralSeparated
        ((R₁ (room₁ k).val).packet.fieldRatio (sheet₁ k) (ctr₁ k)
          ((R₁ (room₁ k).val).packet.key (sheet₁ k)
            (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
              (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ k))))
        (site.amplitude ^ par.η)) :
    let φ_L : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k)))
    let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
    let keyOwner_L : Reg → L := fun k => own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val
    let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyScale_L : Reg → Pos := fun _ => d₀
    let φ_R : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k)))
    let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
    let keyOwner_R : Reg → L := fun k => own₁ (room₁ (idxClamp hPos₁ (Sum.elim id id k))).val
    let keyCenter_R : Reg → X := fun k => ctr₁ (idxClamp hPos₁ (Sum.elim id id k))
    let keyScale_R : Reg → Pos := fun _ => d₁
    (∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) ∧
    (∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim
        (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
        (mergeLeftRightKeys keyOwner_L keyOwner_R) (mergeLeftRightKeys keyCenter_L keyCenter_R)
        (mergeLeftRightKeys keyScale_L keyScale_R)
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) := by
  intro φ_L tune_L keyOwner_L keyCenter_L keyScale_L φ_R tune_R keyOwner_R keyCenter_R keyScale_R
  have hL (u : Fin count₀) :
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left (.inl u.val) := by
    have hu : idxClamp hPos₀ u.val = u := idxClamp_lt hPos₀ u
    let R_u := R₀ (room₀ u).val
    let θ_u := R_u.packet.key (sheet₀ u)
      (radialMomentCommonRead R_u.packet.sheet R_u.packet.arity (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ u))
    have hPhEq : rimAffineOfMat rim (src₀ u) =
        (rim.affine site.center site.scale (own₀ (room₀ u).val)
          ((R_u.packet.original (sheet₀ u)).frequency
            (ctr₀ u, (R_u.packet.original (sheet₀ u)).offset (ctr₀ u) + R_u.packet.samplingRadius • θ_u.val))
          (-((R_u.packet.original (sheet₀ u)).frequency
            (ctr₀ u, (R_u.packet.original (sheet₀ u)).offset (ctr₀ u) + R_u.packet.samplingRadius • θ_u.val)
            (ctr₀ u)))).phase := by
      unfold rimAffineOfMat
      rw [(hSrc₀ u).1, (hSrc₀ u).2.1, (hSrc₀ u).2.2]
    have hConst := keySlotConditioningWitness_of_radialRoom cbk hr bank rim
      (fun _ => rimAffineOfMat rim (src₀ u)) (fun _ => (d₀ : ℝ) ^ 2)
      (fun _ => own₀ (room₀ u).val) (fun _ => ctr₀ u) (fun _ => d₀)
      stage par ord wPos hcG (.inl u.val) (Or.inl rfl) hd₀Eq rfl hSiteExp
      R_u (trace₀ (room₀ u).val) (sheet₀ u)
      (hBallWin₀ u (mem_closedBall_self (half_pos wPos.property).le)) θ_u (hSep₀ u)
      (hRowBd₀ (room₀ u).val) hWle2t (hWinObs₀ (room₀ u).val) (hBallWin₀ u)
      (by rw [hPhEq]; exact Set.eqOn_refl _ _)
      (fun z hz v => hGram _ z (hWinObs₀ (room₀ u).val hz.1) v)
      (fun j' hj' z hz => hPosG _ j' hj' z (hWinObs₀ (room₀ u).val hz.1))
      (hStageA (own₀ (room₀ u).val)) (hStageB (own₀ (room₀ u).val))
    exact keySlotConditioningWitness_congr_key
      (show rimAffineOfMat rim (src₀ u) = φ_L (.inl u.val) by dsimp only [φ_L]; rw [hu])
      rfl
      (show own₀ (room₀ u).val = keyOwner_L (.inl u.val) by dsimp only [keyOwner_L]; rw [hu])
      (show ctr₀ u = keyCenter_L (.inl u.val) by dsimp only [keyCenter_L]; rw [hu])
      rfl hConst
  have hR (k : Fin count₁) :
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_R tune_R keyOwner_R keyCenter_R keyScale_R
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left (.inl k.val) := by
    have hk : idxClamp hPos₁ k.val = k := idxClamp_lt hPos₁ k
    let R_k := R₁ (room₁ k).val
    let θ_k := R_k.packet.key (sheet₁ k)
      (radialMomentCommonRead R_k.packet.sheet R_k.packet.arity (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ k))
    have hPhEq : rimAffineOfMat rim (src₁ k) =
        (rim.affine site.center site.scale (own₁ (room₁ k).val)
          ((R_k.packet.original (sheet₁ k)).frequency
            (ctr₁ k, (R_k.packet.original (sheet₁ k)).offset (ctr₁ k) + R_k.packet.samplingRadius • θ_k.val))
          (-((R_k.packet.original (sheet₁ k)).frequency
            (ctr₁ k, (R_k.packet.original (sheet₁ k)).offset (ctr₁ k) + R_k.packet.samplingRadius • θ_k.val)
            (ctr₁ k)))).phase := by
      unfold rimAffineOfMat
      rw [(hSrc₁ k).1, (hSrc₁ k).2.1, (hSrc₁ k).2.2]
    have hConst := keySlotConditioningWitness_of_radialRoom cbk hr bank rim
      (fun _ => rimAffineOfMat rim (src₁ k)) (fun _ => (d₁ : ℝ) ^ 2)
      (fun _ => own₁ (room₁ k).val) (fun _ => ctr₁ k) (fun _ => d₁)
      stage par ord wPos hcG (.inl k.val) (Or.inr rfl) hd₁Eq rfl hSiteExp
      R_k (trace₁ (room₁ k).val) (sheet₁ k)
      (hBallWin₁ k (mem_closedBall_self (half_pos wPos.property).le)) θ_k (hSep₁ k)
      (hRowBd₁ (room₁ k).val) hWle2t (hWinObs₁ (room₁ k).val) (hBallWin₁ k)
      (by rw [hPhEq]; exact Set.eqOn_refl _ _)
      (fun z hz v => hGram _ z (hWinObs₁ (room₁ k).val hz.1) v)
      (fun j' hj' z hz => hPosG _ j' hj' z (hWinObs₁ (room₁ k).val hz.1))
      (hStageA (own₁ (room₁ k).val)) (hStageB (own₁ (room₁ k).val))
    exact keySlotConditioningWitness_congr_key
      (show rimAffineOfMat rim (src₁ k) = φ_R (.inl k.val) by dsimp only [φ_R]; rw [hk])
      rfl
      (show own₁ (room₁ k).val = keyOwner_R (.inl k.val) by dsimp only [keyOwner_R]; rw [hk])
      (show ctr₁ k = keyCenter_R (.inl k.val) by dsimp only [keyCenter_R]; rw [hk])
      rfl hConst
  exact ⟨totalize_left_keySlotConditioning hPos₀ (fun u => rimAffineOfMat rim (src₀ u))
      (fun u => own₀ (room₀ u).val) ctr₀ d₀ hL,
    totalize_twoBand_keySlotConditioning hPos₀ hPos₁
      (fun u => rimAffineOfMat rim (src₀ u)) (fun u => own₀ (room₀ u).val) ctr₀ d₀
      (fun k => rimAffineOfMat rim (src₁ k)) (fun k => own₁ (room₁ k).val) ctr₁ d₁ hL hR⟩

end TotalizedTwoBandConditioning


end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainTransportSubBall
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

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

/-! ## Section 1: Admission, Nonempty Lattice Sites & Gaussian Menu Frequency Identification -/

section BasicRoomHelpers

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n

/-- Proves `E₀.admitsBand R order par x site.amplitude i a` for any partition `E₀` with
`E₀.width = fun xm => (R xm).radius / 2` on a window-ball room family (covers both Band 0 `R`
and Band 1 `R_shrunk` constructed by `exists_reached_gaussian_partition_with_small_cover`). -/
theorem room_admitsBand_of_window_ball
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (hKept : E₀.width = fun xm => (R xm).radius / 2)
    {t : ℝ}
    (hWinBall : ∀ xm : M, (R xm).packet.window = ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (owner xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hRad2t : ∀ xm : M, 2 * (R xm).radius < t)
    (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (hband : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (hPrice : ∀ xm : M, 8 * site.amplitude ^ (x / 2 - par.β) ≤ (R xm).radius) :
    ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count),
      E₀.admitsBand R order par x site.amplitude i a := by
  have hCollar (j : ↥E₀.labels) :
      closedBall (R j.val).center (2 * (R j.val).radius) ⊆
        CenteredGaussianMenu.sourceInterior site (owner j.val) := by
    have hWinIn : (R j.val).packet.window ⊆
        CenteredGaussianMenu.sourceInterior site (owner j.val) := by
      refine interior_maximal (fun z hz => ?_) (by rw [hWinBall j.val]; exact isOpen_ball)
      have hzObs : z ∈ site.obs (owner j.val) := hWinObs j.val hz
      exact ⟨nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (owner j.val)) _ _ hzObs,
        hObsWin (owner j.val) z hzObs⟩
    exact (closedBall_subset_ball (hRad2t j.val)).trans (by rw [← hWinBall j.val]; exact hWinIn)
  have hxGe : blockExponent stage ≤ x := by
    rcases hband with rfl | rfl <;> linarith only [par.beta_pos]
  have hSmallW : Real.sqrt (site.amplitude ^ x) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_one site.positive.le site.small (by linarith only [blockExponent_pos stage, hxGe])
  have hRoots : Real.sqrt (site.amplitude ^ x) ≤ site.amplitude ^ (x / 2 - par.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.beta_pos])
  intro i a
  obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order hKept hCollar i a
  have hCapOk : site.amplitude ^ (x / 2 - par.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [capEq]; linarith only [hPrice i.val]
  have hOff := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg site.positive.le (x / 2 - par.β))
  refine ⟨hSmallW, hRoots.trans hCapOk, hCapOk, ?_⟩
  rw [congrFun hKept i.val]
  nlinarith only [hOff, hPrice i.val]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
/-- Any closed ball of radius at least `√n * step` contains at least one `physicalLatticeSite`. -/
theorem physicalLatticeSites_closedBall_nonempty
    (c : X) {rad : ℝ} (step : Pos) (hRad : Real.sqrt (n : ℝ) * (step : ℝ) ≤ rad) :
    (physicalLatticeSites (closedBall c rad) (isCompact_closedBall c rad) step).Nonempty := by
  let m : Fin n → ℤ := fun j => -⌊c j / (step : ℝ)⌋
  refine ⟨m, (mem_physicalLatticeSites _ (isCompact_closedBall c rad) step m).mpr ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have hCoord (j : Fin n) : ‖(physicalLatticeSite (step : ℝ) m - c) j‖ ≤ (step : ℝ) := by
    have hVal : (physicalLatticeSite (step : ℝ) m - c) j = (step : ℝ) * (⌊c j / (step : ℝ)⌋ : ℝ) - c j := by
      change (-(step : ℝ)) * ((-⌊c j / (step : ℝ)⌋ : ℤ) : ℝ) - c j = _
      push_cast; ring
    rw [hVal, Real.norm_eq_abs, abs_sub_comm]
    have hfl1 : (⌊c j / (step : ℝ)⌋ : ℝ) ≤ c j / (step : ℝ) := Int.floor_le _
    have hfl2 : c j / (step : ℝ) < (⌊c j / (step : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : (step : ℝ) * (⌊c j / (step : ℝ)⌋ : ℝ) ≤ c j := by
      have := mul_le_mul_of_nonneg_left hfl1 step.property.le
      rwa [mul_div_cancel₀ _ step.property.ne'] at this
    have hm2 : c j < (step : ℝ) * ((⌊c j / (step : ℝ)⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hfl2 step.property
      rwa [mul_div_cancel₀ _ step.property.ne'] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hm1)]
    linarith only [hm2]
  have hSq : ‖physicalLatticeSite (step : ℝ) m - c‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * (step : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      ∑ j : Fin n, ‖(physicalLatticeSite (step : ℝ) m - c) j‖ ^ 2
          ≤ ∑ _j : Fin n, (step : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hCoord j) 2
      _ = (n : ℝ) * (step : ℝ) ^ 2 := by simp [nsmul_eq_mul]
  have hLe : ‖physicalLatticeSite (step : ℝ) m - c‖ ≤ Real.sqrt (n : ℝ) * (step : ℝ) := by
    nlinarith only [hSq, norm_nonneg (physicalLatticeSite (step : ℝ) m - c),
      mul_nonneg (Real.sqrt_nonneg (n : ℝ)) step.property.le]
  exact hLe.trans hRad

/-- Exact frequency identification between `(E₀.gaussian R order i).menu j` and
`(R i.val).packet.original j` at every active point `z ∈ (R i.val).active`. -/
theorem room_gaussian_menu_frequency_eq
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R) (order : ℕ)
    (i : ↥E₀.labels) (j : Fin (R i.val).packet.count)
    (θ : (R i.val).packet.commonBody) (d : ℝ) {z : X} (hz : z ∈ (R i.val).active) :
    (((E₀.gaussian R order i).menu j).mark θ (d, z)).frequency =
      ((R i.val).packet.original j).frequency
        (z, ((R i.val).packet.original j).offset z +
          (R i.val).packet.samplingRadius • ((R i.val).packet.key j θ).val) := by
  let P := (R i.val).packet
  let pt := (z, (P.original j).offset z + P.samplingRadius • (P.key j θ).val)
  change (P.sheetPolynomial j ((R i.val).ground.gate z) pt d).frequency = (P.original j).frequency pt
  rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds]
  change (1 : ℝ) • (P.original j).frequency pt = (P.original j).frequency pt
  exact one_smul ℝ _

end BasicRoomHelpers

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

/-! ## Section 3: Enlarged Covers, `rim.affine` Registers & One-Call Transport Carrier Transfer -/

section EnlargedCoversAndRimCarriers

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL} {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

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
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (laws₀ (own₀ xm)) (bodies₀ (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (laws₁ (own₁ xm)) (bodies₁ (own₁ xm)) r₁ xm)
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
    (Live : L → (Fin n → ℤ) → Prop) :
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₁ : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
    let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
    let packets₀ := fun v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀) =>
      radialFixedMomentPacket_of_subBall_weights hslots₀ (node₀ v) (weight₀ v) (hpos₀ v) (htot₀ v)
    let packets₁ := fun v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁) =>
      radialFixedMomentPacket_of_subBall_weights hslots₁ (node₁ v) (weight₁ v) (hpos₁ v) (htot₁ v)
    let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ 0 i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
    let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ 0 i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
    let prim₀ := fun i => E₀.chargedGridPrimary R₀ 0 0 0 par (Or.inl rfl) i d₀ step₀
    let prim₁ := fun i => E₁.chargedGridPrimary R₁ 0 0 0 par (Or.inr rfl) i d₁ step₁
    let U₀ : Weight := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : Weight := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
      fun k => Finsupp.single (.inr k.val) 1⟩
    let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
    let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
    let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
    let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
    let pick₀ := fun l : Fin U₀.weight.count => index₀ (room₀ l) ((Fintype.equivFin lay₀).symm l).1.2
    let pick₁ := fun l : Fin P₀.weight.count => index₁ (room₁ l) ((Fintype.equivFin lay₁).symm l).1.2
    let slot₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).2.2
    let slot₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).2.2
    (∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
       (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
       (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val),
       let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁
       let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
       let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
       let instW2 := site.withMaterialPhases phaseW2 wavesW2
       ∀ (cover₀ : MixedPrimaryCover instW2 U₀) (cover₁ : MixedPrimaryCover instW2 P₀),
         E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ →
         E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ →
         (∀ a, cover₀.body a ⊆ closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β)))) →
         (∀ k, cover₁.body k ⊆ closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))) →
         (∀ a, (src₀ a).center = physicalLatticeSite (step₀ : ℝ) (pick₀ a).2.val ∧ ‖(src₀ a).frequency‖ ≤ value₀) →
         (∀ k, (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∧ ‖(src₁ k).frequency‖ ≤ value₁) →
         ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
           let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover₀ o (O_cell o idx)
           let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover₁ o (O_cell o idx)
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
               ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
                   (site.chart o).symm z ∈ site.window (src₀ u).source ∧
                   (instW2.phase o l =ᶠ[𝓝 z]
                     fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
                 (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
                   (site.chart o).symm z ∈ site.window (src₁ k).source ∧
                   (instW2.phase o l =ᶠ[𝓝 z]
                     fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)))))) →
    ∃ (hPos₀ : 0 < U₀.weight.count) (hPos₁ : 0 < P₀.weight.count)
      (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
      (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site),
      let φ_L : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k)))
      let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
      let keyOwner_L : Reg → L := fun k => own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val
      let keyCenter_L : Reg → X := fun k => physicalLatticeSite (step₀ : ℝ) (pick₀ (idxClamp hPos₀ (Sum.elim id id k))).2.val
      let keyScale_L : Reg → Pos := fun _ => d₀
      let φ_R : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k)))
      let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
      let keyOwner_R : Reg → L := fun k => own₁ (room₁ (idxClamp hPos₁ (Sum.elim id id k))).val
      let keyCenter_R : Reg → X := fun k => physicalLatticeSite (step₁ : ℝ) (pick₁ (idxClamp hPos₁ (Sum.elim id id k))).2.val
      let keyScale_R : Reg → Pos := fun _ => d₁
      let live_L := site.withMaterialPhases φ_L tune_L
      let φ_both := mergeLeftRightPhases φ_L φ_R
      let tune_both := mergeLeftRightWaves tune_L tune_R
      let live_both := site.withMaterialPhases φ_both tune_both
      -- Exact source, center & frequency match for every Band-0 and Band-1 slot
      (∀ u : Fin U₀.weight.count,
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
        φ_L (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ k : Fin P₀.weight.count,
        (src₁ k).source = own₁ (room₁ k).val ∧
        (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∧
        (src₁ k).frequency =
          ((R₁ (room₁ k).val).packet.original (pick₁ k).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val,
             ((R₁ (room₁ k).val).packet.original (pick₁ k).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val) +
               (R₁ (room₁ k).val).packet.samplingRadius •
                 ((R₁ (room₁ k).val).packet.key (pick₁ k).1
                   (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                     (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))).val) ∧
        φ_R (.inl k.val) = rimAffineOfMat rim (src₁ k)) ∧
      -- One-call carrier transfer for ANY transport primaries `(U_tr, P_tr)` inside the universal compact bodies
      (∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover live_L U_tr)
        (cover_tr_1 : MixedPrimaryCover live_both P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin U₀.weight.count)
        (hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (room₀ (emb₀ u)).val)
        (hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin P₀.weight.count)
        (hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (room₁ (emb₁ v)).val)
        (hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover live_both U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          let pal_tr_0_L := fourierCellPrimaryPalette live_L U_tr cover_tr_0 o (O_cell o idx)
          let pal_tr_0_B := fourierCellPrimaryPalette live_both U_tr cover_tr_0_both o (O_cell o idx)
          let pal_tr_1_B := fourierCellPrimaryPalette live_both P_tr cover_tr_1 o (O_cell o idx)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) := by
  classical
  intro d₀ d₁ index₀ index₁ packets₀ packets₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁
    room₀ room₁ pick₀ pick₁ slot₀ slot₁ hW2All
  -- 1. Prove `0 < U₀.weight.count` and `0 < P₀.weight.count` from `Nonempty M`
  obtain ⟨x₀⟩ := hMne
  have hPos₀ : 0 < U₀.weight.count := by
    obtain ⟨y₀, hy₀, _⟩ := E₀.covered x₀
    let i₀ : ↥E₀.labels := ⟨y₀, hy₀⟩
    obtain ⟨m₀, hm₀⟩ := physicalLatticeSites_closedBall_nonempty (R₀ i₀.val).center step₀ (hStepFit₀ i₀)
    have hNe : Nonempty (E₀.chargedGridIndex R₀ i₀ step₀) := ⟨(⟨0, hCntPos₀ i₀⟩, ⟨m₀, hm₀⟩)⟩
    have hCardPos : 0 < Fintype.card (E₀.chargedGridIndex R₀ i₀ step₀) := Fintype.card_pos
    have hLayNe : Nonempty lay₀ := ⟨⟨⟨i₀, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₀⟩⟩⟩
    exact Fintype.card_pos
  have hPos₁ : 0 < P₀.weight.count := by
    obtain ⟨y₁, hy₁, _⟩ := E₁.covered x₀
    let i₁ : ↥E₁.labels := ⟨y₁, hy₁⟩
    obtain ⟨m₁, hm₁⟩ := physicalLatticeSites_closedBall_nonempty (R₁ i₁.val).center step₁ (hStepFit₁ i₁)
    have hNe : Nonempty (E₁.chargedGridIndex R₁ i₁ step₁) := ⟨(⟨0, hCntPos₁ i₁⟩, ⟨m₁, hm₁⟩)⟩
    have hCardPos : 0 < Fintype.card (E₁.chargedGridIndex R₁ i₁ step₁) := Fintype.card_pos
    have hLayNe : Nonempty lay₁ := ⟨⟨⟨i₁, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₁⟩⟩⟩
    exact Fintype.card_pos
  -- 2. Construct dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)`
  obtain ⟨rawCov₀, _, _, src₀, layoutRaw₀, smallBody₀, rows₀⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ 0 0 0 sheets₀ slots₀ 0 par
      (Or.inl rfl) site.small step₀ hStep₀ w₀ hWithin₀ hBumps₀ hSiteSmall hCntLe₀ hCut₀
      rate₀ value₀ hRate₀ hEarly₀ hAdm₀ atoms₀ (fun _ _ => le_rfl) other later
  obtain ⟨rawCov₁, _, _, src₁, layoutRaw₁, smallBody₁, rows₁⟩ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ 0 0 0 sheets₁ slots₁ 0 par
      (Or.inr rfl) site.small step₁ hStep₁ w₁ hWithin₁ hBumps₁ hSiteSmall hCntLe₁ hCut₁
      rate₁ value₁ hRate₁ hEarly₁ hAdm₁ atoms₁ (fun _ _ => le_rfl) other later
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
  obtain ⟨cover_en₀, layout_en₀, hSmall_en₀, hSrc_en₀, hPrim_en₀, hExtra_en₀⟩ :=
    enlarge_chargedBufferedCover_for_transport (installed := instW2) (fun _ => rfl) R₀ E₀ w₀ hBumps₀ hWide₀
      (U_tgt := U₀) rfl (fun a => .inl a.val) (fun _ => rfl)
      rawCov₀ src₀ (E₀.chargedGridPhaseData R₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ layoutRaw₀
      cutRad₀ (fun a => by rw [(rows₀ a).2.2.1]; exact smallBody₀ a)
      extraBody₀ (fun a => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  obtain ⟨cover_en₁, layout_en₁, hSmall_en₁, hSrc_en₁, hPrim_en₁, hExtra_en₁⟩ :=
    enlarge_chargedBufferedCover_for_transport (installed := instW2) (fun _ => rfl) R₁ E₁ w₁ hBumps₁ hWide₁
      (U_tgt := P₀) rfl (fun k => .inr k.val) (fun _ => rfl)
      rawCov₁ src₁ (E₁.chargedGridPhaseData R₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ layoutRaw₁
      cutRad₁ (fun k => by rw [(rows₁ k).2.2.1]; exact smallBody₁ k)
      extraBody₁ (fun k => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  -- 4. Instantiate W2 carrier oracle + solving-ball affine germs on `(cover_en₀, cover_en₁)`
  have hW2Inst := hW2All src₀ src₁ hSrc₁Std cover_en₀ cover_en₁ layout_en₀ layout_en₁
    hSmall_en₀ hSmall_en₁
    (fun a => ⟨(rows₀ a).2.2.1, (rows₀ a).2.2.2.2.1⟩)
    (fun k => ⟨(rows₁ k).2.2.1, (rows₁ k).2.2.2.2.1⟩)
  -- 5. Exact frequency equality for every `src₀ u` and `src₁ k`
  have hFreq₀ (u : Fin U₀.weight.count) :
      (src₀ u).frequency =
        ((R₀ (room₀ u).val).packet.original (pick₀ u).1).frequency
          (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val,
           ((R₀ (room₀ u).val).packet.original (pick₀ u).1).offset (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val) +
             (R₀ (room₀ u).val).packet.samplingRadius •
               ((R₀ (room₀ u).val).packet.key (pick₀ u).1
                 (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                   (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))).val) := by
    have h1 := (layoutRaw₀.1 u).2.2.2.1
    have hAct : physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∈ (R₀ (room₀ u).val).active :=
      ((E₀.buffer (room₀ u).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp (pick₀ u).2.property)
    exact h1.trans (room_gaussian_menu_frequency_eq R₀ E₀ 0 (room₀ u) (pick₀ u).1 _ (d₀ : ℝ) hAct)
  have hFreq₁ (k : Fin P₀.weight.count) :
      (src₁ k).frequency =
        ((R₁ (room₁ k).val).packet.original (pick₁ k).1).frequency
          (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val,
           ((R₁ (room₁ k).val).packet.original (pick₁ k).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val) +
             (R₁ (room₁ k).val).packet.samplingRadius •
               ((R₁ (room₁ k).val).packet.key (pick₁ k).1
                 (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                   (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))).val) := by
    have h1 := (layoutRaw₁.1 k).2.2.2.1
    have hAct : physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∈ (R₁ (room₁ k).val).active :=
      ((E₁.buffer (room₁ k).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp (pick₁ k).2.property)
    exact h1.trans (room_gaussian_menu_frequency_eq R₁ E₁ 0 (room₁ k) (pick₁ k).1 _ (d₁ : ℝ) hAct)
  refine ⟨hPos₀, hPos₁, src₀, src₁, ?_, ?_, ?_⟩
  · intro u
    refine ⟨(layoutRaw₀.2 u).1, (rows₀ u).2.2.1, hFreq₀ u, ?_⟩
    dsimp only; rw [idxClamp_lt hPos₀ u]
  · intro k
    refine ⟨hSrc₁Std k, (rows₁ k).2.2.1, hFreq₁ k, ?_⟩
    dsimp only; rw [idxClamp_lt hPos₁ k]
  · intro U_tr P_tr cover_tr_0 cover_tr_1 emb₀ hSrcTr₀ hPrimTr₀ hBodyTr₀ emb₁ hSrcTr₁ hPrimTr₁ hBodyTr₁
      cover_tr_0_both o idx hLive
    have hW2Cell := hW2Inst o idx hLive
    exact transport_twoBand_carriers_on_rim_affine (q := q) site rim j₀ dual basis rates budget J
      src₀ src₁ d₀ d₁ (blockExponent stage) par.β Δ phaseW2 wavesW2
      (fun a => by simp only [wavesW2, twoPartitionWaveRegister, dif_pos a.isLt])
      (fun k => by simp only [wavesW2, twoPartitionWaveRegister, dif_pos k.isLt])
      cover_en₀ cover_en₁ hPrim_en₀
      (fun k => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k))))
      (fun k => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k))))
      (fun _ => (d₀ : ℝ) ^ 2) (fun _ => (d₁ : ℝ) ^ 2)
      (fun a => by dsimp only; rw [idxClamp_lt hPos₀ a])
      (fun k => by dsimp only; rw [idxClamp_lt hPos₁ k])
      (fun _ => rfl) (fun _ => rfl)
      cover_tr_0 cover_tr_1 emb₀
      (fun u => (hPrimTr₀ u).trans (hPrim_en₀ (emb₀ u)).symm)
      (fun u => by
        have hSrcEq : cover_tr_0.source u = cover_en₀.source (emb₀ u) := by
          rw [hSrcTr₀ u, hSrc_en₀ (emb₀ u), (rows₀ (emb₀ u)).1]
        rw [hSrcEq]
        exact Set.image_mono ((hBodyTr₀ u).trans (hExtra_en₀ (emb₀ u))))
      emb₁
      (fun v => (hPrimTr₁ v).trans (hPrim_en₁ (emb₁ v)).symm)
      (fun v => by
        have hSrcEq : cover_tr_1.source v = cover_en₁.source (emb₁ v) := by
          rw [hSrcTr₁ v, hSrc_en₁ (emb₁ v), (rows₁ (emb₁ v)).1]
        rw [hSrcEq]
        exact Set.image_mono ((hBodyTr₁ v).trans (hExtra_en₁ (emb₁ v))))
      o (O_cell o idx) (c_cell o idx) r_cell hrCell hW2Cell.1 hW2Cell.2

end EnlargedCoversAndRimCarriers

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

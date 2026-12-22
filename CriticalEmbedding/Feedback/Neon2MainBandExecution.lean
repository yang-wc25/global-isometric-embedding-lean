import CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
import CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
import CriticalEmbedding.NewBatch09.Normal.ShapeEntryReserve

/-!
# Generic Single-Band Transport Execution (`Neon2MainBandExecution`)

Module 3C-2 on the unconditional `Neon2UnconditionalMain` critical path. Bridges Layer 1B
(`Neon2MainRoomTransportPack`) and Layer 2 (`Neon2MainSingleBandSolver`) into a single reusable
band executor invoked verbatim for BOTH Band 0 (`site`, `w = t / 128`, `d = d₀`) and Band 1
(`{ site with demand := T_unit }`, `w = d₀`, `d = d₁`):

1. **Section 1 — Room Outer-Minus-Taylor Hermitian Sum & Uniform-Dimension Stage-A Prices**:
   - `compactMarkBox_mono`: monotonicity of `compactMarkBox` in `M_c` (yielding ONE `univGrowingMenu`
     `U` across all angular dimensions `d_ang ≤ D_ang_max`).
   - `room_outerWave_hermitian_diff_sum_jet`: sums `outerWave_hermitian_diff_jet` over all
     `(a, m, l)` in one room, cancelling `(d / r_step)^n * (r_step / d)^n = 1` identically via
     the active lattice-ball overlap bound `≤ (2 * R_χ + 3)^n * (ρ_cut⁻¹)^n * (d / r_step)^n`!
   - `exists_uniform_angDim_transport_prices`: pure Stage-A aggregation across all
     `d_ang : Fin (D_ang_max + 1)` of `exists_room_history_gradeMatched_jets`,
     `room_monomial_homotopy_from_taylorCoeff`, `exists_room_sourceProjection_price`,
     `room_continuum_transport_spec`, and `univGrowingMenu_attenuated_profile_jet`!
2. **Section 2 — Per-Room Base Geometry, `PhysicalShapeRowSource` & `RealizedNormalMean.SourcePrices`**:
   - `room_base_sourcePrices_and_shapeSource`: zero-`cbk` helper building `PhysicalShapeRowSource`
     (with pure Stage-A `α_src := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹`),
     `RealizedNormalMean.SourcePrices` (with `forcing = 0`, pure Stage-A `lower = α_src`, `frame = 2`,
     `row l = ‖physicalNormalColumnRead j₀ l‖ * B_row`), `PhysicalSourceRowGeometry`, and
     zero-`H₂` `normalSynthesisMap` `ForcingJet`!
3. **Section 3 — Generic Single-Band Executor (`execute_transport_band_on_partition`)**:
   - Chains `room_base_sourcePrices_and_shapeSource` + `room_subBall_transport_pack_of_trace` +
     `exists_uniform_subBall_quadrature_and_angNorm_prices` + `room_outerWave_hermitian_diff_sum_jet`
     + `solve_singleBand_transport_primary_and_mean`, delivering `(W_tr, cover_tr, md, eW)` with
     all Stage-0 primary, mean, and arbitrary-`(N_att, P_mom)` attenuated velocity certificates!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainBandExecution

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Box Monotonicity, Room Outer-Minus-Taylor Sum & Uniform-Dimension Stage-A Prices -/

section UniformPricesAndDiffSum

/-- Monotonicity of `compactMarkBox` in the coefficient radius `M_c`. -/
theorem compactMarkBox_mono {J : Type*} [Fintype J] {n : ℕ}
    {M_w M_wt M_ξ M_d c_pd M_ch M_c₁ M_c₂ : ℝ} (hLe : M_c₁ ≤ M_c₂) :
    compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c₁ ⊆
      compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c₂ := by
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h1, h2, closedBall_subset_closedBall hLe h3.1, closedBall_subset_closedBall hLe h3.2⟩

private lemma int_icc_card_le_real (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌊a⌋ ⌈b⌉).card : ℝ) ≤ (b - a) + 3 := by
  have hfl : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hcl : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  have hflGt : a - 1 < (⌊a⌋ : ℝ) := by linarith [Int.lt_floor_add_one a]
  have hclLt : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have hLeInt : ⌊a⌋ ≤ ⌈b⌉ := by
    have : (⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := hfl.trans (hab.trans hcl)
    exact_mod_cast this
  rw [Int.card_Icc]
  have hDiff : 0 ≤ ⌈b⌉ + 1 - ⌊a⌋ := by omega
  have hCast : ((⌈b⌉ + 1 - ⌊a⌋).toNat : ℝ) = ((⌈b⌉ : ℝ) + 1 - (⌊a⌋ : ℝ)) := by
    have h1 : ((⌈b⌉ + 1 - ⌊a⌋).toNat : ℤ) = ⌈b⌉ + 1 - ⌊a⌋ := Int.toNat_of_nonneg hDiff
    exact_mod_cast h1
  rw [hCast]
  linarith only [hflGt, hclLt]

private lemma active_latticeSites_ball_card_le {n : ℕ} (sites : Finset (Fin n → ℤ))
    (r_step : Pos) (x : E n) {R : ℝ} (hR : 0 ≤ R) :
    ((sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R)).card : ℝ) ≤
      (2 * (R / (r_step : ℝ)) + 3) ^ n := by
  let lo : Fin n → ℤ := fun j => ⌊(-x j - R) / (r_step : ℝ)⌋
  let hi : Fin n → ℤ := fun j => ⌈(-x j + R) / (r_step : ℝ)⌉
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)
  have hSub : sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R) ⊆ box := by
    intro m hm
    have hDist : ‖x - physicalLatticeSite (r_step : ℝ) m‖ ≤ R := by
      simpa only [dist_eq_norm] using (Finset.mem_filter.mp hm).2
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have hCoord : |x j - physicalLatticeSite (r_step : ℝ) m j| ≤ R := by
      have h1 := PiLp.norm_apply_le (x - physicalLatticeSite (r_step : ℝ) m) j
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans hDist
    have hVal : physicalLatticeSite (r_step : ℝ) m j = -(r_step : ℝ) * (m j : ℝ) := by
      change (-(r_step : ℝ)) * (m j : ℝ) = _; rfl
    rw [hVal, abs_le] at hCoord
    have hLo : (-x j - R) / (r_step : ℝ) ≤ (m j : ℝ) := by
      rw [div_le_iff₀ r_step.property]; linarith only [hCoord.1]
    have hHi : (m j : ℝ) ≤ (-x j + R) / (r_step : ℝ) := by
      rw [le_div_iff₀ r_step.property]; linarith only [hCoord.2]
    exact ⟨Int.floor_le_iff.mpr hLo, Int.le_ceil_iff.mpr (by
      have hlt : (m j : ℝ) - 1 < (-x j + R) / (r_step : ℝ) := by linarith only [hHi]
      exact_mod_cast hlt)⟩
  have hCardLe : (sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R)).card ≤ box.card :=
    Finset.card_le_card hSub
  have hBoxCard : (box.card : ℝ) = ∏ j : Fin n, ((Finset.Icc (lo j) (hi j)).card : ℝ) := by
    dsimp only [box]; rw [Fintype.card_piFinset, Nat.cast_prod]
  calc
    ((sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R)).card : ℝ)
        ≤ (box.card : ℝ) := Nat.cast_le.mpr hCardLe
    _ = ∏ j : Fin n, ((Finset.Icc (lo j) (hi j)).card : ℝ) := hBoxCard
    _ ≤ ∏ _j : Fin n, (2 * (R / (r_step : ℝ)) + 3) := by
          refine Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
          have hab : (-x j - R) / (r_step : ℝ) ≤ (-x j + R) / (r_step : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hR]) r_step.property.le
          have h1 := int_icc_card_le_real ((-x j - R) / (r_step : ℝ)) ((-x j + R) / (r_step : ℝ)) hab
          have hDiffEq : (-x j + R) / (r_step : ℝ) - (-x j - R) / (r_step : ℝ) + 3 =
              2 * (R / (r_step : ℝ)) + 3 := by field_simp [r_step.property.ne']; ring
          rwa [hDiffEq] at h1
    _ = (2 * (R / (r_step : ℝ)) + 3) ^ n := by simp

private lemma primaryCutoffBody_subset_closedBall_ex {n : ℕ} {χ : E n → ℝ} {R_χ : ℝ}
    (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ) (z : E n) (d ρ_cut : Pos) :
    primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) z d ⊆ closedBall z ((d : ℝ) / (ρ_cut : ℝ) * R_χ) := by
  intro x hx
  rw [primaryCutoffBody_offset] at hx
  have hSub : tsupport (fun y : E n => χ ((ρ_cut : ℝ) • y)) ⊆ closedBall (0 : E n) (R_χ / (ρ_cut : ℝ)) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hIn := hχSupp (subset_tsupport χ (Function.mem_support.mp hy))
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ρ_cut.property.le] at hIn
    rw [mem_closedBall, dist_zero_right, le_div_iff₀' ρ_cut.property]
    exact hIn
  have hOff := hSub hx
  rw [mem_closedBall, dist_zero_right] at hOff
  change ‖(d : ℝ)⁻¹ • (x - z)‖ ≤ R_χ / (ρ_cut : ℝ) at hOff
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)] at hOff
  rw [mem_closedBall, dist_eq_norm]
  have hMul := mul_le_mul_of_nonneg_left hOff d.property.le
  rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul] at hMul
  exact hMul.trans_eq (by ring)

/-- **Single-Room Outer-Minus-Taylor Hermitian Sum Bound (`room_outerWave_hermitian_diff_sum_jet`)**:
Sums `outerWave_hermitian_diff_jet` over all `(a, m, l)` in one room, collapsing at each point
`x ∈ (site.chart s).target` to active lattice sites within radius `(d / ρ_cut) * R_χ` and cancelling
`(d / r_step)^n * (r_step / d)^n = 1` identically (ZERO `r_step` or `L_at` blowup)! -/
theorem room_outerWave_hermitian_diff_sum_jet {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (site : MixedPhysicalSite Reg «ι» n M) (s : «ι»)
    (count L_at : ℕ) (sites : Finset (Fin n → ℤ))
    (d r_step ρ_cut : Pos) (hd1 : (d : ℝ) ≤ 1) (hrd : (r_step : ℝ) ≤ (d : ℝ)) (hρ1 : (ρ_cut : ℝ) ≤ 1)
    (χ : E n → ℝ) (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (M_ξ : ℝ) (hMξ : 0 ≤ M_ξ) (J_out : ℕ)
    (P_B E_diff : ℝ) (hPB : 0 ≤ P_B) (hEdiff : 0 ≤ E_diff)
    (B_ref B_outer : Fin count → ↥sites → Fin L_at → FixedGaussianMaterial site)
    (hRefMeta : ∀ a m l,
      (B_ref a m l).source = s ∧ (B_ref a m l).center = physicalLatticeSite (r_step : ℝ) m.val ∧
      (B_ref a m l).width = d ∧ ‖(B_ref a m l).frequency‖ ≤ M_ξ ∧
      (B_ref a m l).cutoff = (fun y => χ ((ρ_cut : ℝ) • y)))
    (hOuterMatch : ∀ a m l,
      (B_outer a m l).source = (B_ref a m l).source ∧
      (B_outer a m l).center = (B_ref a m l).center ∧
      (B_outer a m l).width = (B_ref a m l).width ∧
      (B_outer a m l).frequency = (B_ref a m l).frequency ∧
      (B_outer a m l).cutoff = (B_ref a m l).cutoff)
    (hRefJet : ∀ a m l,
      ForcingJet (J_out + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_ref a m l).realShape y) P_B ∧
      ForcingJet (J_out + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_ref a m l).imagShape y) P_B)
    (hDiffJet : ∀ a m l,
      ForcingJet (J_out + 1) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer a m l).realShape y -
          GaussianPrimary.envelope y • (B_ref a m l).realShape y) E_diff ∧
      ForcingJet (J_out + 1) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer a m l).imagShape y -
          GaussianPrimary.envelope y • (B_ref a m l).imagShape y) E_diff)
    (wtRule : Fin count → ↥sites → Fin L_at → ℝ)
    (hWtNN : ∀ a m l, 0 ≤ wtRule a m l) (hWtSum : ∀ a m, ∑ l : Fin L_at, wtRule a m l = 1)
    (amp : Fin count → E n → ℝ) (M_mag : ℝ) (hMmag : 0 ≤ M_mag)
    (hAmpBd : ∀ a (m : ↥sites), |amp a (physicalLatticeSite (r_step : ℝ) m.val)| ≤ M_mag) :
    let mag := fun (a : Fin count) (m : ↥sites) (l : Fin L_at) =>
      Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * wtRule a m l) * amp a (physicalLatticeSite (r_step : ℝ) m.val)
    let H_ref : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
      ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_ref a m l) (mag a m l)
    let H_outer : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
      ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_outer a m l) (mag a m l)
    let unitDiff : ℝ := (n : ℝ) ^ 2 * ((2 : ℝ) ^ J_out * (1 + M_ξ) ^ 2 * (2 * P_B + E_diff) * E_diff)
    ContDiffOn ℝ ∞ (chartTensorField (site.chart s) (H_outer - H_ref)) (site.chart s).target ∧
    WeightedJetBound J_out d (site.chart s).target (chartTensorField (site.chart s) (H_outer - H_ref))
      ((count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 * unitDiff) := by
  intro mag H_ref H_outer unitDiff
  have hUnitNN : 0 ≤ unitDiff := by dsimp only [unitDiff]; positivity
  let Δ (a : Fin count) (m : ↥sites) (l : Fin L_at) : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
    scaledGaussianHermitianTensor (B_outer a m l) (mag a m l) - scaledGaussianHermitianTensor (B_ref a m l) (mag a m l)
  have hEach (a : Fin count) (m : ↥sites) (l : Fin L_at) :=
    outerWave_hermitian_diff_jet site (B_ref a m l) (B_outer a m l)
      (hOuterMatch a m l).1 (hOuterMatch a m l).2.1 (hOuterMatch a m l).2.2.1
      (hOuterMatch a m l).2.2.2.1 (hOuterMatch a m l).2.2.2.2
      (by rw [(hRefMeta a m l).2.2.1]; exact hd1) M_ξ (hRefMeta a m l).2.2.2.1 J_out P_B E_diff hPB hEdiff
      (hRefJet a m l).1 (hRefJet a m l).2 (hDiffJet a m l).1 (hDiffJet a m l).2 (mag a m l)
  have hChartEq (a : Fin count) (m : ↥sites) (l : Fin L_at) : (B_ref a m l).chart = site.chart s := by
    change site.chart (B_ref a m l).source = site.chart s; rw [(hRefMeta a m l).1]
  have hBodySub (a : Fin count) (m : ↥sites) (l : Fin L_at) :
      (B_ref a m l).body ⊆ closedBall (physicalLatticeSite (r_step : ℝ) m.val) ((d : ℝ) / (ρ_cut : ℝ) * R_χ) := by
    dsimp only [FixedGaussianMaterial.body]
    rw [(hRefMeta a m l).2.1, (hRefMeta a m l).2.2.1, (hRefMeta a m l).2.2.2.2]
    exact primaryCutoffBody_subset_closedBall_ex hRχ hχSupp _ d ρ_cut
  have hSumEq : H_outer - H_ref = ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, Δ a m l := by
    dsimp only [H_outer, H_ref, Δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hChartSum : chartTensorField (site.chart s) (H_outer - H_ref) =
      fun x => ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, chartTensorField (site.chart s) (Δ a m l) x := by
    rw [hSumEq]
    funext x
    simp only [chartTensorField_sum, Finset.sum_apply]
  have hTermSm (a : Fin count) (m : ↥sites) (l : Fin L_at) :
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) (Δ a m l)) (site.chart s).target := by
    have h1 := (hEach a m l).2.1; rwa [hChartEq a m l] at h1
  have hSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart s) (H_outer - H_ref)) (site.chart s).target := by
    rw [hChartSum]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun l _ => hTermSm a m l
  refine ⟨hSm, by positivity, fun k hk x hx => ?_⟩
  let R_rad : ℝ := (d : ℝ) / (ρ_cut : ℝ) * R_χ
  let activeM : Finset (↥sites) :=
    Finset.univ.filter (fun m : ↥sites => dist x (physicalLatticeSite (r_step : ℝ) m.val) ≤ R_rad)
  have hOffZero (a : Fin count) (m : ↥sites) (hm : m ∉ activeM) (l : Fin L_at) :
      iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x = 0 := by
    have hNotBall : x ∉ closedBall (physicalLatticeSite (r_step : ℝ) m.val) R_rad := by
      intro hIn; apply hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hIn⟩
    have hNotBody : (site.chart s).symm x ∉ (B_ref a m l).chart.symm '' (B_ref a m l).body := by
      rintro ⟨y, hy, hEq⟩
      rw [hChartEq a m l] at hEq
      have hyT : y ∈ (site.chart s).target := by
        have h1 := (B_ref a m l).target hy; rwa [hChartEq a m l] at h1
      have hxy : x = y := by
        have h1 := congrArg (site.chart s) hEq
        rwa [(site.chart s).right_inv hyT, (site.chart s).right_inv hx] at h1
      exact hNotBall (hxy ▸ hBodySub a m l hy)
    have hNotCl : (site.chart s).symm x ∉ closure {p : M | Δ a m l p ≠ 0} :=
      fun h => hNotBody ((hEach a m l).1 h)
    have hOpenN : IsOpen ((site.chart s).target ∩ (site.chart s).symm ⁻¹' (closure {p : M | Δ a m l p ≠ 0})ᶜ) :=
      (site.chart s).isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
    have hEv : chartTensorField (site.chart s) (Δ a m l) =ᶠ[𝓝 x] (fun _ : E n => (0 : ChartForm (E n))) := by
      filter_upwards [hOpenN.mem_nhds ⟨hx, hNotCl⟩] with y hy
      have hZ : Δ a m l ((site.chart s).symm y) = 0 := by
        by_contra hNe; exact hy.2 (subset_closure hNe)
      ext u v; change Δ a m l ((site.chart s).symm y) _ _ = 0; rw [hZ]; rfl
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    rcases eq_or_ne k 0 with rfl | hk0
    · ext; simp
    · rw [iteratedFDeriv_const_of_ne hk0]; rfl
  have hAtTerm (a : Fin count) (m : ↥sites) (l : Fin L_at) :
      ContDiffAt ℝ k (chartTensorField (site.chart s) (Δ a m l)) x :=
    ((hTermSm a m l).contDiffAt ((site.chart s).open_target.mem_nhds hx)).of_le (by simp)
  have hDerivSum : iteratedFDeriv ℝ k (chartTensorField (site.chart s) (H_outer - H_ref)) x =
      ∑ a : Fin count, ∑ m ∈ activeM, ∑ l : Fin L_at,
        iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x := by
    rw [hChartSum,
      iteratedFDeriv_fun_sum_apply (fun a _ => ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ => hAtTerm a m l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iteratedFDeriv_fun_sum_apply (fun m _ => ContDiffAt.sum fun l _ => hAtTerm a m l),
      ← Finset.sum_subset (Finset.subset_univ activeM)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      exact iteratedFDeriv_fun_sum_apply (fun l _ => hAtTerm a m l)
    · intro m _ hm
      rw [iteratedFDeriv_fun_sum_apply (fun l _ => hAtTerm a m l)]
      exact Finset.sum_eq_zero fun l _ => hOffZero a m hm l
  have hTermBd (a : Fin count) (m : ↥sites) (l : Fin L_at) :
      (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x‖ ≤
        (mag a m l) ^ 2 * unitDiff := by
    have h1 := (hEach a m l).2.2.2 k hk x (by rw [hChartEq a m l]; exact hx)
    rwa [hChartEq a m l, (hRefMeta a m l).2.2.1] at h1
  have hSumL (a : Fin count) (m : ↥sites) :
      ∑ l : Fin L_at, (mag a m l) ^ 2 ≤ ((r_step : ℝ) / (d : ℝ)) ^ n * M_mag ^ 2 := by
    have hSq (l : Fin L_at) : (mag a m l) ^ 2 =
        (((r_step : ℝ) / (d : ℝ)) ^ n * wtRule a m l) * (amp a (physicalLatticeSite (r_step : ℝ) m.val)) ^ 2 := by
      dsimp only [mag]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg (div_nonneg r_step.property.le d.property.le) n) (hWtNN a m l))]
    simp_rw [hSq, ← Finset.sum_mul, ← Finset.mul_sum, hWtSum a m, mul_one]
    have hAmpSq : (amp a (physicalLatticeSite (r_step : ℝ) m.val)) ^ 2 ≤ M_mag ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hAmpBd a m) 2
    exact mul_le_mul_of_nonneg_left hAmpSq (by positivity)
  have hCardAct : (activeM.card : ℝ) ≤ (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * ((d : ℝ) / (r_step : ℝ)) ^ n := by
    have hCardEq : activeM.card = (sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R_rad)).card := by
      refine Finset.card_bij (fun m _ => m.val)
        (fun m hm => Finset.mem_filter.mpr ⟨m.property, (Finset.mem_filter.mp hm).2⟩)
        (fun m₁ _ m₂ _ h => Subtype.ext h)
        (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩, rfl⟩)
    rw [hCardEq]
    have hRaw := active_latticeSites_ball_card_le sites r_step x (by dsimp only [R_rad]; positivity)
    have h1Le : (1 : ℝ) ≤ (ρ_cut : ℝ)⁻¹ * ((d : ℝ) / (r_step : ℝ)) :=
      one_le_mul_of_one_le_of_one_le ((one_le_inv₀ ρ_cut.property).mpr hρ1) ((one_le_div r_step.property).mpr hrd)
    have hBase : 2 * (R_rad / (r_step : ℝ)) + 3 ≤ (2 * R_χ + 3) * ((ρ_cut : ℝ)⁻¹ * ((d : ℝ) / (r_step : ℝ))) := by
      have hReq : R_rad / (r_step : ℝ) = R_χ * ((ρ_cut : ℝ)⁻¹ * ((d : ℝ) / (r_step : ℝ))) := by
        dsimp only [R_rad]; field_simp [ρ_cut.property.ne', r_step.property.ne']
      rw [hReq]
      nlinarith only [h1Le]
    refine hRaw.trans ?_
    calc
      (2 * (R_rad / (r_step : ℝ)) + 3) ^ n
          ≤ ((2 * R_χ + 3) * ((ρ_cut : ℝ)⁻¹ * ((d : ℝ) / (r_step : ℝ)))) ^ n :=
            pow_le_pow_left₀ (by dsimp only [R_rad]; positivity) hBase n
      _ = (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * ((d : ℝ) / (r_step : ℝ)) ^ n := by
            rw [mul_pow, mul_pow, mul_assoc]
  rw [hDerivSum]
  have hCancel : ((d : ℝ) / (r_step : ℝ)) ^ n * ((r_step : ℝ) / (d : ℝ)) ^ n = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ d.property.ne', div_self r_step.property.ne', one_pow]
  calc
    (d : ℝ) ^ k * ‖∑ a : Fin count, ∑ m ∈ activeM, ∑ l : Fin L_at,
        iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x‖
        ≤ (d : ℝ) ^ k * ∑ a : Fin count, ∑ m ∈ activeM, ∑ l : Fin L_at,
            ‖iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _))) (pow_nonneg d.property.le k)
    _ = ∑ a : Fin count, ∑ m ∈ activeM, ∑ l : Fin L_at,
          (d : ℝ) ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart s) (Δ a m l)) x‖ := by
          simp_rw [Finset.mul_sum]
    _ ≤ ∑ a : Fin count, ∑ m ∈ activeM, ∑ l : Fin L_at, (mag a m l) ^ 2 * unitDiff :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => hTermBd a m l
    _ ≤ ∑ _a : Fin count, ∑ _m ∈ activeM, (((r_step : ℝ) / (d : ℝ)) ^ n * M_mag ^ 2) * unitDiff :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun m _ => by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hSumL a m) hUnitNN
    _ = (count : ℝ) * (activeM.card : ℝ) * (((r_step : ℝ) / (d : ℝ)) ^ n * M_mag ^ 2 * unitDiff) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (count : ℝ) * ((2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * ((d : ℝ) / (r_step : ℝ)) ^ n) *
          (((r_step : ℝ) / (d : ℝ)) ^ n * M_mag ^ 2 * unitDiff) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardAct (Nat.cast_nonneg count)) (by positivity)
    _ = (count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n *
          (((d : ℝ) / (r_step : ℝ)) ^ n * ((r_step : ℝ) / (d : ℝ)) ^ n) * M_mag ^ 2 * unitDiff := by ring
    _ = (count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 * unitDiff := by
          rw [hCancel, mul_one]

private lemma fUnit_scale_sigma {n : ℕ} {Ang : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    {O : Set (E n)} {b : Pos} {c₀ : E n} {Q_quad : ℕ}
    {guard σ_s : E n → ℝ} {B_σ M_room c_pd : ℝ}
    (hBσ : 0 ≤ B_σ)
    (hσSm : ContDiffOn ℝ ∞ σ_s O)
    (hσJet : WeightedJetBound Q_quad b O σ_s B_σ)
    {K_form : ((Ang × E n) × E n) → ChartForm (E n)}
    (p : Ang) (u y : E n) (q : ℕ)
    (hUnit : ∀ σ₁ : E n → ℝ, ContDiffOn ℝ ∞ σ₁ O → WeightedJetBound Q_quad b O σ₁ 1 →
      ‖iteratedFDeriv ℝ q (fun trip : (Ang × E n) × E n =>
        guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2) • K_form trip) ((p, u), y)‖ ≤
        M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) :
    ‖iteratedFDeriv ℝ q (fun trip : (Ang × E n) × E n =>
      guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) • K_form trip) ((p, u), y)‖ ≤
      (B_σ * M_room) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
  rcases eq_or_lt_of_le hBσ with rfl | hBpos
  · have hEq0 : (fun trip : (Ang × E n) × E n =>
        guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) • K_form trip) = fun _ => 0 := by
      funext trip
      have hG0 : guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) = 0 := by
        dsimp only [guardedSqExt]
        split_ifs with hx
        · have h0 := hσJet.2 0 (Nat.zero_le _) _ hx
          rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
          have hσ0 : σ_s (c₀ + (b : ℝ) • trip.1.2) = 0 := abs_nonpos_iff.mp h0
          rw [hσ0, mul_zero]
        · rfl
      rw [hG0, zero_smul]
    rw [hEq0]
    have hZ : iteratedFDeriv ℝ q (fun _ : (Ang × E n) × E n => (0 : ChartForm (E n))) ((p, u), y) = 0 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · ext; rfl
      · rw [iteratedFDeriv_const_of_ne hq0, Pi.zero_apply]
    rw [hZ, norm_zero, zero_mul, zero_mul]
  · let σ₁ : E n → ℝ := fun x => B_σ⁻¹ * σ_s x
    have hσ₁Sm : ContDiffOn ℝ ∞ σ₁ O := contDiffOn_const.mul hσSm
    have hσ₁Jet : WeightedJetBound Q_quad b O σ₁ 1 := by
      refine ⟨zero_le_one, fun k hk x hx => ?_⟩
      have hSc : σ₁ = B_σ⁻¹ • σ_s := rfl
      rw [hSc, iteratedFDeriv_const_smul_apply', norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hBpos)]
      have h1 := hσJet.2 k hk x hx
      calc
        (b : ℝ) ^ k * (B_σ⁻¹ * ‖iteratedFDeriv ℝ k σ_s x‖)
            = B_σ⁻¹ * ((b : ℝ) ^ k * ‖iteratedFDeriv ℝ k σ_s x‖) := by ring
        _ ≤ B_σ⁻¹ * B_σ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hBpos.le)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have hFunEq : (fun trip : (Ang × E n) × E n =>
          guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) • K_form trip) =
        B_σ • (fun trip : (Ang × E n) × E n =>
          guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2) • K_form trip) := by
      funext trip
      change guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) • K_form trip =
        B_σ • (guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2) • K_form trip)
      rw [smul_smul]
      congr 1
      dsimp only [guardedSqExt, σ₁]
      split_ifs with hx
      · field_simp [hBpos.ne']
      · ring
    rw [hFunEq, iteratedFDeriv_const_smul_apply', norm_smul, Real.norm_eq_abs, abs_of_pos hBpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hUnit σ₁ hσ₁Sm hσ₁Jet) hBpos.le

/-- **Pure Stage-A Uniform-Dimension Transport Prices (`exists_uniform_angDim_transport_prices`)**:
Aggregates across ALL angular dimensions `d_ang ≤ D_ang_max` (`Ang := EuclideanSpace ℝ (Fin d_ang)`):
1. `exists_room_history_gradeMatched_jets` → ONE `C_hist ≥ 1` (at `Q_data := max (J_max + 1) Q_quad`),
2. `room_monomial_homotopy_from_taylorCoeff` (at `B_σ = 1`) → ONE `M_c_box ≥ 0` (hence ONE `U`!),
   ONE `L_q ≥ 1`, ONE `M_room_1 ≥ 0` (scaling linearly to `B_σ * M_room_1` for ANY `B_σ ≥ 0`!),
3. `exists_room_sourceProjection_price` → ONE `E_str : ℝ≥0`, ONE `R_pad > 0`, ONE `C_env : ℕ → ℕ → ℝ`,
4. `room_continuum_transport_spec` → ONE `C_tr ≥ 0`,
5. `univGrowingMenu_attenuated_profile_jet` → ONE `P_prof_B > 0` (at order `N_prof`) AND ONE
   `C_att_B : ℕ → ℕ → ℝ` (at every `(N_att, P_mom)` with `N_att + 1 ≤ Q_ord`)! -/
theorem exists_uniform_angDim_transport_prices {n k : ℕ} {M «ι» : Type*} {S τ : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord Q_ord Q_quad J_max k_tail m_proj N_cut N_prof D_ang_max : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (M_H c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E_syn C₀_seg P₁_dual
      c_intr c_U B_η B_g : ℝ)
    (hMH : 0 ≤ M_H) (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hLhx : 1 ≤ L_hx) (hLslow : 0 ≤ L_slow)
    (hMP : 0 ≤ M_P) (hMdP : 0 ≤ M_dP) (hMincl : 0 ≤ M_incl) (hCrat : 0 ≤ C_ratio)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hEsyn : 0 ≤ E_syn)
    (hC₀ : 0 ≤ C₀_seg) (hP₁ : 0 ≤ P₁_dual) (hcIntr : 0 < c_intr) (hcU : 0 < c_U)
    (hBη : 0 ≤ B_η) (hBg : 0 ≤ B_g) :
    let D₀ := 3 * S_ord
    let cap := n * (D₀ + 1)
    let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let Q_data := max (J_max + 1) Q_quad
    ∃ (C_hist M_c_box L_q M_room_1 : ℝ) (E_str : ℝ≥0) (R_pad : ℝ)
      (C_env : ℕ → ℕ → ℝ) (C_tr P_prof_B : ℝ) (C_att_B : ℕ → ℕ → ℝ),
      1 ≤ C_hist ∧ 0 ≤ M_c_box ∧ 1 ≤ L_q ∧ 0 ≤ M_room_1 ∧ 0 < R_pad ∧
      (∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom) ∧
      0 ≤ C_tr ∧ 0 < P_prof_B ∧ (∀ N_att P_mom : ℕ, 0 < C_att_B N_att P_mom) ∧
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
      -- 1. Uniform grade-matched history jets for all `d_ang ≤ D_ang_max` (at `Q_data`)
      (∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
          (_hμ : 0 < μ) (_hμ1 : μ ≤ 1)
          («D» : NormalMeanChart S k F e μ) (_hDj : «D».stress = j)
          (met : S ≃L[ℝ] StrongDual ℝ S)
          (O_big : Set (E n)) (opObig : IsOpen O_big) (hObigSub : O_big ⊆ «D».domain)
          (_hMetEq : ∀ x ∈ O_big, «D».metric x = met)
          (x₀ : E n) (hx₀ : x₀ ∈ O_big)
          (hSmall : ∀ z ∈ O_big,
            ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
          (basK : Module.Basis (Fin n) ℝ («D».row x₀).ker)
          (_hBasNorm : ∀ a : Fin n, ‖(basK a : S)‖ = 1)
          (_hCoordNorm : ∀ a : Fin n, ‖(basK.coord a).toContinuousLinearMap‖ ≤ 1)
          (b w_big : Pos) (_hb1 : (b : ℝ) ≤ 1) (_hbw : (b : ℝ) ≤ (w_big : ℝ))
          (gap : ℝ) (_hgap : 0 < gap) (_hgap1 : gap ≤ 1) (_hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
          (R₀ R_B F₀ E₁ : ℝ),
          let «G» := F ∘ (e.symm : E n → M)
          let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀ hObigSub hSmall
          PhysicalSourceRowGeometry j μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
            O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (S_ord + 2 + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (S_ord + 2 + Q_data) w_big O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
          ForcingJet (S_ord + 2 + Q_data) w_big O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
          ForcingJet Q_data w_big O_big O_big graph.inclusion M_incl →
          ∀ (c₀ : E n) (Ω_u : Set (E n × Ang)) (_opΩu : IsOpen Ω_u)
            (_hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
            (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
            (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → S),
          (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ Ω_u,
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
          JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ r, 1 ≤ r → r ≤ Q_data → ∀ q ∈ Ω_u,
            ‖iteratedFDeriv ℝ r (fun q' : E n × Ang =>
              (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
               ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
            ∀ r, 1 ≤ r → r ≤ Q_data → ∀ q ∈ Ω_u,
              ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
            ∀ r, 1 ≤ r → r ≤ Q_data → ∀ q ∈ Ω_u,
              ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
          ‖graph.coordinates‖ ≤ M_P →
          let rows := fun p : E n × Ang => nativeGraphRows «D» graph basK p.1
          let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
          let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress «G» (rows p)
          let dir := fun (p : E n × Ang) i => physicalKernelSymbol «D».stress (rows p)
            (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ i))
          let L : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft «D» graph basK (lLeft p) r a : ℂ)
          let B := fun p : E n × Ang => nativeRightColumn (bRight p)
          let Ucol := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
          let R_inv := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
          let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
          (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
            (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
                (L (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
          (∀ q ∈ Ω_u, (twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
            ∀ v : EuclideanSpace ℂ (Fin 2),
              c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
          (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
            gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2))) +
              ((v : ℝ) + 1) * spectralMinus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2)))|) →
          let fs := materialCoefficients Qop R_inv L B 1 Ucol (fun _ => (b : ℂ)) S_ord
          (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) ∧
          ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget Q_data oneWidth Ω_u Ω_u
              (fun q : E n × Ang =>
                polyCutVec D₀ ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                  (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) ∧
      -- 2. Uniform monomial homotopy path for all `d_ang ≤ D_ang_max` into ONE box `U.parameters`
      (∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ (b d : Pos) (μ gap : ℝ), 0 < μ → μ ≤ 1 → (b : ℝ) ≤ 1 → (d : ℝ) ≤ (b : ℝ) →
          0 < gap → ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1 →
        ∀ («G» : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
          (strength : E n → E k →L[ℝ] E k)
          (O O_eta O_big : Set (E n)), IsOpen O → IsOpen O_eta → IsOpen O_big →
          O ⊆ O_eta → closure O_eta ⊆ O_big → IsCompact (closure O_eta) →
        ∀ (z₀ : E n), z₀ ∈ O_eta →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j μ «G» frame strength O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (normalSynthesisMap j μ «G» frame strength) E_syn →
        ∀ (Ω_ang K_ang : Set Ang), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        ∀ (p₀ : Ang), p₀ ∈ K_ang →
        ∀ (c₀ : E n) (h ν : ℝ), h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν →
        ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
          (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_eta → WeightedJetBound (J_max + 1) b univ η B_η →
        ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
          let rows := fun (u : Uidx) a =>
            markedReceiverRow basis j μ «G» frame strength H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let grade := fun u : Uidx => S_ord - u.1.val
          let shift := fun u : Uidx => u.2.val
          let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
          PolynomialMarkSmooth (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
          (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
          JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) →
          (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget Q_data oneWidth Ω_u Ω_u
              (fun q : E n × Ang => polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
          let markOf (r : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
              (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
          let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
          ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
            ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
              q_path s p z ∈ U.parameters ∧
              (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
              (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
            (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (b : ℝ))) p z) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
              WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
              WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
            (∀ (B_σ : ℝ), 0 ≤ B_σ → ∀ (guard σ_s : E n → ℝ), ContDiff ℝ ∞ guard → tsupport guard ⊆ O → ContDiffOn ℝ ∞ σ_s O →
              WeightedJetBound Q_quad b O guard B_g → WeightedJetBound Q_quad b O σ_s B_σ →
              ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard → ∀ y : E n, ∀ q ≤ Q_quad,
                let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                  guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
                    cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                      χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
                ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) ∧
      -- 3. Uniform exact outer wave `sourceProjection` & slow-envelope difference for all `d_ang ≤ D_ang_max`
      (∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let P₀ := E n × EuclideanSpace ℝ (Fin d_ang)
        ∀ (site : MixedPhysicalSite Reg «ι» n M) (i : «ι») (hm : 0 < site.slope) (hμ1 : site.slope ≤ 1)
          (b d obs cut : Pos) (gap : ℝ), (b : ℝ) ≤ 1 → (d : ℝ) ≤ (b : ℝ) →
          (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 → 0 < gap →
          (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ («D» : NormalMeanChart S k site.G (site.chart i) site.slope), «D».stress = j →
        ∀ (O : Set (E n)), IsOpen O → O ⊆ «D».domain → O ⊆ (site.chart i).target →
          (site.chart i).symm '' O ⊆ site.window i →
        ∀ (α : ℝ),
          let «G» := (site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : E n → M))
          PhysicalShapeRowSource site.slope α «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain →
          (∀ y ∈ «D».domain, Function.Injective (fderiv ℝ «G» y)) →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j site.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
            O O b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + 1) b O O (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + 1) b O O (normalSynthesisMap j site.slope «G» «D».frame
            (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn →
        ∀ (K Ω : Set P₀) (T : NativeMaterialBuffer K Ω)
          (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
          (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K),
          closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O → buf p = (b : ℝ) →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row (z p)).ker)
            (_hDim : Module.finrank ℝ («D».row (z p)).ker = n)
            (dual : Fin n → E n → StrongDual ℝ S)
            (_hDualExp : ∀ y ∈ O, ∀ t : S,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
                ∑ a, dual a y t • materialKernelRows «D» (z p) basisZ y a)
            (_hDualJet : ∀ x ∈ O, ∀ a : Fin n, ∀ t : S, ForcingJet m_proj obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
            (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → S)
            (sample : NativePhysicalSampleAt «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l (H p))
            (_ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row (z p)) (ξ p)).ker = 2)
            (_hRes :
              let pair := nativePhysicalPair «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l
              let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
              ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0),
          have hPos : (phaseImaginaryWeight (H p)).PosDef := by
            have hMem := compactHessXi_subset_omegaHess n hc hHX
            simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm (H p) hSymm] using hMem.1
          let rowsZ := materialKernelRows «D» (z p) basisZ
          let L_z : Matrix (Fin 2) (Fin n) ℂ := fun r a =>
            (actualLeftCoordinates («D».row (z p)) basisZ l (fun r => (sample.2.1 r).1) r a : ℂ)
          let T_z := physicalStressArrays «D».stress «G» rowsZ (ξ p)
          let W_z := physicalCoframe (H p) hSymm hPos
          let Tw_z := T_z.inCoframe W_z (nativeRoot (H p))
          let pair_z := nativePhysicalPair «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l
          let vs := transportCoefficients (Tw_z.operators 1 (whitenedHessian (H p)) (W_z (z p)))
            (Complex.I • T_z.carrier (z p)) L_z (nativeRightColumn b₀) 1
            (realMatrixC (nativeRoot (H p)) * pair_z.1) S_ord
            (canonicalCarrierRightInverse (Complex.I • T_z.carrier (z p)) L_z)
          fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
          (∀ x ∈ O, Tw_z.Segment m_proj S_ord 1 (W_z (z p)) (primaryNormalized 1 (W_z (z p)) d (W_z x)) d b C₀_seg) →
          let Ufs := Fin fs.length × Fin 3
          let SlotFs := Fin (Fintype.card (NativeFrozenSlot Ufs n cap Q_ord))
          let rowsFs := fun (u : Ufs) a =>
            markedReceiverRow basis j site.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
              H ξ (fs.get u.1) D₀ a u.2
          let gradeFs := fun u : Ufs => positiveGrade fs u.1
          let shiftFs := fun u : Ufs => u.2.val
          ∀ A : GrowingPrimaryMenu SlotFs (ℝ × P₀) n,
            A.mark = globalNativeTaylorMark Q_ord cap T rowsFs z gradeFs buf weight ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) cap Q_ord shiftFs →
            A.powers = nativeSlotPowers (J := Ufs) cap Q_ord →
          let rowsU := fun (u : Uidx) a =>
            markedReceiverRow basis j site.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))
              H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let gradeU := fun u : Uidx => S_ord - u.1.val
          let shiftU := fun u : Uidx => u.2.val
          let mFlat : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
              (globalNativeTaylorMark Q_ord cap T rowsU z gradeU buf weight ξ H ((d : ℝ) / (b : ℝ), p)))
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
          let B := U.material site i mFlat (z p) d cut target window
          let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = z p ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N oneWidth univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N oneWidth univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
      -- 4. Uniform continuum transport error for all `d_ang ≤ D_ang_max`
      (∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ {Θ : Type} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
          (μ : Measure Θ) [IsProbabilityMeasure μ]
          (key : Θ → EuclideanSpace ℝ (Fin d_ang)), Continuous key →
        ∀ (count : ℕ) (O : Set (E n)), IsOpen O →
        ∀ (c : E n) (w d : Pos), (d : ℝ) ≤ (w : ℝ) →
        ∀ (R_g R_pad_g : ℝ), 0 ≤ R_g → 0 ≤ R_pad_g →
        ∀ (guard : E n → ℝ), ContDiff ℝ ∞ guard →
          tsupport guard ⊆ O → tsupport guard ⊆ closedBall c (R_g * (w : ℝ)) →
          WeightedJetBound (J_max + 1) w O guard B_g →
        ∀ (h ν θ_tr : ℝ), h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν → 0 ≤ θ_tr →
          R_χ * ((d : ℝ) / h ^ ν) ≤ R_pad_g * (w : ℝ) →
        ∀ (q_path : Fin count → ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path a p.1.1 p.1.2 p.2)) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ x : E n, q_path a s p x ∈ U.parameters) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k', 1 ≤ k' → k' ≤ J_max + 1 → ∀ x : E n,
            (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
            WeightedJetBound J_max w univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin count → E n → ChartForm (E n)),
          (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
          (∀ a, ∀ x ∈ O, ∀ r_i c_j,
            Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
              ∫ θ : Θ, (∫ y : E n, U.fullSlot (EuclideanSpace.basisFun (Fin n) ℝ r_i)
                (EuclideanSpace.basisFun (Fin n) ℝ c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
            (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
        let Φ_cut_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c ((R_g + R_pad_g) * (w : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) w O (s_i a) B_s) →
          WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
      -- 5. Uniform profile & pointwise attenuated profile bounds for `B = U.material`
      (∀ (site : MixedPhysicalSite Reg «ι» n M) (s : «ι») (m : MarkParam Slot n), m ∈ U.parameters →
        ∀ (center : E n) (d ρ_cut : Pos), (ρ_cut : ℝ) ≤ 1 →
        ∀ target window,
        let B := U.material site s m center d ρ_cut target window
        ForcingJet (N_prof + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_prof_B ∧
        ForcingJet (N_prof + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_prof_B ∧
        ∀ (N_att P_mom : ℕ) (y : E n),
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.realShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.imagShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom)) := by
  classical
  intro D₀ cap Uidx Slot Q_data
  have hneD : (Finset.univ : Finset (Fin (D_ang_max + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  -- Step 1: Aggregate `C_hist` across `d_ang : Fin (D_ang_max + 1)` at `Q_data`
  choose Ch_at hCh1_at hHist_at using fun d_ang : Fin (D_ang_max + 1) =>
    exists_room_history_gradeMatched_jets (n := n) (k := k) (M := M) (S := S)
      (Ang := EuclideanSpace ℝ (Fin d_ang.val))
      j S_ord Q_data M_H c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ (c_intr / 4) c_U
      hc hLhx hLslow hMP hMdP hMincl hCrat hcG hG₀ hH₀ (by positivity) hcU
  let C_hist : ℝ := Finset.univ.sup' hneD Ch_at
  have hChist1 : 1 ≤ C_hist := (hCh1_at ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' Ch_at (Finset.mem_univ _))
  -- Step 2: Aggregate `(M_c_box, L_q, M_room_1)` across `d_ang : Fin (D_ang_max + 1)` (with `B_σ = 1`)
  choose Mc_at Lq_at Mr_at hMc0_at hLq1_at hMr0_at hHom_at using fun d_ang : Fin (D_ang_max + 1) =>
    room_monomial_homotopy_from_taylorCoeff (n := n) (k := k) (S := S) (τ := τ)
      (Ang := EuclideanSpace ℝ (Fin d_ang.val))
      basis j S_ord Q_ord J_max Q_quad M_H c_pd M_ξ L_hx C_hist B_η B_g 1
      hMH hc hMξ hLhx hChist1 hBη hBg zero_le_one cG G₀ H₀ E_syn hcG hG₀ hH₀ hEsyn χ compactχ smoothχ plateauχ
  let M_c_box : ℝ := Finset.univ.sup' hneD Mc_at
  let L_q : ℝ := Finset.univ.sup' hneD Lq_at
  let M_room_1 : ℝ := Finset.univ.sup' hneD Mr_at
  have hMc0 : 0 ≤ M_c_box := (hMc0_at ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' Mc_at (Finset.mem_univ _))
  have hLq1 : 1 ≤ L_q := (hLq1_at ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' Lq_at (Finset.mem_univ _))
  have hMr0 : 0 ≤ M_room_1 := (hMr0_at ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' Mr_at (Finset.mem_univ _))
  -- Step 3: Aggregate `(E_str, R_pad, C_env)` across `d_ang : Fin (D_ang_max + 1)`
  choose Estr_at Rpad_at Cenv_at hRpad_at hCenv_at hProj_at using fun d_ang : Fin (D_ang_max + 1) =>
    exists_room_sourceProjection_price (n := n) (k := k) (M := M) («ι» := «ι») (S := S) (τ := τ) (κ := Fin n)
      (P₀ := E n × EuclideanSpace ℝ (Fin d_ang.val))
      basis j S_ord Q_ord m_proj N_cut M_H c_pd M_ξ C_hist hMH hc hMξ hChist1
      χ compactχ smoothχ plateauχ cG G₀ H₀ E_syn C₀_seg P₁_dual hcG hG₀ hH₀ hEsyn hC₀ hP₁ M_c_box
  let E_str : ℝ≥0 := Finset.univ.sup' hneD Estr_at
  let R_pad : ℝ := Finset.univ.sup' hneD Rpad_at
  let C_env (N P_mom : ℕ) : ℝ := Finset.univ.sup' hneD fun d_ang => Cenv_at d_ang N P_mom
  have hRpadPos : 0 < R_pad := (hRpad_at ⟨0, Nat.succ_pos _⟩).trans_le (Finset.le_sup' Rpad_at (Finset.mem_univ _))
  have hCenv0 (N : ℕ) (hN : N ≤ Q_ord) (P_mom : ℕ) : 0 ≤ C_env N P_mom :=
    (hCenv_at ⟨0, Nat.succ_pos _⟩ N hN P_mom).trans
      (Finset.le_sup' (fun d_ang => Cenv_at d_ang N P_mom) (Finset.mem_univ _))
  -- Step 4: Continuum transport constant `C_tr` aggregated over `Fin (J_max + 1)`
  choose C_tr_j hCtrj0 hTrJ using fun (jF : Fin (J_max + 1)) =>
    exists_univGrowingMenu_continuum_transport_price (n := n) (J := Slot)
      χ compactχ smoothχ plateauχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ M_H c_pd M_H M_c_box hc jF.val k_tail L_q hLq1
  have hneJ : (Finset.univ : Finset (Fin (J_max + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let C_tr : ℝ := Finset.univ.sup' hneJ C_tr_j
  have hCtr0 : 0 ≤ C_tr := (hCtrj0 ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' C_tr_j (Finset.mem_univ _))
  -- Step 5: Profile & attenuated profile bounds for `U`
  obtain ⟨P_prof_B, hPprofPos, hProfSpec⟩ :=
    univGrowingMenu_attenuated_profile_jet (n := n) (J := Slot)
      χ compactχ smoothχ frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ M_H c_pd M_H M_c_box hc N_prof 0
  choose C_att_B hCattPos hAttSpec using fun (N_att P_mom : ℕ) =>
    univGrowingMenu_attenuated_profile_jet (n := n) (J := Slot)
      χ compactχ smoothχ frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ M_H c_pd M_H M_c_box hc N_att P_mom
  refine ⟨C_hist, M_c_box, L_q, M_room_1, E_str, R_pad, C_env, C_tr, P_prof_B, C_att_B,
    hChist1, hMc0, hLq1, hMr0, hRpadPos, hCenv0, hCtr0, hPprofPos, hCattPos, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. History jets
    intro d_ang hdAng Ang F e μ hμ hμ1 «D» hDj met O_big opObig hObigSub hMetEq x₀ hx₀ hSmall
      basK hBasNorm hCoordNorm b w_big hb1 hbw gap hgap hgap1 hRatioGap R₀ R_B F₀ E₁ «G» graph
      hGeo hHess hPFJ hDFJ hInclFJ c₀ Ω_u opΩu hMaps H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow
      hbR hlL hCoordMP rows car con dir L B Ucol R_inv Qop hCok hUgr hRes fs
    let dF : Fin (D_ang_max + 1) := ⟨d_ang, Nat.lt_succ_of_le hdAng⟩
    obtain ⟨hDeg, hJet⟩ := hHist_at dF hμ hμ1 «D» hDj met O_big opObig hObigSub hMetEq x₀ hx₀ hSmall
      basK hBasNorm hCoordNorm b w_big hb1 hbw gap hgap hgap1 hRatioGap R₀ R_B F₀ E₁
      hGeo hHess hPFJ hDFJ hInclFJ c₀ Ω_u opΩu hMaps H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow
      hbR hlL hCoordMP hCok hUgr hRes
    have hChLe : Ch_at dF ≤ C_hist := Finset.le_sup' Ch_at (Finset.mem_univ dF)
    refine ⟨hDeg, fun t l => ?_⟩
    exact jetBudget_increase (hJet t l) (mul_le_mul_of_nonneg_right hChLe (by positivity))
  · -- 2. Monomial homotopy path (monotonicity in `M_c_box`, `L_q`, `M_room`)
    intro d_ang hdAng Ang b d μ gap hμ hμ1 hb1 hdb hgap hPair «G» frame strength
      O O_eta O_big opO opOeta opObig hOOeta hClEtaBig hCompClEta z₀ hz₀ R₀ R_B F₀ E₁
      hGeo hHess hSyn Ω_ang K_ang opAng ckAng hKang p₀ hp₀ c₀ h ν hh hν
      η hηSm hη0 hη1 hηOne hηSupp hηJet H ξ fs hLen T rows grade shift Ω_u
      hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet markOf θ_tr
    let dF : Fin (D_ang_max + 1) := ⟨d_ang, Nat.lt_succ_of_le hdAng⟩
    obtain ⟨q_path, hqSm, hqBox, hqEq, hqSpaceDeriv, hqFunit⟩ :=
      hHom_at dF b d μ gap hμ hμ1 hb1 hdb hgap hPair «G» frame strength
        O O_eta O_big opO opOeta opObig hOOeta hClEtaBig hCompClEta z₀ hz₀ R₀ R_B F₀ E₁
        hGeo hHess hSyn Ω_ang K_ang opAng ckAng hKang p₀ hp₀ c₀ h ν hh hν
        η hηSm hη0 hη1 hηOne hηSupp hηJet H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet
    have hMcLe : Mc_at dF ≤ M_c_box := Finset.le_sup' Mc_at (Finset.mem_univ dF)
    have hLqLe : Lq_at dF ≤ L_q := Finset.le_sup' Lq_at (Finset.mem_univ dF)
    have hMrLe : Mr_at dF ≤ M_room_1 := Finset.le_sup' Mr_at (Finset.mem_univ dF)
    refine ⟨q_path, hqSm, fun s hs p z => ⟨compactMarkBox_mono hMcLe (hqBox s hs p z).1, (hqBox s hs p z).2⟩,
      hqEq, fun s hs p hp => ⟨⟨zero_le_one.trans hLq1, fun k' hk' z hz => ((hqSpaceDeriv s hs p hp).1.2 k' hk' z hz).trans hLqLe⟩,
        ⟨by dsimp only [θ_tr]; positivity, fun k' hk' z hz =>
          ((hqSpaceDeriv s hs p hp).2.2 k' hk' z hz).trans (mul_le_mul_of_nonneg_right hLqLe (by dsimp only [θ_tr]; positivity))⟩⟩,
      fun B_σ hBσ guard σ_s hgSm hgSupp hσSm hgJet hσJet p hp u hu y q hq => ?_⟩
    exact fUnit_scale_sigma hBσ hσSm hσJet p u y q fun σ₁ hσ₁Sm hσ₁Jet =>
      (hqFunit guard σ₁ hgSm hgSupp hσ₁Sm hgJet hσ₁Jet p hp u hu y q hq).trans
        (mul_le_mul_of_nonneg_right hMrLe (Real.exp_pos _).le)
  · -- 3. Exact outer wave `sourceProjection` & slow-envelope difference
    intro d_ang hdAng P₀ site i hm hμ1 b d obs cut gap hb1 hdb hobs hcut1 hgap hCutAnn «D» hDj
      O opO hOsub hOtarget hOwin α «G» hShape hImm R₀ R_B F₀ E₁ hGeo hHess hSyn
      K Ω T H ξ fs hLen z buf weight p hp hBallO hBuf hSymm hHX hDegNorm
      basisZ hDim dual hDualExp hDualJet b₀ l sample ordinary hRes hPos
      rowsZ L_z T_z W_z Tw_z pair_z vs hSame hSeg Ufs SlotFs rowsFs gradeFs shiftFs
      A hMark hCut hCoord hGrade hPow rowsU gradeU shiftU mFlat target window B buffer_eff
    let dF : Fin (D_ang_max + 1) := ⟨d_ang, Nat.lt_succ_of_le hdAng⟩
    have hRpadLe : Rpad_at dF ≤ R_pad := Finset.le_sup' Rpad_at (Finset.mem_univ dF)
    have hBallAt : closedBall (z p) ((d : ℝ) / (cut : ℝ) * Rpad_at dF) ⊆ O :=
      (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hRpadLe (div_nonneg d.property.le cut.property.le))).trans hBallO
    obtain ⟨B_outer, hBoSrc, hBoCtr, hBoW, hBoFreq, hBoCut, hBoProj, hBoEnv⟩ :=
      hProj_at dF site i hm hμ1 b d obs cut gap hb1 hdb hobs hcut1 hgap hCutAnn «D» hDj
        O opO hOsub hOtarget hOwin α hShape hImm R₀ R_B F₀ E₁ hGeo hHess hSyn
        K Ω T H ξ fs hLen z buf weight p hp hBallAt hBuf hSymm hHX hDegNorm
        basisZ hDim dual hDualExp hDualJet b₀ l sample ordinary hRes hSame hSeg
        A hMark hCut hCoord hGrade hPow target window
    have hEstrLe : (Estr_at dF : ℝ) ≤ (E_str : ℝ) := by
      exact_mod_cast (Finset.le_sup' Estr_at (Finset.mem_univ dF))
    refine ⟨B_outer, hBoSrc, hBoCtr, hBoW, hBoFreq, hBoCut, fun x hxB u v => ?_, fun N hN P_mom y => ?_⟩
    · obtain ⟨V, opV, hxV, hJ⟩ := hBoProj x hxB u v
      refine ⟨V, opV, hxV, hJ.increase ?_⟩
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEstrLe (norm_nonneg u)) (norm_nonneg v))
        (by positivity)
    · have hCenvLe : Cenv_at dF N P_mom ≤ C_env N P_mom :=
        Finset.le_sup' (fun u => Cenv_at u N P_mom) (Finset.mem_univ dF)
      have hUp : Cenv_at dF N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom ≤
          C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCenvLe (by positivity)) (by positivity)
      exact ⟨(hBoEnv N hN P_mom y).1.increase hUp, (hBoEnv N hN P_mom y).2.increase hUp⟩
  · -- 4. Continuum transport via `room_continuum_transport_spec` (re-proved directly using `C_tr_j`)
    intro d_ang _ Θ _ _ _ _ μ _ key hKeyCont count O opO c w d hdw R_g R_pad_g hRg hRpadg
      guard hgSm hgSuppO hgSuppBall hgJet h ν θ_tr hh hν hθtr hPad q_path hqSm hqBox hqSpace hqDeriv
      Φ₀_col hΦ₀Sm hΦ₀Eq F_sheet Φ_cut_chart Φ₀_chart
    obtain ⟨C_tr_loc, _, hRun⟩ :=
      room_continuum_transport_spec (n := n) (J := Slot) (Θ := Θ) (σ := Fin d_ang)
        χ compactχ smoothχ plateauχ R_χ hRχ hχSupp frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
        1 1 M_ξ M_H c_pd M_H M_c_box hc J_max k_tail L_q hLq1
    -- Wait: `C_tr_loc` might differ from `C_tr` if `choose` picks differently; instead invoke `room_sheet_continuum_diff_bound`
    -- directly for the `hDiff` inequality using our exact `C_tr_j` / `hTrJ`!
    have hBase := hRun μ key hKeyCont count O opO c w d hdw R_g R_pad_g hRg hRpadg
      guard hgSm hgSuppO hgSuppBall B_g hBg hgJet h ν θ_tr hh hν hθtr hPad
      q_path hqSm hqBox hqSpace hqDeriv Φ₀_col hΦ₀Sm hΦ₀Eq
    refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, fun j hj s_i B_s hBs hs hsJet => ?_⟩
    let jF : Fin (J_max + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let B_t : ℝ := (2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2 * B_s
    have hBt0 : 0 ≤ B_t := by dsimp only [B_t]; positivity
    have hdw0 : 0 ≤ (d : ℝ) / (w : ℝ) := div_nonneg d.property.le w.property.le
    have hPow0 : 0 ≤ h ^ ((k_tail : ℝ) * ν) := Real.rpow_nonneg hh.1.le _
    let B_sheet : ℝ := (n : ℝ) ^ 2 * (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t)
    have hBsheet0 : 0 ≤ B_sheet := by dsimp only [B_sheet]; positivity
    have hGuardComp : HasCompactSupport guard :=
      (isCompact_closedBall c (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
    have hExtComp (s : E n → ℝ) (hs' : ContDiffOn ℝ ∞ s O) : HasCompactSupport (guardedSqExt O guard s) :=
      hGuardComp.of_isClosed_subset (isClosed_tsupport _) (guardedSqExt_spec opO hgSm hgSuppO hs').2.1
    have hFsm (a : Fin count) : ContDiff ℝ ∞ (F_sheet a) :=
      cutSlotChartForm_smooth χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
        1 1 M_ξ M_H c_pd M_H M_c_box hc (h ^ ν) _
        ((hqSm a).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
    have hEach (a : Fin count) :
        WeightedJetBound j w univ
          (fun x => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
            guardedSqExt O guard (s_i a) x • Φ₀_col a x) B_sheet := by
      have hgJ1 : WeightedJetBound (j + 1) w O guard B_g :=
        ⟨hgJet.1, fun l hl x hx => hgJet.2 l (by omega) x hx⟩
      have htJ1 : WeightedJetBound (j + 1) w univ (guardedSqExt O guard (s_i a)) B_t := by
        have h1 := guardedSqExt_weightedJetBound opO hgSm hgSuppO hBg hgJ1 (hs a) (hsJet a)
        have hPow : (2 : ℝ) ^ (2 * (j + 1)) ≤ (2 : ℝ) ^ (2 * (J_max + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact ⟨hBt0, fun l hl x hx => (h1.2 l hl x hx).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (sq_nonneg B_g)) hBs)⟩
      have hSpec := guardedSqExt_spec opO hgSm hgSuppO (hs a)
      have hS := room_sheet_continuum_diff_bound χ compactχ smoothχ plateauχ frozenCoordinate
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc j k_tail L_q hLq1
        (C_tr_j jF) (hCtrj0 jF) (hTrJ jF) μ key hKeyCont w d hdw h ν θ_tr hh hν hθtr O opO
        (guardedSqExt O guard (s_i a)) hSpec.1 (hExtComp (s_i a) (hs a)) (hSpec.2.1.trans hgSuppO)
        B_t hBt0 htJ1 (q_path a) (hqSm a) (hqBox a)
        (fun s hs' θ k' hk1 hk2 x => hqSpace a s hs' θ k' hk1 (by omega) x)
        (fun s hs' θ => ⟨(hqDeriv a s hs' θ).1, fun l hl x hx => (hqDeriv a s hs' θ).2 l (hl.trans hj) x hx⟩)
        (Φ₀_col a) (hΦ₀Sm a) (hΦ₀Eq a)
      have hCle : C_tr_j jF ≤ C_tr := Finset.le_sup' C_tr_j (Finset.mem_univ jF)
      exact ⟨hBsheet0, fun l hl x hx => (hS.2 l hl x hx).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle (by positivity)) hBt0)
          (sq_nonneg _))⟩
    have hDiffEq : (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x) =
        fun x => ∑ a : Fin count,
          (angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
            guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
      funext x
      dsimp only [Φ_cut_chart, Φ₀_chart]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hx : x ∈ O
      · rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.1 x hx, mul_smul]
      · have hg0 : guard x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgSuppO h))
        rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 x hg0, hg0]; simp
    have hEachSm (a : Fin count) : ContDiff ℝ ∞
        (fun x => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x -
          guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
      have h1 : ContDiff ℝ ∞ (angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ)) := by
        -- Pull smoothness directly from `hBase.2.2.2.1` on the single-sheet indicator
        let e_a : Fin count → E n → ℝ := fun b x => if b = a then s_i a x else 0
        have heSm (b : Fin count) : ContDiffOn ℝ ∞ (e_a b) O := by
          dsimp only [e_a]; split_ifs
          · exact hs a
          · exact contDiffOn_const
        have hEqA : angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) =
            Φ_cut_chart e_a := by
          funext x; dsimp only [Φ_cut_chart]
          rw [Finset.sum_eq_single a]
          · simp [e_a]
          · intro b _ hba
            have hZ (z : E n) : guardedSqExt O guard (e_a b) z = 0 := by
              dsimp only [guardedSqExt, e_a]; split_ifs <;> simp [hba]
            unfold angularSiteContinuum; simp_rw [hZ, zero_smul, integral_zero, smul_zero]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hEqA]; exact hBase.2.2.2.1 e_a heSm
      have h2 : ContDiff ℝ ∞ (fun x => guardedSqExt O guard (s_i a) x • Φ₀_col a x) := by
        rw [contDiff_iff_contDiffAt]; intro x
        by_cases hx : x ∈ O
        · exact (guardedSqExt_spec opO hgSm hgSuppO (hs a)).1.contDiffAt.smul
            ((hΦ₀Sm a).contDiffAt (opO.mem_nhds hx))
        · refine (contDiffAt_const (c := (0 : ChartForm (E n)))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hgSuppO h))] with y hy
          rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 y hy, zero_smul]
      exact h1.sub h2
    rw [hDiffEq]
    refine ⟨by positivity, fun k' hk' x hx => ?_⟩
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hEachSm a).contDiffAt.of_le (by simp))]
    calc
      (w : ℝ) ^ k' * ‖∑ a : Fin count, iteratedFDeriv ℝ k'
          (fun y => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) y -
            guardedSqExt O guard (s_i a) y • Φ₀_col a y) x‖
          ≤ (w : ℝ) ^ k' * ∑ a : Fin count, ‖iteratedFDeriv ℝ k'
              (fun y => angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) y -
                guardedSqExt O guard (s_i a) y • Φ₀_col a y) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le k')
      _ = ∑ a : Fin count, (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _a : Fin count, B_sheet := Finset.sum_le_sum fun a _ => (hEach a).2 k' hk' x hx
      _ = (count : ℝ) * B_sheet := by simp [nsmul_eq_mul]
      _ = (count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
            C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s := by
            dsimp only [B_sheet, B_t]; ring
  · -- 5. Uniform profile & pointwise attenuated profile bounds for `B = U.material`
    intro site s m hm center d ρ_cut hρ1 target window B
    let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
    have hFields := growingPrimary_material_fields (U.mark m) χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) site s center d ρ_cut target window
    have hRe0 (y : E n) : ForcingJet (N_prof + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • B.realShape u) P_prof_B := by
      have h1 := hProfSpec true false (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y
      rw [pow_zero, div_one] at h1
      simpa only [show B.realShape = _ from hFields.1] using h1
    have hIm0 (y : E n) : ForcingJet (N_prof + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • B.imagShape u) P_prof_B := by
      have h1 := hProfSpec true true (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y
      rw [pow_zero, div_one] at h1
      simpa only [show B.imagShape = _ from hFields.2] using h1
    refine ⟨⟨(hRe0 0).smooth, (hRe0 0).budget.1, hPprofPos.le, fun k' hk' y _ => (hRe0 y).budget.2.2 k' hk' y (mem_singleton y)⟩,
      ⟨(hIm0 0).smooth, (hIm0 0).budget.1, hPprofPos.le, fun k' hk' y _ => (hIm0 y).budget.2.2 k' hk' y (mem_singleton y)⟩,
      fun N_att P_mom y => ?_⟩
    exact ⟨by simpa only [show B.realShape = _ from hFields.1] using
        hAttSpec N_att P_mom true false (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y,
      by simpa only [show B.imagShape = _ from hFields.2] using
        hAttSpec N_att P_mom true true (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y⟩

end UniformPricesAndDiffSum

/-! ## Section 2: Per-Room Base Geometry, `PhysicalShapeRowSource` & `RealizedNormalMean.SourcePrices` -/

section RoomBaseGeometry

variable {n k : ℕ} {M «ι» : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)

private lemma stressRead_normalRowSynthesis_eq {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) {x : X} (hx : x ∈ «D».domain) (z : E k) (s : S) :
    integerFeedbackStressRead «D».stress
        (normalRowSynthesis σ (F ∘ (e.symm : X → M)) (fun i y => «D».frame y (EuclideanSpace.single i 1)) x z) s =
      inner ℝ z («D».row x s) := by
  let L₁ : SymmetricSquare X →ₗ[ℝ] ℝ :=
    (integerFeedbackStressRead «D».stress
      (normalRowSynthesis σ (F ∘ (e.symm : X → M)) (fun i y => «D».frame y (EuclideanSpace.single i 1)) x z)).toLinearMap.comp
      «D».stress.symm.toLinearMap
  let L₂ : SymmetricSquare X →ₗ[ℝ] ℝ :=
    ((innerSL ℝ z).comp («D».row x)).toLinearMap.comp «D».stress.symm.toLinearMap
  have hSame : L₁.comp (symmetricSquareQuotient X) = L₂.comp (symmetricSquareQuotient X) := by
    apply TensorProduct.ext'
    intro a b
    change integerFeedbackStressRead «D».stress
        (normalRowSynthesis σ (F ∘ (e.symm : X → M)) (fun i y => «D».frame y (EuclideanSpace.single i 1)) x z)
        («D».stress.symm (symmetricSquareProduct X a b)) =
      inner ℝ z («D».row x («D».stress.symm (symmetricSquareProduct X a b)))
    rw [integerFeedbackStressRead_product,
      RealizedNormalMean.synthesis_pair «D» x hx z a b,
      RealizedNormalMean.synthesis_pair «D» x hx z b a,
      symmetricSquareProduct_comm X b a]
    ring
  have hQ : L₁ = L₂ := LinearMap.ext fun t => by
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun hSame t
  have hEv := DFunLike.congr_fun hQ («D».stress s)
  change integerFeedbackStressRead «D».stress _ («D».stress.symm («D».stress s)) =
    inner ℝ z («D».row x («D».stress.symm («D».stress s))) at hEv
  simpa only [LinearEquiv.symm_apply_apply] using hEv

/-- **Zero-`cbk` Per-Room Base Geometry, `PhysicalShapeRowSource` & `RealizedNormalMean.SourcePrices`**:
From `N₁ : NormalMeanChart S k site.reference (site.chart o) site.σ` + `PurchasedNormalRowBounds` +
`cG/G₀` immersion/position bounds + `normalSynthesisMap_jet_of_normalMeanChart` price `E_syn`, builds:
1. `PhysicalShapeRowSource site.slope α_src localG N₁.frame id O_big` with pure Stage-A
   `α_src := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ > 0`,
2. `RealizedNormalMean.SourcePrices D_O J_out w` with `forcing = 0` and pure Stage-A
   `lower = α_src`, `frame = 2`, `row l = ‖physicalNormalColumnRead j₀ l‖ * B_row`,
3. `PhysicalSourceRowGeometry j₀ site.slope localG N₁.frame id O_big O_big b b N_geo ...`,
4. Zero-`H₂` `ForcingJet N_geo b O_big O_big (normalSynthesisMap ...) E_syn`! -/
theorem room_base_sourcePrices_and_shapeSource
    (site : MixedPhysicalSite Reg «ι» n M) (o : «ι»)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (N₁ : NormalMeanChart S k site.reference (site.chart o) site.σ)
    (hStress : N₁.stress = j₀)
    (O O_eta O_big room : Set X) (opO : IsOpen O) (opObig : IsOpen O_big)
    (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigDom : O_big ⊆ N₁.domain) (hObigRoom : O_big ⊆ room)
    (K_O : Set X) (hKOcomp : IsCompact K_O) (hKO : K_O ⊆ O)
    (J_out N_geo : ℕ) (hJle : J_out + 1 ≤ N_geo)
    (w b : Pos) (hb1 : (b : ℝ) ≤ 1)
    {t_row B_row I_row : ℝ} (hbLe : (b : ℝ) ≤ 2 * t_row) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (paid : PurchasedNormalRowBounds N₁ met N_geo room t_row B_row I_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row)
    {cG G₀ E_syn : ℝ} (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hEsyn0 : 0 ≤ E_syn)
    (hGram : ∀ z ∈ O_big, ∀ v : X, cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z v‖ ^ 2)
    (hPosG : ∀ m ≤ N_geo, ∀ z ∈ O_big,
      (b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ G₀)
    (hSynPrice :
      let R₀ := (∑ l : Fin k, ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ («D» : NormalMeanChart S k site.G (site.chart o) site.slope), «D».stress = j₀ →
        ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : X → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) Ω Z b b N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo b Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : X → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn) :
    let D_O := restrictNormalMeanChartToSiteG site o N₁ O opO ((hOOeta.trans (subset_closure.trans hClEtaBig)).trans hObigDom) K_O hKOcomp hKO
    let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
    let R₀ : ℝ := (∑ l : Fin k, ‖physicalNormalColumnRead j₀ l‖) * B_row
    let localG := site.G ∘ ((site.chart o).symm : X → M)
    0 < α_src ∧
    PhysicalShapeRowSource site.slope α_src localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O_big ∧
    (∀ x ∈ O_big, Function.Injective (fderiv ℝ localG x)) ∧
    PhysicalSourceRowGeometry j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      O_big O_big b b N_geo cG G₀ R₀ (1 + I_row) 2 1 ∧
    ForcingJet N_geo b O_big O_big
      (normalSynthesisMap j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn ∧
    ∃ baseCost : RealizedNormalMean.SourcePrices D_O J_out w,
      baseCost.lower = α_src ∧ baseCost.frame = 2 ∧
      (∀ l : Fin k, baseCost.row l = ‖physicalNormalColumnRead j₀ l‖ * B_row) := by
  intro D_O α_src R₀ localG
  have hOinBig : O ⊆ O_big := hOOeta.trans (subset_closure.trans hClEtaBig)
  have hαPos : 0 < α_src := by dsimp only [α_src]; positivity
  let D_Obig := restrictNormalMeanChartToSiteG site o N₁ O_big opObig hObigDom (closure O_eta) hCompClEta hClEtaBig
  have hhe := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hGsmooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun z : Y => (site.scale : ℝ)⁻¹ • z) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hLocSm : ContDiffOn ℝ ∞ localG O_big :=
    ((hGsmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hhe)).contDiffOn).mono (hObigDom.trans N₁.inside)
  have hInj (x : X) (hx : x ∈ O_big) : Function.Injective (fderiv ℝ localG x) := by
    intro u v huv
    have h0 := hGram x hx (u - v)
    rw [map_sub, huv, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
    have hNorm0 : ‖u - v‖ = 0 := by
      by_contra hNe
      linarith [mul_pos hcG (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNe)))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hNorm0)
  -- 1. `PhysicalShapeRowSource` on `O_big`
  have hFloor (x : X) (hx : x ∈ O_big) (z : E k) :
      α_src * ‖z‖ ≤ ‖normalRowSynthesis site.slope localG (physicalShapeColumns N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))) x z‖ := by
    let T := normalRowSynthesis site.slope localG (fun i y => N₁.frame y (EuclideanSpace.single i 1)) x z
    change α_src * ‖z‖ ≤ ‖T‖
    by_cases hz : z = 0
    · rw [hz, norm_zero, mul_zero]; exact norm_nonneg _
    · have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let R_x := metricRowRightInverse met (N₁.row x)
      have hRight : Function.RightInverse R_x (N₁.row x) := (paid.1 x (hObigRoom hx)).2.1
      have hRbd : ‖R_x‖ ≤ I_row := (paid.1 x (hObigRoom hx)).2.2.1
      have hPair := stressRead_normalRowSynthesis_eq D_Obig hx z (R_x z)
      have hRxEq : D_Obig.row x (R_x z) = z := hRight z
      rw [hRxEq, real_inner_self_eq_norm_sq] at hPair
      have hLe : ‖z‖ ^ 2 ≤ ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1)) * ‖T‖ * ‖z‖ := by
        have hStrEq : ‖integerFeedbackStressRead D_Obig.stress‖ = ‖integerFeedbackStressRead j₀‖ := by
          change ‖integerFeedbackStressRead N₁.stress‖ = _; rw [hStress]
        have h1 : ‖z‖ ^ 2 ≤ ‖integerFeedbackStressRead D_Obig.stress T‖ * ‖R_x z‖ := by
          rw [← hPair]
          exact (le_abs_self _).trans ((integerFeedbackStressRead D_Obig.stress T).le_opNorm (R_x z))
        have h2 : ‖integerFeedbackStressRead D_Obig.stress T‖ ≤ (‖integerFeedbackStressRead j₀‖ + 1) * ‖T‖ := by
          calc
            ‖integerFeedbackStressRead D_Obig.stress T‖
                ≤ ‖integerFeedbackStressRead D_Obig.stress‖ * ‖T‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖integerFeedbackStressRead j₀‖ * ‖T‖ := by rw [hStrEq]
            _ ≤ (‖integerFeedbackStressRead j₀‖ + 1) * ‖T‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg T)
        have h3 : ‖R_x z‖ ≤ (I_row + 1) * ‖z‖ := by
          calc
            ‖R_x z‖ ≤ ‖R_x‖ * ‖z‖ := R_x.le_opNorm z
            _ ≤ (I_row + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
        calc
          ‖z‖ ^ 2 ≤ ((‖integerFeedbackStressRead j₀‖ + 1) * ‖T‖) * ((I_row + 1) * ‖z‖) :=
                h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1)) * ‖T‖ * ‖z‖ := by ring
      have hDenPos : 0 < (‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1) := by positivity
      have hCancel : ‖z‖ ≤ ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1)) * ‖T‖ := by
        nlinarith only [hLe, hzPos]
      dsimp only [α_src]
      rw [inv_mul_eq_div, div_le_iff₀ hDenPos]
      linarith only [hCancel]
  have hShapeSrc : PhysicalShapeRowSource site.slope α_src localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O_big :=
    ⟨hαPos, fun x hx => hLocSm.contDiffAt (opObig.mem_nhds hx), hFloor⟩
  -- 2. `PhysicalSourceRowGeometry` at `(b, b)` on `O_big` + zero-`H₂` `normalSynthesisMap` `ForcingJet`
  obtain ⟨hRowW_b, hDerW_b, hFrameW_b⟩ := paid.2 b hbLe O_big hObigRoom
  have hRowLow : WeightedJetBound 1 oneWidth O_big D_Obig.row B_row := by
    refine ⟨hRowW_b.1, fun m hm z hz => ?_⟩
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hRowW_b.2 0 (Nat.zero_le _) z hz
    · have hd0 := hDerW_b.2 0 (Nat.zero_le _) z hz
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hd0
      simpa only [pow_one, one_mul, norm_iteratedFDeriv_one] using hd0
  have hInv : ∀ z ∈ O_big, ∃ R : E k →L[ℝ] S, Function.RightInverse R (D_Obig.row z) ∧ ‖R‖ ≤ I_row :=
    fun z hz => ⟨_, (paid.1 z (hObigRoom hz)).2.1, (paid.1 z (hObigRoom hz)).2.2.1⟩
  have hGeoRaw := (geometry_of_measured_sections D_Obig O_big O_big opObig Subset.rfl Subset.rfl
    N_geo b (b : ℝ) 1 cG G₀ B_row B_row 2 I_row b.property.le le_rfl (by rw [div_self b.property.ne'])
    hRowLow hRowW_b hFrameW_b hInv hLocSm hInj hGram hPosG).2.2
  have hGeo : PhysicalSourceRowGeometry j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      O_big O_big b b N_geo cG G₀ R₀ (1 + I_row) 2 1 := by
    have hS : D_Obig.stress = j₀ := hStress
    simpa only [hS, R₀] using hGeoRaw
  have hRow0Bd (x : X) (hx : x ∈ O_big) : ‖D_Obig.row x‖ ≤ B_row := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hRowW_b.2 0 (Nat.zero_le _) x hx
  have hSynFJ : ForcingJet N_geo b O_big O_big
      (normalSynthesisMap j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))) E_syn :=
    hSynPrice D_Obig hStress O_big O_big opObig Subset.rfl Subset.rfl hGeo hRow0Bd
  -- 3. `RealizedNormalMean.SourcePrices D_O J_out w`
  obtain ⟨hRowW_w, _, hFrameW_w⟩ := paid.2 w hwLe O (hOinBig.trans hObigRoom)
  have hRowW_J : WeightedJetBound (J_out + 1) w O D_O.row B_row :=
    ⟨hRowW_w.1, fun m hm z hz => hRowW_w.2 m (hm.trans hJle) z hz⟩
  have hFrameW_J : WeightedJetBound (J_out + 1) w O D_O.frame 2 :=
    ⟨hFrameW_w.1, fun m hm z hz => hFrameW_w.2 m (hm.trans hJle) z hz⟩
  have hColJet (l : Fin k) : WeightedJetBound (J_out + 1) w D_O.domain
      (normalizedNormalShapeRow site.slope localG (fun y => D_O.frame y (EuclideanSpace.single l 1)))
      (‖physicalNormalColumnRead j₀ l‖ * B_row) := by
    have h1 := measured_column_jet_on D_O opO Subset.rfl Subset.rfl w (J_out + 1) hRowW_J l
    have hS : D_O.stress = j₀ := hStress
    simpa only [hS, physicalShapeColumns, ContinuousLinearMap.id_apply] using h1.budget.2
  have hUpper (x : X) (hx : x ∈ O) :
      ‖normalRowSynthesis site.slope localG (fun i y => D_O.frame y (EuclideanSpace.single i 1)) x‖ ≤ R₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [R₀]; positivity) fun v => ?_
    rw [normalRowSynthesis_apply]
    calc
      ‖∑ l : Fin k, v l • normalizedNormalShapeRow site.slope localG (fun y => D_O.frame y (EuclideanSpace.single l 1)) x‖
          ≤ ∑ l : Fin k, ‖v l • normalizedNormalShapeRow site.slope localG (fun y => D_O.frame y (EuclideanSpace.single l 1)) x‖ :=
            norm_sum_le _ _
      _ ≤ ∑ l : Fin k, ‖v‖ * (‖physicalNormalColumnRead j₀ l‖ * B_row) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hVl : |v l| ≤ ‖v‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v l
            have hR0 : ‖normalizedNormalShapeRow site.slope localG (fun y => D_O.frame y (EuclideanSpace.single l 1)) x‖ ≤
                ‖physicalNormalColumnRead j₀ l‖ * B_row := by
              simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using (hColJet l).2 0 (Nat.zero_le _) x hx
            exact mul_le_mul hVl hR0 (norm_nonneg _) (norm_nonneg v)
      _ = R₀ * ‖v‖ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [R₀]; ring
  have hClass (x : X) (hx : x ∈ D_O.domain) :
      normalRowEntryMap site.slope localG (fun i y => D_O.frame y (EuclideanSpace.single i 1)) x ∈
        FirstJetClass.firstJets (Real.sqrt (n : ℝ) * R₀) α_src := by
    have hMemS : normalRowSynthesis site.slope localG (fun i y => D_O.frame y (EuclideanSpace.single i 1)) x ∈
        FirstJetClass.firstJets R₀ α_src := ⟨hUpper x hx, fun v => hFloor x (hOinBig hx) v⟩
    exact bilinearEntries_comp_mem_firstJets n _ R₀ α_src hMemS
  have hForceZero : WeightedJetBound (J_out + 1) w D_O.domain (RealizedNormalMean.signedForm D_O) 0 := by
    have hEq0 : RealizedNormalMean.signedForm D_O = fun _ => 0 := by
      funext x; ext u v; change -(D_O.forcing x _) = 0; simp [D_O, restrictNormalMeanChartToSiteG]
    rw [hEq0]
    refine ⟨le_rfl, fun m _ z _ => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [iteratedFDeriv_const_of_ne hm0]; simp
  let baseCost : RealizedNormalMean.SourcePrices D_O J_out w :=
    { upper := Real.sqrt (n : ℝ) * R₀
      lower := α_src
      forcing := 0
      frame := 2
      row := fun l => ‖physicalNormalColumnRead j₀ l‖ * B_row
      positive := hαPos
      classBound := hClass
      rowJets := hColJet
      forcingJets := hForceZero
      frameJets := ⟨D_O.frameSmooth.of_le (by simp), hFrameW_J⟩ }
  exact ⟨hαPos, hShapeSrc, hInj, hGeo, hSynFJ, baseCost, rfl, rfl, fun _ => rfl⟩

end RoomBaseGeometry


/-! ## Section 3: Partition Room-Pack Builder & Generic Single-Band Transport Executor -/

section GenericBandExecutor

universe uM uL

private lemma physicalSourceRowGeometry_mono_order {n q : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {μ : ℝ} {G : E n → E (criticalDim n)}
    {frame : E n → E q →L[ℝ] E (criticalDim n)} {strength : E n → E q →L[ℝ] E q}
    {Ω Z : Set (E n)} {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N₁ N₂ : ℕ} (hLe : N₁ ≤ N₂)
    (h : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N₂ cG G₀ R₀ R_B F₀ E₀) :
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N₁ cG G₀ R₀ R_B F₀ E₀ :=
  { h with
    position := fun i hi => h.position i (hi.trans hLe)
    rows := fun d h1 h2 => h.rows d h1 (h2.trans hLe)
    frameJets := fun d hd => h.frameJets d (hd.trans hLe) }

private lemma forcingJet_mono_order {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hLe : N₁ ≤ N₂) {w : Pos} {Ω Z : Set X} {f : X → V} {B : ℝ}
    (h : ForcingJet N₂ w Ω Z f B) : ForcingJet N₁ w Ω Z f B :=
  ⟨h.smooth, h.budget.1, h.budget.2.1, fun k hk => h.budget.2.2 k (hk.trans hLe)⟩

/-- **Partition Room-Pack Builder (`band_room_pack_of_uniform_prices`)**:
Applies `room_base_sourcePrices_and_shapeSource` + `room_subBall_transport_pack_of_trace` to EVERY
room `i : ↥E₀.labels` of a reached Gaussian partition `E₀`, consuming all `cbk`/`bank`/`trace`/
`hGeoJets`/`hSubBallRes` inputs once and outputting the clean per-room transport pack `hRoomPack`
for `execute_transport_band_on_partition` (at pure Stage-A `B_σ_cap` and `M_room = B_σ_cap * M_room_1`). -/
theorem band_room_pack_of_uniform_prices
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    -- Fixed `cbk` / `bank` installation
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} {fields_i : ReferencePulseFields (f := f_i) weight_i weak_i}
    {g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray_i : NativePhysicalSprayAt inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i (f := f_i)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B_i}
    {parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    -- Site, partition `E₀`, room traces & uniform dimension cap
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    {own : M → L} {a_scale : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
          (originalCutoffBody atlas chart (own xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
          (originalCutoffBody atlas chart (own xm))) k => nativeSamplingUnitBall k)) a_scale xm)
    (E₀ : ReachedGaussianPartition R)
    (trace : ∀ i : ↥E₀.labels, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R i.val) true)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
    (D_ang_max : ℕ)
    (hDimLe : ∀ i : ↥E₀.labels, Module.finrank ℝ (radialMomentAmbient (arity i)) ≤ D_ang_max)
    -- Scales, orders & cutoff
    (w d r_step w_big : Pos) (ν : ℝ) (hν : 0 ≤ ν)
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (K J_obs J_neu m_prim S_ord Q_ord P_quad N_quad k_tail N_cut : ℕ)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (guard η_room : ↥E₀.labels → E n → ℝ)
    (B_g B_η : ℝ) (hBg0 : 0 ≤ B_g) (hBη0 : 0 ≤ B_η)
    (hGuardSpec : ∀ i : ↥E₀.labels,
      ContDiff ℝ ∞ (guard i) ∧
      tsupport (guard i) ⊆ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ∧
      tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ∧
      WeightedJetBound (J_neu + K + 2) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) B_g)
    (hEtaSpec : ∀ i : ↥E₀.labels,
      ContDiff ℝ ∞ (η_room i) ∧ (∀ x, 0 ≤ η_room i x) ∧ (∀ x, η_room i x ≤ 1) ∧
      (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), η_room i x = 1) ∧
      tsupport (η_room i) ⊆ ball (R i.val).center (4 * (w : ℝ)) ∧
      WeightedJetBound (J_neu + K + 2) w univ (η_room i) B_η)
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    -- Purchased row bounds, `G` & `rawHessian` jets, raw room cone/slow jets, sub-ball resonance
    (t_row B_row I_row cG G₀ H₀ : ℝ) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (N_geo : ℕ)
    (hNgeo :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      max (max (max (S_ord + 2 + Q_data) (Q_ord + Q_data)) (S_ord + m_prim)) (J_neu + K + 2) ≤ N_geo)
    (hPaidRow : ∀ i : ↥E₀.labels,
      PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
        (R i.val).packet.window t_row B_row I_row)
    (hRowBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row)
    (hDerBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (fderiv ℝ (R i.val).normal.row) B_row)
    (hFrBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.frame 2)
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
      (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hRawHess : ∀ i : ↥E₀.labels,
      ForcingJet N_geo w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
        (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀)
    (M₀_raw γ_cone slowFee₂ : ℝ) (hM0nn : 0 ≤ M₀_raw) (hγCone : 0 < γ_cone) (hSlow2nn : 0 ≤ slowFee₂)
    (m₂ : ↥E₀.labels → ℕ) (slots₂ : ∀ i : ↥E₀.labels, Fin (m₂ i) ≃ Fin (R i.val).packet.count)
    (hRawNorm : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ‖(R i.val).packet.templateRaw (slots₂ i) z‖ ≤ M₀_raw)
    (hRawMargin : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₂ i), ∀ u : E n, ‖u‖ = 1 →
      ∃ qIdx, γ_cone / 2 ≤ inner ℝ (((R i.val).packet.templateRaw (slots₂ i) z a).2.1
        (((R i.val).packet.templateRaw (slots₂ i) z a).1 qIdx)) u)
    (hRawJet : ∀ i : ↥E₀.labels, WeightedJetBound (J_neu + K + 1) w (R i.val).packet.window
      ((R i.val).packet.templateRaw (slots₂ i)) slowFee₂)
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i))
    (ht₀ : ∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity i))
    (c_sub_min ρ_sub gap : ℝ)
    (hcSubPos : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2)
    (hρPos : 0 < ρ_sub) (hρLe : ρ_sub ≤ c_sub_min / 2)
    (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hSubBallRes : ∀ (i : ↥E₀.labels) (j_r : Fin (R i.val).packet.count),
      ∀ z ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ u ∈ radialMomentBody (arity i),
      let hj : arity i j_r + 1 = (R i.val).packet.arity j_r := (congrFun (hShape i) j_r).symm
      let θ_u : nativeRadialBodies
          (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ g_i
              (originalCutoffBody atlas chart (own i.val))) k => nativeSamplingUnitBall k)
          ((R i.val).packet.sheet j_r) ((R i.val).packet.arity j_r) :=
        ⟨castMarkSource hj ((t₀ i + c_sub_min • u) j_r), by
          cases hj
          exact (convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec (arity i)).2.1
            (interior_subset (radialMomentBody_and_haar_spec (arity i)).2.2.1) (ht₀ i) hcSubPos hcSubHalf).1
            hu j_r (mem_univ j_r)⟩
      let field := (R i.val).packet.original j_r
      let p_r := (z, field.offset z + a_scale • θ_u.val)
      let pair_r := nativePhysicalPair (R i.val).normal.stress ((R i.val).normal.metric z) (R i.val).packet.basis
        ((R i.val).normal.row z) (fderiv ℝ (R i.val).normal.row z)
        (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
      let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
      ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
        gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
          ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|)
    -- Pure Stage-A uniform constants & `B_σ_cap`
    (M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      C_ratio E_syn M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room_1 C_tr R_pad B_σ_cap : ℝ)
    (E_str : ℝ≥0) (C_env : ℕ → ℕ → ℝ)
    (hmMassPos : 0 < m_mass) (hMmass1 : 1 ≤ M_mass)
    (hMHmat : 0 < M_H_mat) (hc : 0 < c_pd) (hMll : 0 ≤ M_ll)
    (hcIntr : 0 < c_intr) (hCosc0 : 0 ≤ C_osc) (hBraw0 : 0 ≤ B_raw_col) (hEsyn0 : 0 ≤ E_syn)
    (hMP0 : 0 ≤ M_P) (hMincl0 : 0 ≤ M_incl) (hChist1 : 1 ≤ C_hist) (hCtr0 : 0 ≤ C_tr) (hBσCap0 : 0 ≤ B_σ_cap)
    -- Smallness inequalities
    (hOsc1 : 3 * C_osc * a_scale ≤ 1)
    (hOscCone : M₀_raw * (3 * C_osc * a_scale) ≤ γ_cone / (4 * M_mass))
    (hRatioGap : (w : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (hScaleGap : a_scale * M_ang ≤ C_ratio * gap)
    (hPair : ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (ε_cok : ℝ) (hε0 : 0 ≤ ε_cok) (hε1 : ε_cok ≤ 1 / 8) (hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr)
    (hCloseCok : ∀ i : ↥E₀.labels, ∀ z ∈ ball (R i.val).center (8 * (w : ℝ)),
      ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ *
        ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤ ε_cok)
    -- Pre-instantiated `hGeoJets`, `hSynPrice`, `hCbk*`, `hMassBd`, `hAngNorm`, and `exists_uniform_angDim_transport_prices` #1-#4
    (hGeoJets :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let N_j := max (S_ord + 2 + Q_data) (S_ord + m_prim)
      ∀ (i : ↥E₀.labels),
        let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
          (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain)
          (closure (ball (R i.val).center (4 * (w : ℝ)))) isCompact_closure
          (by rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith [w.property]))
        let graph := purchasedGlobalKernelGraph D_Obig (R i.val).center (ball (R i.val).center (8 * (w : ℝ)))
          isOpen_ball (mem_ball_self (by positivity)) Subset.rfl
          (fun z hz => (hCloseCok i z hz).trans_lt (by linarith only [hε1]))
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x)) M_P ∧
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x))) M_dP ∧
        ForcingJet Q_data w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          graph.inclusion M_incl ∧
        (∀ (z₀ : E n) (_hz₀ : z₀ ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z₀).ker),
          (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + I_row * B_row) →
          ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
            (∀ a, ContDiffOn ℝ ∞ (dual a) (ball (R i.val).center (8 * (w : ℝ)))) ∧
            (∀ y ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ t : StressCoordinateModel n,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
                ((R i.val).normal.row y) ((R i.val).normal.row y t) =
                ∑ a, dual a y t • materialKernelRows D_Obig z₀ basisZ y a) ∧
            ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              ∀ a : Fin n, ∀ t : StressCoordinateModel n,
                ForcingJet m_prim obs (ball (R i.val).center (8 * (w : ℝ))) {x} (fun y => dual a y t) (‖t‖ * P₁_dual)) ∧
        (∀ (z : E n) (_hz : z ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z).ker),
          (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
          ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
            (ξ₀ : StrongDual ℝ (E n)),
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
            let W := physicalCoframe H₀ hSymm hPos
            let Tw := (physicalStressArrays (R i.val).normal.stress (site.G ∘ ((site.chart (own i.val)).symm : E n → M))
              (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
            ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d w C₀_seg))
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ (o : L) («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ → ∀ Ω Z : Set (E n), IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    (hCbkCok : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := α • src.chart (1, cell.angle pt)
            let H := α • cell.hessian pt
            (∀ v : EuclideanSpace ℂ (Fin n),
              c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
            ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
            Module.finrank ℝ (mixedStressPencil j₀ w'.2.1 ξ).ker = 2 ∧
            NativePhysicalSampleAt j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := α • src.chart (1, cell.angle pt)
            ∀ q' : StressCoordinateModel n, c_intr * ‖q'‖ ^ 2 ≤ intrCokernelQuad j₀ w'.2.1 ξ (cell.left pt) q'))
    (hCbkRat : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            ∀ r' c' : Fin n, ‖(α • cell.hessian pt) r' c'‖ ≤ M_H_mat) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := src.chart (1, cell.angle pt)
            let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt)
            let G := α • phaseRowGram pair.1 pair.2
            ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re))
    (hCbkSlow : ∀ (i : ↥E₀.labels) (room : cbk.rooms (own i.val) true) (k : (cbk.template (own i.val) true room).centers),
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))
      let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
      let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
      let Ω_u : Set (E n × Ang) := {q | c₀ + (w : ℝ) • q.1 ∈ ball (R i.val).center (8 * (w : ℝ)) ∧ q.2 ∈
        radialMomentCoordEquiv (arity i) ⁻¹' ((fun u => t₀ i + c_sub_min • u) '' interior (radialMomentBody (arity i)))}
      let T := cbk.template (own i.val) true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
      let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
      let K_shift : Set (NativeMarkSource 96 cell.d) :=
        (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
      let nominal : Stem → Raw := fun q =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q))
      ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ (stem : Stem),
        (∀ x ∈ ball (R i.val).center (8 * (w : ℝ)), dist (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x)) (nominal z_anc.val) ≤ r / 2) →
        ∀ (L_s : Ang →L[ℝ] NativeMarkSource 96 cell.d) (α₀ : ℝ) (L_α : Ang →L[ℝ] ℝ),
          ‖L_s‖ ≤ C_ratio * gap → ‖L_α‖ ≤ C_ratio * gap →
          (∀ q ∈ Ω_u, (0 : NativeMarkSource 96 cell.d) + L_s q.2 ∈ K_shift) →
          (∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)) →
          let pt (q : E n × Ang) :=
            let wq : Raw := (stem, ((R i.val).normal.row (c₀ + (w : ℝ) • q.1), fderiv ℝ (R i.val).normal.row (c₀ + (w : ℝ) • q.1)))
            (wq, cell.sectionPoint wq + ((0 : NativeMarkSource 96 cell.d) + L_s q.2))
          let H_q (q : E n × Ang) := (α₀ + L_α q.2) • cell.hessian (pt q)
          let ξ_q (q : E n × Ang) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
          let hx_q (q : E n × Ang) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_data oneWidth Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap))
    (hCbkCol : ∀ (i : ↥E₀.labels) (room : cbk.rooms (own i.val) true) (k : (cbk.template (own i.val) true room).centers),
      let T := cbk.template (own i.val) true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
      let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
      let K_shift : Set (NativeMarkSource 96 cell.d) :=
        (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
      let nominal : Stem → Raw := fun q =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w' : Raw, dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
          ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
            let p₁ := (w', cell.sectionPoint w' + sh₁)
            let p₂ := (w', cell.sectionPoint w' + sh₂)
            ‖rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w'.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
             rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w'.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
              C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ (stem : Stem),
          (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)),
            dist (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x)) (nominal z_anc.val) ≤ r / 2) →
          let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
            let wx : Raw := (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x))
            let px := (wx, cell.sectionPoint wx + sh)
            rawGroundColumn j₀ (registeredStressCoordinateMetric n) ((R i.val).normal.frame x) ((R i.val).normal.row x)
              (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
          (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
            IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ⊆ W_j ∧
            ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
          ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            ContDiffOn ℝ ∞ (colAt sh α) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
            WeightedJetBound (J_neu + K + 1) w_big (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (colAt sh α) B_raw_col))
    (hMassBd : ∀ (i : ↥E₀.labels) (j : Fin (R i.val).packet.count),
      m_mass ≤ ((R i.val).packet.sheetLaw j).real Set.univ ∧
      ((R i.val).packet.sheetLaw j).real Set.univ ≤ M_mass ∧
      IsFiniteMeasure ((R i.val).packet.sheetLaw j) ∧ ((R i.val).packet.sheetLaw j) Set.univ ≠ 0)
    (hAngNorm : ∀ i : ↥E₀.labels, ‖(radialMomentCoordEquiv (arity i)).toContinuousLinearMap‖ ≤ M_ang)
    -- Direct outputs #1-#4 of `exists_uniform_angDim_transport_prices`
    (hUnifHist :
      let D₀ := 3 * S_ord
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ},
          0 < μ → μ ≤ 1 →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F e μ), «D».stress = j₀ →
          ∀ (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
            (O_big : Set (E n)) (opObig : IsOpen O_big) (hObigSub : O_big ⊆ «D».domain),
            (∀ x ∈ O_big, «D».metric x = met) →
          ∀ (x₀ : E n) (hx₀ : x₀ ∈ O_big)
            (hSmall : ∀ z ∈ O_big, ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
            (basK : Module.Basis (Fin n) ℝ («D».row x₀).ker),
            (∀ a : Fin n, ‖(basK a : StressCoordinateModel n)‖ = 1) →
            (∀ a : Fin n, ‖(basK.coord a).toContinuousLinearMap‖ ≤ 1) →
          ∀ (b w_big' : Pos), (b : ℝ) ≤ 1 → (b : ℝ) ≤ (w_big' : ℝ) →
          ∀ (gap' : ℝ), 0 < gap' → gap' ≤ 1 → (b : ℝ) / (w_big' : ℝ) ≤ C_ratio * gap' →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            let «G» := F ∘ (e.symm : E n → M)
            let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀ hObigSub hSmall
            PhysicalSourceRowGeometry j₀ μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (S_ord + 2 + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
            ForcingJet Q_data w_big' O_big O_big graph.inclusion M_incl →
            ∀ (c₀ : E n) (Ω_u : Set (E n × Ang)), IsOpen Ω_u →
              MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big →
              ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
                (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → StressCoordinateModel n),
              (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
                (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
              (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
              ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
              JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
                (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                 ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
              (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang =>
                  (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
                   ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              ‖graph.coordinates‖ ≤ M_P →
              let rows := fun p : E n × Ang => nativeGraphRows «D» graph basK p.1
              let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
              let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress «G» (rows p)
              let dir := fun (p : E n × Ang) l => physicalKernelSymbol «D».stress (rows p)
                (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
              let Lm : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r' a => (nativeGraphLeft «D» graph basK (lLeft p) r' a : ℂ)
              let Bm := fun p : E n × Ang => nativeRightColumn (bRight p)
              let Ucol := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (Lm p) (Bm p)
              let R_inv := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (Lm p)
              let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
              (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
                (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                  carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
                    (Lm (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, (twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
                ∀ v : EuclideanSpace ℂ (Fin 2),
                  c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                    twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                gap' ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2))) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2)))|) →
              let fs := materialCoefficients Qop R_inv Lm Bm 1 Ucol (fun _ => (b : ℂ)) S_ord
              (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) ∧
              ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                JetBudget Q_data oneWidth Ω_u Ω_u
                  (fun q : E n × Ang =>
                    polyCutVec D₀ ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                      (c₀ + (b : ℝ) • q.1, q.2) l))
                  (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val)))
    (hUnifHom :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ (b d' : Pos) (μ gap' : ℝ), 0 < μ → μ ≤ 1 → (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
          0 < gap' → ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹) ≤ 1 →
        ∀ («G» : E n → E (criticalDim n)) (frame : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n))
          (strength : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n - n))
          (O O_eta O_big : Set (E n)), IsOpen O → IsOpen O_eta → IsOpen O_big →
          O ⊆ O_eta → closure O_eta ⊆ O_big → IsCompact (closure O_eta) →
        ∀ (z₀ : E n), z₀ ∈ O_eta →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j₀ μ «G» frame strength O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (normalSynthesisMap j₀ μ «G» frame strength) E_syn →
        ∀ (Ω_ang K_ang : Set Ang), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        ∀ (p₀ : Ang), p₀ ∈ K_ang →
        ∀ (c₀ : E n) (h' ν' : ℝ), h' ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν' →
        ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
          (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_eta → WeightedJetBound (J_neu + K + 2) b univ η B_η →
        ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
          let rows := fun (u : Uidx) a =>
            markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ μ «G» frame strength H ξ
              (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let grade := fun u : Uidx => S_ord - u.1.val
          let shift := fun u : Uidx => u.2.val
          let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
          PolynomialMarkSmooth (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
          (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
          JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) →
          (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget Q_data oneWidth Ω_u Ω_u
              (fun q : E n × Ang => polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val))) →
          let markOf (r' : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
              (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r', (z, p))))
          let θ_tr : ℝ := ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹)
          ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
            ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
              q_path s p z ∈ U.parameters ∧
              (markParamToPolynomialMark (q_path s p z)).width = s * (d' : ℝ) ∧
              (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
            (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d' : ℝ) / (b : ℝ))) p z) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
              WeightedJetBound (J_neu + K + 2) b univ (fun z => q_path s p z) L_q ∧
              WeightedJetBound (J_neu + K + 1) b univ (fun z => deriv (fun r' => q_path r' p z) s) (L_q * θ_tr)) ∧
            (∀ (B_σ : ℝ), 0 ≤ B_σ → ∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
              WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
              ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
                let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                  guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                    cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                      χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h' ^ ν') trip.2
                ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    (hUnifProj :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let P₀ := E n × EuclideanSpace ℝ (Fin d_ang)
        ∀ (site' : MixedPhysicalSite Reg L n M) (i' : L), 0 < site'.slope → site'.slope ≤ 1 →
          ∀ (b d' obs cut : Pos) (gap' : ℝ), (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
            (obs : ℝ) ≤ (d' : ℝ) ^ 2 → (cut : ℝ) ≤ 1 → 0 < gap' →
            (cut : ℝ) ^ N_cut ≤ ((d' : ℝ) / (b : ℝ)) ^ S_ord →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site'.G (site'.chart i') site'.slope), «D».stress = j₀ →
          ∀ (O : Set (E n)), IsOpen O → O ⊆ «D».domain → O ⊆ (site'.chart i').target →
            (site'.chart i').symm '' O ⊆ site'.window i' →
          ∀ (α : ℝ),
            let «G» := (site'.scale : ℝ)⁻¹ • (site'.reference ∘ ((site'.chart i').symm : E n → M))
            PhysicalShapeRowSource site'.slope α «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) «D».domain →
            (∀ y ∈ «D».domain, Function.Injective (fderiv ℝ «G» y)) →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            PhysicalSourceRowGeometry j₀ site'.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O O b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (Q_ord + 1) b O O (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (Q_ord + 1) b O O (normalSynthesisMap j₀ site'.slope «G» «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn →
          ∀ (K_s Ω_s : Set P₀) (T : NativeMaterialBuffer K_s Ω_s)
            (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
            (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
            (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K_s),
            closedBall (z p) ((d' : ℝ) / (cut : ℝ) * R_pad) ⊆ O → buf p = (b : ℝ) →
            (hSymm : (H p).transpose = H p) →
            (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
            (∀ u : Fin fs.length, ∀ l : Fin n,
              ((fs.get u p) l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) l) ≤ C_hist * (1 + gap'⁻¹) ^ S_ord) →
            ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row (z p)).ker)
              (_hDim : Module.finrank ℝ («D».row (z p)).ker = n)
              (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
              (_hDualExp : ∀ y ∈ O, ∀ t : StressCoordinateModel n,
                t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv («D».row y) («D».row y t) =
                  ∑ a, dual a y t • materialKernelRows «D» (z p) basisZ y a)
              (_hDualJet : ∀ x ∈ O, ∀ a : Fin n, ∀ t : StressCoordinateModel n, ForcingJet m_prim obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
              (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → StressCoordinateModel n)
              (sample : NativePhysicalSampleAt «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l (H p))
              (_ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row (z p)) (ξ p)).ker = 2)
              (_hRes :
                let pair := nativePhysicalPair «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l
                let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
                ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                  ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                    ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0),
            have hPos : (phaseImaginaryWeight (H p)).PosDef := by
              have hMem := compactHessXi_subset_omegaHess n hc hHX
              simpa only [omegaHess, mem_ofPred_eq, hessVecToSymMatrix_of_symm (H p) hSymm] using hMem.1
            let rowsZ := materialKernelRows «D» (z p) basisZ
            let L_z : Matrix (Fin 2) (Fin n) ℂ := fun r' a =>
              (actualLeftCoordinates («D».row (z p)) basisZ l (fun r' => (sample.2.1 r').1) r' a : ℂ)
            let T_z := physicalStressArrays «D».stress «G» rowsZ (ξ p)
            let W_z := physicalCoframe (H p) hSymm hPos
            let Tw_z := T_z.inCoframe W_z (nativeRoot (H p))
            let pair_z := nativePhysicalPair «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l
            let vs := transportCoefficients (Tw_z.operators 1 (whitenedHessian (H p)) (W_z (z p)))
              (Complex.I • T_z.carrier (z p)) L_z (nativeRightColumn b₀) 1
              (realMatrixC (nativeRoot (H p)) * pair_z.1) S_ord
              (canonicalCarrierRightInverse (Complex.I • T_z.carrier (z p)) L_z)
            fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs →
            (∀ x ∈ O, Tw_z.Segment m_prim S_ord 1 (W_z (z p)) (primaryNormalized 1 (W_z (z p)) d' (W_z x)) d' b C₀_seg) →
            let Ufs := Fin fs.length × Fin 3
            let SlotFs := Fin (Fintype.card (NativeFrozenSlot Ufs n cap Q_ord))
            let rowsFs := fun (u : Ufs) a =>
              markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site'.slope «G» «D».frame
                (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ (fs.get u.1) D₀ a u.2
            let gradeFs := fun u : Ufs => positiveGrade fs u.1
            let shiftFs := fun u : Ufs => u.2.val
            ∀ A : GrowingPrimaryMenu SlotFs (ℝ × P₀) n,
              A.mark = globalNativeTaylorMark Q_ord cap T rowsFs z gradeFs buf weight ξ H →
              A.cutoff = χ → A.coordinate = frozenCoordinate →
              A.grade = nativeSlotGrade (n := n) cap Q_ord shiftFs →
              A.powers = nativeSlotPowers (J := Ufs) cap Q_ord →
            let rowsU := fun (u : Uidx) a =>
              markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site'.slope «G» «D».frame
                (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ
                (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
            let gradeU := fun u : Uidx => S_ord - u.1.val
            let shiftU := fun u : Uidx => u.2.val
            let mFlat : MarkParam Slot n :=
              polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
                (globalNativeTaylorMark Q_ord cap T rowsU z gradeU buf weight ξ H ((d' : ℝ) / (b : ℝ), p)))
            ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d' ⊆ (site'.chart i').target,
            ∀ window : (site'.chart i').symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d' ⊆ site'.window i',
            let B := U.material site' i' mFlat (z p) d' cut target window
            let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap'⁻¹), div_pos b.property (by positivity)⟩
            ∃ B_outer : FixedGaussianMaterial site',
              B_outer.source = i' ∧ B_outer.center = z p ∧ B_outer.width = d' ∧
              B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
              (∀ x ∈ B_outer.body, ∀ u v : E n,
                ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                  ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site'.reference site'.σ u v)
                    (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
              (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • B.realShape w')
                  (C_env N P_mom * (C_hist * (1 + gap'⁻¹) ^ S_ord) * ((d' : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • B.imagShape w')
                  (C_env N P_mom * (C_hist * (1 + gap'⁻¹) ^ S_ord) * ((d' : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)))
    (hUnifContTr :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ {Θ : Type} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
          (μ : Measure Θ) [IsProbabilityMeasure μ]
          (key : Θ → EuclideanSpace ℝ (Fin d_ang)), Continuous key →
        ∀ (count : ℕ) (O : Set (E n)), IsOpen O →
        ∀ (c : E n) (w' d' : Pos), (d' : ℝ) ≤ (w' : ℝ) →
        ∀ (R_g R_pad_g : ℝ), 0 ≤ R_g → 0 ≤ R_pad_g →
        ∀ (guard' : E n → ℝ), ContDiff ℝ ∞ guard' →
          tsupport guard' ⊆ O → tsupport guard' ⊆ closedBall c (R_g * (w' : ℝ)) →
          WeightedJetBound (J_neu + K + 2) w' O guard' B_g →
        ∀ (h' ν' θ_tr : ℝ), h' ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν' → 0 ≤ θ_tr →
          R_χ * ((d' : ℝ) / h' ^ ν') ≤ R_pad_g * (w' : ℝ) →
        ∀ (q_path : Fin count → ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path a p.1.1 p.1.2 p.2)) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ x : E n, q_path a s p x ∈ U.parameters) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k', 1 ≤ k' → k' ≤ J_neu + K + 2 → ∀ x : E n,
            (w' : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
            WeightedJetBound (J_neu + K + 1) w' univ (fun x => deriv (fun r' => q_path a r' (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin count → E n → ChartForm (E n)),
          (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
          (∀ a, ∀ x ∈ O, ∀ r_i c_j,
            Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
              ∫ θ : Θ, (∫ y : E n, U.fullSlot (EuclideanSpace.basisFun (Fin n) ℝ r_i)
                (EuclideanSpace.basisFun (Fin n) ℝ c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
            (nativeSlotPowers (J := Uidx) cap Q_ord) (h' ^ ν') trip.2
        let Φ_cut_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard' (s_i a)) (F_sheet a) (d' : ℝ) x
        let Φ₀_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard' x ^ 2) • ∑ a : Fin count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c ((R_g + R_pad_g) * (w' : ℝ))) ∧
        (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) w' O (s_i a) B_s) →
          WeightedJetBound j w' univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
              C_tr * ((d' : ℝ) / (w' : ℝ) + θ_tr + h' ^ ((k_tail : ℝ) * ν')) * B_s))) :
    let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
    let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
    let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
    let M_room : ℝ := B_σ_cap * M_room_1
    ∀ i : ↥E₀.labels,
      let hSp := radialMomentBody_and_haar_spec (arity i)
      letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
      letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
      letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
        samplingProbability_univ _ hSp.2.2.2.2.1
      let μ := samplingProbability (radialMomentHaar (arity i))
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))
      let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
      let K_ang := contractedAngularBody (radialMomentCoordinate (arity i)) a_ang ρ_sub
      let key : radialMomentBody (arity i) → Ang := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
      let O := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
      let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
      let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
      ∃ (raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) (R i.val).packet.count n)
        (q_path : Fin (R i.val).packet.count → ℝ → Ang → E n → MarkParam Slot n),
        ContDiffOn ℝ ∞ raw_sub O ∧
        (∀ z ∈ O, ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
        (∀ z ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin (R i.val).packet.count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
        (∀ k' : ℕ, 1 ≤ k' → k' ≤ J_neu + K + 1 → ∀ z ∈ O, (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
        (∀ z ∈ O, ∀ w' : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w' = 0 →
          ∀ q' ∈ ((R i.val).normal.row z).ker, w' q' = 0) ∧
        (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path a p.1.1 p.1.2 p.2)) ∧
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
          q_path a s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
        (∀ a, ∀ (σ_s : E n → ℝ), ContDiffOn ℝ ∞ σ_s O → WeightedJetBound Q_quad w O σ_s B_σ_cap →
          ∀ p ∈ K_ang, ∀ u : E n, c₀ + (w : ℝ) • u ∈ tsupport (guard i) → ∀ y : E n, ∀ q' ≤ Q_quad,
            let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt O (guard i) σ_s (c₀ + (w : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_path a 1 trip.1.1 (c₀ + (w : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
            ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
        (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
          (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord →
          ∀ a : Fin (R i.val).packet.count, ∀ p ∈ K_ang, ∀ z ∈ O,
          closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ ball (R i.val).center (8 * (w : ℝ)) →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart (own i.val)).target,
          ∀ window : (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window (own i.val),
          let B := U.material site (own i.val) (q_path a 1 p z) z d cut target window
          let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (by positivity)⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = own i.val ∧ B_outer.center = z ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N oneWidth univ {y}
                (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • B.realShape w')
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N oneWidth univ {y}
                (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • B.imagShape w')
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
        (let F_sheet : Fin (R i.val).packet.count → ((Ang × E n) × E n) → ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
              (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
          let Φ_cut_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
            ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key (guardedSqExt O (guard i) (s_i a)) (F_sheet a) (d : ℝ) x
          let Φ₀_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
            (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (R i.val).normal.stress ((raw_sub x).1 a)
          (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
          (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
            ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
          (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
          (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
          (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
            tsupport (Φ_cut_chart s_i) ⊆ closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
          (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
            (∀ a, WeightedJetBound (j + 1) w O (s_i a) B_s) →
            WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
              (((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
                C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
        (∀ (a : Fin (R i.val).packet.count) (θ t_sub : radialMomentBody (arity i)),
          t_sub.val = t₀ i + ρ_sub • θ.val → ∀ z ∈ O,
          (U.mark (q_path a 1 (key θ) z)).frequency =
            ((R i.val).packet.original a).frequency
              (z, ((R i.val).packet.original a).offset z +
                (R i.val).packet.samplingRadius •
                  ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                    (arity i) (hShape i) t_sub)).val)) := by
  classical
  intro D₀ cap Uidx Slot U θ_tr Q_quad M_room i hSp _ _ _ μ Ang a_ang K_ang key O m₀ c₀
  let Q_data := max (J_neu + K + 2) Q_quad
  let O_eta : Set (E n) := ball (R i.val).center (4 * (w : ℝ))
  let O_big : Set (E n) := ball (R i.val).center (8 * (w : ℝ))
  have hOOeta : O ⊆ O_eta := ball_subset_ball (by linarith [w.property])
  have hClEtaBig : closure O_eta ⊆ O_big := by
    rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith [w.property])
  have hGuardComp : HasCompactSupport (guard i) :=
    (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
      (isClosed_tsupport _) (hGuardSpec i).2.2.1
  have hBase := room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
    (R i.val).normal (R i.val).tensor_eq O O_eta O_big (R i.val).packet.window
    isOpen_ball isOpen_ball hOOeta hClEtaBig isCompact_closure
    ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
    (tsupport (guard i)) hGuardComp (hGuardSpec i).2.1
    J_neu N_geo (by omega) w w hw1 hwLe hwLe (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
    (fun z hz => hGram (own i.val) z (hWinObs i (hBall8Win i hz)))
    (fun m hm z hz => hPosG (own i.val) m hm z (hWinObs i (hBall8Win i hz)))
    (hSynPrice (own i.val))
  have hObigTarget : O_big ⊆ (site.chart (own i.val)).target :=
    (hBall8Win i).trans ((hWinObs i).trans fun z hz =>
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own i.val)) _ _ hz)
  have hObigSiteWin : (site.chart (own i.val)).symm '' O_big ⊆ site.window (own i.val) := by
    rintro _ ⟨z, hz, rfl⟩; exact hObsWin (own i.val) z (hWinObs i (hBall8Win i hz))
  have hQdataLeN : max Q_data (J_neu + K + 1) ≤ N_geo := by dsimp only [Q_data]; omega
  have hRowJ : WeightedJetBound (max Q_data (J_neu + K + 1)) w_big O_big (R i.val).normal.row B_row :=
    ⟨(hRowBig i).1, fun m hm z hz => (hRowBig i).2 m (hm.trans hQdataLeN) z hz⟩
  have hDerJ : WeightedJetBound (max Q_data (J_neu + K + 1)) w_big O_big (fderiv ℝ (R i.val).normal.row) B_row :=
    ⟨(hDerBig i).1, fun m hm z hz => (hDerBig i).2 m (hm.trans hQdataLeN) z hz⟩
  have hFrJ : WeightedJetBound (J_neu + K + 1) w_big O_big (R i.val).normal.frame 2 :=
    ⟨(hFrBig i).1, fun m hm z hz => (hFrBig i).2 m (hm.trans (by omega)) z hz⟩
  have hInvBd : ∀ x ∈ O_big, ‖metricRowRightInverse (registeredStressCoordinateMetric n) ((R i.val).normal.row x)‖ ≤ I_row :=
    fun x hx => ((hPaidRow i).1 x (hBall8Win i hx)).2.2.1
  have hGeoHist := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : S_ord + 2 + Q_data ≤ N_geo) hBase.2.2.2.1
  have hHessHist := forcingJet_mono_order (by dsimp only [Q_data]; omega : S_ord + 2 + Q_data ≤ N_geo) (hRawHess i)
  have hGeoHom := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) hBase.2.2.2.1
  have hHessHom := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) (hRawHess i)
  have hSynHom := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) hBase.2.2.2.2.1
  have hGeoProj := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) hBase.2.2.2.1
  have hHessProj := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) (hRawHess i)
  have hSynProj := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) hBase.2.2.2.2.1
  have hPFJ_hist := forcingJet_mono_order (le_max_left (S_ord + 2 + Q_data) (S_ord + m_prim)) (hGeoJets i).1
  have hDFJ_hist := forcingJet_mono_order (le_max_left (S_ord + 2 + Q_data) (S_ord + m_prim)) (hGeoJets i).2.1
  have hKeyCont : Continuous key :=
    continuous_const.add ((angularVector_continuous _ (radialMomentCoordinate_continuous (arity i))).const_smul ρ_sub)
  have hΩ_ang_spec := room_subBall_ang_open_nbhd (arity i) (ht₀ i) hcSubPos hcSubHalf hρPos hρLe
  let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
    O_big isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain) (closure O_eta) isCompact_closure hClEtaBig
  obtain ⟨raw_sub, q_path, hRawSm, hRawN, hRawM, hRawJ, hRawA, hqSm, hqBox, hqFu, hqPr, hContTr, hqFr⟩ :=
    room_subBall_transport_pack_of_trace cbk hr bank hsmoothShape hsmoothJet (R i.val) (trace i) (arity i) (hShape i)
      (ht₀ i) hcSubPos hcSubHalf hρPos hρLe
      (S_ord := S_ord) (Q_ord := Q_ord) (Q_quad := Q_quad) (Q_data := Q_data)
      (J_max := J_neu + K + 1) (k_tail := k_tail) (m_proj := m_prim) (N_cut := N_cut) (N_raw := J_neu + K + 1)
      χ compactχ smoothχ plateauχ R_χ hRχ hχSupp
      M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      M₀_raw γ_cone slowFee₂ I_row B_row C_ratio cG G₀ H₀ E_syn B_η B_g B_σ_cap
      M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room C_tr R_pad C_env E_str
      (hAngNorm i) (hMassBd i) hmMassPos hMmass1 hM0nn hγCone hMHmat hc hcIntr hMll
      hBraw0 hCosc0 hSlow2nn hIrow0 hBrow0 hMP0 hMincl0 hChist1 hCtr0 hOsc1 hOscCone
      hm hm1 w d w_big w hw1 hdw hwwbig hwwbig gap hgap hgap1 hRatioGap hScaleGap hPair
      O O_eta O_big isOpen_ball isOpen_ball isOpen_ball hOOeta hClEtaBig isCompact_closure
      (hBall8Win i) hObigTarget hObigSiteWin (convex_ball _ _)
      (R i.val).center (mem_ball_self (by positivity)) (R i.val).center c₀
      hRowJ hDerJ hFrJ hInvBd ε_cok hε0 hε1 hε2 (hCloseCok i)
      (hGeoJets i).1 (hGeoJets i).2.1 (hGeoJets i).2.2.1 (hGeoJets i).2.2.2.1 (hGeoJets i).2.2.2.2
      ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ hBase.2.1 hBase.2.2.1
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
      hGeoHist hHessHist hGeoHom hHessHom hSynHom
      site.amplitude ν ⟨site.positive, site.small⟩ hν
      (η_room i) (hEtaSpec i).1 (hEtaSpec i).2.1 (hEtaSpec i).2.2.1 (hEtaSpec i).2.2.2.1
      (hEtaSpec i).2.2.2.2.1 (hEtaSpec i).2.2.2.2.2
      (guard i) (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (hGuardSpec i).1 (hGuardSpec i).2.1 (hGuardSpec i).2.2.1 hBg0 (hGuardSpec i).2.2.2 hPad
      (m₂ i) (slots₂ i) (hRawNorm i) (hRawMargin i) (hRawJet i) (hSubBallRes i)
      (hCbkCok (own i.val)) (hCbkRat (own i.val)) (hCbkSlow i) (hCbkCol i)
      (fun H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL basK hBasN hCoordN hCoordMP =>
        hUnifHist _ (hDimLe i) hm hm1 D_Obig (R i.val).tensor_eq (registeredStressCoordinateMetric n)
          O_big isOpen_ball Subset.rfl (fun x _ => congrFun (R i.val).metric_eq x)
          (R i.val).center (mem_ball_self (by positivity))
          (fun z hz => (hCloseCok i z hz).trans_lt (by linarith only [hε1]))
          basK hBasN hCoordN w w_big hw1 hwwbig gap hgap hgap1 hRatioGap
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoHist hHessHist hPFJ_hist hDFJ_hist (hGeoJets i).2.2.1
          c₀ _ ((isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_fst))).inter
            (hΩ_ang_spec.1.preimage continuous_snd))
          (fun _ hq => hq.1) H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL hCoordMP)
      (fun H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet => by
        obtain ⟨q_p, h1, h2, h3, h4, h5⟩ := hUnifHom _ (hDimLe i) w d site.slope gap hm hm1 hw1 hdw hgap hPair
          (site.G ∘ ((site.chart (own i.val)).symm : E n → M)) (R i.val).normal.frame
          (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
          O O_eta O_big isOpen_ball isOpen_ball isOpen_ball hOOeta hClEtaBig isCompact_closure
          (R i.val).center (mem_ball_self (by positivity))
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoHom hHessHom hSynHom _ K_ang hΩ_ang_spec.1 hΩ_ang_spec.2.1 hΩ_ang_spec.2.2.1
          a_ang hΩ_ang_spec.2.2.2.1 c₀ site.amplitude ν ⟨site.positive, site.small⟩ hν
          (η_room i) (hEtaSpec i).1 (hEtaSpec i).2.1 (hEtaSpec i).2.2.1 (hEtaSpec i).2.2.2.1
          (hEtaSpec i).2.2.2.2.1 (hEtaSpec i).2.2.2.2.2 H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet
        exact ⟨q_p, h1, h2, h3, h4, h5 B_σ_cap hBσCap0⟩)
      (fun obs cut hobs hcut1 hCutAnn H ξ bRight lLeft T fs hLen p hp hBallO hSymm hHX hDegNorm
        basisZ hDimZ dual hDualExp hDualJet sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window =>
        hUnifProj _ (hDimLe i) site (own i.val) hm hm1 w d obs cut gap hw1 hdw hobs hcut1 hgap hCutAnn
          D_Obig (R i.val).tensor_eq O_big isOpen_ball Subset.rfl hObigTarget hObigSiteWin
          ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ hBase.2.1 hBase.2.2.1
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoProj hHessProj hSynProj _ _ T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p hp
          hBallO rfl hSymm hHX hDegNorm basisZ hDimZ dual hDualExp hDualJet (bRight p) (lLeft p)
          sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window)
      (fun q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq =>
        hUnifContTr _ (hDimLe i) μ key hKeyCont (R i.val).packet.count O isOpen_ball (R i.val).center
          w d hdw (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
          (guard i) (hGuardSpec i).1 (hGuardSpec i).2.1 (hGuardSpec i).2.2.1 (hGuardSpec i).2.2.2
          site.amplitude ν θ_tr ⟨site.positive, site.small⟩ hν (by dsimp only [θ_tr]; positivity) hPad
          q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq)
  have hGuardQ : WeightedJetBound Q_quad w O (guard i) B_g :=
    ⟨(hGuardSpec i).2.2.2.1, fun m hm x hx => (hGuardSpec i).2.2.2.2 m (by dsimp only [Q_quad] at hm; omega) x hx⟩
  refine ⟨raw_sub, q_path, hRawSm, hRawN, hRawM, hRawJ, hRawA, hqSm, hqBox,
    fun a σ_s hσSm hσJet p hp u hu y q' hq' =>
      hqFu a (guard i) σ_s (hGuardSpec i).1 (hGuardSpec i).2.1 hσSm hGuardQ hσJet p hp u hu y q' hq',
    hqPr, hContTr, hqFr⟩

/-- **Generic Single-Band Transport Executor (`execute_transport_band_on_partition`)**:
Invoked verbatim for BOTH Band 0 (`site` on `site.demand`, `w = t / 128`, `d = d₀`) and Band 1
(`{ site with demand := T_unit }`, `w = d₀`, `d = d₁`)!
Zero `cbk`/`bank`/`trace` dependencies — consumes `hRoomPack` (from `band_room_pack_of_uniform_prices`),
`hQuadSpec`, `hProfB`, `hMeanRoomPrice`, `room_base_sourcePrices_and_shapeSource`,
`room_outerWave_hermitian_diff_sum_jet`, and `solve_singleBand_transport_primary_and_mean` to produce
`(W_tr, cover_tr, md, eW)` with exact outer waves `B_outer` matching `(R.packet.original).frequency`! -/
theorem execute_transport_band_on_partition
    {n q : ℕ} {M : Type uM} {L : Type uL} {J_grid : Type*} {S_grid F_sp : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
    [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    -- Site, grid, phases, room family `R` & partition `E₀`
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare (E n))
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ (E n))) (basis_grid : Module.Basis J_grid ℝ F_sp)
    (site : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r_stage m_grade : ℕ) (par : PhysicalFeedbackParameters n r_stage)
    (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (T_dem : symTensorSubmodule n M)
    (V_aux Z_aux : MixedPhysicalWeight Reg n M)
    {own : M → L} {a_scale : ℝ}
    {Hh : L → Type*}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : Hh (own xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own xm)) k => nativeSamplingUnitBall k)) a_scale xm)
    (E₀ : ReachedGaussianPartition R)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
    (sheetsCap : ℕ)
    (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
    -- Scales, orders & cutoff
    (w d r_step w_big : Pos) (ν : ℝ) (hν : 0 ≤ ν)
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hrd : (r_step : ℝ) ≤ (d : ℝ))
    (hd1 : (d : ℝ) ≤ 1) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (hBand : site.δ ≤ (d : ℝ) ^ 2)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hδd : (site.withMaterialPhases phase wave).δ ≤ (d : ℝ))
    (hWider : Real.sqrt site.δ ≤ (w : ℝ)) (hδ1 : site.δ ≤ 1)
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r_stage) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad k_tail N_cut : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    -- Small-bump partition & guard
    (partSq : ↥E₀.labels → M → ℝ) (guard : ↥E₀.labels → E n → ℝ)
    (B_p B_g : ℝ) (hBp0 : 0 ≤ B_p) (hBg0 : 0 ≤ B_g)
    (hPartSpec :
      let O (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
      let Q_cut (i : ↥E₀.labels) : Set (E n) := closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))
      (∀ x : M, ∑ i : ↥E₀.labels, partSq i x = 1) ∧
      (∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (own i.val)).symm x)) (O i)) ∧
      (∀ i, ∀ x ∈ O i, partSq i ((site.chart (own i.val)).symm x) ≠ 0 → guard i x = 1) ∧
      (∀ i (y : M), y ∉ (site.chart (own i.val)).symm '' tsupport (guard i) → partSq i y = 0) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (fun x => partSq i ((site.chart (own i.val)).symm x)) B_p) ∧
      (∀ i, ContDiff ℝ ∞ (guard i)) ∧
      (∀ i, tsupport (guard i) ⊆ O i) ∧
      (∀ i, tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' tsupport (guard i)) ⊆ site.window (own i.val)) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (guard i) B_g) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' Q_cut i) ⊆ site.window (own i.val)) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ closure ((site.chart (own i.val)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤
          physicalMaterialOverlap (n := n) M L) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ (site.chart (own i.val)).symm '' tsupport (guard i))).card ≤
          physicalMaterialOverlap (n := n) M L))
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    -- Base row bounds & `G` bounds (for `room_base_sourcePrices_and_shapeSource` → `baseCost i`)
    (t_row B_row I_row cG G₀ E_syn : ℝ) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hEsyn0 : 0 ≤ E_syn)
    (N_geo : ℕ) (hJneuNgeo : J_neu + 1 ≤ N_geo)
    (hPaidRow : ∀ i : ↥E₀.labels,
      PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
        (R i.val).packet.window t_row B_row I_row)
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
      (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ (o : L) («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ → ∀ Ω Z : Set (E n), IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    -- Sub-ball centers, Stage-A prices, and smallness bounds
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i))
    (ρ_sub gap : ℝ) (hρPos : 0 < ρ_sub) (hgap : 0 < gap)
    (m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap : ℝ)
    (E_str : ℝ≥0) (C_env C_att_B : ℕ → ℕ → ℝ)
    (C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt : ℝ)
    (hAquad0 : 0 ≤ A_quad) (hEquad0 : 0 ≤ E_quad)
    (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hChist1 : 1 ≤ C_hist) (hMroom0 : 0 ≤ M_room)
    (hCtr0 : 0 ≤ C_tr) (hPprofPos : 0 < P_prof_B)
    (hCenv0 : ∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom)
    (hCattPos : ∀ N_att P_mom : ℕ, 0 < C_att_B N_att P_mom)
    (hCwt0 : 0 ≤ C_wt) (hCgram0 : 0 ≤ C_gram) (hCoff0 : 0 ≤ C_off) (hCresp0 : 0 ≤ C_resp)
    (hCscale0 : 0 ≤ C_scale) (hBdem0 : 0 ≤ B_demand) (hCov0 : 0 ≤ C_ov) (hCsqrt0 : 0 ≤ C_sqrt)
    (hCutAnn : (site.amplitude ^ ν) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (hPadBig : (d : ℝ) / site.amplitude ^ ν * R_pad ≤ (9 / 2 : ℝ) * (w : ℝ))
    (hTailEnv1 : (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) ≤ 1)
    (hBσCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_scale * C_wt + 2 * C_S * (B_demand + C_R * θ_eff * (C_scale * C_wt)) ≤ B_σ_cap)
    -- Pre-computed room pack (from `band_room_pack_of_uniform_prices`), quadrature, profile & mean prices
    (hRoomPack :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      ∀ i : ↥E₀.labels,
        let hSp := radialMomentBody_and_haar_spec (arity i)
        letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
        letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
        letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
          samplingProbability_univ _ hSp.2.2.2.2.1
        let μ := samplingProbability (radialMomentHaar (arity i))
        let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))
        let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
        let K_ang := contractedAngularBody (radialMomentCoordinate (arity i)) a_ang ρ_sub
        let key : radialMomentBody (arity i) → Ang := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
        let O := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
        let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
        let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
        ∃ (raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) (R i.val).packet.count n)
          (q_path : Fin (R i.val).packet.count → ℝ → Ang → E n → MarkParam Slot n),
          ContDiffOn ℝ ∞ raw_sub O ∧
          (∀ z ∈ O, ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
          (∀ z ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin (R i.val).packet.count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
          (∀ k' : ℕ, 1 ≤ k' → k' ≤ J_neu + K + 1 → ∀ z ∈ O, (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
          (∀ z ∈ O, ∀ w' : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w' = 0 →
            ∀ q' ∈ ((R i.val).normal.row z).ker, w' q' = 0) ∧
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path a p.1.1 p.1.2 p.2)) ∧
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
            q_path a s p z ∈ U.parameters ∧
            (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
            (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
          (∀ a, ∀ (σ_s : E n → ℝ), ContDiffOn ℝ ∞ σ_s O → WeightedJetBound Q_quad w O σ_s B_σ_cap →
            ∀ p ∈ K_ang, ∀ u : E n, c₀ + (w : ℝ) • u ∈ tsupport (guard i) → ∀ y : E n, ∀ q' ≤ Q_quad,
              let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                guardedSqExt O (guard i) σ_s (c₀ + (w : ℝ) • trip.1.2) •
                  cutSlotChartForm (U.mark (q_path a 1 trip.1.1 (c₀ + (w : ℝ) • trip.1.2)))
                    χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
              ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
          (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
            (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord →
            ∀ a : Fin (R i.val).packet.count, ∀ p ∈ K_ang, ∀ z ∈ O,
            closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ ball (R i.val).center (8 * (w : ℝ)) →
            ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart (own i.val)).target,
            ∀ window : (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window (own i.val),
            let B := U.material site (own i.val) (q_path a 1 p z) z d cut target window
            let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (by positivity)⟩
            ∃ B_outer : FixedGaussianMaterial site,
              B_outer.source = own i.val ∧ B_outer.center = z ∧ B_outer.width = d ∧
              B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
              (∀ x ∈ B_outer.body, ∀ u v : E n,
                ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                  ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                    (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
              (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • B.realShape w')
                  (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • B.imagShape w')
                  (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
          (let F_sheet : Fin (R i.val).packet.count → ((Ang × E n) × E n) → ChartForm (E n) := fun a trip =>
              cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
                (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
            let Φ_cut_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
              ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key (guardedSqExt O (guard i) (s_i a)) (F_sheet a) (d : ℝ) x
            let Φ₀_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
              (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (R i.val).normal.stress ((raw_sub x).1 a)
            (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
            (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
              ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
            (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
            (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
            (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
              tsupport (Φ_cut_chart s_i) ⊆ closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
            (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
              (∀ a, WeightedJetBound (j + 1) w O (s_i a) B_s) →
              WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
                (((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
                  C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
          (∀ (a : Fin (R i.val).packet.count) (θ t_sub : radialMomentBody (arity i)),
            t_sub.val = t₀ i + ρ_sub • θ.val → ∀ z ∈ O,
            (U.mark (q_path a 1 (key θ) z)).frequency =
              ((R i.val).packet.original a).frequency
                (z, ((R i.val).packet.original a).offset z +
                  (R i.val).packet.samplingRadius •
                    ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                      (arity i) (hShape i) t_sub)).val)))
    (hQuadSpec :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (i : ↥E₀.labels),
        let hSp := radialMomentBody_and_haar_spec (arity i)
        letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
        letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
        letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
          samplingProbability_univ _ hSp.2.2.2.2.1
        let μ := samplingProbability (radialMomentHaar (arity i))
        let coords := radialMomentCoordinate (arity i)
        let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
        ∀ (σ_tot amp : Fin (R i.val).packet.count → E n → ℝ),
          (∀ a, ContDiffOn ℝ ∞ (σ_tot a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ_tot a x) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), amp a x ^ 2 = guard i x ^ 2 * σ_tot a x) →
          (∀ a x, guard i x = 0 → amp a x = 0) →
        ∀ (q_ang : Fin (R i.val).packet.count → EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) → E n → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n => q_ang a p.1 p.2)) →
          (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
            (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
          let ρ_cut : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive ν⟩
          let F_sheet : Fin (R i.val).packet.count → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n) × E n) →
              ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ frozenCoordinate
              (nativeSlotPowers (J := Uidx) cap Q_ord) (ρ_cut : ℝ) trip.2
          (∀ a, ∀ p ∈ contractedAngularBody coords a_ang ρ_sub, ∀ u : E n,
            let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
            let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
            c₀ + (w : ℝ) • u ∈ tsupport (guard i) →
            ∀ y : E n, ∀ q' ≤ max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1),
            let F_unit : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n) × E n) →
                ChartForm (E n) := fun trip =>
              guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
                F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
            ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) →
          let hgComp : HasCompactSupport (guard i) :=
            (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
              (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
          let sites := physicalLatticeSites (tsupport (guard i)) hgComp r_step
          ∀ (L_at : ℕ)
            (R_m : ∀ (_a : Fin (R i.val).packet.count) (_m : ↥sites), PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (_R_def : PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (fit : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
                (site.chart (own i.val)).target)
            (win : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
                (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window (own i.val)),
            let key := fun θ => a_ang + ρ_sub • angularVector coords θ
            let B_mat := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              U.material site (own i.val) (q_ang a (key ((R_m a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
                (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
            let mag := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R_m a m).weight l) *
                amp a (physicalLatticeSite (r_step : ℝ) m.val)
            let H_room : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
              ∑ a : Fin (R i.val).packet.count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
            let Φ_cut_room : E n → ChartForm (E n) := fun x =>
              ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key
                (guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a)) (F_sheet a) (d : ℝ) x
            (ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_room) (site.chart (own i.val)).target) ∧
            WeightedJetBound J_obs d (site.chart (own i.val)).target
              (fun x => Φ_cut_room x - chartTensorField (site.chart (own i.val)) H_room x)
              (((R i.val).packet.count : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)))
    (hProfB :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (s : L) (m : MarkParam Slot n), m ∈ U.parameters →
        ∀ (center : E n) (ρ_cut : Pos), (ρ_cut : ℝ) ≤ 1 → ∀ target window,
        let B := U.material site s m center d ρ_cut target window
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_prof_B ∧
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_prof_B ∧
        ∀ (N_att P_mom : ℕ) (y : E n),
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.realShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.imagShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom))
    -- Room mean solver prices, demand, overlap, sqrt & Neumann budgets
    (hMeanRoomPrice :
      ∀ (count : ℕ), 0 < count → count ≤ sheetsCap →
      ∀ (O : Set (E n)), IsOpen O →
      ∀ raw : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) count n,
        ContDiffOn ℝ ∞ raw O →
        (∀ x ∈ O, ‖raw x‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) →
        (∀ x ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw x) j) u) →
        (∀ j' : ℕ, 1 ≤ j' → j' ≤ J_neu + K + 1 → ∀ x ∈ O, (w : ℝ) ^ j' * ‖iteratedFDeriv ℝ j' raw x‖ ≤ max B_raw_col slowFee₂) →
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomPosWeight (raw x) j) C_wt) ∧
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomGramMap (raw x) j) C_gram) ∧
        (ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomOffsetMean (raw x)) C_off) ∧
        (ContDiffOn ℝ ∞ (fun x => roomRespMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomRespMean (raw x)) C_resp) ∧
        (∀ x ∈ O, (raw x).2 (roomOffsetMean (raw x)) = 0 ∧ ∀ H, (raw x).2 (roomRespMean (raw x) H) = 0) ∧
        (∀ (m_sq : ℝ), 0 ≤ m_sq → m_sq ≤ 1 → ∀ x ∈ O, ∀ j : Fin count, ∀ H : StrongDual ℝ (StressCoordinateModel n),
          ‖H‖ ≤ ‖integerFeedbackStressRead j₀‖ * B_demand →
          1 ≤ C_scale * roomPosWeight (raw x) j + m_sq * roomGramMap (raw x) j H))
    (hDemandSm : ∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target)
    (hDemandJet : ∀ b : L, WeightedJetBound (J_neu + K) w (site.obs b)
      (chartTensorField (site.chart b) T_dem.val) B_demand)
    (hOverlapPrice_j : ∀ j ≤ J_neu + K, ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L' : ℝ),
        WeightedJetBound j δ (site.chart s).target (chartTensorField (site.chart s) T) L' →
        WeightedJetBound j δ (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L'))
    (hContr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_R * C_S * θ_eff ≤ 1 / 2)
    (hPosCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)) ≤ 1 / 2)
    (hSqrtPrice :
      ∀ i : ↥E₀.labels, ∀ σ : E n → ℝ,
        ContDiffOn ℝ ∞ σ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) →
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) σ B_σ_cap →
        (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (fun x => Real.sqrt (σ x)) C_sqrt)
    -- Pre-elected moment rules, global keys, phase/wave matching & absorption budgets
    (L_at : ℕ)
    (rule : ∀ (i : ↥E₀.labels) (_a : Fin (R i.val).packet.count)
      (_m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)),
      let hSp := radialMomentBody_and_haar_spec (arity i)
      letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
      letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
      letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
        samplingProbability_univ _ hSp.2.2.2.2.1
      PositiveMomentRule (samplingProbability (radialMomentHaar (arity i)))
        (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad)
          (radialMomentCoordinate (arity i))) L_at)
    (rule_def : ∀ i : ↥E₀.labels,
      let hSp := radialMomentBody_and_haar_spec (arity i)
      letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
      letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
      letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
        samplingProbability_univ _ hSp.2.2.2.2.1
      PositiveMomentRule (samplingProbability (radialMomentHaar (arity i)))
        (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad)
          (radialMomentCoordinate (arity i))) L_at)
    (node_sub : ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step))
      (l : Fin L_at), radialMomentBody (arity i))
    (hNodeSubEq : ∀ i a m l, (node_sub i a m l).val = t₀ i + ρ_sub • ((rule i a m).node l).val)
    (keyOf : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at) → Reg)
    (hKeyInj : Function.Injective keyOf)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (hPhaseWave : ∀ i a m l,
      let pos := physicalLatticeSite (r_step : ℝ) m.val
      let ξ_exp := ((R i.val).packet.original a).frequency
        (pos, ((R i.val).packet.original a).offset pos +
          (R i.val).packet.samplingRadius •
            ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
              (arity i) (hShape i) (node_sub i a m l))).val)
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) pos d
      keyOwner (keyOf ⟨i, a, m, l⟩) = own i.val ∧
      keyCenter (keyOf ⟨i, a, m, l⟩) = pos ∧
      keyScale (keyOf ⟨i, a, m, l⟩) = d ∧
      wave (keyOf ⟨i, a, m, l⟩) = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set (E n), IsOpen Ω ∧ body ⊆ Ω ∧ Ω ⊆ (site.chart (own i.val)).target ∧
        EqOn (phase (keyOf ⟨i, a, m, l⟩) ∘ ((site.chart (own i.val)).symm : E n → M))
          (GaussianPrimary.phase ξ_exp pos) Ω)
    (countRate : ℝ≥0)
    (hOcc : ∀ b z, z ∈ site.obs b →
      let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i))
          ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
            (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at
      let occ := Finset.univ.filter (fun idx : Idx =>
        let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
        (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm '' body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)))
    (hStepRatio : (r_step : ℝ) / (d : ℝ) ≤ site.amplitude ^ par.β)
    (hRatio :
      let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (by positivity)⟩
      (d : ℝ) ^ 2 * ((d : ℝ) / (buffer_eff : ℝ)) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos)
    (hBposLe :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_base := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
      let B_force_max := max B_force_base (B_force_step * B₀)
      let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
      let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos)
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hPaidPos :
      let overlap := (K + 1) * physicalMaterialOverlap (n := n) M L
      let B_room := (normalMeanChartPrice site J_neu : ℝ) * B_pos
      let B_tot := (overlap : ℝ) * B_room
      site.amplitude * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let q_n := C_R * C_S * θ_eff
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
      let err_diff : ℝ := (sheetsCap : ℝ) * (2 * R_χ + 3) ^ n * ((site.amplitude ^ ν)⁻¹) ^ n * M_mag ^ 2 *
        ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
      let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
      site.amplitude * ((physicalMaterialOverlap (n := n) M L : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤
        (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos) ≤
        ((rawCost.mean 0).coefficient : ℝ))
    (hBoughtHi :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * (normalMeanChartPrice site J_neu : ℝ) * B_pos ≤
        (B_mean_hi : ℝ))
    (hVelAbsorb :
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m_prim + 2)
      let P_prof_tot : ℝ := P_prof_B + C_env (m_prim + 3) 0
      let P_tr := packetTransitionPrice T (m_prim + 2) * spatialPrimaryNativePrice (m_prim + 2) M_ξ P_prof_tot
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * P_tr) * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (hErrAbsorb :
      let Q_str := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) * (E_str : ℝ)
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * Q_str) * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
    let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
    let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at
    ∃ (W : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live W)
      (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave r_stage m_grade
        rawRates rawCost W V_aux Z_aux 0)
      (eW : Fin W.weight.count ≃ Idx),
      W.weight.mean = 0 ∧
      (∀ u, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
      (∀ u, W.label u = Finsupp.single (keyOf (eW u)) 1 ∧ cover.primary u = keyOf (eW u) ∧
        cover.source u = own (eW u).1.val ∧
        cover.body u = primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) (eW u).2.2.1.val) d) ∧
      cover.countRate = countRate ∧ cover.loss = loss_cov ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W.weight site.reference
          (site.chart b) z m_prim (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
          site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
      (∀ b z, md.value b z =
        ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ∧
      (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
        ∀ k ≤ N_Y, (w : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
            ((live.chart b).symm : E n → M)) z‖ ≤ mf) ∧
      (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate) (C_att : ℝ),
        let chart := returnedVelocityChartPrice
          (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att
        let unitVal := M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)
        (countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ) →
        (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
        (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ) →
        ∀ (key : Reg) (b : L) (z : E n), z ∈ site.obs b →
          LetterAttenuatedVelocityWindow live W b N_att P_mom d rate_target τ 0
            keyOwner keyCenter keyScale key C_att z) := by
  classical
  intro live meanRate₀_hi loss_cov M_mag C_att_tot Idx
  let O (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
  let O_eta (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center (4 * (w : ℝ))
  let O_big (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center (8 * (w : ℝ))
  let ρ_cut : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive ν⟩
  have hρCut1 : (ρ_cut : ℝ) ≤ 1 := Real.rpow_le_one site.positive.le site.small hν
  let D₀ := 3 * S_ord
  let cap := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
  let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
    (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
  -- 1. Extract per-room `(raw_sub i, q_path i, hProj i, Φ_cut_chart i, hFreq i)` from `hRoomPack`
  choose raw_sub q_path hRawSm hRawNormSub hRawMargSub hRawJetSub hRawAnnSub
    hqSm hqBox hqFunit hqProj hContTr hqFreq using hRoomPack
  -- 2. Construct `D_at i` and pure Stage-A `baseCost i` via `room_base_sourcePrices_and_shapeSource`
  have hOinBig (i : ↥E₀.labels) : O i ⊆ O_big i := ball_subset_ball (by linarith [w.property])
  have hOobs (i : ↥E₀.labels) : O i ⊆ site.obs (own i.val) :=
    (hOinBig i).trans ((hBall8Win i).trans (hWinObs i))
  have hGuardComp (i : ↥E₀.labels) : HasCompactSupport (guard i) :=
    (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
      (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
  let D_at (i : ↥E₀.labels) :
      NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart (own i.val)) site.slope :=
    restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal (O i) isOpen_ball
      (((hOinBig i).trans (hBall8Win i)).trans (R i.val).packet.inDomain)
      (tsupport (guard i)) (hGuardComp i) (hPartSpec.2.2.2.2.2.2.2.1 i)
  have hBaseRoom (i : ↥E₀.labels) :=
    room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
      (R i.val).normal (R i.val).tensor_eq (O i) (O_eta i) (O_big i) (R i.val).packet.window
      isOpen_ball isOpen_ball (ball_subset_ball (by linarith [w.property]))
      (by rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith [w.property]))
      isCompact_closure ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
      (tsupport (guard i)) (hGuardComp i) (hPartSpec.2.2.2.2.2.2.2.1 i)
      J_neu N_geo hJneuNgeo w w hw1 hwLe hwLe (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
      (fun z hz => hGram (own i.val) z (hWinObs i (hBall8Win i hz)))
      (fun m hm z hz => hPosG (own i.val) m hm z (hWinObs i (hBall8Win i hz)))
      (hSynPrice (own i.val))
  choose baseCost hBaseLower hBaseFrame hBaseRow using fun i => (hBaseRoom i).2.2.2.2.2
  -- 3. Construct per-atom reference `B_ref i a m l` and exact forward outer wave `B_outer i a m l`
  let sites (i : ↥E₀.labels) := physicalLatticeSites (tsupport (guard i)) (hGuardComp i) r_step
  let keyAng (i : ↥E₀.labels) (θ : radialMomentBody (arity i)) :=
    (radialMomentCoordEquiv (arity i)).symm (t₀ i) + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
  have hAtomInQ (i : ↥E₀.labels) (m : ↥(sites i)) :
      primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ)) := by
    have hmG : physicalLatticeSite (r_step : ℝ) m.val ∈ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) :=
      hPartSpec.2.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    refine (primaryCutoffBody_subset_closedBall_ex hRχ hχSupp _ d ρ_cut).trans ?_
    intro x hx
    rw [mem_closedBall] at hmG hx ⊢
    have hTri := dist_triangle x (physicalLatticeSite (r_step : ℝ) m.val) (R i.val).center
    linarith only [hTri, hx, hmG, hPad]
  have hAtomFit (i : ↥E₀.labels) (m : ↥(sites i)) :
      primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        (site.chart (own i.val)).target :=
    (hAtomInQ i m).trans ((closedBall_subset_ball (by linarith [w.property])).trans
      ((hBall8Win i).trans ((hWinObs i).trans fun z hz =>
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own i.val)) _ _ hz)))
  have hAtomWin (i : ↥E₀.labels) (m : ↥(sites i)) :
      (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        site.window (own i.val) :=
    (Set.image_mono (hAtomInQ i m)).trans (subset_closure.trans (hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1 i))
  let B_ref (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) : FixedGaussianMaterial site :=
    U.material site (own i.val) (q_path i a 1 (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
      (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (hAtomFit i m) (hAtomWin i m)
  have hOuterEx (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) := by
    have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
      hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    have hmCl : physicalLatticeSite (r_step : ℝ) m.val ∈ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) :=
      hPartSpec.2.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    have hBall8 : closedBall (physicalLatticeSite (r_step : ℝ) m.val) ((d : ℝ) / (ρ_cut : ℝ) * R_pad) ⊆ O_big i := by
      intro x hx
      rw [mem_closedBall] at hmCl hx; rw [mem_ball]
      have hTri := dist_triangle x (physicalLatticeSite (r_step : ℝ) m.val) (R i.val).center
      linarith only [hTri, hx, hmCl, hPadBig, w.property]
    have hkMem : keyAng i ((rule i a m).node l) ∈
        contractedAngularBody (radialMomentCoordinate (arity i)) ((radialMomentCoordEquiv (arity i)).symm (t₀ i)) ρ_sub :=
      ⟨(ρ_sub, (rule i a m).node l), ⟨⟨hρPos.le, le_rfl⟩, mem_univ _⟩, rfl⟩
    exact hqProj i ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ ρ_cut hBand hρCut1 hCutAnn
      a (keyAng i ((rule i a m).node l)) hkMem (physicalLatticeSite (r_step : ℝ) m.val) hmO
      hBall8 (hAtomFit i m) (hAtomWin i m)
  choose B_outer hBoSrc hBoCtr hBoW hBoFreq hBoCut hBoProj hBoEnv using hOuterEx
  -- 4. Verify `B_outer` metadata, profile, attenuated profile, and combined room quadrature + diff error
  have hRefFreqBd (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      ‖(B_ref i a m l).frequency‖ ≤ M_ξ := by
    have hMem := (hqBox i a 1 ⟨zero_le_one, le_rfl⟩ (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val)).1
    have hFr := hMem.1.2.2
    rw [mem_closedBall, dist_zero_right] at hFr
    change ‖InnerProductSpace.toDual ℝ (E n) _‖ ≤ M_ξ
    simpa only [LinearIsometryEquiv.norm_map] using hFr
  have hRefProfAll (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :=
    hProfB (own i.val) (q_path i a 1 (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
      (hqBox i a 1 ⟨zero_le_one, le_rfl⟩ _ _).1 (physicalLatticeSite (r_step : ℝ) m.val) ρ_cut hρCut1
      (hAtomFit i m) (hAtomWin i m)
  let P_prof_tot : ℝ≥0 := ⟨P_prof_B + C_env (m_prim + 3) 0,
    add_nonneg hPprofPos.le (hCenv0 (m_prim + 3) ((le_max_right _ _).trans hQord) 0)⟩
  have hPlacedProf (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      ForcingJet (m_prim + 3) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y) (P_prof_tot : ℝ) ∧
      ForcingJet (m_prim + 3) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y) (P_prof_tot : ℝ) := by
    have hmQ : m_prim + 3 ≤ Q_ord := (le_max_right _ _).trans hQord
    have hDRe : ForcingJet (m_prim + 3) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y -
          GaussianPrimary.envelope y • (B_ref i a m l).realShape y) (C_env (m_prim + 3) 0) :=
      ⟨(hBoEnv i a m l (m_prim + 3) hmQ 0 0).1.smooth, (hBoEnv i a m l (m_prim + 3) hmQ 0 0).1.budget.1,
        hCenv0 (m_prim + 3) hmQ 0, fun k' hk' y _ => by
          have h1 := (hBoEnv i a m l (m_prim + 3) hmQ 0 y).1.budget.2.2 k' hk' y (mem_singleton y)
          rw [pow_zero, div_one] at h1
          exact h1.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 _ hmQ 0) hTailEnv1)⟩
    have hDIm : ForcingJet (m_prim + 3) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y -
          GaussianPrimary.envelope y • (B_ref i a m l).imagShape y) (C_env (m_prim + 3) 0) :=
      ⟨(hBoEnv i a m l (m_prim + 3) hmQ 0 0).2.smooth, (hBoEnv i a m l (m_prim + 3) hmQ 0 0).2.budget.1,
        hCenv0 (m_prim + 3) hmQ 0, fun k' hk' y _ => by
          have h1 := (hBoEnv i a m l (m_prim + 3) hmQ 0 y).2.budget.2.2 k' hk' y (mem_singleton y)
          rw [pow_zero, div_one] at h1
          exact h1.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 _ hmQ 0) hTailEnv1)⟩
    have hRefRe := forcingJet_mono_order (le_max_right (J_obs + 1) (m_prim + 3)) (hRefProfAll i a m l).1
    have hRefIm := forcingJet_mono_order (le_max_right (J_obs + 1) (m_prim + 3)) (hRefProfAll i a m l).2.1
    exact ⟨ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hRefRe hDRe) (fun _ _ => by abel),
      ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hRefIm hDIm) (fun _ _ => by abel)⟩
  have hPlacedAtt (N_att P_mom : ℕ) (hNQ : N_att + 1 ≤ Q_ord) (i : ↥E₀.labels)
      (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) (y : E n) :
      ForcingJet (N_att + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • (B_outer i a m l).realShape u)
        (C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
      ForcingJet (N_att + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • (B_outer i a m l).imagShape u)
        (C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom) := by
    have hRef := (hRefProfAll i a m l).2.2 N_att P_mom y
    have hDiff := hBoEnv i a m l (N_att + 1) hNQ P_mom y
    have hDiffUp : C_env (N_att + 1) P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom ≤
        C_env (N_att + 1) P_mom / (1 + ‖y‖) ^ P_mom := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 (N_att + 1) hNQ P_mom) hTailEnv1
    have hAddEq : C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom + C_env (N_att + 1) P_mom / (1 + ‖y‖) ^ P_mom =
        C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom := by
      dsimp only [C_att_tot]; rw [add_div]
    exact ⟨(ForcingJet.congr isOpen_univ (subset_univ {y})
        (ForcingJet.add isOpen_univ (subset_univ {y}) hRef.1 (hDiff.1.increase hDiffUp)) (fun _ _ => by abel)).increase (le_of_eq hAddEq),
      (ForcingJet.congr isOpen_univ (subset_univ {y})
        (ForcingJet.add isOpen_univ (subset_univ {y}) hRef.2 (hDiff.2.increase hDiffUp)) (fun _ _ => by abel)).increase (le_of_eq hAddEq)⟩
  -- 5. Combine `room_hermitian_quadrature_error` (`B_ref`) + `room_outerWave_hermitian_diff_sum_jet` (`B_outer - B_ref`)
  let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
  have hEdiffNN : 0 ≤ E_diff_h := by
    have h1 := hCenv0 (J_obs + 1) ((le_max_left _ _).trans hQord) 0
    dsimp only [E_diff_h]; positivity
  let err_diff : ℝ := (sheetsCap : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 *
    ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
  let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
  have hErrQuadNN : 0 ≤ err_quad := by dsimp only [err_quad]; positivity
  have hErrDiffNN : 0 ≤ err_diff := by dsimp only [err_diff, M_mag]; positivity
  let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
  let θ_eff : ℝ := (d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)
  let C_room : ℝ := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) * C_tr
  let Φ_cut_chart (i : ↥E₀.labels) : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) :=
    let hSp := radialMomentBody_and_haar_spec (arity i)
    letI : CompactSpace (radialMomentBody (arity i)) := isCompact_iff_compactSpace.mp hSp.1
    letI : IsFiniteMeasure (radialMomentHaar (arity i)) := hSp.2.2.2.1
    letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar (arity i))) :=
      samplingProbability_univ _ hSp.2.2.2.2.1
    fun s_i x => ∑ a : Fin (R i.val).packet.count,
      angularSiteContinuum (samplingProbability (radialMomentHaar (arity i))) (keyAng i)
        (guardedSqExt (O i) (guard i) (s_i a))
        (fun trip => cutSlotChartForm (U.mark (q_path i a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
          (nativeSlotPowers (J := Uidx) cap Q_ord) (ρ_cut : ℝ) trip.2) (d : ℝ) x
  have hRoomQuadTot :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      ∀ (i : ↥E₀.labels) (σ_i amp_i : Fin (R i.val).packet.count → E n → ℝ),
        (∀ a, ContDiffOn ℝ ∞ (σ_i a) (O i)) →
        (∀ a, WeightedJetBound (J_neu + 1) w (O i) (σ_i a) (B_base + 2 * C_S * B₀)) →
        (∀ a, ∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ_i a x) →
        (∀ a, ∀ x ∈ O i, amp_i a x ^ 2 = guard i x ^ 2 * σ_i a x) →
        (∀ a x, guard i x = 0 → amp_i a x = 0) →
        (∀ a, WeightedJetBound (J_neu + 1) w (O i) (amp_i a) M_mag) →
        let mag_i := fun (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) =>
          Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (rule i a m).weight l) * amp_i a (physicalLatticeSite (r_step : ℝ) m.val)
        let H_outer : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
          ∑ a : Fin (R i.val).packet.count, ∑ m : ↥(sites i), ∑ l : Fin L_at,
            scaledGaussianHermitianTensor (B_outer i a m l) (mag_i a m l)
        ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_outer) (site.chart (own i.val)).target ∧
        WeightedJetBound J_obs d (site.chart (own i.val)).target
          (fun x => Φ_cut_chart i σ_i x - chartTensorField (site.chart (own i.val)) H_outer x) (err_quad + err_diff) := by
    intro J_max C_S C_R B_base B₀ i σ_i amp_i hσSm hσJet hσPos hAmpSq hAmpZero hAmpJet mag_i H_outer
    let H_ref : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
      ∑ a : Fin (R i.val).packet.count, ∑ m : ↥(sites i), ∑ l : Fin L_at,
        scaledGaussianHermitianTensor (B_ref i a m l) (mag_i a m l)
    have hσCap (a : Fin (R i.val).packet.count) :
        WeightedJetBound (max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)) w (O i) (σ_i a) B_σ_cap :=
      ⟨(hσJet a).1.trans hBσCap, fun k' hk' x hx => ((hσJet a).2 k' (hk'.trans hQuadLeNeu) x hx).trans hBσCap⟩
    obtain ⟨hHrefSm, hQuadRef⟩ :=
      hQuadSpec i σ_i amp_i hσSm hσPos hAmpSq hAmpZero (fun a => q_path i a 1)
        (fun a => (hqSm i a).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
        (fun a p z => by
          have h1 := hqBox i a 1 ⟨zero_le_one, le_rfl⟩ p z
          exact ⟨by simpa only [one_mul] using h1.2.1, h1.2.2⟩)
        (fun a p hp u hu y q' hq' => hqFunit i a (σ_i a) (hσSm a) (hσCap a) p hp u hu y q' hq')
        L_at (rule i) (rule_def i) (fun _ m _ => hAtomFit i m) (fun _ m _ => hAtomWin i m)
    have hDiffJetAt (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
        ForcingJet (J_obs + 1) oneWidth univ univ
          (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y -
            GaussianPrimary.envelope y • (B_ref i a m l).realShape y) E_diff_h ∧
        ForcingJet (J_obs + 1) oneWidth univ univ
          (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y -
            GaussianPrimary.envelope y • (B_ref i a m l).imagShape y) E_diff_h := by
      have hJleQ : J_obs + 1 ≤ Q_ord := (le_max_left _ _).trans hQord
      exact ⟨⟨(hBoEnv i a m l (J_obs + 1) hJleQ 0 0).1.smooth, (hBoEnv i a m l (J_obs + 1) hJleQ 0 0).1.budget.1, hEdiffNN,
          fun k' hk' y _ => by
            have h1 := (hBoEnv i a m l (J_obs + 1) hJleQ 0 y).1.budget.2.2 k' hk' y (mem_singleton y)
            simpa only [pow_zero, div_one] using h1⟩,
        ⟨(hBoEnv i a m l (J_obs + 1) hJleQ 0 0).2.smooth, (hBoEnv i a m l (J_obs + 1) hJleQ 0 0).2.budget.1, hEdiffNN,
          fun k' hk' y _ => by
            have h1 := (hBoEnv i a m l (J_obs + 1) hJleQ 0 y).2.budget.2.2 k' hk' y (mem_singleton y)
            simpa only [pow_zero, div_one] using h1⟩⟩
    obtain ⟨hDiffSm, hDiffBd⟩ :=
      room_outerWave_hermitian_diff_sum_jet site (own i.val) (R i.val).packet.count L_at (sites i)
        d r_step ρ_cut hd1 hrd hρCut1 χ R_χ hRχ hχSupp M_ξ hMξ J_obs P_prof_B E_diff_h hPprofPos.le hEdiffNN
        (B_ref i) (B_outer i)
        (fun a m l => ⟨rfl, rfl, rfl, hRefFreqBd i a m l, rfl⟩)
        (fun a m l => ⟨hBoSrc i a m l, hBoCtr i a m l, hBoW i a m l, hBoFreq i a m l, hBoCut i a m l⟩)
        (fun a m l => ⟨forcingJet_mono_order (le_max_left _ _) (hRefProfAll i a m l).1,
          forcingJet_mono_order (le_max_left _ _) (hRefProfAll i a m l).2.1⟩)
        hDiffJetAt (fun a m l => (rule i a m).weight l)
        (fun a m l => ((rule i a m).positive l).le) (fun a m => (rule i a m).total)
        amp_i M_mag (by dsimp only [M_mag]; positivity)
        (fun a m => by
          have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
            hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            (hAmpJet a).2 0 (Nat.zero_le _) _ hmO)
    have hOuterSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_outer) (site.chart (own i.val)).target := by
      have hEq : chartTensorField (site.chart (own i.val)) H_outer =
          fun x => chartTensorField (site.chart (own i.val)) (H_outer - H_ref) x +
            chartTensorField (site.chart (own i.val)) H_ref x := by
        funext x; rw [chartTensorField_sub]; simp
      rw [hEq]; exact hDiffSm.add hHrefSm
    refine ⟨hOuterSm, add_nonneg hErrQuadNN hErrDiffNN, fun k' hk' x hx => ?_⟩
    have hPhiSm : ContDiffOn ℝ ∞ (Φ_cut_chart i σ_i) (site.chart (own i.val)).target :=
      ((hContTr i).2.2.2.1 σ_i hσSm).contDiffOn
    have hSubEq : (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_outer y) =
        fun y => (Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) -
          chartTensorField (site.chart (own i.val)) (H_outer - H_ref) y := by
      funext y; rw [chartTensorField_sub]; simp
    rw [hSubEq]
    have hAt1 : ContDiffAt ℝ k' (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) x :=
      ((hPhiSm.sub hHrefSm).contDiffAt ((site.chart (own i.val)).open_target.mem_nhds hx)).of_le (by simp)
    have hAt2 : ContDiffAt ℝ k' (chartTensorField (site.chart (own i.val)) (H_outer - H_ref)) x :=
      (hDiffSm.contDiffAt ((site.chart (own i.val)).open_target.mem_nhds hx)).of_le (by simp)
    rw [iteratedFDeriv_sub_apply hAt1 hAt2]
    have hCntCast : ((R i.val).packet.count : ℝ) ≤ (sheetsCap : ℝ) := by exact_mod_cast hCntLe i
    have hB1 : (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) x‖ ≤ err_quad :=
      (hQuadRef.2 k' hk' x hx).trans (mul_le_mul_of_nonneg_right hCntCast (by positivity))
    have hB2 : (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (chartTensorField (site.chart (own i.val)) (H_outer - H_ref)) x‖ ≤ err_diff := by
      have hU := hDiffBd.2 k' hk' x hx
      refine hU.trans ?_
      dsimp only [err_diff]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCntCast (by positivity)) (by positivity)) (sq_nonneg _)) (by positivity)
    calc
      (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x - iteratedFDeriv ℝ k' _ x‖
          ≤ (d : ℝ) ^ k' * (‖iteratedFDeriv ℝ k' _ x‖ + ‖iteratedFDeriv ℝ k' _ x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg d.property.le k')
      _ = (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x‖ + (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x‖ := by ring
      _ ≤ err_quad + err_diff := add_le_add hB1 hB2
  -- 6. Invoke `solve_singleBand_transport_primary_and_mean`
  have hMeanRoom (i : ↥E₀.labels) :=
    hMeanRoomPrice (R i.val).packet.count (hCntPos i) (hCntLe i) (O i) isOpen_ball (raw_sub i)
      (hRawSm i) (hRawNormSub i) (hRawMargSub i) (hRawJetSub i)
  have hPhiDiff (i : ↥E₀.labels) (j : ℕ) (hj : j ≤ J_neu + K) (s_i : Fin (R i.val).packet.count → E n → ℝ)
      (B_s : ℝ) (hBs : 0 ≤ B_s) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) (O i))
      (hsJet : ∀ a, WeightedJetBound (j + 1) w (O i) (s_i a) B_s) :
      WeightedJetBound j w (site.chart (own i.val)).target
        (fun x => Φ_cut_chart i s_i x -
          (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (D_at i).stress ((raw_sub i x).1 a))
        (C_room * θ_eff * B_s) := by
    have hD := (hContTr i).2.2.2.2.2 j (by omega) s_i B_s hBs hs hsJet
    have hCntCast : ((R i.val).packet.count : ℝ) ≤ (sheetsCap : ℝ) := by exact_mod_cast hCntLe i
    have hUp : ((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
        C_tr * θ_eff * B_s ≤ C_room * θ_eff * B_s := by
      dsimp only [C_room]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCntCast (sq_nonneg _)) (by positivity)) hCtr0)
        (by dsimp only [θ_eff, θ_tr]; positivity)) hBs
    exact ⟨by dsimp only [C_room, θ_eff, θ_tr]; positivity, fun k' hk' x _ => (hD.2 k' hk' x (mem_univ x)).trans hUp⟩
  have hBposAt (i : ↥E₀.labels) :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_base := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
      let B_force_max := max B_force_base (B_force_step * B₀)
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * (baseCost i).frame * 1) *
        halfCoefficientJetBudget (J_neu + 1) (baseCost i).lower
          (‖bilinearEntries n‖ * ∑ l, (baseCost i).row l) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos := by
    simpa only [hBaseFrame i, hBaseLower i, hBaseRow i] using hBposLe
  have hPhaseOuter (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      let pos := physicalLatticeSite (r_step : ℝ) m.val
      let B := B_outer i a m l
      keyOwner (keyOf ⟨i, a, m, l⟩) = own i.val ∧
      keyCenter (keyOf ⟨i, a, m, l⟩) = pos ∧
      keyScale (keyOf ⟨i, a, m, l⟩) = d ∧
      wave (keyOf ⟨i, a, m, l⟩) = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set (E n), IsOpen Ω ∧ B.body ⊆ Ω ∧ Ω ⊆ (site.chart (own i.val)).target ∧
        EqOn (phase (keyOf ⟨i, a, m, l⟩) ∘ ((site.chart (own i.val)).symm : E n → M))
          (GaussianPrimary.phase B.frequency pos) Ω := by
    have hP := hPhaseWave i a m l
    have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
      hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    have hFreqEq : (B_outer i a m l).frequency =
        ((R i.val).packet.original a).frequency
          (physicalLatticeSite (r_step : ℝ) m.val,
            ((R i.val).packet.original a).offset (physicalLatticeSite (r_step : ℝ) m.val) +
              (R i.val).packet.samplingRadius •
                ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                  (arity i) (hShape i) (node_sub i a m l))).val) := by
      rw [hBoFreq i a m l]
      exact hqFreq i a ((rule i a m).node l) (node_sub i a m l) (hNodeSubEq i a m l) _ hmO
    have hBodyEq : (B_outer i a m l).body =
        primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) m.val) d := by
      dsimp only [FixedGaussianMaterial.body]
      rw [hBoCut i a m l, hBoCtr i a m l, hBoW i a m l]; rfl
    refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_⟩
    rw [hBodyEq, hFreqEq]; exact hP.2.2.2.2
  have hOccOuter (b : L) (z : E n) (hz : z ∈ site.obs b) :
      let occ := Finset.univ.filter (fun idx : Idx =>
        let B := B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
    have hEqF : Finset.univ.filter (fun idx : Idx =>
        (site.chart b).symm z ∈ (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).chart.symm ''
          (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).body) =
        Finset.univ.filter (fun idx : Idx =>
          (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm ''
            primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
              (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hCh : (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).chart = site.chart (own idx.1.val) := by
        change site.chart (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).source = _; rw [hBoSrc]
      have hBd : (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).body =
          primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
            (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d := by
        dsimp only [FixedGaussianMaterial.body]; rw [hBoCut, hBoCtr, hBoW]; rfl
      rw [hCh, hBd]
    rw [hEqF]; exact hOcc b z hz
  let site_dem : MixedPhysicalSite Reg L n M := { site with demand := T_dem }
  let B_outer_dem (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      FixedGaussianMaterial site_dem :=
    let B := B_outer i a m l
    ⟨B.source, B.center, B.width, B.frequency, B.cutoff, B.regular, B.compact,
      B.cosine, B.sine, B.cosine_regular, B.sine_regular, B.target, B.window⟩
  obtain ⟨W, cover_d, md, eW, hMean0, hImagSm, hModeMeta, hCovCnt, hCovLoss,
      hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩ :=
    solve_singleBand_transport_primary_and_mean (q := q) j_grid β_grid basis_grid
      site_dem phase wave r_stage m_grade par rawRates rawCost V_aux Z_aux
      χ M_ξ hMξ w d r_step ν
      (fun i => own i.val) (fun i => (R i.val).packet.count) n O (fun _ => isOpen_ball) hOobs
      (fun i => (R i.val).center) (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      guard B_g hBg0 hPartSpec.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.2.1
      hPartSpec.2.2.2.2.2.2.2.2.2.1 partSq B_p hBp0 hPartSpec.1 hPartSpec.2.1 hPartSpec.2.2.1
      hPartSpec.2.2.2.1 hPartSpec.2.2.2.2.1 (fun _ => criticalDim n - n) D_at
      (fun _ => rfl) (fun _ => rfl) raw_sub
      (fun i a => (ContinuousLinearMap.proj (R := ℝ) a).comp_contDiffOn
        (ContinuousLinearMap.fst ℝ _ _ |>.comp_contDiffOn (hRawSm i)))
      hRawAnnSub hw1 hdw hrd hd1 hBand hδw hδd hWider hδ1 hCoarseW hwInvLe
      K J_obs J_neu N_Y m_prim Q_ord hK hObsLeNeu hObsOrd hNY
      hPartSpec.2.2.2.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.1
      C_wt C_gram C_off C_resp hCwt0 hCgram0 hCoff0 hCresp0
      (fun i => (hMeanRoom i).1) (fun i => (hMeanRoom i).2.1) (fun i => (hMeanRoom i).2.2.1)
      (fun i => (hMeanRoom i).2.2.2.1) (fun i => (hMeanRoom i).2.2.2.2.1)
      ‖normalMeanStressReader j₀‖ ‖integerFeedbackStressRead j₀‖ (norm_nonneg _) (norm_nonneg _)
      (fun i => by change ‖normalMeanStressReader (R i.val).normal.stress‖ ≤ _; rw [(R i.val).tensor_eq])
      (fun i => by change ‖integerFeedbackStressRead (R i.val).normal.stress‖ ≤ _; rw [(R i.val).tensor_eq])
      C_scale B_demand hCscale0 hBdem0 hDemandSm hDemandJet
      (fun i x hx a m_sq hm0 hm1 H hH => (hMeanRoom i).2.2.2.2.2 m_sq hm0 hm1 x hx a H hH)
      Φ_cut_chart (fun i => (hContTr i).1) (fun i => (hContTr i).2.1) (fun i => (hContTr i).2.2.1)
      hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1 (fun i s_i hs => ((hContTr i).2.2.2.1 s_i hs).contDiffOn)
      (fun i => (hContTr i).2.2.2.2.1) C_room θ_eff
      (by dsimp only [C_room]; positivity) (by dsimp only [θ_eff, θ_tr]; positivity) hPhiDiff
      C_ov hCov0 hOverlapPrice_j (physicalMaterialOverlap (n := n) M L) (physicalMaterialOverlap (n := n) M L)
      hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.2
      hContr hPosCap hCsqrt0
      (fun i σ hσSm hσJ hσP => hSqrtPrice i σ hσSm ⟨hσJ.1.trans hBσCap, fun k' hk' x hx => (hσJ.2 k' hk' x hx).trans hBσCap⟩ hσP)
      baseCost B_pos hBpos hBposAt L_at B_outer_dem
      (fun i a m l => ⟨hBoSrc i a m l, hBoCtr i a m l, hBoW i a m l, by rw [hBoFreq]; exact hRefFreqBd i a m l, hBoCut i a m l⟩)
      P_prof_tot hPlacedProf C_att_tot
      (fun N_att P_mom hNQ => add_nonneg (hCattPos N_att P_mom).le (hCenv0 (N_att + 1) hNQ P_mom))
      hPlacedAtt (fun i a m l => (rule i a m).weight l)
      (fun i a m l => ((rule i a m).positive l).le)
      (fun i a m l => (Finset.single_le_sum (fun l' _ => ((rule i a m).positive l').le) (Finset.mem_univ l)).trans_eq (rule i a m).total)
      (fun i a m l => by
        dsimp only [B_outer_dem, FixedGaussianMaterial.body]; rw [hBoCut, hBoCtr, hBoW]; exact hAtomInQ i m)
      (err_quad + err_diff) (add_nonneg hErrQuadNN hErrDiffNN) hRoomQuadTot
      keyOf hKeyInj keyOwner keyCenter keyScale hPhaseOuter countRate hOccOuter hStepRatio
      S_ord ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (by positivity)⟩ E_str
      (fun i a m l => hBoProj i a m l) hRatio B_mean_hi τ
      hPaidPos hPaidErr hMeanCoeff hBoughtHi hVelAbsorb hErrAbsorb
  let cover : MixedPrimaryCover live W :=
    ⟨cover_d.source, cover_d.body, cover_d.primary, cover_d.closed, cover_d.realBody,
      cover_d.imagBody, cover_d.label, cover_d.countRate, cover_d.loss, cover_d.count⟩
  exact ⟨W, cover, md, eW, hMean0, hImagSm, hModeMeta, hCovCnt, hCovLoss,
    hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩

end GenericBandExecutor

#print axioms compactMarkBox_mono
#print axioms room_outerWave_hermitian_diff_sum_jet
#print axioms exists_uniform_angDim_transport_prices
#print axioms room_base_sourcePrices_and_shapeSource
#print axioms band_room_pack_of_uniform_prices
#print axioms execute_transport_band_on_partition

end CriticalEmbedding.Feedback.Neon2MainBandExecution

import CriticalEmbedding.Feedback.Neon2MainRoomSheetPack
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
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

private abbrev bandMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev bandMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] bandMapNorm bandMapSpace

private abbrev bandFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bandFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] bandFormNorm bandFormSpace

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
    exact ⟨Int.floor_le_iff.mpr (by linarith only [hLo]), Int.le_ceil_iff.mpr (by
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
          refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => ?_)
          have hab : (-x j - R) / (r_step : ℝ) ≤ (-x j + R) / (r_step : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hR]) r_step.property.le
          have h1 := int_icc_card_le_real ((-x j - R) / (r_step : ℝ)) ((-x j + R) / (r_step : ℝ)) hab
          have hDiffEq : (-x j + R) / (r_step : ℝ) - (-x j - R) / (r_step : ℝ) + 3 =
              2 * (R / (r_step : ℝ)) + 3 := by field_simp [r_step.property.ne']; ring
          rwa [hDiffEq] at h1
    _ = (2 * (R / (r_step : ℝ)) + 3) ^ n := by simp

lemma primaryCutoffBody_subset_closedBall_ex {n : ℕ} {χ : E n → ℝ} {R_χ : ℝ}
    (_hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ) (z : E n) (d ρ_cut : Pos) :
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

private lemma chartTensorField_finset_sum {n : ℕ} {M «α» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (e : OpenPartialHomeomorph M (E n)) (s : Finset «α»)
    (T : «α» → TensorSection (I := 𝓘(ℝ, E n)) (M := M)) :
    chartTensorField e (∑ a ∈ s, T a) = fun z => ∑ a ∈ s, chartTensorField e (T a) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext z; ext u v; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, chartTensorField_add, ih]
    funext z
    simp only [Pi.add_apply, Finset.sum_insert ha]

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
    (amp : Fin count → E n → ℝ) (M_mag : ℝ) (_hMmag : 0 ≤ M_mag)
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
  have hChartSum : chartTensorField (site.chart s) (H_outer - H_ref) =
      fun x => ∑ a : Fin count, ∑ m : ↥sites, ∑ l : Fin L_at, chartTensorField (site.chart s) (Δ a m l) x := by
    rw [chartTensorField_sub]
    funext x
    simp only [Pi.sub_apply, H_outer, H_ref, chartTensorField_finset_sum,
      ← Finset.sum_sub_distrib, Δ, chartTensorField_sub]
  have hTermSm (a : Fin count) (m : ↥sites) (l : Fin L_at) :
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) (Δ a m l)) (site.chart s).target := by
    have h1 := (hEach a m l).2.1; rwa [hChartEq a m l] at h1
  have hSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart s) (H_outer - H_ref)) (site.chart s).target := by
    rw [hChartSum]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun l _ => hTermSm a m l
  have hOutNN : 0 ≤ (count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 * unitDiff :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg count) (pow_nonneg (by linarith only [hRχ]) n))
          (pow_nonneg (inv_nonneg.mpr ρ_cut.property.le) n))
        (sq_nonneg M_mag))
      hUnitNN
  refine ⟨hSm, hOutNN, fun k hk x hx => ?_⟩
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
        have h1 := (B_ref a m l).target hy; rwa [(hRefMeta a m l).1] at h1
      have hxy : x = y := by
        have h1 := congrArg (site.chart s) hEq
        rw [(site.chart s).right_inv hyT, (site.chart s).right_inv hx] at h1
        exact h1.symm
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
    exact mul_le_mul_of_nonneg_left hAmpSq (pow_nonneg (div_nonneg r_step.property.le d.property.le) n)
  have hCardAct : (activeM.card : ℝ) ≤ (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * ((d : ℝ) / (r_step : ℝ)) ^ n := by
    have hCardEq : activeM.card = (sites.filter (fun m => dist x (physicalLatticeSite (r_step : ℝ) m) ≤ R_rad)).card := by
      refine Finset.card_bij (fun m _ => m.val)
        (fun m hm => Finset.mem_filter.mpr ⟨m.property, (Finset.mem_filter.mp hm).2⟩)
        (fun m₁ _ m₂ _ h => Subtype.ext h)
        (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩, rfl⟩)
    rw [hCardEq]
    have hRradNN : 0 ≤ R_rad := mul_nonneg (div_nonneg d.property.le ρ_cut.property.le) hRχ
    have hRaw := active_latticeSites_ball_card_le sites r_step x hRradNN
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
            pow_le_pow_left₀ (by linarith only [div_nonneg hRradNN r_step.property.le]) hBase n
      _ = (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * ((d : ℝ) / (r_step : ℝ)) ^ n := by
            rw [mul_pow, mul_pow, mul_assoc]
  rw [hDerivSum]
  have hCancel : ((d : ℝ) / (r_step : ℝ)) ^ n * ((r_step : ℝ) / (d : ℝ)) ^ n = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ r_step.property.ne', div_self d.property.ne', one_pow]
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
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardAct (Nat.cast_nonneg count))
            (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg r_step.property.le d.property.le) n) (sq_nonneg M_mag)) hUnitNN)
    _ = (count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n *
          (((d : ℝ) / (r_step : ℝ)) ^ n * ((r_step : ℝ) / (d : ℝ)) ^ n) * M_mag ^ 2 * unitDiff := by ring
    _ = (count : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 * unitDiff := by
          rw [hCancel, mul_one]

private lemma fUnit_scale_sigma {n : ℕ} {Ang : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    {O : Set (E n)} {b : Pos} {c₀ : E n} {Q_quad : ℕ}
    {guard σ_s : E n → ℝ} {B_σ M_room c_pd : ℝ}
    {K_form : ((Ang × E n) × E n) → ChartForm (E n)}
    (opO : IsOpen O) (hgSm : ContDiff ℝ ∞ guard) (hgSupp : tsupport guard ⊆ O)
    (hKsm : ContDiff ℝ ∞ K_form)
    (hBσ : 0 ≤ B_σ)
    (hσSm : ContDiffOn ℝ ∞ σ_s O)
    (hσJet : WeightedJetBound Q_quad b O σ_s B_σ)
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
      rw [hG0, zero_smul ℝ (K_form trip)]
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
      have hSc : σ₁ = fun y => B_σ⁻¹ • σ_s y := rfl
      rw [hSc, iteratedFDeriv_const_smul_apply' ((hσSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBpos)]
      have h1 := hσJet.2 k hk x hx
      calc
        (b : ℝ) ^ k * (B_σ⁻¹ * ‖iteratedFDeriv ℝ k σ_s x‖)
            = B_σ⁻¹ * ((b : ℝ) ^ k * ‖iteratedFDeriv ℝ k σ_s x‖) := by ring
        _ ≤ B_σ⁻¹ * B_σ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hBpos.le)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have hFunEq : (fun trip : (Ang × E n) × E n =>
          guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) • K_form trip) =
        fun trip : (Ang × E n) × E n =>
          B_σ • (guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2) • K_form trip) := by
      funext trip
      rw [smul_smul]
      congr 1
      dsimp only [guardedSqExt, σ₁]
      split_ifs with hx
      · field_simp [hBpos.ne']
      · ring
    have hArgSm : ContDiff ℝ ∞ (fun trip : (Ang × E n) × E n => c₀ + (b : ℝ) • trip.1.2) := by
      have h1 : ContDiff ℝ ∞ (fun trip : (Ang × E n) × E n => trip.1) := contDiff_fst
      have h2 : ContDiff ℝ ∞ (fun p : Ang × E n => p.2) := contDiff_snd
      exact contDiff_const.add ((h2.comp h1).const_smul (b : ℝ))
    have hGSm : ContDiff ℝ ∞ (fun trip : (Ang × E n) × E n =>
        guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2)) :=
      (guardedSqExt_spec opO hgSm hgSupp hσ₁Sm).1.comp hArgSm
    have hF₁Sm : ContDiff ℝ ∞ (fun trip : (Ang × E n) × E n =>
        guardedSqExt O guard σ₁ (c₀ + (b : ℝ) • trip.1.2) • K_form trip) :=
      hGSm.smul hKsm
    rw [hFunEq, iteratedFDeriv_const_smul_apply' (hF₁Sm.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hBpos, mul_assoc]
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
    ∃ (C_hist M_c_box L_q M_room_1 : ℝ) (E_str : ℝ≥0) (R_pad : ℝ)
      (C_env : ℕ → ℕ → ℝ) (C_tr P_prof_B : ℝ) (C_att_B : ℕ → ℕ → ℝ),
      1 ≤ C_hist ∧ 0 ≤ M_c_box ∧ 1 ≤ L_q ∧ 0 ≤ M_room_1 ∧ 0 < R_pad ∧
      (∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom) ∧
      0 ≤ C_tr ∧ 0 < P_prof_B ∧ (∀ N_att P_mom : ℕ, 0 < C_att_B N_att P_mom) ∧
      -- 1. Uniform grade-matched history jets for all `d_ang ≤ D_ang_max` (at `max (J_max + 1) Q_quad`)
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
            O_big O_big b b (S_ord + 2 + max (J_max + 1) Q_quad) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (S_ord + 2 + max (J_max + 1) Q_quad) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (S_ord + 2 + max (J_max + 1) Q_quad) w_big O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
          ForcingJet (S_ord + 2 + max (J_max + 1) Q_quad) w_big O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
          ForcingJet (max (J_max + 1) Q_quad) w_big O_big O_big graph.inclusion M_incl →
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
          JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ r, 1 ≤ r → r ≤ max (J_max + 1) Q_quad → ∀ q ∈ Ω_u,
            ‖iteratedFDeriv ℝ r (fun q' : E n × Ang =>
              (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
               ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
            JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
            ∀ r, 1 ≤ r → r ≤ max (J_max + 1) Q_quad → ∀ q ∈ Ω_u,
              ‖iteratedFDeriv ℝ r (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
            JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
            ∀ r, 1 ≤ r → r ≤ max (J_max + 1) Q_quad → ∀ q ∈ Ω_u,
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
            (listGetByLen fs (materialCoefficients_length Qop R_inv L B 1 Ucol (fun _ => (b : ℂ)) S_ord) t
              (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) ∧
          ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u
              (fun q : E n × Ang =>
                polyCutVec (3 * S_ord) (listGetByLen fs (materialCoefficients_length Qop R_inv L B 1 Ucol (fun _ => (b : ℂ)) S_ord) t
                  (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) ∧
      -- 2. Uniform monomial homotopy path for all `d_ang ≤ D_ang_max` into ONE box `roomSourceMenu.parameters`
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
          PhysicalSourceRowGeometry j μ «G» frame strength O_big O_big b b (Q_ord + max (J_max + 1) Q_quad) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + max (J_max + 1) Q_quad) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + max (J_max + 1) Q_quad) b O_big O_big (normalSynthesisMap j μ «G» frame strength) E_syn →
        ∀ (Ω_ang K_ang : Set Ang), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        ∀ (p₀ : Ang), p₀ ∈ K_ang →
        ∀ (c₀ : E n) (h ν : ℝ), h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν →
        ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
          (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_eta → WeightedJetBound (J_max + 1) b univ η B_η →
        ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
          let rows := fun (u : roomSourceUidx S_ord) a =>
            markedReceiverRow basis j μ «G» frame strength H ξ (listGetByLen fs hLen u.1) (3 * S_ord) a u.2
          let grade := fun u : roomSourceUidx S_ord => S_ord - u.1.val
          let shift := fun u : roomSourceUidx S_ord => u.2.val
          let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
          PolynomialMarkSmooth (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
          (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n M_H c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
          JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            (listGetByLen fs hLen t (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) →
          (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget (max (J_max + 1) Q_quad) oneWidth Ω_u Ω_u
              (fun q : E n × Ang => polyCutVec (3 * S_ord) (listGetByLen fs hLen t (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
          let markOf (r : ℝ) (p : Ang) (z : E n) : MarkParam (roomSourceSlot n S_ord Q_ord) n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord shift)
              (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
          let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
          ∃ q_path : ℝ → Ang → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n,
            ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
              q_path s p z ∈ (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters ∧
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
                    cutSlotChartForm ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark
                        (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                      χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
                ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) ∧
      -- 3. Uniform exact outer wave `sourceProjection` & slow-envelope difference for all `d_ang ≤ D_ang_max`
      (∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let P₀ := E n × EuclideanSpace ℝ (Fin d_ang)
        ∀ (site : MixedPhysicalSite Reg «ι» n M) (i : «ι») (_hm : 0 < site.slope) (_hμ1 : site.slope ≤ 1)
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
          (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (_hp : p ∈ K),
          closedBall (z p) ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O → buf p = (b : ℝ) →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧ polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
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
          fs.map (fun f => f p) = normalizeHistory (buf p : ℂ)
            (roomSourceVs hc site i «D» S_ord (H p) (ξ p) (z p) hSymm hHX basisZ b₀ l sample) →
          (∀ x ∈ O,
            (roomSourceTw hc site i «D» (H p) (ξ p) (z p) hSymm hHX basisZ).Segment m_proj S_ord 1
              (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p))
              (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p)) d
                (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d b C₀_seg) →
          ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × P₀) n,
            A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
              (fun (u : Fin fs.length × Fin 3) a =>
                markedReceiverRow basis j site.slope (roomSourceG site i) «D».frame
                  (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * S_ord) a u.2)
              z (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1) buf weight ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
            A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d ⊆ site.window i,
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = z p ∧ B_outer.width = d ∧
            B_outer.frequency =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                (z p) d cut target window).frequency ∧
            B_outer.cutoff =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                (z p) d cut target window).cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 *
                    ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap⁻¹))) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N oneWidth univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                    (z p) d cut target window).realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N oneWidth univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d)
                    (z p) d cut target window).imagShape w)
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
        ∀ (q_path : Fin count → ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n),
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path a p.1.1 p.1.2 p.2)) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ x : E n,
            q_path a s p x ∈ (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k', 1 ≤ k' → k' ≤ J_max + 1 → ∀ x : E n,
            (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
            WeightedJetBound J_max w univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin count → E n → ChartForm (E n)),
          (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
          (∀ a, ∀ x ∈ O, ∀ r_i c_j,
            Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
              ∫ θ : Θ, (∫ y : E n, (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).fullSlot
                (EuclideanSpace.basisFun (Fin n) ℝ r_i)
                (EuclideanSpace.basisFun (Fin n) ℝ c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 trip.1.2))
            χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h ^ ν) trip.2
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
      -- 5. Uniform profile & pointwise attenuated profile bounds for `B = roomSourceMenu.material`
      (∀ (site : MixedPhysicalSite Reg «ι» n M) (s : «ι») (m : MarkParam (roomSourceSlot n S_ord Q_ord) n),
        m ∈ (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters →
        ∀ (center : E n) (d ρ_cut : Pos), (ρ_cut : ℝ) ≤ 1 →
        ∀ target window,
        let B := (roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site s m center d ρ_cut target window
        ForcingJet (N_prof + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_prof_B ∧
        ForcingJet (N_prof + 1) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_prof_B ∧
        ∀ (N_att P_mom : ℕ) (y : E n),
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.realShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.imagShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom)) := by
  let D₀ := 3 * S_ord
  let cap := roomSourceCap n S_ord
  let Uidx := roomSourceUidx S_ord
  let Slot := roomSourceSlot n S_ord Q_ord
  let Q_data := max (J_max + 1) Q_quad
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
    have hθtr0 : 0 ≤ θ_tr :=
      mul_nonneg (div_nonneg d.property.le b.property.le) (by linarith only [inv_pos.mpr hgap])
    refine ⟨q_path, hqSm, fun s hs p z => ⟨compactMarkBox_mono hMcLe (hqBox s hs p z).1, (hqBox s hs p z).2⟩,
      hqEq, fun s hs p hp => ⟨⟨zero_le_one.trans hLq1, fun k' hk' z hz => ((hqSpaceDeriv s hs p hp).1.2 k' hk' z hz).trans hLqLe⟩,
        ⟨mul_nonneg (zero_le_one.trans hLq1) hθtr0, fun k' hk' z hz =>
          ((hqSpaceDeriv s hs p hp).2.2 k' hk' z hz).trans (mul_le_mul_of_nonneg_right hLqLe hθtr0)⟩⟩,
      fun B_σ hBσ guard σ_s hgSm hgSupp hσSm hgJet hσJet p hp u hu y q hq => ?_⟩
    have hKsm : ContDiff ℝ ∞ (fun trip : (Ang × E n) × E n =>
        cutSlotChartForm ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark
            (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
          χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2) := by
      have hArg : ContDiff ℝ ∞ (fun p : Ang × E n => ((1 : ℝ), p.1)) :=
        contDiff_const.prodMk (contDiff_fst : ContDiff ℝ ∞ (fun p : Ang × E n => p.1))
      have hPos : ContDiff ℝ ∞ (fun p : Ang × E n => c₀ + (b : ℝ) • p.2) :=
        contDiff_const.add ((contDiff_snd : ContDiff ℝ ∞ (fun p : Ang × E n => p.2)).const_smul (b : ℝ))
      have hQmap : ContDiff ℝ ∞ (fun p : Ang × E n => q_path 1 p.1 (c₀ + (b : ℝ) • p.2)) :=
        hqSm.comp (hArg.prodMk hPos)
      exact cutSlotChartForm_smooth (P := Ang × E n) χ compactχ smoothχ frozenCoordinate
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc (h ^ ν)
        (fun p : Ang × E n => q_path 1 p.1 (c₀ + (b : ℝ) • p.2)) hQmap
    exact fUnit_scale_sigma opO hgSm hgSupp hKsm hBσ hσSm hσJet p u y q fun σ₁ hσ₁Sm hσ₁Jet =>
      (hqFunit guard σ₁ hgSm hgSupp hσ₁Sm hgJet hσ₁Jet p hp u hu y q hq).trans
        (mul_le_mul_of_nonneg_right hMrLe (Real.exp_pos _).le)
  · -- 3. Exact outer wave `sourceProjection` & slow-envelope difference
    intro d_ang hdAng P₀ site i hm hμ1 b d obs cut gap hb1 hdb hobs hcut1 hgap hCutAnn «D» hDj
      O opO hOsub hOtarget hOwin α «G» hShape hImm R₀ R_B F₀ E₁ hGeo hHess hSyn
      K Ω T H ξ fs hLen z buf weight p hp hBallO hBuf hSymm hHX hDegNorm
      basisZ hDim dual hDualExp hDualJet b₀ l sample ordinary hRes
      hSame hSeg A hMark hCut hCoord hGrade hPow target window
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
      have hW0 : 0 ≤ (B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap⁻¹))) ^ S_ord :=
        mul_nonneg (sq_nonneg _)
          (pow_nonneg (div_nonneg B_outer.width.property.le
            (div_nonneg b.property.le (by linarith only [inv_pos.mpr hgap]))) S_ord)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEstrLe (norm_nonneg u)) (norm_nonneg v))
        hW0
    · have hCenvLe : Cenv_at dF N P_mom ≤ C_env N P_mom :=
        Finset.le_sup' (fun u => Cenv_at u N P_mom) (Finset.mem_univ dF)
      have hUp : Cenv_at dF N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom ≤
          C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom := by
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith only [norm_nonneg y]) P_mom)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCenvLe
            (mul_nonneg (zero_le_one.trans hChist1) (pow_nonneg (by linarith only [inv_pos.mpr hgap]) S_ord)))
          (pow_nonneg (div_nonneg d.property.le b.property.le) (Q_ord + 1))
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
    have hSum0 : 0 ≤ (d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν) := by linarith only [hdw0, hθtr, hPow0]
    let B_sheet : ℝ := (n : ℝ) ^ 2 * (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t)
    have hBsheet0 : 0 ≤ B_sheet := mul_nonneg (sq_nonneg (n : ℝ)) (mul_nonneg (mul_nonneg hCtr0 hSum0) hBt0)
    have hGuardComp : HasCompactSupport guard :=
      (isCompact_closedBall c (R_g * (w : ℝ))).of_isClosed_subset (isClosed_tsupport guard) hgSuppBall
    have hExtComp (s : E n → ℝ) (hs' : ContDiffOn ℝ ∞ s O) : HasCompactSupport (guardedSqExt O guard s) :=
      hGuardComp.of_isClosed_subset (isClosed_tsupport _) (guardedSqExt_spec opO hgSm hgSuppO hs').2.1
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
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hSum0) hBt0)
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
              dsimp only [guardedSqExt, e_a]; split_ifs <;> simp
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
          rw [(guardedSqExt_spec opO hgSm hgSuppO (hs a)).2.2.2 y hy, zero_smul ℝ (Φ₀_col a y)]
      exact h1.sub h2
    rw [hDiffEq]
    have hOut4 : 0 ≤ (count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
        C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s := by
      have hEq4 : (count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
          C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s = (count : ℝ) * B_sheet := by
        dsimp only [B_sheet, B_t]; ring
      rw [hEq4]; exact mul_nonneg (Nat.cast_nonneg count) hBsheet0
    refine ⟨hOut4, fun k' hk' x hx => ?_⟩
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
    have hEqRe : (fun u => GaussianPrimary.envelope u • B.realShape u) =
        growingPrimaryProfile (U.mark m) χ frozenCoordinate (fun _ => 0)
          (nativeSlotPowers (J := Uidx) cap Q_ord) true false (ρ_cut : ℝ) := by
      funext u; rw [show B.realShape = _ from hFields.1]; rfl
    have hEqIm : (fun u => GaussianPrimary.envelope u • B.imagShape u) =
        growingPrimaryProfile (U.mark m) χ frozenCoordinate (fun _ => 0)
          (nativeSlotPowers (J := Uidx) cap Q_ord) true true (ρ_cut : ℝ) := by
      funext u; rw [show B.imagShape = _ from hFields.2]; rfl
    have hRe0 (y : E n) : ForcingJet (N_prof + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • B.realShape u) P_prof_B := by
      have h1 := hProfSpec true false (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y
      rw [pow_zero, div_one] at h1
      rw [hEqRe]; exact h1
    have hIm0 (y : E n) : ForcingJet (N_prof + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • B.imagShape u) P_prof_B := by
      have h1 := hProfSpec true true (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y
      rw [pow_zero, div_one] at h1
      rw [hEqIm]; exact h1
    refine ⟨⟨(hRe0 0).smooth, (hRe0 0).budget.1, hPprofPos.le, fun k' hk' y _ => (hRe0 y).budget.2.2 k' hk' y (mem_singleton y)⟩,
      ⟨(hIm0 0).smooth, (hIm0 0).budget.1, hPprofPos.le, fun k' hk' y _ => (hIm0 y).budget.2.2 k' hk' y (mem_singleton y)⟩,
      fun N_att P_mom y => ?_⟩
    exact ⟨by rw [hEqRe]; exact hAttSpec N_att P_mom true false (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y,
      by rw [hEqIm]; exact hAttSpec N_att P_mom true true (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm y⟩

end UniformPricesAndDiffSum

/-! ## Section 2: Per-Room Base Geometry, `PhysicalShapeRowSource` & `RealizedNormalMean.SourcePrices` -/

section RoomBaseGeometry

private local instance rowMapNorm {k : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rowMapSpace {k : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] E k) := inferInstance
private local instance rowDerivNorm {n k : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (E n →L[ℝ] S →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance rowDerivSpace {n k : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (E n →L[ℝ] S →L[ℝ] E k) := inferInstance

variable {n k : ℕ} {M «ι» : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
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
  have hRowEq : D_Obig.row = N₁.row := rfl
  have hRowLow : WeightedJetBound 1 oneWidth O_big D_Obig.row B_row := by
    rw [hRowEq]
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
  have hS_Obig : D_Obig.stress = j₀ := hStress
  have hGeoS : PhysicalSourceRowGeometry j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      O_big O_big (b : ℝ) 1 N_geo cG G₀ R₀ (1 + I_row) 2 1 := by
    rw [hS_Obig] at hGeoRaw
    exact hGeoRaw
  have hGeo : PhysicalSourceRowGeometry j₀ site.slope localG N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k))
      O_big O_big b b N_geo cG G₀ R₀ (1 + I_row) 2 1 := by
    refine { hGeoS with rows := ?_ }
    intro d hd1 hdN z hz
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
    have hDerM : (b : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fderiv ℝ N₁.row) z‖ ≤ B_row :=
      hDerW_b.2 m (by omega) z hz
    have hRowAt : ContDiffAt ℝ ∞ N₁.row z :=
      (N₁.rowSmooth.mono hObigDom).contDiffAt (opObig.mem_nhds hz)
    have hTerm (l : Fin k) :
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1)
          (normalizedNormalShapeRow site.slope localG
            (physicalShapeColumns N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k)) l)) z‖ ≤
          ‖physicalNormalColumnRead j₀ l‖ * B_row * (b : ℝ) := by
      let L := physicalNormalColumnRead j₀ l
      have hEv : normalizedNormalShapeRow site.slope localG
          (physicalShapeColumns N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k)) l) =ᶠ[𝓝 z]
          (fun y => L (N₁.row y)) := by
        filter_upwards [opObig.mem_nhds hz] with y hy
        ext u v
        have hRead := normalizedNormalShapeRow_frame_apply site.slope localG D_Obig.frame
          (fun _ => ContinuousLinearMap.id ℝ (E k)) l y u v
        change normalizedNormalShapeRow site.slope localG
            (fun y' => D_Obig.frame y' (ContinuousLinearMap.id ℝ (E k) (EuclideanSpace.single l 1))) y u v =
          (D_Obig.row y (j₀.symm (symmetricSquareProduct X u v))) l
        rw [hRead, ← hS_Obig, D_Obig.shape y hy,
          show (ContinuousLinearMap.id ℝ (E k)).adjoint = ContinuousLinearMap.id ℝ (E k) by
            simp only [ContinuousLinearMap.adjoint_id]]
        change (((D_Obig.frame y).adjoint (nativeSecondFormArray localG y u v)) l) / site.slope =
          site.slope⁻¹ * (((D_Obig.frame y).adjoint (nativeSecondFormArray localG y u v)) l)
        rw [div_eq_mul_inv, mul_comm]
      rw [(hEv.iteratedFDeriv ℝ (m + 1)).eq_of_nhds]
      have hComp : ‖iteratedFDeriv ℝ (m + 1) (L ∘ N₁.row) z‖ ≤
          ‖L‖ * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖ :=
        L.norm_iteratedFDeriv_comp_left hRowAt (by simp)
      rw [← norm_iteratedFDeriv_fderiv (f := N₁.row)] at hComp
      have hComp' : (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) (fun y => L (N₁.row y)) z‖ ≤
          ‖L‖ * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fderiv ℝ N₁.row) z‖) * (b : ℝ) := by
        calc
          (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) (fun y => L (N₁.row y)) z‖
              ≤ (b : ℝ) ^ (m + 1) * (‖L‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ N₁.row) z‖) :=
                mul_le_mul_of_nonneg_left hComp (pow_nonneg b.property.le _)
          _ = ‖L‖ * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ m (fderiv ℝ N₁.row) z‖) * (b : ℝ) := by
                rw [pow_succ]; ring
      exact hComp'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDerM (norm_nonneg L)) b.property.le)
    calc
      ∑ l : Fin k, (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1)
          (normalizedNormalShapeRow site.slope localG
            (physicalShapeColumns N₁.frame (fun _ => ContinuousLinearMap.id ℝ (E k)) l)) z‖
          ≤ ∑ l : Fin k, ‖physicalNormalColumnRead j₀ l‖ * B_row * (b : ℝ) :=
            Finset.sum_le_sum fun l _ => hTerm l
      _ = R₀ * (b : ℝ) := by
            dsimp only [R₀]
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hRow0Bd (x : X) (hx : x ∈ O_big) : ‖D_Obig.row x‖ ≤ B_row := by
    rw [hRowEq]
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
    have h2 := h1.budget.2
    rw [hS] at h2
    exact h2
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
      funext x
      dsimp only [RealizedNormalMean.signedForm]
      rw [show D_O.forcing x = 0 from rfl, map_zero, neg_zero]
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


end CriticalEmbedding.Feedback.Neon2MainBandExecution

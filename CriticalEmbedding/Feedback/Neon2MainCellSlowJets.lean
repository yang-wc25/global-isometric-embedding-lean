import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainContinuumKernel
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-!
# Zero-`Coefficients/` Half-Radius Cell Slow Pullback Jets & Ground-Stress Column Bounds (`Neon2MainCellSlowJets`)

Pure zero-`Coefficients/` bridge delivering the two remaining `cbk` compact-tube jet prices
required by `Neon2MainRoomHistoryJets` and `Neon2MainRoomTransportPack`:

1. **`cell_halfRadius_pullback_slow_jets`**:
   For any `NativeMarkedCell` on `cbk` and any order `Q_quad`, produces pure Stage-A/B constants
   `(L_hx, L_slow)` (`1 ≤ L_hx`, `0 ≤ L_slow`) certifying `ContDiffOn ℝ ∞`, unit-space
   `JetBudget Q_quad 1` (`≤ L_hx`), AND `gap`-scaled positive derivatives (`≤ L_slow * gap`)
   for `(H_α, ξ_α)`, `bRight`, and `lLeft` pulled back along `(row, fderiv row)` + affine angular
   `(shiftAng, αAng)`!
2. **`cell_halfRadius_groundStress_lip_and_jets`**:
   For any `NativeMarkedCell` on `cbk`, `I_row ≥ 0`, and order `N`, produces pure Stage-A/B
   constants `(C_osc, B_raw_col)` certifying:
   - Global `C_osc`-Lipschitzness of the pointwise ground-stress column in `(shift, α)` (driving
     `subBall_average_perturbation_le` + `subBall_cone_margin_of_perturbation` from
     `samplingRadius = (radius / 2) * h ^ par.β → 0`), AND
   - Pointwise-in-`(shift, α)` `WeightedJetBound N w_big O` bound `B_raw_col` in `z` (driving
     smoothness and `WeightedJetBound` of the sub-ball averaged room columns `raw`!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainCellSlowJets

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Endpoint CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: General Compact Pullback Slow-Jet Helper & Surjective-Tube Openness -/

section Helpers

private lemma iteratedFDeriv_comp_clm_right_at
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) {f : E₂ → F} {x : E₁} {k : ℕ}
    (hf : ContDiffAt ℝ ∞ f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ : Fin k => L) := by
  obtain ⟨nbhd, nearby, reg⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O, hO, openO, pointO⟩ := _root_.mem_nhds_iff.mp nearby
  have openU : IsOpen (L ⁻¹' O) := openO.preimage L.continuous
  have pointU : x ∈ L ⁻¹' O := pointO
  have chain := L.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointO (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain

private theorem exists_compact_pullback_jetBudget {E_dom P Y : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : ℕ) {W K : Set P} (hOpenW : IsOpen W) (hCompK : IsCompact K) (hKW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W) (L : ℝ) (hL : 1 ≤ L) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (w : Pos) {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ raw : E_dom → P,
      ContDiffOn ℝ ∞ raw Ω → MapsTo raw Ω W → MapsTo raw Z K →
      JetBudget N w Ω Z raw L →
      JetBudget N w Ω Z (g ∘ raw) fee := by
  have hContSum : ContinuousOn (fun p : P => ∑ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j g p‖) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.norm ?_
    intro p hp
    exact ((hg.contDiffAt (hOpenW.mem_nhds (hKW hp))).iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M_g, hMg⟩ := hCompK.exists_bound_of_continuousOn hContSum
  let C_g : ℝ := max 0 M_g
  have hCg0 : 0 ≤ C_g := le_max_left _ _
  let fee : ℝ := (N.factorial : ℝ) * C_g * L ^ N
  refine ⟨fee, by dsimp only [fee]; positivity, ?_⟩
  intro w Ω Z opΩ hZΩ raw hRawSm hRawW hRawK hRawJet
  have hCompSm : ContDiffOn ℝ ∞ (g ∘ raw) Ω := hg.comp hRawSm hRawW
  refine ⟨hCompSm.of_le (by simp), by dsimp only [fee]; positivity, fun j hj x hx => ?_⟩
  have hOut (l : ℕ) (hl : l ≤ j) : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ C_g := by
    have h1 : ‖iteratedFDeriv ℝ l g (raw x)‖ ≤ ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ :=
      Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m g (raw x)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hj)))
    have h2 : ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m g (raw x)‖ ≤ M_g :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hMg (raw x) (hRawK hx))
    exact (h1.trans h2).trans (le_max_right 0 M_g)
  have hIn (l : ℕ) (hl1 : 1 ≤ l) (hlj : l ≤ j) :
      ‖iteratedFDeriv ℝ l raw x‖ ≤ (L * (w : ℝ)⁻¹) ^ l := by
    have h1 := hRawJet.2.2 l (hlj.trans hj) x hx
    have h2 : ‖iteratedFDeriv ℝ l raw x‖ ≤ L * ((w : ℝ)⁻¹) ^ l := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos w.property l), mul_comm]
      exact h1
    have hLpow : L ≤ L ^ l := by simpa only [pow_one] using pow_le_pow_right₀ hL hl1
    rw [mul_pow]
    exact h2.trans (mul_le_mul_of_nonneg_right hLpow (pow_nonneg (inv_nonneg.mpr w.property.le) l))
  have hChDirect := norm_iteratedFDerivWithin_comp_le hg hRawSm (n := j) (by simp)
    hOpenW.uniqueDiffOn opΩ.uniqueDiffOn hRawW (hZΩ hx)
    (fun l hl => by
      rw [iteratedFDerivWithin_of_isOpen l hOpenW (hRawW (hZΩ hx))]
      exact hOut l hl)
    (fun l hl1 hlj => by
      rw [iteratedFDerivWithin_of_isOpen l opΩ (hZΩ hx)]
      exact hIn l hl1 hlj)
  rw [iteratedFDerivWithin_of_isOpen j opΩ (hZΩ hx), mul_pow, inv_pow] at hChDirect
  have hFac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hPowL : L ^ j ≤ L ^ N := pow_le_pow_right₀ hL hj
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (g ∘ raw) x‖
        ≤ (w : ℝ) ^ j * ((j.factorial : ℝ) * C_g * (L ^ j * ((w : ℝ) ^ j)⁻¹)) :=
          mul_le_mul_of_nonneg_left hChDirect (pow_nonneg w.property.le j)
    _ = (j.factorial : ℝ) * C_g * L ^ j := by field_simp [(pow_pos w.property j).ne']
    _ ≤ (N.factorial : ℝ) * C_g * L ^ N := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hFac hCg0) hPowL (by positivity) (by positivity)

private lemma slow_compact_pullback {E_dom P Y : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : ℕ) {W K : Set P} (hOpenW : IsOpen W) (hCompK : IsCompact K) (hKW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W)
    (L_in L_d : ℝ) (hLin : 1 ≤ L_in) (hLd : 0 ≤ L_d) :
    ∃ (M_out D_out : ℝ), 1 ≤ M_out ∧ 0 ≤ D_out ∧
      ∀ {Ω : Set E_dom} (_opΩ : IsOpen Ω) {gap : ℝ} (_hgap : 0 < gap)
        (raw : E_dom → P),
        ContDiffOn ℝ ∞ raw Ω → MapsTo raw Ω W → MapsTo raw Ω K →
        JetBudget Q ⟨1, one_pos⟩ Ω Ω raw L_in →
        (∀ r, 1 ≤ r → r ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r raw q‖ ≤ L_d * gap) →
        ContDiffOn ℝ ∞ (g ∘ raw) Ω ∧
        JetBudget Q ⟨1, one_pos⟩ Ω Ω (g ∘ raw) M_out ∧
        ∀ r, 1 ≤ r → r ≤ Q → ∀ q ∈ Ω, ‖iteratedFDeriv ℝ r (g ∘ raw) q‖ ≤ D_out * gap := by
  obtain ⟨M0, hM0, hSpec0⟩ := exists_compact_pullback_jetBudget (E_dom := E_dom) Q hOpenW hCompK hKW g hg L_in hLin
  obtain ⟨M1, hM1, hSpec1⟩ := exists_compact_pullback_jetBudget (E_dom := E_dom) Q hOpenW hCompK hKW
    (fderiv ℝ g) (hg.fderiv_of_isOpen hOpenW (m := ∞) (by simp)) L_in hLin
  let M_out : ℝ := max 1 M0
  let D_out : ℝ := (2 : ℝ) ^ Q * M1 * L_d
  refine ⟨M_out, D_out, le_max_left 1 M0, by dsimp only [D_out]; positivity, ?_⟩
  intro Ω opΩ gap hgap raw hRawSm hRawW hRawK hRawJet hRawSlow
  have hCompSm : ContDiffOn ℝ ∞ (g ∘ raw) Ω := hg.comp hRawSm hRawW
  have hJb : JetBudget Q ⟨1, one_pos⟩ Ω Ω (g ∘ raw) M_out :=
    jetBudget_increase (hSpec0 ⟨1, one_pos⟩ opΩ Subset.rfl raw hRawSm hRawW hRawK hRawJet) (le_max_right 1 M0)
  refine ⟨hCompSm, hJb, fun r hr1 hrQ q hq => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr1)
  have hFdG := hSpec1 ⟨1, one_pos⟩ opΩ Subset.rfl raw hRawSm hRawW hRawK hRawJet
  have hFdGm : JetBudget m ⟨1, one_pos⟩ Ω Ω (fderiv ℝ g ∘ raw) M1 :=
    ⟨hFdG.1.of_le (by exact_mod_cast (show m ≤ Q by omega)), hFdG.2.1,
      fun k hk x hx => hFdG.2.2 k (by omega) x hx⟩
  have hFdRaw : JetBudget m ⟨1, one_pos⟩ Ω Ω (fderiv ℝ raw) (L_d * gap) := by
    refine ⟨(hRawSm.fderiv_of_isOpen opΩ (m := ∞) (by simp)).of_le (by simp), by positivity, fun k hk x hx => ?_⟩
    rw [one_pow, one_mul, norm_iteratedFDeriv_fderiv]
    exact hRawSlow (k + 1) (Nat.succ_pos k) (by omega) x hx
  have hComp := JetBudget.bilinear opΩ Subset.rfl (ContinuousLinearMap.compL ℝ E_dom P Y)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hFdGm hFdRaw
  have hGerm : fderiv ℝ (g ∘ raw) =ᶠ[𝓝 q] (fun x => (fderiv ℝ g (raw x)).comp (fderiv ℝ raw x)) := by
    filter_upwards [opΩ.mem_nhds hq] with x hx
    exact fderiv_comp x ((hg.contDiffAt (hOpenW.mem_nhds (hRawW hx))).differentiableAt (by simp))
      ((hRawSm.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp))
  rw [← norm_iteratedFDeriv_fderiv, (hGerm.iteratedFDeriv ℝ m).eq_of_nhds]
  have hB := hComp.2.2 m le_rfl q hq
  rw [one_pow, one_mul] at hB
  have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ Q := pow_le_pow_right₀ (by norm_num) (by omega)
  exact hB.trans (by
    calc
      (2 : ℝ) ^ m * M1 * (L_d * gap) ≤ (2 : ℝ) ^ Q * M1 * (L_d * gap) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hM1) (by positivity)
      _ = D_out * gap := by dsimp only [D_out]; ring)

private lemma exists_open_surjective_nbhd {S Out : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [FiniteDimensional ℝ Out]
    {K : Set (S →L[ℝ] Out)} (hOnto : ∀ C ∈ K, Function.Surjective C) :
    ∃ U : Set (S →L[ℝ] Out), IsOpen U ∧ K ⊆ U ∧ ∀ C ∈ U, Function.Surjective C := by
  classical
  have hEach (C : S →L[ℝ] Out) (hC : C ∈ K) :
      ∃ R : Out →L[ℝ] S, C.comp R = ContinuousLinearMap.id ℝ Out := by
    obtain ⟨Rlin, hR⟩ := C.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hOnto C hC))
    refine ⟨Rlin.toContinuousLinearMap, ContinuousLinearMap.ext fun y => ?_⟩
    exact LinearMap.congr_fun hR y
  choose R hR using hEach
  let rad (C : K) : ℝ := (‖R C.1 C.2‖ + 1)⁻¹ / 2
  have hRadPos (C : K) : 0 < rad C := by dsimp only [rad]; positivity
  let U : Set (S →L[ℝ] Out) := ⋃ C : K, Metric.ball C.1 (rad C)
  refine ⟨U, isOpen_iUnion fun _ => isOpen_ball, fun C hC => mem_iUnion.mpr ⟨⟨C, hC⟩, Metric.mem_ball_self (hRadPos _)⟩, ?_⟩
  intro C hCU
  obtain ⟨⟨C₀, hC₀⟩, hBall⟩ := mem_iUnion.mp hCU
  have hDist : ‖C - C₀‖ < rad ⟨C₀, hC₀⟩ := by rwa [Metric.mem_ball, dist_eq_norm] at hBall
  let T : Out →L[ℝ] Out := C.comp (R C₀ hC₀)
  have hTdiff : T - ContinuousLinearMap.id ℝ Out = (C - C₀).comp (R C₀ hC₀) := by
    rw [← hR C₀ hC₀]; ext y; simp [T]
  have hTlt : ‖T - ContinuousLinearMap.id ℝ Out‖ < 1 := by
    rw [hTdiff]
    have h1 : ‖(C - C₀).comp (R C₀ hC₀)‖ ≤ ‖C - C₀‖ * ‖R C₀ hC₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖C - C₀‖ * ‖R C₀ hC₀‖ ≤ ‖C - C₀‖ * (‖R C₀ hC₀‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h3 : ‖C - C₀‖ * (‖R C₀ hC₀‖ + 1) < (1 / 2 : ℝ) := by
      have hMul := mul_lt_mul_of_pos_right hDist (show 0 < ‖R C₀ hC₀‖ + 1 by positivity)
      dsimp only [rad] at hMul
      have hEq : (‖R C₀ hC₀‖ + 1)⁻¹ / 2 * (‖R C₀ hC₀‖ + 1) = 1 / 2 := by
        field_simp [(show (0 : ℝ) < ‖R C₀ hC₀‖ + 1 by positivity).ne']
      rwa [hEq] at hMul
    linarith only [h1, h2, h3]
  have hTinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy; by_contra hy0
    have hPos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h1 : ‖y‖ = ‖(T - ContinuousLinearMap.id ℝ Out) y‖ := by
      change ‖y‖ = ‖T y - y‖; rw [show T y = 0 from hy, zero_sub, norm_neg]
    have h2 : ‖(T - ContinuousLinearMap.id ℝ Out) y‖ < ‖y‖ :=
      ((T - ContinuousLinearMap.id ℝ Out).le_opNorm y).trans_lt (by nlinarith)
    linarith
  have hTsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hTinj
  intro y
  obtain ⟨u, hu⟩ := hTsurj y
  exact ⟨R C₀ hC₀ u, hu⟩

/-- Pure algebraic ground-stress column map (matching `«D».primaryIntegrand z («D».complexColumnMark ...)`). -/
def rawGroundColumn {n h : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (met : S ≃L[ℝ] StrongDual ℝ S)
    (F_fr : E h →L[ℝ] E (criticalDim n)) (C : S →L[ℝ] E h)
    (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n))
    (H : Matrix (Fin n) (Fin n) ℂ) : StrongDual ℝ S :=
  let mass := nativeGaussianMass (markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)
  let gv (i : Fin 2) : E (criticalDim n) :=
    F_fr ((InnerProductSpace.toDual ℝ (E h)).symm (metricRowCoefficient met C (mixedStressCovector j ξ (b i))))
  (mass * (1 / 2 : ℝ) * (‖gv 0‖ ^ 2 + ‖gv 1‖ ^ 2)) • mixedStressCovector j ξ ξ

theorem rawGroundColumn_eq_primaryIntegrand {n h : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S h F e μ) (met : S ≃L[ℝ] StrongDual ℝ S)
    (z : E n) (hMet : «D».metric z = met)
    (ξ : StrongDual ℝ (E n)) (b : Fin 2 → StrongDual ℝ (E n))
    (H : Matrix (Fin n) (Fin n) ℂ) :
    rawGroundColumn «D».stress met («D».frame z) («D».row z) ξ b H =
      «D».primaryIntegrand z («D».complexColumnMark z ξ (b 0) (b 1)
        (nativeGaussianMass (markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) := by
  rw [«D».complexColumnMark_value]
  simp only [rawGroundColumn, NormalMeanChart.groundEnergy, NormalMeanChart.groundVector, hMet]

private lemma spatial_shift_deriv_bound {n : ℕ} {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q_quad r' : ℕ} (hr1 : 1 ≤ r') (hrQ : r' ≤ Q_quad)
    {R_row₂ C_ratio gap : ℝ} (hC : 0 ≤ C_ratio) (hgap : 0 < gap)
    {O_big : Set (E n)} (opObig : IsOpen O_big)
    {b w_big : Pos} (hbw : (b : ℝ) ≤ (w_big : ℝ))
    (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (c₀ : E n) {Ω_u : Set (E n × Ang)} (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
    {q : E n × Ang} (hq : q ∈ Ω_u)
    {fn : E n → V} (hfnSm : ContDiffOn ℝ ∞ fn O_big) (hfnJet : WeightedJetBound Q_quad w_big O_big fn R_row₂) :
    ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => fn (c₀ + (b : ℝ) • q'.1)) q‖ ≤ R_row₂ * (C_ratio * gap) := by
  have hCg0 : 0 ≤ C_ratio * gap := mul_nonneg hC hgap.le
  let L_b : E n × Ang →L[ℝ] E n := (b : ℝ) • ContinuousLinearMap.fst ℝ (E n) Ang
  have hLbNorm : ‖L_b‖ ≤ (b : ℝ) := ContinuousLinearMap.opNorm_le_bound _ b.property.le fun v => by
    change ‖(b : ℝ) • v.1‖ ≤ (b : ℝ) * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg b.property.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) b.property.le
  have hAt : ContDiffAt ℝ ∞ fn (c₀ + (b : ℝ) • q.1) := hfnSm.contDiffAt (opObig.mem_nhds (hMaps hq))
  have hShiftAt : ContDiffAt ℝ ∞ (fun x : E n => fn (c₀ + x)) (L_b q) :=
    hAt.comp (L_b q) (contDiff_const.add contDiff_id).contDiffAt
  have hEq : (fun q' : E n × Ang => fn (c₀ + (b : ℝ) • q'.1)) = (fun x : E n => fn (c₀ + x)) ∘ L_b := rfl
  rw [hEq, iteratedFDeriv_comp_clm_right_at L_b (k := r') hShiftAt,
    iteratedFDeriv_comp_add_left]
  have hOp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ r' fn (c₀ + L_b q)) (fun _ : Fin r' => L_b)
  have hP : (∏ _l : Fin r', ‖L_b‖) ≤ (b : ℝ) ^ r' := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLbNorm r'
  have hBd := hfnJet.2 r' hrQ (c₀ + L_b q) (hMaps hq)
  have hPowR : ((b : ℝ) / (w_big : ℝ)) ^ r' ≤ C_ratio * gap :=
    ((pow_le_pow_of_le_one (div_nonneg b.property.le w_big.property.le) ((div_le_one w_big.property).mpr hbw) hr1).trans_eq (pow_one _)).trans hRatioGap
  calc
    ‖(iteratedFDeriv ℝ r' fn (c₀ + L_b q)).compContinuousLinearMap (fun _ => L_b)‖
        ≤ ‖iteratedFDeriv ℝ r' fn (c₀ + L_b q)‖ * (b : ℝ) ^ r' := hOp.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
    _ = ((b : ℝ) / (w_big : ℝ)) ^ r' * ((w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' fn (c₀ + L_b q)‖) := by
          rw [div_pow]; field_simp [(pow_pos w_big.property r').ne']
    _ ≤ (C_ratio * gap) * R_row₂ :=
          mul_le_mul hPowR hBd (mul_nonneg (pow_nonneg w_big.property.le _) (norm_nonneg _)) hCg0
    _ = R_row₂ * (C_ratio * gap) := mul_comm _ _

private lemma affine_snd_deriv_bound {n : ℕ} {Ang V : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r' : ℕ} (hr1 : 1 ≤ r') {C_ratio gap : ℝ} (hCg0 : 0 ≤ C_ratio * gap)
    (q : E n × Ang) (v₀ : V) (Lv : Ang →L[ℝ] V) (hLv : ‖Lv‖ ≤ C_ratio * gap) :
    ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => v₀ + Lv q'.2) q‖ ≤ C_ratio * gap := by
  let Ltot : E n × Ang →L[ℝ] V := Lv.comp (ContinuousLinearMap.snd ℝ (E n) Ang)
  have hSndNorm : ‖ContinuousLinearMap.snd ℝ (E n) Ang‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖v.2‖ ≤ 1 * ‖v‖; rw [one_mul]; exact norm_snd_le v
  have hLtotNorm : ‖Ltot‖ ≤ C_ratio * gap :=
    (ContinuousLinearMap.opNorm_comp_le Lv _).trans
      (((mul_le_mul_of_nonneg_left hSndNorm (norm_nonneg Lv)).trans_eq (mul_one _)).trans hLv)
  have hEq : (fun q' : E n × Ang => v₀ + Lv q'.2) = (fun _ => v₀) + (fun q' => Ltot q') := rfl
  rw [hEq, iteratedFDeriv_add_apply contDiffAt_const Ltot.contDiff.contDiffAt,
    iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr1), Pi.zero_apply, zero_add]
  cases r' with
  | zero => omega
  | succ s' =>
    cases s' with
    | zero =>
      rw [norm_iteratedFDeriv_one, Ltot.fderiv]
      exact hLtotNorm
    | succ t' =>
      have hFdEq : fderiv ℝ (fun q' : E n × Ang => Ltot q') = fun _ => Ltot :=
        funext fun _ => Ltot.fderiv
      rw [← norm_iteratedFDeriv_fderiv, hFdEq,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero t'), Pi.zero_apply, norm_zero]
      exact hCg0

private lemma pair_iteratedFDeriv_bound {X A₁ A₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    {r' : ℕ} {q : X} {f1 : X → A₁} {f2 : X → A₂} {B : ℝ} (hB0 : 0 ≤ B)
    (hf1 : ContDiffAt ℝ r' f1 q) (hf2 : ContDiffAt ℝ r' f2 q)
    (hB1 : ‖iteratedFDeriv ℝ r' f1 q‖ ≤ B) (hB2 : ‖iteratedFDeriv ℝ r' f2 q‖ ≤ B) :
    ‖iteratedFDeriv ℝ r' (fun x => (f1 x, f2 x)) q‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB0 fun mv => ?_
  have h1 : (iteratedFDeriv ℝ r' (fun x => (f1 x, f2 x)) q mv).1 = iteratedFDeriv ℝ r' f1 q mv :=
    (congrArg (fun M => M mv) ((ContinuousLinearMap.fst ℝ A₁ A₂).iteratedFDeriv_comp_left (hf1.prodMk hf2) (i := r') le_rfl)).symm
  have h2 : (iteratedFDeriv ℝ r' (fun x => (f1 x, f2 x)) q mv).2 = iteratedFDeriv ℝ r' f2 q mv :=
    (congrArg (fun M => M mv) ((ContinuousLinearMap.snd ℝ A₁ A₂).iteratedFDeriv_comp_left (hf1.prodMk hf2) (i := r') le_rfl)).symm
  rw [Prod.norm_def, h1, h2]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ mv).trans (mul_le_mul_of_nonneg_right hB1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ mv).trans (mul_le_mul_of_nonneg_right hB2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

private lemma weighted_pair_iteratedFDeriv_bound {X A₁ A₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    {r' : ℕ} {w_big : Pos} {L_in : ℝ} {x : X}
    {f1 : X → A₁} {f2 : X → A₂}
    (hf1 : ContDiffAt ℝ r' f1 x) (hf2 : ContDiffAt ℝ r' f2 x)
    (hB1 : (w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' f1 x‖ ≤ L_in)
    (hB2 : (w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' f2 x‖ ≤ L_in) :
    (w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' (fun y => (f1 y, f2 y)) x‖ ≤ L_in := by
  have hNorm : ‖iteratedFDeriv ℝ r' (fun y => (f1 y, f2 y)) x‖ ≤
      max ‖iteratedFDeriv ℝ r' f1 x‖ ‖iteratedFDeriv ℝ r' f2 x‖ :=
    pair_iteratedFDeriv_bound (le_max_of_le_left (norm_nonneg _)) hf1 hf2 (le_max_left _ _) (le_max_right _ _)
  calc
    (w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' (fun y => (f1 y, f2 y)) x‖
        ≤ (w_big : ℝ) ^ r' * max ‖iteratedFDeriv ℝ r' f1 x‖ ‖iteratedFDeriv ℝ r' f2 x‖ :=
          mul_le_mul_of_nonneg_left hNorm (pow_nonneg w_big.property.le _)
    _ = max ((w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' f1 x‖)
            ((w_big : ℝ) ^ r' * ‖iteratedFDeriv ℝ r' f2 x‖) :=
          mul_max_of_nonneg _ _ (pow_nonneg w_big.property.le _)
    _ ≤ L_in := max_le hB1 hB2

private lemma weighted_const_iteratedFDeriv_bound {X C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {s' : ℕ} {w_big : Pos} {L_in : ℝ} (hL0 : 0 ≤ L_in) (x : X) (c : C) :
    (w_big : ℝ) ^ (s' + 1) * ‖iteratedFDeriv ℝ (s' + 1) (fun _ : X => c) x‖ ≤ L_in := by
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero s'), Pi.zero_apply, norm_zero, mul_zero]
  exact hL0

/-- Low-parameter helper isolating product derivative bounds of `(stem, (row, drow), (s₀ + L_s, α₀ + L_α))`
from nested CLM types inside `cell_halfRadius_pullback_slow_jets`. -/
private lemma prod_raw_slow_deriv_bound {n : ℕ} {Ang Stem RowTy DRowTy Sh : Type*}
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang]
    [NormedAddCommGroup Stem] [NormedSpace ℝ Stem]
    [NormedAddCommGroup RowTy] [NormedSpace ℝ RowTy]
    [NormedAddCommGroup DRowTy] [NormedSpace ℝ DRowTy]
    [NormedAddCommGroup Sh] [NormedSpace ℝ Sh]
    {Q_quad : ℕ} {R_row₂ C_ratio : ℝ} (hC : 0 ≤ C_ratio)
    {O_big : Set (E n)} (opObig : IsOpen O_big)
    {b w_big : Pos} (hbw : (b : ℝ) ≤ (w_big : ℝ))
    {gap : ℝ} (hgap : 0 < gap) (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (stem : Stem) (row : E n → RowTy) (drow : E n → DRowTy)
    (hRowSm : ContDiffOn ℝ ∞ row O_big) (hDRowSm : ContDiffOn ℝ ∞ drow O_big)
    (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
    (hDRowJet : WeightedJetBound Q_quad w_big O_big drow R_row₂)
    (c₀ : E n) {Ω_u : Set (E n × Ang)} (opΩu : IsOpen Ω_u)
    (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
    (s₀ : Sh) (L_s : Ang →L[ℝ] Sh) (α₀ : ℝ) (L_α : Ang →L[ℝ] ℝ)
    (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap) :
    let raw : E n × Ang → (Stem × (RowTy × DRowTy)) × (Sh × ℝ) := fun q =>
      ((stem, (row (c₀ + (b : ℝ) • q.1), drow (c₀ + (b : ℝ) • q.1))), (s₀ + L_s q.2, α₀ + L_α q.2))
    ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u,
      ‖iteratedFDeriv ℝ r' raw q‖ ≤ (max R_row₂ 1 * C_ratio) * gap := by
  intro raw r' hr1 hrQ q hq
  let L_d : ℝ := max R_row₂ 1 * C_ratio
  have hLd0 : 0 ≤ L_d := mul_nonneg (le_trans zero_le_one (le_max_right R_row₂ 1)) hC
  have hCg0 : 0 ≤ C_ratio * gap := mul_nonneg hC hgap.le
  have hMapSm : ContDiffOn ℝ ∞ (fun q' : E n × Ang => c₀ + (b : ℝ) • q'.1) Ω_u :=
    (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn
  have hR1At : ContDiffAt ℝ r' (fun q' : E n × Ang => row (c₀ + (b : ℝ) • q'.1)) q :=
    ((hRowSm.comp hMapSm hMaps).contDiffAt (opΩu.mem_nhds hq)).of_le (by simp)
  have hR2At : ContDiffAt ℝ r' (fun q' : E n × Ang => drow (c₀ + (b : ℝ) • q'.1)) q :=
    ((hDRowSm.comp hMapSm hMaps).contDiffAt (opΩu.mem_nhds hq)).of_le (by simp)
  have hA1At : ContDiffAt ℝ r' (fun q' : E n × Ang => s₀ + L_s q'.2) q :=
    ((contDiff_const (c := s₀)).add ((L_s.contDiff (n := (r' : ℕ∞ω))).comp contDiff_snd)).contDiffAt
  have hA2At : ContDiffAt ℝ r' (fun q' : E n × Ang => α₀ + L_α q'.2) q :=
    ((contDiff_const (c := α₀)).add ((L_α.contDiff (n := (r' : ℕ∞ω))).comp contDiff_snd)).contDiffAt
  have hLdGap0 : 0 ≤ L_d * gap := mul_nonneg hLd0 hgap.le
  have hR1Bd : ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => row (c₀ + (b : ℝ) • q'.1)) q‖ ≤ L_d * gap :=
    (spatial_shift_deriv_bound hr1 hrQ hC hgap opObig hbw hRatioGap c₀ hMaps hq hRowSm hRowJet).trans
      (by dsimp only [L_d]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left R_row₂ 1) hCg0)
  have hR2Bd : ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => drow (c₀ + (b : ℝ) • q'.1)) q‖ ≤ L_d * gap :=
    (spatial_shift_deriv_bound hr1 hrQ hC hgap opObig hbw hRatioGap c₀ hMaps hq hDRowSm hDRowJet).trans
      (by dsimp only [L_d]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left R_row₂ 1) hCg0)
  have hR12Bd := pair_iteratedFDeriv_bound hLdGap0 hR1At hR2At hR1Bd hR2Bd
  have hStemBd : ‖iteratedFDeriv ℝ r' (fun _ : E n × Ang => stem) q‖ ≤ L_d * gap := by
    rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr1), Pi.zero_apply, norm_zero]
    exact hLdGap0
  have hFstBd := pair_iteratedFDeriv_bound hLdGap0 contDiffAt_const (hR1At.prodMk hR2At) hStemBd hR12Bd
  have hA1Bd : ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => s₀ + L_s q'.2) q‖ ≤ L_d * gap :=
    (affine_snd_deriv_bound hr1 hCg0 q s₀ L_s hLsNorm).trans
      (by dsimp only [L_d]; rw [mul_assoc]; exact le_mul_of_one_le_left hCg0 (le_max_right R_row₂ 1))
  have hA2Bd : ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => α₀ + L_α q'.2) q‖ ≤ L_d * gap :=
    (affine_snd_deriv_bound hr1 hCg0 q α₀ L_α hLαNorm).trans
      (by dsimp only [L_d]; rw [mul_assoc]; exact le_mul_of_one_le_left hCg0 (le_max_right R_row₂ 1))
  have hSndBd := pair_iteratedFDeriv_bound hLdGap0 hA1At hA2At hA1Bd hA2Bd
  exact pair_iteratedFDeriv_bound hLdGap0 (contDiffAt_const.prodMk (hR1At.prodMk hR2At)) (hA1At.prodMk hA2At) hFstBd hSndBd

/-- Low-parameter helper isolating `JetBudget` of `(frame x, (stem, (row x, drow x)), (sh, α))`
from nested CLM types inside `cell_halfRadius_groundStress_lip_and_jets`. -/
private lemma prod_rawZ_jetBudget {n : ℕ} {Fr Stem RowTy DRowTy Sh : Type*}
    [NormedAddCommGroup Fr] [NormedSpace ℝ Fr]
    [NormedAddCommGroup Stem] [NormedSpace ℝ Stem]
    [NormedAddCommGroup RowTy] [NormedSpace ℝ RowTy]
    [NormedAddCommGroup DRowTy] [NormedSpace ℝ DRowTy]
    [NormedAddCommGroup Sh] [NormedSpace ℝ Sh]
    {N_ord : ℕ} {O : Set (E n)} (opO : IsOpen O) {w_big : Pos}
    {R_row₂ M_K0 L_col_in : ℝ}
    (hL0 : 0 ≤ L_col_in) (hLMK : M_K0 ≤ L_col_in) (hLR : R_row₂ ≤ L_col_in) (hL2 : 2 ≤ L_col_in)
    (stem : Stem) (sh : Sh) (α : ℝ)
    (frame : E n → Fr) (row : E n → RowTy) (drow : E n → DRowTy)
    (hFrSm : ContDiffOn ℝ ∞ frame O) (hRowSm : ContDiffOn ℝ ∞ row O) (hDRowSm : ContDiffOn ℝ ∞ drow O)
    (hFrJet : WeightedJetBound N_ord w_big O frame 2)
    (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
    (hDRowJet : WeightedJetBound N_ord w_big O drow R_row₂)
    (hZeroBd : ∀ x ∈ O, ‖(frame x, (stem, (row x, drow x)), (sh, α))‖ ≤ M_K0) :
    JetBudget N_ord w_big O O (fun x : E n => (frame x, (stem, (row x, drow x)), (sh, α))) L_col_in := by
  let rawZ : E n → Fr × (Stem × (RowTy × DRowTy)) × (Sh × ℝ) :=
    fun x => (frame x, (stem, (row x, drow x)), (sh, α))
  have hRawSm : ContDiffOn ℝ ∞ rawZ O :=
    hFrSm.prodMk ((contDiffOn_const.prodMk (hRowSm.prodMk hDRowSm)).prodMk contDiffOn_const)
  refine ⟨hRawSm.of_le (by simp), hL0, fun r' hrN x hx => ?_⟩
  cases r' with
  | zero =>
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact (hZeroBd x hx).trans hLMK
  | succ s' =>
    have hFrAt : ContDiffAt ℝ (s' + 1) frame x := (hFrSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp)
    have hRAt : ContDiffAt ℝ (s' + 1) row x := (hRowSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp)
    have hDAt : ContDiffAt ℝ (s' + 1) drow x := (hDRowSm.contDiffAt (opO.mem_nhds hx)).of_le (by simp)
    have hBdF : (w_big : ℝ) ^ (s' + 1) * ‖iteratedFDeriv ℝ (s' + 1) frame x‖ ≤ L_col_in :=
      (hFrJet.2 (s' + 1) hrN x hx).trans hL2
    have hBdR : (w_big : ℝ) ^ (s' + 1) * ‖iteratedFDeriv ℝ (s' + 1) row x‖ ≤ L_col_in :=
      (hRowJet.2 (s' + 1) hrN x hx).trans hLR
    have hBdD : (w_big : ℝ) ^ (s' + 1) * ‖iteratedFDeriv ℝ (s' + 1) drow x‖ ≤ L_col_in :=
      (hDRowJet.2 (s' + 1) hrN x hx).trans hLR
    have hRD := weighted_pair_iteratedFDeriv_bound hRAt hDAt hBdR hBdD
    have hSRD := weighted_pair_iteratedFDeriv_bound contDiffAt_const (hRAt.prodMk hDAt)
      (weighted_const_iteratedFDeriv_bound hL0 x stem) hRD
    have hMid := weighted_pair_iteratedFDeriv_bound (contDiffAt_const.prodMk (hRAt.prodMk hDAt)) contDiffAt_const
      hSRD (weighted_const_iteratedFDeriv_bound hL0 x (sh, α))
    exact weighted_pair_iteratedFDeriv_bound hFrAt ((contDiffAt_const.prodMk (hRAt.prodMk hDAt)).prodMk contDiffAt_const) hBdF hMid

end Helpers

/-! ## Section 2: Half-Radius Cell Slow Pullback Jets & Ground-Stress Column Prices -/

section CellSlowJets

set_option maxHeartbeats 800000 in
/-- **Half-Radius Cell Slow Pullback Jets (`cell_halfRadius_pullback_slow_jets`)**:
Produces pure Stage-A/B `(L_hx, L_slow)` (`1 ≤ L_hx`, `0 ≤ L_slow`) certifying `ContDiffOn ℝ ∞`,
`JetBudget Q_quad 1` (`≤ L_hx`), AND `gap`-scaled positive derivatives (`≤ L_slow * gap`) for
`(H_α, ξ_α)`, `bRight`, and `lLeft` pulled back along `(row, fderiv row)` + affine angular
`(shiftAng, αAng)`! -/
theorem cell_halfRadius_pullback_slow_jets
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {room : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S}
    {packet : A → S →L[ℝ] (E (m + 1) × E N)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (E (m + 1) × E N)}
    {σ : A → S} {sg : A → ℝ} {r : ℝ}
    {law : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B → ∀ d, Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      packet angular σ sg law body r)
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (compact : ∀ x d, IsCompact (body x d))
    (k : T.centers) (Q_quad : ℕ) (R_row₂ C_ratio : ℝ) (hR : 0 ≤ R_row₂) (hC : 0 ≤ C_ratio)
    (Ang : Type*) [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang] :
    let Out := E h
    let Stem := A × (Out →L[ℝ] Out)
    let Raw := Stem × ((S →L[ℝ] Out) × (E n →L[ℝ] S →L[ℝ] Out))
    let anchors := room.core ×ˢ orthogonalOutputActions Out
    let nominal : Stem → Raw := fun z ↦
      (z, (outputOrbitShape (room.shape packet) z, outputOrbitJet (room.jet angular) z))
    let cell := T.cell k
    let src := T.source k.val
    let L_k := body ⟨k.val.val.1, room.subset k.val.property.1⟩ cell.d
    let K_shift : Set (NativeMarkSource 96 cell.d) :=
      (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_k)
    ∃ L_hx L_slow : ℝ, 1 ≤ L_hx ∧ 0 ≤ L_slow ∧
      ∀ (z : anchors), z ∈ T.window k →
      ∀ (stem : Stem) (O_big : Set (E n)) (opObig : IsOpen O_big)
        (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
        (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
        (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
        (row : E n → (S →L[ℝ] Out)) (hRowSm : ContDiffOn ℝ ∞ row O_big)
        (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
        (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
        (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) (nominal z.val) ≤ r / 2)
        (c₀ : E n) (Ω_u : Set (E n × Ang)) (opΩu : IsOpen Ω_u)
        (hMaps : MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big)
        (s₀ : NativeMarkSource 96 cell.d) (L_s : Ang →L[ℝ] NativeMarkSource 96 cell.d)
        (α₀ : ℝ) (L_α : Ang →L[ℝ] ℝ)
        (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
        (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ K_shift)
        (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
        let pt (q : E n × Ang) :=
          let wq : Raw := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
          (wq, cell.sectionPoint wq + (s₀ + L_s q.2))
        let H_q (q : E n × Ang) := (α₀ + L_α q.2) • cell.hessian (pt q)
        let ξ_q (q : E n × Ang) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
        let hx_q (q : E n × Ang) : HessVec n × StrongDual ℝ (E n) :=
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
        (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
          ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
        (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
          ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
        (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
          JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
          ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap) := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k K_shift
  let _ : NormedAddCommGroup (Out →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (S →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : ProperSpace (Out →L[ℝ] Out) := FiniteDimensional.proper ℝ (Out →L[ℝ] Out)
  let _ : ProperSpace Stem := prod_properSpace
  let _ : ProperSpace (S →L[ℝ] Out) := FiniteDimensional.proper ℝ (S →L[ℝ] Out)
  let _ : ProperSpace (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    FiniteDimensional.proper ℝ (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
  let _ : ProperSpace ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)) := prod_properSpace
  let _ : ProperSpace Raw := prod_properSpace
  have hdist_raw (a b : Raw) : dist a b = ‖a - b‖ := by
    rcases a with ⟨⟨a1, a2⟩, a3, a4⟩
    rcases b with ⟨⟨b1, b2⟩, b3, b4⟩
    change dist ((a1, a2), (a3, a4)) ((b1, b2), (b3, b4)) = ‖((a1, a2), (a3, a4)) - ((b1, b2), (b3, b4))‖
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  have hr : 0 < r := T.positive
  obtain ⟨_, _, hscale_r, _, hOpenGuard, hsm_guard, _⟩ := T.paid k
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let x_k : B := ⟨k.val.val.1, room.subset k.val.property.1⟩
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ S _ Out).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ S Out Out).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have hcomp_img : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N := Out))).image_of_continuousOn cn
  let family : Set Raw := (fun z : anchors ↦ nominal z.val) '' T.window k
  have hincl : family ⊆ nominal '' anchors := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.val, z.property, rfl⟩
  have hwf : ∀ v ∈ family, ∀ w : Raw, dist w v ≤ r →
      cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro _ ⟨z, hz, rfl⟩ w hw
    have ds : dist w.1 z.val ≤ r := (le_max_left _ _).trans hw
    have dc : ‖w.2.1 - outputOrbitShape (room.shape packet) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    have dj : ‖w.2.2 - outputOrbitJet (room.jet angular) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (σ z.val.1)
      (by simpa only [sub_self, norm_zero] using hr.le) (sg z.val.1)
      (by simpa only [sub_self, abs_zero] using hr.le)).1
  let sumTube : Set Raw :=
    (fun p : Raw × Raw ↦ p.1 + p.2) '' ((closure family) ×ˢ Metric.closedBall (0 : Raw) (r / 2))
  have hcl_comp : IsCompact (closure family) :=
    hcomp_img.of_isClosed_subset isClosed_closure (closure_minimal hincl hcomp_img.isClosed)
  have hsum_comp : IsCompact sumTube :=
    (hcl_comp.prod (isCompact_closedBall (0 : Raw) (r / 2))).image (continuous_fst.add continuous_snd)
  let openTube : Set Raw := ⋃ v ∈ family, Metric.ball v r
  have hOpenTube : IsOpen openTube := isOpen_biUnion fun _ _ => isOpen_ball
  have hSumOpenTube : sumTube ⊆ openTube := by
    rintro w ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    have hu_le : ‖u‖ ≤ r / 2 := by
      have h1 : dist u 0 ≤ r / 2 := Metric.mem_closedBall.mp hu; rwa [hdist_raw, sub_zero] at h1
    have hdx : dist (x + u) x ≤ r / 2 := by rw [hdist_raw, add_sub_cancel_left]; exact hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact mem_biUnion hv (Metric.mem_ball.mpr ((dist_triangle _ x _).trans_lt (by linarith)))
  have hOpenWorks : ∀ w ∈ openTube, cell.works j met eb src (law x_k cell.d) L_k w := by
    intro w hw; obtain ⟨v, hv, hball⟩ := mem_iUnion₂.mp hw; exact hwf v hv w (Metric.mem_ball.mp hball).le
  have hsum_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2) :
      w ∈ sumTube := by
    refine ⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hdist_raw, sub_zero, ← hdist_raw]; exact hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  have hSecSm : ContDiffOn ℝ ∞ cell.sectionPoint openTube :=
    fun w hw => (hOpenWorks w hw).2.1.contDiffWithinAt
  let P_cell := Raw × (NativeMarkSource 96 cell.d × ℝ)
  let K_cell : Set P_cell := sumTube ×ˢ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2))
  have hKshift_comp : IsCompact K_shift :=
    (isCompact_Icc.prod (compact x_k cell.d)).image (continuous_fst.smul continuous_snd)
  have hKcell_comp : IsCompact K_cell := hsum_comp.prod (hKshift_comp.prod isCompact_Icc)
  let Φ_cell : P_cell → Raw × NativeMarkSource 96 cell.d := fun q => (q.1, cell.sectionPoint q.1 + q.2.1)
  let W_cell : Set P_cell := {q : P_cell | q.1 ∈ openTube ∧ Φ_cell q ∈ cell.guard ∧ 0 < q.2.2}
  have hΦSm : ContDiffOn ℝ ∞ Φ_cell (openTube ×ˢ Set.univ) :=
    contDiffOn_fst.prodMk ((hSecSm.comp contDiffOn_fst (fun _ h => h.1)).add
      (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hWcellOp : IsOpen W_cell := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hqU, hqG, hqα⟩
    have hUmem : openTube ×ˢ Set.univ ∈ 𝓝 q := (hOpenTube.prod isOpen_univ).mem_nhds ⟨hqU, mem_univ _⟩
    have hΦcont : ContinuousAt Φ_cell q := (hΦSm.contDiffAt hUmem).continuousAt
    have hGmem : Φ_cell ⁻¹' cell.guard ∈ 𝓝 q := hΦcont.preimage_mem_nhds (hOpenGuard.mem_nhds hqG)
    have hαmem : {p : P_cell | 0 < p.2.2} ∈ 𝓝 q :=
      (isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)).mem_nhds hqα
    exact Filter.mem_of_superset (inter_mem hUmem (inter_mem hGmem hαmem)) fun p hp => ⟨hp.1.1, hp.2.1, hp.2.2⟩
  have hKW : K_cell ⊆ W_cell := by
    rintro ⟨w, sh, α⟩ ⟨hw, ⟨⟨sc, t⟩, ⟨hsc, ht⟩, rfl⟩, hα⟩
    refine ⟨hSumOpenTube hw, ?_, zero_lt_one.trans_le hα.1⟩
    change (w, cell.sectionPoint w + sc • t) ∈ cell.guard
    rcases eq_or_lt_of_le hsc.1 with h0 | hpos
    · have h0' : sc = 0 := h0.symm
      simpa only [h0', zero_smul, add_zero] using (hOpenWorks w (hSumOpenTube hw)).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hOpenWorks w (hSumOpenTube hw)
      exact (hfiber sc hpos (hsc.2.trans ((half_le_self hr.le).trans hscale_r))).1 ht
  have hΦSmW : ContDiffOn ℝ ∞ Φ_cell W_cell := hΦSm.mono fun _ h => ⟨h.1, mem_univ _⟩
  -- Smooth cell observables on `W_cell`
  let g_hx : P_cell → HessVec n × StrongDual ℝ (E n) := fun q =>
    (WithLp.toLp 2 (fun rc : Fin n × Fin n => (q.2.2 • cell.hessian (Φ_cell q)) rc.1 rc.2),
     q.2.2 • src.chart (1, cell.angle (Φ_cell q)))
  have hghxSm : ContDiffOn ℝ ∞ g_hx W_cell := by
    have hαSm : ContDiffOn ℝ ∞ (fun q : P_cell => q.2.2) W_cell := (contDiff_snd.comp contDiff_snd).contDiffOn
    have hHsm : ContDiffOn ℝ ∞ (fun q : P_cell => cell.hessian (Φ_cell q)) W_cell :=
      hsm_guard.2.2.1.comp hΦSmW fun _ h => h.2.1
    let matToHessVec : Matrix (Fin n) (Fin n) ℂ →L[ℝ] HessVec n :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => WithLp.toLp 2 (fun rc : Fin n × Fin n => M rc.1 rc.2)
          map_add' := fun _ _ => by ext rc; rfl
          map_smul' := fun _ _ => by ext rc; rfl }
    have hHvec : ContDiffOn ℝ ∞ (fun q : P_cell =>
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => (q.2.2 • cell.hessian (Φ_cell q)) rc.1 rc.2) : HessVec n)) W_cell :=
      matToHessVec.contDiff.comp_contDiffOn (hαSm.smul hHsm)
    have hξ0 : ContDiffOn ℝ ∞ (fun q : P_cell => src.chart ((1 : ℝ), cell.angle (Φ_cell q))) W_cell := by
      let chartCLM := src.chart.toContinuousLinearMap
      change ContDiffOn ℝ ∞ (fun q : P_cell => chartCLM ((1 : ℝ), cell.angle (Φ_cell q))) W_cell
      exact chartCLM.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := (1 : ℝ))).prodMk (hsm_guard.2.2.2.comp hΦSmW fun _ h => h.2.1))
    have hξsm : ContDiffOn ℝ ∞ (fun q : P_cell => q.2.2 • src.chart (1, cell.angle (Φ_cell q))) W_cell :=
      hαSm.smul hξ0
    exact hHvec.prodMk hξsm
  have hgBrSm (a : Fin 2) : ContDiffOn ℝ ∞ (fun q : P_cell => cell.right (Φ_cell q) a) W_cell :=
    (hsm_guard.1 a).comp hΦSmW fun _ h => h.2.1
  have hgLlSm (a : Fin 2) : ContDiffOn ℝ ∞ (fun q : P_cell => cell.left (Φ_cell q) a) W_cell :=
    (hsm_guard.2.1 a).comp hΦSmW fun _ h => h.2.1
  -- Compact bound `M_K` for `‖q‖` on `K_cell`
  obtain ⟨M_K0, hMK0⟩ := hKcell_comp.exists_bound_of_continuousOn (continuousOn_id (s := K_cell))
  let M_K : ℝ := max 0 M_K0
  let L_d : ℝ := max R_row₂ 1 * C_ratio
  let L_in : ℝ := max 1 (max M_K L_d)
  have hLin1 : 1 ≤ L_in := le_max_left 1 _
  have hLd0 : 0 ≤ L_d := by dsimp only [L_d]; positivity
  obtain ⟨M_hx, D_hx, hMhx1, hDhx0, hSpecHx⟩ :=
    slow_compact_pullback (E_dom := E n × Ang) Q_quad hWcellOp hKcell_comp hKW g_hx hghxSm L_in L_d hLin1 hLd0
  choose M_br D_br hMbr1 hDbr0 hSpecBr using fun a : Fin 2 =>
    slow_compact_pullback (E_dom := E n × Ang) Q_quad hWcellOp hKcell_comp hKW _ (hgBrSm a) L_in L_d hLin1 hLd0
  choose M_ll D_ll hMll1 hDll0 hSpecLl using fun a : Fin 2 =>
    slow_compact_pullback (E_dom := E n × Ang) Q_quad hWcellOp hKcell_comp hKW _ (hgLlSm a) L_in L_d hLin1 hLd0
  let L_hx : ℝ := max M_hx (max (max (M_br 0) (M_br 1)) (max (M_ll 0) (M_ll 1)))
  let L_slow : ℝ := max D_hx (max (max (D_br 0) (D_br 1)) (max (D_ll 0) (D_ll 1)))
  refine ⟨L_hx, L_slow, hMhx1.trans (le_max_left _ _), hDhx0.trans (le_max_left _ _), ?_⟩
  intro z hz stem O_big opObig b w_big hbw gap hgap hgap1 hRatioGap row hRowSm hRowJet hRowDerivJet
    hInTube c₀ Ω_u opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm hShiftMem hαMem pt H_q ξ_q hx_q
  let raw : E n × Ang → P_cell := fun q =>
    ((stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1))), (s₀ + L_s q.2, α₀ + L_α q.2))
  have hRawK : MapsTo raw Ω_u K_cell := fun q hq =>
    ⟨hsum_mem z hz _ (hInTube _ (hMaps hq)), hShiftMem q hq, hαMem q hq⟩
  have hRawW : MapsTo raw Ω_u W_cell := fun q hq => hKW (hRawK hq)
  have hRawSm : ContDiffOn ℝ ∞ raw Ω_u := by
    have hMapSm : ContDiffOn ℝ ∞ (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u :=
      (contDiff_const.add (contDiff_fst.const_smul (b : ℝ))).contDiffOn
    have hR1 : ContDiffOn ℝ ∞ (fun q : E n × Ang => row (c₀ + (b : ℝ) • q.1)) Ω_u := hRowSm.comp hMapSm hMaps
    have hR2 : ContDiffOn ℝ ∞ (fun q : E n × Ang => fderiv ℝ row (c₀ + (b : ℝ) • q.1)) Ω_u :=
      (hRowSm.fderiv_of_isOpen opObig (m := ∞) (by simp)).comp hMapSm hMaps
    have hA1 : ContDiffOn ℝ ∞ (fun q : E n × Ang => s₀ + L_s q.2) Ω_u :=
      (contDiff_const.add (L_s.contDiff.comp contDiff_snd)).contDiffOn
    have hA2 : ContDiffOn ℝ ∞ (fun q : E n × Ang => α₀ + L_α q.2) Ω_u :=
      (contDiff_const.add (L_α.contDiff.comp contDiff_snd)).contDiffOn
    exact (contDiffOn_const.prodMk (hR1.prodMk hR2)).prodMk (hA1.prodMk hA2)
  -- Compute positive-order derivatives `1 ≤ r' ≤ Q_quad` of `raw` via low-parameter `prod_raw_slow_deriv_bound`!
  have hRawSlow : ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' raw q‖ ≤ L_d * gap :=
    prod_raw_slow_deriv_bound hC opObig hbw hgap hRatioGap stem row (fderiv ℝ row)
      hRowSm (hRowSm.fderiv_of_isOpen opObig (m := ∞) (by simp)) hRowJet hRowDerivJet
      c₀ opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm
  have hRawJet : JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u raw L_in := by
    refine ⟨hRawSm.of_le (by simp), zero_le_one.trans hLin1, fun r' hrQ q hq => ?_⟩
    rw [one_pow, one_mul]
    cases r' with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ((hMK0 (raw q) (hRawK hq)).trans (le_max_right 0 M_K0)).trans ((le_max_left M_K L_d).trans (le_max_right 1 _))
    | succ s' =>
      exact ((hRawSlow (s' + 1) (Nat.succ_pos _) hrQ q hq).trans (mul_le_of_le_one_right hLd0 hgap1)).trans
        ((le_max_right M_K L_d).trans (le_max_right 1 _))
  obtain ⟨hHxSm, hHxJb, hHxSl⟩ := hSpecHx opΩu hgap raw hRawSm hRawW hRawK hRawJet hRawSlow
  refine ⟨⟨hHxSm, jetBudget_increase hHxJb (le_max_left _ _),
      fun r' hr1 hrQ q hq => (hHxSl r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgap.le)⟩,
    fun a => ?_, fun a => ?_⟩
  · obtain ⟨hSm, hJb, hSl⟩ := hSpecBr a opΩu hgap raw hRawSm hRawW hRawK hRawJet hRawSlow
    have hMle : M_br a ≤ L_hx := match a with
      | ⟨0, _⟩ => (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      | ⟨1, _⟩ => (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hDle : D_br a ≤ L_slow := match a with
      | ⟨0, _⟩ => (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      | ⟨1, _⟩ => (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨hSm, jetBudget_increase hJb hMle, fun r' hr1 hrQ q hq => (hSl r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right hDle hgap.le)⟩
  · obtain ⟨hSm, hJb, hSl⟩ := hSpecLl a opΩu hgap raw hRawSm hRawW hRawK hRawJet hRawSlow
    have hMle : M_ll a ≤ L_hx := match a with
      | ⟨0, _⟩ => (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      | ⟨1, _⟩ => (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hDle : D_ll a ≤ L_slow := match a with
      | ⟨0, _⟩ => (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      | ⟨1, _⟩ => (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨hSm, jetBudget_increase hJb hMle, fun r' hr1 hrQ q hq => (hSl r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right hDle hgap.le)⟩

set_option maxHeartbeats 800000 in
/-- **Half-Radius Ground-Stress Column Oscillation & Spatial Jets (`cell_halfRadius_groundStress_lip_and_jets`)**:
Produces pure Stage-A/B `(C_osc, B_raw_col)` on `domI × closedBall (0 : E h →L[ℝ] E (criticalDim n)) 2`
certifying BOTH:
1. `C_osc`-Lipschitzness of `rawGroundColumn` in `(shift, α)` (driving sub-ball vs full-ball average
   closeness `≤ 2 * C_osc * (2 * a_scale)`), AND
2. Uniform `WeightedJetBound N_ord w_big O` bound `B_raw_col` in `z` for fixed `(shift, α)`! -/
theorem cell_halfRadius_groundStress_lip_and_jets
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {room : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} (hmet_pos : ∀ w : S, w ≠ 0 → 0 < met w w)
    {packet : A → S →L[ℝ] (E (m + 1) × E N)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (E (m + 1) × E N)}
    {σ : A → S} {sg : A → ℝ} {r : ℝ}
    {law : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B → ∀ d, Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      packet angular σ sg law body r)
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (compact : ∀ x d, IsCompact (body x d))
    (k : T.centers) (I_row R_row₂ : ℝ) (hI : 0 ≤ I_row) (hR : 0 ≤ R_row₂) (N_ord : ℕ) :
    let Out := E h
    let Stem := A × (Out →L[ℝ] Out)
    let Raw := Stem × ((S →L[ℝ] Out) × (E n →L[ℝ] S →L[ℝ] Out))
    let anchors := room.core ×ˢ orthogonalOutputActions Out
    let nominal : Stem → Raw := fun z ↦
      (z, (outputOrbitShape (room.shape packet) z, outputOrbitJet (room.jet angular) z))
    let cell := T.cell k
    let src := T.source k.val
    let L_k := body ⟨k.val.val.1, room.subset k.val.property.1⟩ cell.d
    let K_shift : Set (NativeMarkSource 96 cell.d) :=
      (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_k)
    ∃ C_osc B_raw_col : ℝ, 0 ≤ C_osc ∧ 0 ≤ B_raw_col ∧
      (∀ z : anchors, z ∈ T.window k →
        ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
          ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
            let p₁ := (w, cell.sectionPoint w + sh₁)
            let p₂ := (w, cell.sectionPoint w + sh₂)
            ‖rawGroundColumn j met F_fr w.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
             rawGroundColumn j met F_fr w.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
              C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
      (∀ z : anchors, z ∈ T.window k →
        ∀ (stem : Stem) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
          (row : E n → (S →L[ℝ] Out)) (frame : E n → (Out →L[ℝ] E (criticalDim n)))
          (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
          (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
          (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
          (hFrJet : WeightedJetBound N_ord w_big O frame 2)
          (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) (nominal z.val) ≤ r / 2)
          (hInv : ∀ x ∈ O, ∃ R_inv : Out →L[ℝ] S, (row x).comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row),
          let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ S :=
            let wx : Raw := (stem, (row x, fderiv ℝ row x))
            let px := (wx, cell.sectionPoint wx + sh)
            rawGroundColumn j met (frame x) (row x) (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
          (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
            IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
            ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
          ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col) := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k K_shift
  let _ : NormedAddCommGroup (Out →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (S →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (Out →L[ℝ] E (criticalDim n)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : ProperSpace (Out →L[ℝ] Out) := FiniteDimensional.proper ℝ (Out →L[ℝ] Out)
  let _ : ProperSpace Stem := prod_properSpace
  let _ : ProperSpace (S →L[ℝ] Out) := FiniteDimensional.proper ℝ (S →L[ℝ] Out)
  let _ : ProperSpace (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    FiniteDimensional.proper ℝ (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
  let _ : ProperSpace ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)) := prod_properSpace
  let _ : ProperSpace Raw := prod_properSpace
  let _ : ProperSpace (Out →L[ℝ] E (criticalDim n)) :=
    FiniteDimensional.proper ℝ (Out →L[ℝ] E (criticalDim n))
  have hdist_raw (a b : Raw) : dist a b = ‖a - b‖ := by
    rcases a with ⟨⟨a1, a2⟩, a3, a4⟩
    rcases b with ⟨⟨b1, b2⟩, b3, b4⟩
    change dist ((a1, a2), (a3, a4)) ((b1, b2), (b3, b4)) = ‖((a1, a2), (a3, a4)) - ((b1, b2), (b3, b4))‖
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  have hr : 0 < r := T.positive
  obtain ⟨_, _, hscale_r, _, hOpenGuard, hsm_guard, _⟩ := T.paid k
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let x_k : B := ⟨k.val.val.1, room.subset k.val.property.1⟩
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ S _ Out).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ S Out Out).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have hcomp_img : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N := Out))).image_of_continuousOn cn
  let family : Set Raw := (fun z : anchors ↦ nominal z.val) '' T.window k
  have hincl : family ⊆ nominal '' anchors := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.val, z.property, rfl⟩
  have hwf : ∀ v ∈ family, ∀ w : Raw, dist w v ≤ r →
      cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro _ ⟨z, hz, rfl⟩ w hw
    have ds : dist w.1 z.val ≤ r := (le_max_left _ _).trans hw
    have dc : ‖w.2.1 - outputOrbitShape (room.shape packet) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    have dj : ‖w.2.2 - outputOrbitJet (room.jet angular) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (σ z.val.1)
      (by simpa only [sub_self, norm_zero] using hr.le) (sg z.val.1)
      (by simpa only [sub_self, abs_zero] using hr.le)).1
  let sumTube : Set Raw :=
    (fun p : Raw × Raw ↦ p.1 + p.2) '' ((closure family) ×ˢ Metric.closedBall (0 : Raw) (r / 2))
  have hcl_comp : IsCompact (closure family) :=
    hcomp_img.of_isClosed_subset isClosed_closure (closure_minimal hincl hcomp_img.isClosed)
  have hsum_comp : IsCompact sumTube :=
    (hcl_comp.prod (isCompact_closedBall (0 : Raw) (r / 2))).image (continuous_fst.add continuous_snd)
  let openTube : Set Raw := ⋃ v ∈ family, Metric.ball v r
  have hOpenTube : IsOpen openTube := isOpen_biUnion fun _ _ => isOpen_ball
  have hSumOpenTube : sumTube ⊆ openTube := by
    rintro w ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    have hu_le : ‖u‖ ≤ r / 2 := by
      have h1 : dist u 0 ≤ r / 2 := Metric.mem_closedBall.mp hu; rwa [hdist_raw, sub_zero] at h1
    have hdx : dist (x + u) x ≤ r / 2 := by rw [hdist_raw, add_sub_cancel_left]; exact hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact mem_biUnion hv (Metric.mem_ball.mpr ((dist_triangle _ x _).trans_lt (by linarith)))
  have hOpenWorks : ∀ w ∈ openTube, cell.works j met eb src (law x_k cell.d) L_k w := by
    intro w hw; obtain ⟨v, hv, hball⟩ := mem_iUnion₂.mp hw; exact hwf v hv w (Metric.mem_ball.mp hball).le
  have hsum_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2) :
      w ∈ sumTube := by
    refine ⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hdist_raw, sub_zero, ← hdist_raw]; exact hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  let invSet : Set Raw :=
    {w : Raw | ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row}
  let tube : Set Raw := sumTube ∩ invSet
  have htube_comp : IsCompact tube :=
    hsum_comp.inter_right ((isClosed_hasBoundedRightInverse (S := S) (Out := Out) I_row).preimage
      (continuous_fst.comp continuous_snd))
  have htube_onto : ∀ C ∈ (fun w : Raw => w.2.1) '' tube, Function.Surjective C := by
    rintro _ ⟨w, ⟨_, R_inv, hcomp, _⟩, rfl⟩ y
    refine ⟨R_inv y, ?_⟩
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Out →L[ℝ] Out => L y) hcomp
  obtain ⟨U_surj, hUsurjOp, hTubeSurj, hUsurjOnto⟩ := exists_open_surjective_nbhd htube_onto
  have hSecSm : ContDiffOn ℝ ∞ cell.sectionPoint openTube :=
    fun w hw => (hOpenWorks w hw).2.1.contDiffWithinAt
  let P_col := (Out →L[ℝ] E (criticalDim n)) × (Raw × (NativeMarkSource 96 cell.d × ℝ))
  let K_col : Set P_col :=
    Metric.closedBall (0 : Out →L[ℝ] E (criticalDim n)) 2 ×ˢ (tube ×ˢ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)))
  have hKshift_comp : IsCompact K_shift :=
    (isCompact_Icc.prod (compact x_k cell.d)).image (continuous_fst.smul continuous_snd)
  have hKcol_comp : IsCompact K_col :=
    (isCompact_closedBall _ 2).prod (htube_comp.prod (hKshift_comp.prod isCompact_Icc))
  let Φ_col : P_col → Raw × NativeMarkSource 96 cell.d := fun q => (q.2.1, cell.sectionPoint q.2.1 + q.2.2.1)
  let W_col : Set P_col :=
    {q : P_col | q.2.1 ∈ openTube ∧ q.2.1.2.1 ∈ U_surj ∧ Φ_col q ∈ cell.guard ∧ 0 < q.2.2.2}
  have hΦSm : ContDiffOn ℝ ∞ Φ_col {q : P_col | q.2.1 ∈ openTube} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((hSecSm.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ h => h)).add
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
  have hWcolOp : IsOpen W_col := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨h1, h2, h3, h4⟩
    have hm1 : {p : P_col | p.2.1 ∈ openTube} ∈ 𝓝 q :=
      (hOpenTube.preimage (continuous_fst.comp continuous_snd)).mem_nhds h1
    have hm2 : {p : P_col | p.2.1.2.1 ∈ U_surj} ∈ 𝓝 q :=
      (hUsurjOp.preimage (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))).mem_nhds h2
    have hm3 : Φ_col ⁻¹' cell.guard ∈ 𝓝 q :=
      (hΦSm.contDiffAt hm1).continuousAt.preimage_mem_nhds (hOpenGuard.mem_nhds h3)
    have hm4 : {p : P_col | 0 < p.2.2.2} ∈ 𝓝 q :=
      (isOpen_Ioi.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))).mem_nhds h4
    exact Filter.mem_of_superset (inter_mem hm1 (inter_mem hm2 (inter_mem hm3 hm4)))
      fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hKW : K_col ⊆ W_col := by
    rintro ⟨F_fr, w, sh, α⟩ ⟨_, ⟨hwSum, hwInv⟩, ⟨⟨sc, t⟩, ⟨hsc, ht⟩, rfl⟩, hα⟩
    refine ⟨hSumOpenTube hwSum, hTubeSurj ⟨w, ⟨hwSum, hwInv⟩, rfl⟩, ?_, zero_lt_one.trans_le hα.1⟩
    change (w, cell.sectionPoint w + sc • t) ∈ cell.guard
    rcases eq_or_lt_of_le hsc.1 with h0 | hpos
    · have h0' : sc = 0 := h0.symm
      simpa only [h0', zero_smul, add_zero] using (hOpenWorks w (hSumOpenTube hwSum)).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hOpenWorks w (hSumOpenTube hwSum)
      exact (hfiber sc hpos (hsc.2.trans ((half_le_self hr.le).trans hscale_r))).1 ht
  -- `g_col : P_col → StrongDual ℝ S` is `C^∞` on `W_col`!
  let g_col : P_col → StrongDual ℝ S := fun q =>
    rawGroundColumn j met q.1 q.2.1.2.1 (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))
      (cell.right (Φ_col q)) (q.2.2.2 • cell.hessian (Φ_col q))
  have hgColSm : ContDiffOn ℝ ∞ g_col W_col := by
    have hΦSmW : ContDiffOn ℝ ∞ Φ_col W_col := hΦSm.mono fun _ h => h.1
    have hαSm : ContDiffOn ℝ ∞ (fun q : P_col => q.2.2.2) W_col :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hξ0 : ContDiffOn ℝ ∞ (fun q : P_col => src.chart ((1 : ℝ), cell.angle (Φ_col q))) W_col := by
      let chartCLM := src.chart.toContinuousLinearMap
      change ContDiffOn ℝ ∞ (fun q : P_col => chartCLM ((1 : ℝ), cell.angle (Φ_col q))) W_col
      exact chartCLM.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := (1 : ℝ))).prodMk (hsm_guard.2.2.2.comp hΦSmW fun _ h => h.2.2.1))
    have hξSm : ContDiffOn ℝ ∞ (fun q : P_col => q.2.2.2 • src.chart (1, cell.angle (Φ_col q))) W_col :=
      hαSm.smul hξ0
    have hBrSm (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : P_col => cell.right (Φ_col q) i) W_col :=
      (hsm_guard.1 i).comp hΦSmW fun _ h => h.2.2.1
    have hHsm : ContDiffOn ℝ ∞ (fun q : P_col => q.2.2.2 • cell.hessian (Φ_col q)) W_col :=
      hαSm.smul (hsm_guard.2.2.1.comp hΦSmW fun _ h => h.2.2.1)
    have hMassSm : ContDiffOn ℝ ∞ (fun q : P_col =>
        nativeGaussianMass (markHessianForm (q.2.2.2 • cell.hessian (Φ_col q))
          (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)) W_col := by
      let entryCLM (i l : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M i l
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      refine nativeHessian_standard_mass_smoothOn W_col (fun q => q.2.2.2 • cell.hessian (Φ_col q))
        (fun i l => (entryCLM i l).contDiff.comp_contDiffOn hHsm)
        (fun q hq => ?_) (fun q hq => ?_)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hOpenWorks q.2.1 hq.1
        ext i l
        have hSym := congrFun (congrFun (hphys (Φ_col q) hq.2.2.1).1.2.2.1 i) l
        simpa only [Matrix.transpose_apply, Matrix.smul_apply] using congrArg (q.2.2.2 • ·) hSym
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hOpenWorks q.2.1 hq.1
        exact phaseImaginaryWeight_smul_posDef (hphys (Φ_col q) hq.2.2.1).1.2.2.2.2.1 hq.2.2.2
    have hRinvSm : ContDiffOn ℝ ∞ (fun q : P_col => metricRowRightInverse met q.2.1.2.1) W_col := by
      intro q hq
      have hCsm : ContDiffAt ℝ ∞ (fun p : P_col => p.2.1.2.1) q :=
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
      exact ((metricRowRightInverse_smooth met hmet_pos q.2.1.2.1 (hUsurjOnto _ hq.2.1)).comp q hCsm).contDiffWithinAt
    have hGvSm (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : P_col =>
        q.1 ((InnerProductSpace.toDual ℝ Out).symm
          (metricRowCoefficient met q.2.1.2.1 (mixedStressCovector j (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))
            (cell.right (Φ_col q) i))))) W_col := by
      have hMix : ContDiffOn ℝ ∞ (fun q : P_col =>
          mixedStressCovector j (q.2.2.2 • src.chart (1, cell.angle (Φ_col q))) (cell.right (Φ_col q) i)) W_col :=
        hξSm.clm_comp ((contractionKernelCovectorOperator j.toLinearMap).contDiff.comp_contDiffOn (hBrSm i))
      have hCoeff : ContDiffOn ℝ ∞ (fun q : P_col =>
          metricRowCoefficient met q.2.1.2.1 (mixedStressCovector j (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))
            (cell.right (Φ_col q) i))) W_col :=
        hMix.clm_comp hRinvSm
      exact contDiffOn_fst.clm_apply
        ((InnerProductSpace.toDual ℝ Out).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hCoeff)
    have hNormSqSm (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : P_col =>
        ‖q.1 ((InnerProductSpace.toDual ℝ Out).symm
          (metricRowCoefficient met q.2.1.2.1 (mixedStressCovector j (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))
            (cell.right (Φ_col q) i))))‖ ^ 2) W_col := by
      simpa only [real_inner_self_eq_norm_sq] using (hGvSm i).inner ℝ (hGvSm i)
    have hMixSq : ContDiffOn ℝ ∞ (fun q : P_col =>
        mixedStressCovector j (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))
          (q.2.2.2 • src.chart (1, cell.angle (Φ_col q)))) W_col :=
      hξSm.clm_comp ((contractionKernelCovectorOperator j.toLinearMap).contDiff.comp_contDiffOn hξSm)
    exact ((hMassSm.mul contDiffOn_const).mul ((hNormSqSm 0).add (hNormSqSm 1))).smul hMixSq
  -- Part 1: Compact `C¹` Lipschitz constant `C_osc` on `K_col`
  obtain ⟨L_lip, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcol_comp fun q hq => by
    have h1 : ContDiffAt ℝ 1 g_col q := (hgColSm.contDiffAt (hWcolOp.mem_nhds (hKW hq))).of_le (by simp)
    obtain ⟨L₀, t₀, ht₀, hL₀⟩ := h1.exists_lipschitzOnWith
    exact ⟨L₀, t₀, mem_nhdsWithin_of_mem_nhds ht₀, hL₀⟩
  -- Part 2: Compact pullback `WeightedJetBound` constant `B_raw_col` on `K_col`
  obtain ⟨M_K0, hMK0⟩ := hKcol_comp.exists_bound_of_continuousOn (continuousOn_id (s := K_col))
  let L_col_in : ℝ := max 1 (max (max 0 M_K0) (max R_row₂ 2))
  obtain ⟨B_raw_col, hBraw0, hSpecCol⟩ :=
    exists_compact_pullback_jetBudget (E_dom := E n) N_ord hWcolOp hKcol_comp hKW g_col hgColSm L_col_in (le_max_left 1 _)
  refine ⟨(L_lip : ℝ), B_raw_col, L_lip.coe_nonneg, hBraw0, ?_, ?_⟩
  · intro z hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂ p₁ p₂
    have hq₁ : (F_fr, w, sh₁, α₁) ∈ K_col := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hFr, ⟨hsum_mem z hz w hw, hinv⟩, hsh₁, hα₁⟩
    have hq₂ : (F_fr, w, sh₂, α₂) ∈ K_col := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hFr, ⟨hsum_mem z hz w hw, hinv⟩, hsh₂, hα₂⟩
    have hd := hLip.dist_le_mul _ hq₁ _ hq₂
    rw [dist_eq_norm] at hd
    have hDistEq : dist (F_fr, w, sh₁, α₁) (F_fr, w, sh₂, α₂) ≤ dist sh₁ sh₂ + |α₁ - α₂| := by
      rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self, Prod.dist_eq, Real.dist_eq]
      exact max_le (by positivity) (max_le (by positivity) (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left dist_nonneg)))
    exact hd.trans (mul_le_mul_of_nonneg_left hDistEq L_lip.coe_nonneg)
  · intro z hz stem O opO w_big row frame hRowSm hFrSm hRowJet hRowDerivJet hFrJet hInTube hInv colAt
    constructor
    · let pullJ : (NativeMarkSource 96 cell.d × ℝ) × E n → P_col := fun q =>
        (frame q.2, (stem, (row q.2, fderiv ℝ row q.2)), q.1)
      have hPullSm : ContDiffOn ℝ ∞ pullJ (Set.univ ×ˢ O) :=
        (hFrSm.comp contDiffOn_snd (fun _ h => h.2)).prodMk
          ((contDiffOn_const.prodMk ((hRowSm.comp contDiffOn_snd (fun _ h => h.2)).prodMk
            ((hRowSm.fderiv_of_isOpen opO (m := ∞) (by simp)).comp contDiffOn_snd (fun _ h => h.2)))).prodMk contDiffOn_fst)
      let W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n) := {q | q.2 ∈ O ∧ pullJ q ∈ W_col}
      have hOpenWj : IsOpen W_j := by
        rw [isOpen_iff_mem_nhds]
        rintro q ⟨hqO, hqW⟩
        have hUO : Set.univ ×ˢ O ∈ 𝓝 q := (isOpen_univ.prod opO).mem_nhds ⟨mem_univ _, hqO⟩
        have hUW : pullJ ⁻¹' W_col ∈ 𝓝 q := (hPullSm.contDiffAt hUO).continuousAt.preimage_mem_nhds (hWcolOp.mem_nhds hqW)
        exact Filter.mem_of_superset (inter_mem hUO hUW) fun p hp => ⟨hp.1.2, hp.2⟩
      have hSubWj : (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j := by
        rintro ⟨⟨sh, α⟩, x⟩ ⟨⟨hsh, hα⟩, hx⟩
        have hFr0 : ‖frame x‖ ≤ 2 := by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hFrJet.2 0 (Nat.zero_le N_ord) x hx
        exact ⟨hx, hKW ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hFr0,
          ⟨hsum_mem z hz _ (hInTube x hx), hInv x hx⟩, hsh, hα⟩⟩
      have hEqPull : (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) = g_col ∘ pullJ :=
        funext fun _ => rfl
      rw [hEqPull]
      exact ⟨W_j, hOpenWj, hSubWj, hgColSm.comp (hPullSm.mono fun _ h => ⟨mem_univ _, h.1⟩) fun _ h => h.2⟩
    intro sh hsh α hα
    let rawZ : E n → P_col := fun x => (frame x, (stem, (row x, fderiv ℝ row x)), (sh, α))
    have hRawK : MapsTo rawZ O K_col := fun x hx => by
      have hFr0 : ‖frame x‖ ≤ 2 := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hFrJet.2 0 (Nat.zero_le N_ord) x hx
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hFr0, ⟨hsum_mem z hz _ (hInTube x hx), hInv x hx⟩, hsh, hα⟩
    have hRawW : MapsTo rawZ O W_col := fun x hx => hKW (hRawK hx)
    have hRawSm : ContDiffOn ℝ ∞ rawZ O :=
      hFrSm.prodMk ((contDiffOn_const.prodMk (hRowSm.prodMk (hRowSm.fderiv_of_isOpen opO (m := ∞) (by simp)))).prodMk contDiffOn_const)
    have hRawJet : JetBudget N_ord w_big O O rawZ L_col_in :=
      prod_rawZ_jetBudget opO
        (zero_le_one.trans (le_max_left 1 _))
        ((le_max_right 0 M_K0).trans ((le_max_left _ _).trans (le_max_right 1 _)))
        ((le_max_left R_row₂ 2).trans ((le_max_right _ _).trans (le_max_right 1 _)))
        ((le_max_right R_row₂ 2).trans ((le_max_right _ _).trans (le_max_right 1 _)))
        stem sh α frame row (fderiv ℝ row)
        hFrSm hRowSm (hRowSm.fderiv_of_isOpen opO (m := ∞) (by simp))
        hFrJet hRowJet hRowDerivJet (fun x hx => hMK0 (rawZ x) (hRawK hx))
    have hOut := hSpecCol w_big opO Subset.rfl rawZ hRawSm hRawW hRawK hRawJet
    have hEqRaw : colAt sh α = g_col ∘ rawZ := funext fun _ => rfl
    rw [hEqRaw]
    exact ⟨hgColSm.comp hRawSm hRawW, hOut.2⟩

end CellSlowJets

#print axioms rawGroundColumn_eq_primaryIntegrand
#print axioms cell_halfRadius_pullback_slow_jets
#print axioms cell_halfRadius_groundStress_lip_and_jets

end CriticalEmbedding.Feedback.Neon2MainCellSlowJets

import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows

/-!
# Sharpened fourth-order polarization and displaced quadratic solves

This module provides a self-contained, exponent-sharp analysis of the three
displaced quadratic solves used in fourth-order polarization:

    Q(A + 2 t C + 2 √t B),   Q(A + 2 t C - 2 √t B),   Q(A - 2 t C),

with projection `(1, 1, -2) / (8 t)` recovering `-cross(A, C) - g(B)`.

## Exponent audit summary

1. Taking `t = δ³` with standard `1/40`-loss bounds on `B` and `C` produces an
   additive `20 * h^(-1/40)` blowup on the displaced mean. Because `Q(V)` is
   quadratic in `DV`, a `h^(-1/40)` velocity factor squares to `h^(-1/20)` in
   the forcing seed, overflowing both `mixedModeFitsFour` (`1/160`) and
   `MixedStageInput.reserve` (`1/40`).
2. Parameterizing `t = h^γ * δ³` with `γ ∈ [0, 1/40]` yields the exact
   three-way exponent balance:
   - `2 * α_B ≤ γ` makes `|2 √t| * P_B ≤ 2 * K_B` purely `O(1)`;
   - `α_C ≤ γ` makes `|2 t| * P_C ≤ 2 * K_C` purely `O(1)`;
   - `α_q + γ ≤ 1/40` ensures the polarized quartic output fits the standard
     `QuarticWeightPrices 3` movement bound (`1/40`), while `h^(1 - γ) ≤ δ³`
     preserves the `h^(2 + 1/8)` comparison error bound.
   At the canonical choice `γ = 1/80` (`t = h^(1/80) * δ³`), `α_B = 1/160`,
   `α_C = 1/80`, `α_q = 1/80` (`= 1/160` reserve `+ 1/160` discount), the
   displaced-mean perturbation is a pure constant `2 * (K_B + K_C)` (`= 20`
   for `K_B = K_C = 5`) with zero negative power of `h`.
3. For slow-width forcing jets (`ell = √w >> δ`), dumping oscillatory modes of
   `B` and `C` into `V.mean` cannot avoid `(ell / δ)^N`. Instead, the
   carrier-preserving displaced weight `displacedModes U B C x y` adds only the
   smooth means and concatenates the scaled modes of `U`, `x • C`, and `y • B`,
   preserving the exact total field `U.field + x • C.field + y • B.field` and
   transferring `MixedPhysicalSite.observedVelocityWindow` at *any* slow width
   `ell` and *any* order `N` into a degree-0 `ForcingSeedRate` with no `1/40`
   blowup.
-/

noncomputable section

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

namespace NeonFourthDisplaced

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ### Section 1: Pure normed-space, ForcingJet, and exponent-balance lemmas -/

section PureAlgebra

/-- Signed three-point polarization projection with weights `(1, 1, -2) / (8 t)`. -/
def project {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (U V' W : V) : V :=
  (8 * t)⁻¹ • (U + (1 : ℝ) • V' + (-2 : ℝ) • W)

/-- Absolute weight multiplier `(|1| + |1| + |-2|) / (8 t) = 1 / (2 t)`. -/
def price (t Q : ℝ) : ℝ :=
  (8 * t)⁻¹ * (4 * Q)

/-- The three polarization wings `(x, y)` for `A + x • C + y • B`. -/
inductive Wing (t : ℝ) : ℝ → ℝ → Prop where
  | plus : Wing t (2 * t) (2 * Real.sqrt t)
  | minus : Wing t (2 * t) (-2 * Real.sqrt t)
  | axis : Wing t (-2 * t) 0

theorem wing_abs_bounds {t x y : ℝ} (ht : 0 < t) (side : Wing t x y) :
    |x| ≤ 2 * (Real.sqrt t) ^ (2 : ℕ) ∧ |y| ≤ 2 * (Real.sqrt t) ^ (1 : ℕ) := by
  rw [Real.sq_sqrt ht.le, pow_one]
  have a : 0 < 2 * t := by positivity
  have b : 0 < 2 * Real.sqrt t := by positivity
  cases side <;> simp only [neg_mul, abs_neg, abs_zero, abs_of_pos a, abs_of_pos b,
    le_refl, b.le, and_self]

private theorem norm_linearComb3_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v w : V) (x y : ℝ) :
    ‖u + x • v + y • w‖ ≤ ‖u‖ + |x| * ‖v‖ + |y| * ‖w‖ := by
  calc
    ‖u + x • v + y • w‖ ≤ ‖u + x • v‖ + ‖y • w‖ := norm_add_le _ _
    _ ≤ (‖u‖ + ‖x • v‖) + ‖y • w‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖u‖ + |x| * ‖v‖ + |y| * ‖w‖ := by
      simp only [norm_smul, Real.norm_eq_abs]

private theorem norm_project_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (pt : 0 < t) (hn : 0 ≤ K) {U V' W : V}
    (a : K * ‖U‖ ≤ Q) (b : K * ‖V'‖ ≤ Q) (c : K * ‖W‖ ≤ Q) :
    K * ‖project t U V' W‖ ≤ price t Q := by
  have tri : ‖U + (1 : ℝ) • V' + (-2 : ℝ) • W‖ ≤ ‖U‖ + ‖V'‖ + 2 * ‖W‖ := by
    have h := norm_linearComb3_le U V' W 1 (-2)
    simpa only [abs_one, one_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using h
  unfold project price
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (8 * t)⁻¹), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left tri hn, a, b, c]

/-- Pure normed-space `iteratedFDerivWithin` perturbation bound for `f + x • g + y • k`. -/
theorem iteratedFDerivWithin_linearComb3_bound {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set X} {z : X} (ho : IsOpen O) (hz : z ∈ O) {j : ℕ} {K P Q R x y : ℝ} (hK : 0 ≤ K)
    {f g k : X → V}
    (df : ContDiffWithinAt ℝ j f O z) (dg : ContDiffWithinAt ℝ j g O z)
    (dk : ContDiffWithinAt ℝ j k O z)
    (hf : K * ‖iteratedFDerivWithin ℝ j f O z‖ ≤ P)
    (hg : K * ‖iteratedFDerivWithin ℝ j g O z‖ ≤ Q)
    (hk : K * ‖iteratedFDerivWithin ℝ j k O z‖ ≤ R) :
    K * ‖iteratedFDerivWithin ℝ j (f + x • g + y • k) O z‖ ≤ P + |x| * Q + |y| * R := by
  have dxg : ContDiffWithinAt ℝ j (x • g) O z := dg.const_smul x
  have dyk : ContDiffWithinAt ℝ j (y • k) O z := dk.const_smul y
  have dfg : ContDiffWithinAt ℝ j (f + x • g) O z := df.add dxg
  have hu : UniqueDiffOn ℝ O := ho.uniqueDiffOn
  rw [iteratedFDerivWithin_add_apply dfg dyk hu hz,
    iteratedFDerivWithin_add_apply df dxg hu hz,
    iteratedFDerivWithin_const_smul_apply dg hu hz,
    iteratedFDerivWithin_const_smul_apply dk hu hz]
  have tri := norm_linearComb3_le (iteratedFDerivWithin ℝ j f O z)
    (iteratedFDerivWithin ℝ j g O z) (iteratedFDerivWithin ℝ j k O z) x y
  calc
    K * ‖iteratedFDerivWithin ℝ j f O z + x • iteratedFDerivWithin ℝ j g O z +
        y • iteratedFDerivWithin ℝ j k O z‖
      ≤ K * (‖iteratedFDerivWithin ℝ j f O z‖ + |x| * ‖iteratedFDerivWithin ℝ j g O z‖ +
          |y| * ‖iteratedFDerivWithin ℝ j k O z‖) := mul_le_mul_of_nonneg_left tri hK
    _ = K * ‖iteratedFDerivWithin ℝ j f O z‖ + |x| * (K * ‖iteratedFDerivWithin ℝ j g O z‖) +
        |y| * (K * ‖iteratedFDerivWithin ℝ j k O z‖) := by ring
    _ ≤ P + |x| * Q + |y| * R := by
      exact add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left hg (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hk (abs_nonneg _))

/-- Pure normed-space `iteratedFDeriv` bound for the three-point polarization projection. -/
theorem iteratedFDeriv_project_bound {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (pt : 0 < t) (hK : 0 ≤ K) {j : ℕ} {z : X} {f g k : X → V}
    (df : ContDiffAt ℝ j f z) (dg : ContDiffAt ℝ j g z) (dk : ContDiffAt ℝ j k z)
    (hf : K * ‖iteratedFDeriv ℝ j f z‖ ≤ Q)
    (hg : K * ‖iteratedFDeriv ℝ j g z‖ ≤ Q)
    (hk : K * ‖iteratedFDeriv ℝ j k z‖ ≤ Q) :
    ContDiffAt ℝ j (project t f g k) z ∧
      K * ‖iteratedFDeriv ℝ j (project t f g k) z‖ ≤ price t Q := by
  have dg' : ContDiffAt ℝ j ((1 : ℝ) • g) z := dg.const_smul _
  have dk' : ContDiffAt ℝ j ((-2 : ℝ) • k) z := dk.const_smul _
  have dfg : ContDiffAt ℝ j (f + (1 : ℝ) • g) z := df.add dg'
  have total : ContDiffAt ℝ j (f + (1 : ℝ) • g + (-2 : ℝ) • k) z := dfg.add dk'
  refine ⟨total.const_smul (8 * t)⁻¹, ?_⟩
  unfold project
  rw [iteratedFDeriv_const_smul_apply total, iteratedFDeriv_add_apply dfg dk',
    iteratedFDeriv_add_apply df dg', iteratedFDeriv_const_smul_apply dg,
    iteratedFDeriv_const_smul_apply dk]
  exact norm_project_le pt hK hf hg hk

/-- Abstract `ForcingJet` transfer for a three-term linear combination `f + x • g + y • k`. -/
theorem forcingJet_linearComb3 {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : {r : ℝ // 0 < r}} {U Z : Set (E n)}
    (ho : IsOpen U) (hz : Z ⊆ U) {f g k : E n → V} {P Q R : ℝ} (x y : ℝ)
    (hf : ForcingJet N ell U Z f P) (hg : ForcingJet N ell U Z g Q)
    (hk : ForcingJet N ell U Z k R) :
    ForcingJet N ell U Z (f + x • g + y • k) (P + |x| * Q + |y| * R) :=
  ForcingJet.add ho hz (ForcingJet.add ho hz hf (ForcingJet.scale ho hz x hg))
    (ForcingJet.scale ho hz y hk)

/-- Abstract `ForcingJet` transfer for the signed polarization projection. -/
theorem forcingJet_project {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : {r : ℝ // 0 < r}} {U Z : Set (E n)}
    (ho : IsOpen U) (hz : Z ⊆ U) {t Q : ℝ} (pt : 0 < t) {f g k : E n → V}
    (hf : ForcingJet N ell U Z f Q) (hg : ForcingJet N ell U Z g Q)
    (hk : ForcingJet N ell U Z k Q) :
    ForcingJet N ell U Z (project t f g k) (price t Q) := by
  have comb := forcingJet_linearComb3 ho hz (1 : ℝ) (-2 : ℝ) hf hg hk
  have scaled := ForcingJet.scale ho hz (8 * t)⁻¹ comb
  have coeff : |(8 * t)⁻¹| * (Q + |(1 : ℝ)| * Q + |(-2 : ℝ)| * Q) = price t Q := by
    unfold price
    rw [abs_of_pos (by positivity : 0 < (8 * t)⁻¹), abs_one, abs_neg,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  simpa only [project, coeff] using scaled

/-- Sharp exponent scaling of a grade-`i` weight under shift `t = h^γ * δ³`:
the `δ^(-3i/2)` factor cancels identically, leaving `h^(i*γ/2 - α)`. -/
theorem displaced_shift_price {i : ℕ} {h δ γ α K P a : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hP : 0 ≤ P)
    (degree : |Real.sqrt h| ^ (i + 1) * P ≤
      K * (h ^ (((i : ℝ) + 1) / 2 - α) * δ ^ (-3 * (i : ℝ) / 2)))
    (small : |a| ≤ 2 * (Real.sqrt (h ^ γ * δ ^ 3)) ^ i) :
    |a| * P ≤ (2 * K) * h ^ ((i : ℝ) * γ / 2 - α) := by
  have hp' : 0 < |Real.sqrt h| ^ (i + 1) := by positivity
  have hpw : |Real.sqrt h| ^ (i + 1) = h ^ (((i : ℝ) + 1) / 2) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
  have tpw : (Real.sqrt (h ^ γ * δ ^ 3)) ^ i = h ^ ((i : ℝ) * γ / 2) * δ ^ (3 * (i : ℝ) / 2) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hp.le γ), mul_pow,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hp.le γ),
      ← Real.rpow_mul hp.le,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (pow_pos dp 3).le,
      ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
    congr 1
    · exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
    · exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num; ring)
  apply (mul_le_mul_of_nonneg_right small hP).trans
  apply le_of_mul_le_mul_left _ hp'
  calc
    |Real.sqrt h| ^ (i + 1) * (2 * (Real.sqrt (h ^ γ * δ ^ 3)) ^ i * P)
      = 2 * (Real.sqrt (h ^ γ * δ ^ 3)) ^ i * (|Real.sqrt h| ^ (i + 1) * P) := by ring
    _ ≤ 2 * (Real.sqrt (h ^ γ * δ ^ 3)) ^ i *
        (K * (h ^ (((i : ℝ) + 1) / 2 - α) * δ ^ (-3 * (i : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left degree (by positivity)
    _ = |Real.sqrt h| ^ (i + 1) * ((2 * K) * h ^ ((i : ℝ) * γ / 2 - α)) := by
      rw [hpw, tpw, sub_eq_add_neg, Real.rpow_add hp, sub_eq_add_neg, Real.rpow_add hp,
        neg_mul, neg_div, Real.rpow_neg dp.le]
      have nz : δ ^ (3 * (i : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
      field_simp

/-- When `α ≤ i * γ / 2` and `h ≤ 1`, the displaced shift cost is a pure constant `2 * K`
with zero negative power of `h`. -/
theorem displaced_shift_price_const {i : ℕ} {h δ γ α K P a : ℝ}
    (hp : 0 < h) (h1 : h ≤ 1) (dp : 0 < δ) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (absorb : α ≤ (i : ℝ) * γ / 2)
    (degree : |Real.sqrt h| ^ (i + 1) * P ≤
      K * (h ^ (((i : ℝ) + 1) / 2 - α) * δ ^ (-3 * (i : ℝ) / 2)))
    (small : |a| ≤ 2 * (Real.sqrt (h ^ γ * δ ^ 3)) ^ i) :
    |a| * P ≤ 2 * K := by
  have base := displaced_shift_price hp dp hP degree small
  have pow_le : h ^ ((i : ℝ) * γ / 2 - α) ≤ 1 :=
    Real.rpow_le_one hp.le h1 (by linarith)
  exact base.trans (mul_le_of_le_one_right (by positivity) pow_le)

/-- Exact quartic movement and comparison-error closure for `t = h^γ * δ³`
whenever `α + γ ≤ 1/40` and `h^(1 - γ) ≤ δ³`. -/
theorem polarized_quartic_charges {h δ γ α K L : ℝ}
    (hp : 0 < h) (h1 : h ≤ 1) (dp : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (sum_loss : α + γ ≤ 1 / 40) (fit : h ^ (1 - γ) ≤ δ ^ 3) :
    let t := h ^ γ * δ ^ 3
    |Real.sqrt h| ^ 4 * price t (K * (h ^ (1 - α) * δ ^ (-3 / 2 : ℝ)) / h) ≤
      K * (h ^ (2 - 1 / 40 : ℝ) * δ ^ (-9 / 2 : ℝ)) ∧
    |Real.sqrt h| ^ 4 * price t (L * h ^ (2 + 1 / 8 : ℝ) / h) ≤ L * h ^ (2 + 1 / 8 : ℝ) := by
  intro t
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hp γ) (pow_pos dp 3)
  have hsq : |Real.sqrt h| ^ 4 = h ^ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg h), show (Real.sqrt h) ^ 4 = ((Real.sqrt h) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hp.le]
  have paid (Q : ℝ) : h ^ 2 * price t (Q / h) = (1 / 2 : ℝ) * (h * Q / t) := by
    unfold price
    have hne : h ≠ 0 := hp.ne'
    have tne : t ≠ 0 := ht.ne'
    field_simp
    ring
  rw [hsq, paid, paid]
  constructor
  · have h_eq : h * (K * (h ^ (1 - α) * δ ^ (-3 / 2 : ℝ))) / t =
        K * (h ^ (2 - (α + γ)) * δ ^ (-9 / 2 : ℝ)) := by
      dsimp only [t]
      have h_pow : h * h ^ (1 - α) / h ^ γ = h ^ (2 - (α + γ)) := by
        rw [show (2 - (α + γ) : ℝ) = (1 + (1 - α)) - γ by ring,
          Real.rpow_sub hp (1 + (1 - α)) γ, Real.rpow_add hp 1 (1 - α), Real.rpow_one]
      have d_pow : δ ^ (-3 / 2 : ℝ) / δ ^ 3 = δ ^ (-9 / 2 : ℝ) := by
        rw [show (-9 / 2 : ℝ) = -3 / 2 - ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_sub dp, Real.rpow_natCast]
      calc
        h * (K * (h ^ (1 - α) * δ ^ (-3 / 2 : ℝ))) / (h ^ γ * δ ^ 3)
          = K * ((h * h ^ (1 - α) / h ^ γ) * (δ ^ (-3 / 2 : ℝ) / δ ^ 3)) := by ring
        _ = K * (h ^ (2 - (α + γ)) * δ ^ (-9 / 2 : ℝ)) := by rw [h_pow, d_pow]
    rw [h_eq]
    have half_le : (1 / 2 : ℝ) * (K * (h ^ (2 - (α + γ)) * δ ^ (-9 / 2 : ℝ))) ≤
        K * (h ^ (2 - (α + γ)) * δ ^ (-9 / 2 : ℝ)) :=
      mul_le_of_le_one_left (by positivity) (by norm_num)
    refine half_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith))
        (Real.rpow_nonneg dp.le _)) hK)
  · have nonneg : 0 ≤ h * (L * h ^ (2 + 1 / 8 : ℝ)) / t := by positivity
    apply (mul_le_of_le_one_left nonneg (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
    rw [div_le_iff₀ ht]
    have h_split : h = h ^ (1 - γ) * h ^ γ := by
      rw [← Real.rpow_add hp, show (1 - γ) + γ = 1 by ring, Real.rpow_one]
    calc
      h * (L * h ^ (2 + 1 / 8 : ℝ))
        = (L * h ^ (2 + 1 / 8 : ℝ)) * (h ^ γ * h ^ (1 - γ)) := by
          conv_lhs => arg 1; rw [h_split]
          ring
      _ ≤ (L * h ^ (2 + 1 / 8 : ℝ)) * (h ^ γ * δ ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left fit (Real.rpow_nonneg hp.le γ))
            (by positivity)

/-- Generalized mode-sum payment achieving an arbitrary movement loss `α ≤ 1/40`
from `loss + disc ≤ α` and discount `bill * h^disc ≤ 1`.
In particular, `loss ≤ 1/160` and `disc = 1/160` yield `α = 1/80`. -/
theorem tight_mode_sums {h A g B K E₀ S₀ velocity error loss disc α : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1 / 100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss + disc ≤ α) (hα : α ≤ 1 / 40) (depth : 3 ≤ g * ((L + 1 : ℕ) : ℝ))
    (move : K * B * h ^ disc ≤ 1) (last : E₀ * B * h ^ disc ≤ 1) :
    let v := h ^ A
    let i := r + 1
    S₀ ≤ B * h ^ (-loss) * v ^ (-3 * (r : ℝ) / 2) →
    velocity ≤ K * v ^ (-3 / 2 : ℝ) * S₀ →
    error ≤ E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * S₀ →
    (Real.sqrt h) ^ (i + 1) * velocity ≤ 1 * (h ^ (((i : ℝ) + 1) / 2 - α) * v ^ (-3 * (i : ℝ) / 2)) ∧
    (Real.sqrt h) ^ (i + 1) * error ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  intro v i active movement residual
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have ti : (Real.sqrt h) ^ (i + 1) = h ^ (((i : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) (i + 1), ← Real.rpow_mul hh.le]
    push_cast
    congr 1
    ring
  have hi : (i : ℝ) = (r : ℝ) + 1 := by simp [i]
  have charged : S₀ ≤ (B * h ^ disc) * h ^ (-(loss + disc)) * v ^ (-3 * (r : ℝ) / 2) := by
    rw [mul_assoc B, ← Real.rpow_add hh, show disc + -(loss + disc) = -loss by ring]
    exact active
  constructor
  · rw [ti]
    have pv : v ^ (-3 / 2 : ℝ) * v ^ (-3 * (r : ℝ) / 2) = v ^ (-3 * (i : ℝ) / 2) := by
      rw [← Real.rpow_add hv, hi]
      congr 1
      ring
    have hpow : 0 ≤ h ^ (((i : ℝ) + 1) / 2) := (Real.rpow_pos_of_pos hh _).le
    have step1 := mul_le_mul_of_nonneg_left
      (movement.trans (mul_le_mul_of_nonneg_left charged (by positivity))) hpow
    calc
      h ^ (((i : ℝ) + 1) / 2) * velocity
        ≤ (K * B * h ^ disc) * (h ^ (((i : ℝ) + 1) / 2) * h ^ (-(loss + disc))) *
            (v ^ (-3 / 2 : ℝ) * v ^ (-3 * (r : ℝ) / 2)) := by
          linarith only [step1]
      _ ≤ 1 * h ^ (((i : ℝ) + 1) / 2 - α) * v ^ (-3 * (i : ℝ) / 2) := by
          rw [pv, ← Real.rpow_add hh]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv.le _)
          refine mul_le_mul move
            (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith))
            (Real.rpow_nonneg hh.le _) zero_le_one
      _ = 1 * (h ^ (((i : ℝ) + 1) / 2 - α) * v ^ (-3 * (i : ℝ) / 2)) := by ring
  · have paid := integerReturn_quartic_purchase (r := r) (L := L) hh h1 hA smallA hr
      (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE (reserve.trans hα) depth
      charged movement residual
    have last' : E₀ * (B * h ^ disc) ≤ 1 := by linarith only [last]
    exact paid.2.trans (mul_le_mul_of_nonneg_right last' (Real.rpow_nonneg hh.le _))

end PureAlgebra

/-! ### Section 2: Loss-parameterized component solves and `MixedStageInput` bridge -/

section TightSolves

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Single-weight certificate identical to `QuarticWeightPrices`, parameterized by the
movement amplitude loss `α` (where `α = 1/40` recovers `QuarticWeightPrices`). -/
structure TightWeightPrices (i : Fin 4) (H : Tensor) (W : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (t σ h v α K L : ℝ) where
  meanPrice : ℝ
  packetPrice : Fin W.count → ℝ
  errorPrice : ℕ → ℝ
  mean : NativePacketBound e z (m + 2) v W.mean meanPrice
  packet : ∀ j, NativePacketBound e z (m + 2) v (W.realField j) (packetPrice j)
  degree : |t| ^ (i.val + 1) * (meanPrice + ∑ j, packetPrice j) ≤
    K * (h ^ (((i.val : ℝ) + 1) / 2 - α) * v ^ (-3 * (i.val : ℝ) / 2))
  error : ∀ k ≤ m, |t| ^ (i.val + 1) * errorPrice k ≤ L * h ^ (2 + 1 / 8 : ℝ)
  slot : ∀ k ≤ m, ∀ a d, Nonempty (QuarticWeightSlot W H F σ v e a d z k (errorPrice k))

def TightWeightPrices.ofStandard {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v K L : ℝ}
    (q : QuarticWeightPrices i H W F e z m t σ h v K L) :
    TightWeightPrices i H W F e z m t σ h v (1 / 40) K L :=
  ⟨q.meanPrice, q.packetPrice, q.errorPrice, q.mean, q.packet, q.degree, q.error, q.slot⟩

def TightWeightPrices.toStandard {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v α K L : ℝ}
    (q : TightWeightPrices i H W F e z m t σ h v α K L)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hα : α ≤ 1 / 40) :
    QuarticWeightPrices i H W F e z m t σ h v K L where
  meanPrice := q.meanPrice
  packetPrice := q.packetPrice
  errorPrice := q.errorPrice
  mean := q.mean
  packet := q.packet
  degree := q.degree.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith))
      (Real.rpow_nonneg hv _)) hK)
  error := q.error
  slot := q.slot

/-- Component-solve predicate identical to `QuarticComponentSolve`, parameterized by the
movement loss exponent `α`. -/
def TightComponentSolve {idx : Type v} (chart : idx → OpenPartialHomeomorph M X)
    (observe : idx → Set X) (i : Fin 4) (H : Tensor) (F : M → Y) (m : ℕ)
    (t σ h v α K L : ℝ) (out : Set (QuarticWeight n M)) : Prop :=
  ∃ (N : ℕ) («D» : QuarticComponentData n idx N) (means : Set (QuarticMeanField n M))
      (modes : QuarticMeanField n M → (j : Fin N) → Set (QuarticModeField n M)),
    quarticComponentOutputs «D».wavelength means modes ⊆ out ∧
    (∀ b, ∀ z ∈ observe b, |t| ^ (i.val + 1) * («D».meanValue b z + ∑ j, «D».packetValue b z j) ≤
      K * (h ^ (((i.val : ℝ) + 1) / 2 - α) * v ^ (-3 * (i.val : ℝ) / 2))) ∧
    (∀ b, ∀ z ∈ observe b, ∀ k ≤ m, |t| ^ (i.val + 1) * («D».meanError b z k + ∑ j, «D».packetError b z k j) ≤
      L * h ^ (2 + 1 / 8 : ℝ)) ∧
    (∃ P ∈ means, «D».MeanReady chart observe H F σ v m P) ∧
    (∀ P ∈ means, «D».MeanReady chart observe H F σ v m P →
      ∀ j, ∃ V ∈ modes P j, «D».ModeReady chart observe F σ v m j V)

theorem TightComponentSolve.ofStandard {idx : Type v} {chart : idx → OpenPartialHomeomorph M X}
    {observe : idx → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ}
    {t σ h v K L : ℝ} {out : Set (QuarticWeight n M)}
    (raw : QuarticComponentSolve chart observe i H F m t σ h v K L out) :
    TightComponentSolve chart observe i H F m t σ h v (1 / 40) K L out := raw

theorem TightComponentSolve.toStandard {idx : Type v} {chart : idx → OpenPartialHomeomorph M X}
    {observe : idx → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ}
    {t σ h v α K L : ℝ} {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v α K L out)
    (hp : 0 < h) (h1 : h ≤ 1) (hv : 0 ≤ v) (hK : 0 ≤ K) (hα : α ≤ 1 / 40) :
    QuarticComponentSolve chart observe i H F m t σ h v K L out := by
  obtain ⟨N, «D», means, modes, sub, deg, err, hm, hmod⟩ := raw
  refine ⟨N, «D», means, modes, sub, ?_, err, hm, hmod⟩
  intro b z hz
  exact (deg b z hz).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith))
      (Real.rpow_nonneg hv _)) hK)

theorem TightComponentSolve.exists_weight {idx : Type v} {chart : idx → OpenPartialHomeomorph M X}
    {observe : idx → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ}
    {t σ h v α K L : ℝ} {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart observe i H F m t σ h v α K L out) :
    ∃ W ∈ out, ∀ b, ∀ z ∈ observe b, Nonempty (TightWeightPrices i H W F (chart b) z m t σ h v α K L) := by
  classical
  obtain ⟨N, «D», means, modes, output, degree, error, ⟨P, hP, mean⟩, solve⟩ := raw
  choose V selected modal using solve P hP mean
  refine ⟨QuarticWeight.fromComponents «D».wavelength P V, output ⟨P, hP, V, selected, rfl⟩, ?_⟩
  intro b z hz
  refine ⟨⟨«D».meanValue b z, «D».packetValue b z, fun k ↦ «D».meanError b z k + ∑ j, «D».packetError b z k j,
    (mean b z hz).1, fun j ↦ (modal j b z hz).1, degree b z hz, error b z hz, ?_⟩⟩
  intro k hk a d
  exact ⟨quarticWeightSlot_of_componentGerms «D» b H F (chart b) σ v a d z k P V
    ((mean b z hz).2 k hk a d).some (fun j ↦ ((modal j b z hz).2 k hk a d).some)⟩

theorem TightComponentSolve.retain_field {idx : Type v} {chart : idx → OpenPartialHomeomorph M X}
    {obs : idx → Set X} {i : Fin 4} {H : Tensor} {F : M → Y} {m N : ℕ}
    {t σ h δ α K fee K' fee' : ℝ} {W : QuarticWeight n M} {out : Set (QuarticWeight n M)}
    (raw : TightComponentSolve chart obs i H F N t σ h δ α K fee {W})
    (hm : m ≤ N) (h₀ : 0 ≤ h) (hd : 0 ≤ δ) (kp : K ≤ K') (ep : fee ≤ fee') (member : W ∈ out) :
    TightComponentSolve chart obs i H F m t σ h δ α K' fee' out := by
  classical
  obtain ⟨count, «D», means, modes, same, degree, error, ⟨U, hu, uReady⟩, modal⟩ := raw
  choose V chosen vReady using modal U hu uReady
  have actual : QuarticWeight.fromComponents «D».wavelength U V = W :=
    same ⟨U, hu, V, chosen, rfl⟩
  refine ⟨count, «D», {U}, fun _ a ↦ {V a}, ?_, ?_, ?_, ?_, ?_⟩
  · rintro Z ⟨U', hU, V', hV, eq⟩
    have eqU : U' = U := hU
    have eqV : V' = V := funext fun a ↦ hV a
    subst U' V'
    rw [eq, actual]
    exact member
  · intro b z hz
    exact (degree b z hz).trans (mul_le_mul_of_nonneg_right kp
      (mul_nonneg (Real.rpow_nonneg h₀ _) (Real.rpow_nonneg hd _)))
  · intro b z hz k hk
    exact (error b z hz k (hk.trans hm)).trans (mul_le_mul_of_nonneg_right ep (Real.rpow_nonneg h₀ _))
  · refine ⟨U, rfl, ?_⟩
    intro b z hz
    exact ⟨(uReady b z hz).1.lower_order (by omega), fun k hk ↦ (uReady b z hz).2 k (hk.trans hm)⟩
  · intro U' hU _ a
    refine ⟨V a, rfl, ?_⟩
    intro b z hz
    exact ⟨(vReady a b z hz).1.lower_order (by omega), fun k hk ↦ (vReady a b z hz).2 k (hk.trans hm)⟩

/-- Convert a `MixedStageInput` with tightened loss reserve `≤ loss`, mode discount `disc`,
and tight mean movement bound at loss `α` (`loss + disc ≤ α ≤ 1/40`) directly into a
`TightComponentSolve` at loss `α` and prices `(c.meanMovement + 1, c.meanError + 1)`. -/
theorem tightComponentSolve_of_mixed_stage
    {κ idx J S F Cut : Type*} {q : ℕ} [DecidableEq κ] [DecidableEq Cut]
    [Fintype J] [DecidableEq J] [Fintype idx] [T2Space M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    {L : MixedPhysicalSite κ idx n M} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    {cover : MixedPrimaryCover L U}
    (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R c m depth U V Z i cover)
    {loss disc α : ℝ}
    (tightReserve : c.cutLoss + ((i.val + 2 : ℕ) : ℝ) * cover.loss + c.seedLoss ≤ loss)
    (lossSum : loss + disc ≤ α) (hα : α ≤ 1 / 40)
    (discount :
      let bill := mixedChainPrices (q := q) j dual basis L R c m depth (i.val + 2) cover.countRate
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1)
    (tightMean : ∀ b z, z ∈ L.obs b →
      (Real.sqrt L.amplitude) ^ (i.succ.val + 1) * S₀.meanValue b z ≤
        (c.meanMovement : ℝ) * (L.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - α) *
          L.δ ^ (-3 * (i.succ.val : ℝ) / 2)))
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    TightComponentSolve L.chart L.obs i.succ
      (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1)
      {(S₀.output j dual basis).weight} := by
  let fees := mixedUnitFees (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
  let «D» := S₀.data j dual basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j dual basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H
    L.scale L.reference L.smooth L.slope L.δ m P (S₀.paidMean j dual basis)
  have sums (b : idx) (z : X) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ L.transition m :=
      zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice, packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice, packetTransportPrice]; positivity
    have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv
      spec.1 K₀ c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le)
      S₀.band S₀.meanValue S₀.meanError b z
    let B := (c.cut : ℝ) * (1 + 2 * (cover.countRate : ℝ)) ^ (i.val + 2) * c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a + x) * L.amplitude ^ disc ≤ 1) :
        x * L.amplitude ^ disc ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    have seedActive : (∑ a ∈ activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source)
        (fun a ↦ (S₀.words a).body) b z, (S₀.words a).seed) ≤
        B * L.amplitude ^ (-loss) * L.δ ^ (-3 * (i.val : ℝ) / 2) := by
      have raw := S₀.seedSum j dual basis b z hz priorB priorC
      refine raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        (by positivity)) (Real.rpow_nonneg hv.le _))
      exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small (neg_le_neg tightReserve)
    exact tight_mode_sums (r := i.val) (L := depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega)
      (show 0 ≤ B by dsimp only [B]; positivity)
      nonnegM nonnegE lossSum hα S₀.depthGain
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2)
      seedActive bound.1 (bound.2 k hk)
  refine ⟨S₀.count, «D», {P}, fun _ a ↦ {modes a}, ?_, ?_, ?_, ⟨P, rfl, physicalMean⟩, ?_⟩
  · rintro W ⟨P', hp, V', hv', eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv' a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (tightMean b z hz) (sums b z hz 0 (Nat.zero_le m)).1).trans_eq
      (add_mul _ _ _).symm
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (sums b z hz k hk).2).trans_eq
      (add_mul _ _ _).symm
  · intro _ _ _ a
    exact ⟨modes a, rfl, (S₀.paidModes j dual basis a).1⟩

end TightSolves

/-! ### Section 3: Displaced-mean weight, `O(1)` Native bound, and width-`δ` ForcingJet transfer -/

section DisplacedMean

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)

variable {idx : Type v} {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

private theorem weight_field_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

/-- Displace only the smooth mean of `U` by `x • C.field + y • B.field`, retaining
all oscillatory modes and integer labels of `U`. -/
def displaced (U : Weight) (B C : QuarticWeight n M) (x y : ℝ) : Weight :=
  ⟨{ U.weight with
      mean := U.weight.mean + x • C.field + y • B.field
      meanSmooth := (U.weight.meanSmooth.add (contMDiff_const_rescale _ (weight_field_smooth C) x)).add
        (contMDiff_const_rescale _ (weight_field_smooth B) y) }, U.label⟩

/-- The primary cover of `U` transfers identically to `displaced U B C x y`. -/
def displacedCover {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) (x y : ℝ) :
    MixedPrimaryCover L (displaced U B C x y) :=
  ⟨cover.source, cover.body, cover.primary, cover.closed, cover.realBody, cover.imagBody,
    cover.label, cover.countRate, cover.loss, cover.count⟩

omit [DecidableEq κ] in
theorem displaced_field (U : Weight) (B C : QuarticWeight n M) (x y : ℝ) :
    (displaced U B C x y).weight.field =
      U.weight.field + x • C.field + y • B.field := by
  change (U.weight.mean + x • C.field + y • B.field) + ∑ j, U.weight.realField j =
    (U.weight.mean + ∑ j, U.weight.realField j) + x • C.field + y • B.field
  abel

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- Convert a `NativePacketBound` at width `δ` on a smooth field into a `ForcingJet`
for its chart derivative `fderiv ℝ (f ∘ e.symm)` at width `δ`. -/
theorem forcingJet_of_nativePacketBound {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target)
    {N : ℕ} {δ P : ℝ} (dp : 0 < δ) {f : M → Y} (hf : ContMDiff IM IY ∞ f)
    (bound : NativePacketBound e z N δ f P) :
    ForcingJet N ⟨δ, dp⟩ e.target {z} (fderiv ℝ (f ∘ (e.symm : X → M))) P := by
  have smooth : ContDiffOn ℝ ∞ (f ∘ (e.symm : X → M)) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hP : 0 ≤ P := (norm_nonneg _).trans bound.1
  refine ForcingJet.derivative e.open_target smooth hP ?_
  intro k hk y hy
  have eqy : y = z := hy
  subst y
  have pay := bound.2 k hk
  rwa [iteratedFDerivWithin_of_isOpen (k + 1) e.open_target hz] at pay

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem nativePacketBound_linearComb3 {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target) {N : ℕ} {δ : ℝ} (dp : 0 < δ)
    {f g k : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    (hk : ContMDiff IM IY ∞ k) {P Q R : ℝ} (x y : ℝ)
    (bf : NativePacketBound e z N δ f P) (bg : NativePacketBound e z N δ g Q)
    (bk : NativePacketBound e z N δ k R) :
    NativePacketBound e z N δ (f + x • g + y • k) (P + |x| * Q + |y| * R) := by
  constructor
  · change ‖f (e.symm z) + x • g (e.symm z) + y • k (e.symm z)‖ ≤ P + |x| * Q + |y| * R
    exact (norm_linearComb3_le _ _ _ x y).trans
      (add_le_add (add_le_add bf.1 (mul_le_mul_of_nonneg_left bg.1 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left bk.1 (abs_nonneg _)))
  · intro j hj
    have reg (u : M → Y) (hu : ContMDiff IM IY ∞ u) :
        ContDiffWithinAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) e.target z :=
      ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
        (by simp)
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
      ((f ∘ (e.symm : X → M)) + x • (g ∘ (e.symm : X → M)) + y • (k ∘ (e.symm : X → M)))
      e.target z‖ ≤ P + |x| * Q + |y| * R
    exact iteratedFDerivWithin_linearComb3_bound e.open_target hz (pow_nonneg dp.le j)
      (reg f hf) (reg g hg) (reg k hk) (bf.2 j hj) (bg.2 j hj) (bk.2 j hj)

private theorem tightWeight_native_sum {e : OpenPartialHomeomorph M X} {z : X}
    {m : ℕ} {i : Fin 4} {h δ μ α K L : ℝ} {H : Tensor} {F : M → Y} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (dp : 0 < δ)
    (q : TightWeightPrices i H W F e z m (Real.sqrt h) μ h δ α K L) :
    NativePacketBound e z (m + 2) δ W.field (q.meanPrice + ∑ j, q.packetPrice j) := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound i e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  refine ⟨bound.1, ?_⟩
  intro j hj
  have pay := bound.2.2 j hj
  rwa [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz] at pay

omit [DecidableEq κ] in
/-- Constant `O(1)` native perturbation theorem for `displaced U B C x y` at `t = h^γ * δ³`.
Whenever `2 * α_B ≤ γ` and `α_C ≤ γ` (in particular `γ = 1/80`, `α_B = 1/160`, `α_C = 1/80`),
the displaced mean price increases by the pure constant `2 * (K_B + K_C)` (no `h^(-1/40)`). -/
theorem displaced_native_tight {L : Site} {m : ℕ} {U : Weight} {B C : QuarticWeight n M}
    {γ α_B α_C K_B L_B K_C L_C : ℝ}
    (hKB : 0 ≤ K_B) (hKC : 0 ≤ K_C)
    (absorbB : 2 * α_B ≤ γ) (absorbC : α_C ≤ γ)
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (second : TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_B K_B L_B {B})
    (third : TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_C K_C L_C {C})
    {x y : ℝ} (side : Wing (L.amplitude ^ γ * L.δ ^ 3) x y) :
    ∃ P : (displaced U B C x y).Native L.chart L.obs (m + 2) L.δ,
      P.wordPrice = native.wordPrice ∧
      ∀ b z, P.meanPrice b z = native.meanPrice b z + 2 * (K_B + K_C) := by
  obtain ⟨B', hb, pb⟩ := TightComponentSolve.exists_weight second
  obtain ⟨C', hc, pc⟩ := TightComponentSolve.exists_weight third
  have b_eq : B' = B := hb
  have c_eq : C' = C := hc
  subst B'
  subst C'
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have ht : 0 < L.amplitude ^ γ * L.δ ^ 3 :=
    mul_pos (Real.rpow_pos_of_pos L.positive γ) (pow_pos dp 3)
  have fit := wing_abs_bounds ht side
  refine ⟨⟨fun b z ↦ native.meanPrice b z + 2 * (K_B + K_C),
    native.wordPrice, ?_, native.both⟩, rfl, fun _ _ ↦ rfl⟩
  intro b z seen
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hz : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale seen
  have qB := (pb b z seen).some
  have qC := (pc b z seen).some
  have nbB := tightWeight_native_sum he hz dp qB
  have nbC := tightWeight_native_sum he hz dp qC
  have comb := nativePacketBound_linearComb3 he hz dp U.weight.meanSmooth
    (weight_field_smooth C) (weight_field_smooth B) x y (native.mean b z seen) nbC nbB
  have pC : |x| * (qC.meanPrice + ∑ j, qC.packetPrice j) ≤ 2 * K_C :=
    displaced_shift_price_const L.positive L.small dp hKC ((norm_nonneg _).trans nbC.1)
      (by simpa using absorbC) qC.degree fit.1
  have pB : |y| * (qB.meanPrice + ∑ j, qB.packetPrice j) ≤ 2 * K_B :=
    displaced_shift_price_const L.positive L.small dp hKB ((norm_nonneg _).trans nbB.1)
      (by simpa using (by linarith : α_B ≤ 1 * γ / 2)) qB.degree fit.2
  have total : native.meanPrice b z + |x| * (qC.meanPrice + ∑ j, qC.packetPrice j) +
      |y| * (qB.meanPrice + ∑ j, qB.packetPrice j) ≤ native.meanPrice b z + 2 * (K_B + K_C) := by
    linarith only [pC, pB]
  exact ⟨comb.1.trans total, fun j hj ↦ (comb.2 j hj).trans total⟩

/-- Direct `ForcingJet` transfer for the displaced mean velocity at native width `δ`,
with pure `O(1)` additive cost `2 * (K_B + K_C)`. -/
theorem displaced_mean_forcingJet_tight {L : Site} {m N : ℕ} {U : Weight} {B C : QuarticWeight n M}
    {γ α_B α_C K_B L_B K_C L_C : ℝ}
    (hN : N ≤ m + 2) (hKB : 0 ≤ K_B) (hKC : 0 ≤ K_C)
    (absorbB : 2 * α_B ≤ γ) (absorbC : α_C ≤ γ)
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (second : TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_B K_B L_B {B})
    (third : TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_C K_C L_C {C})
    {x y : ℝ} (side : Wing (L.amplitude ^ γ * L.δ ^ 3) x y)
    (b : idx) (z : X) (seen : z ∈ L.obs b) :
    let dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    ForcingJet N ⟨L.δ, dp⟩ (L.chart b).target {z}
      (fderiv ℝ ((displaced U B C x y).weight.mean ∘ ((L.chart b).symm : X → M)))
      (native.meanPrice b z + 2 * (K_B + K_C)) := by
  intro dp
  obtain ⟨P, _, hmean⟩ := displaced_native_tight hKB hKC absorbB absorbC native second third side
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hz : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale seen
  have bound := (P.mean b z seen).lower_order hN
  rw [hmean b z] at bound
  exact forcingJet_of_nativePacketBound he hz dp (displaced U B C x y).weight.meanSmooth bound

/-- Transfer a full velocity jet table of `U` at native width `δ` to `displaced U B C x y`
on the exact same open neighborhood `O` and sample `{z}`. Every oscillatory slot `some a`
keeps its exact original fee; only the mean slot `none` takes `native.meanPrice b z + 2 * (K_B + K_C)`. -/
theorem displaced_velocityTable_at_delta_tight {L : Site} {m N : ℕ} {U : Weight}
    {B C : QuarticWeight n M} {γ α_B α_C K_B L_B K_C L_C : ℝ}
    (hN : N ≤ m + 2) (hKB : 0 ≤ K_B) (hKC : 0 ≤ K_C)
    (absorbB : 2 * α_B ≤ γ) (absorbC : α_C ≤ γ)
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (second : TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_B K_B L_B {B})
    (third : TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ α_C K_C L_C {C})
    {x y : ℝ} (side : Wing (L.amplitude ^ γ * L.δ ^ 3) x y)
    (b : idx) (z : X) (seen : z ∈ L.obs b)
    {O : Set X} (openO : IsOpen O) (hzO : z ∈ O) (inChart : O ⊆ (L.chart b).target)
    {fees : Option (Fin U.weight.count) → ℝ}
    (table : FullVelocityJetTable
      (WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b))
      (L.chart b) N ⟨L.δ, Real.rpow_pos_of_pos L.positive _⟩ O {z} fees) :
    let V := displaced U B C x y
    let dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    FullVelocityJetTable
      (WeightCarrierTable.integer V.weight V.label (L.phase b) (L.wavelength b))
      (L.chart b) N ⟨L.δ, dp⟩ O {z}
      (Option.elim' (native.meanPrice b z + 2 * (K_B + K_C)) (fun a ↦ fees (some a))) := by
  intro V dp
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have meanJet := displaced_mean_forcingJet_tight hN hKB hKC absorbB absorbC
    native second third side b z seen
  apply fullVelocityJetTable_of_slots
  · apply fullIntegerVelocityOperators_mean _ (L.chart b) he N ⟨L.δ, dp⟩ O {z} openO
      (Set.singleton_subset_iff.mpr hzO) inChart _ meanJet.budget.2.1
    intro k hk y hy
    have eqy : y = z := hy
    subst y
    have h := meanJet.budget.2.2 k hk z (Set.mem_singleton z)
    rwa [norm_iteratedFDeriv_fderiv] at h
  · intro a
    exact table (some a)

end DisplacedMean

/-! ### Section 4: Carrier-preserving displaced weight and slow-width `observedVelocityWindow` -/

section CarrierDisplaced

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

variable {idx : Type v} {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

private theorem actualVelocity_const_smul_unconditional (f : M → Y) (c : ℝ) (x : M) :
    actualVelocity (I := IM) (c • f) x = c • actualVelocity (I := IM) f x := by
  by_cases hc : c = 0
  · subst hc
    have hzero : (0 : ℝ) • f = fun _ : M ↦ (0 : Y) := by
      funext p
      simp
    apply ContinuousLinearMap.ext
    intro v
    rw [hzero, smul_apply, zero_smul]
    unfold actualVelocity
    rw [mfderiv_const, ContinuousLinearMap.comp_zero]
    rfl
  · let S : Y →L[ℝ] Y := c • ContinuousLinearMap.id ℝ Y
    have hcf : c • f = S ∘ f := by
      funext p
      simp [S]
    by_cases hf : MDifferentiableAt IM IY f x
    · have hS : MDifferentiableAt IY IY S (f x) := S.differentiableAt.mdifferentiableAt
      have hcomp := mfderiv_comp x hS hf
      have hmS : mfderiv IY IY S (f x) = S := by
        rw [mfderiv_eq_fderiv]
        exact S.fderiv
      apply ContinuousLinearMap.ext
      intro v
      change tangentSpaceCastModel IY ((c • f) x) (mfderiv IM IY (c • f) x v) =
        c • tangentSpaceCastModel IY (f x) (mfderiv IM IY f x v)
      rw [hcf, hcomp, ContinuousLinearMap.comp_apply, hmS]
      rfl
    · have hncf : ¬ MDifferentiableAt IM IY (c • f) x := by
        intro h
        apply hf
        let Sinv : Y →L[ℝ] Y := c⁻¹ • ContinuousLinearMap.id ℝ Y
        have hback : f = Sinv ∘ (c • f) := by
          funext p
          simp [Sinv, smul_smul, inv_mul_cancel₀ hc]
        rw [hback]
        exact Sinv.differentiableAt.mdifferentiableAt.comp x h
      apply ContinuousLinearMap.ext
      intro v
      unfold actualVelocity
      rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hncf,
        ContinuousLinearMap.comp_zero, smul_apply]
      change (0 : Y) = c • (0 : Y)
      rw [smul_zero]

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem actualVelocity_linearComb3_smooth {f g k : M → Y}
    (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g) (hk : ContMDiff IM IY ∞ k)
    (x y : ℝ) (p : M) :
    actualVelocity (I := IM) (f + x • g + y • k) p =
      actualVelocity (I := IM) f p + x • actualVelocity (I := IM) g p +
      y • actualVelocity (I := IM) k p := by
  have hxg : ContMDiff IM IY ∞ (x • g) := contMDiff_const_rescale _ hg x
  have hyk : ContMDiff IM IY ∞ (y • k) := contMDiff_const_rescale _ hk y
  unfold actualVelocity
  rw [ambientDerivative_add _ _ (hf.add hxg) hyk,
    ambientDerivative_add _ _ hf hxg,
    ambientDerivative_const_rescale _ hg,
    ambientDerivative_const_rescale _ hk]

/-- Carrier-preserving displaced weight combining the smooth means and concatenating
the oscillatory modes of `U`, `x • C`, and `y • B` with their original integer labels. -/
def displacedModes (U B C : Weight) (x y : ℝ) : Weight :=
  let J := Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count)
  let pick := (Fintype.equivFin J).symm
  { weight := {
      count := Fintype.card J
      mean := U.weight.mean + x • C.weight.mean + y • B.weight.mean
      meanSmooth := (U.weight.meanSmooth.add (contMDiff_const_rescale _ C.weight.meanSmooth x)).add
        (contMDiff_const_rescale _ B.weight.meanSmooth y)
      realField := fun j ↦ match pick j with
        | .inl a => U.weight.realField a
        | .inr (.inl c) => x • C.weight.realField c
        | .inr (.inr b) => y • B.weight.realField b
      imagField := fun j ↦ match pick j with
        | .inl a => U.weight.imagField a
        | .inr (.inl c) => x • C.weight.imagField c
        | .inr (.inr b) => y • B.weight.imagField b
      wavelength := fun j ↦ match pick j with
        | .inl a => U.weight.wavelength a
        | .inr (.inl c) => C.weight.wavelength c
        | .inr (.inr b) => B.weight.wavelength b
      realSmooth := by
        intro j
        cases pick j with
        | inl a => exact U.weight.realSmooth a
        | inr s =>
          cases s with
          | inl c => exact contMDiff_const_rescale _ (C.weight.realSmooth c) x
          | inr b => exact contMDiff_const_rescale _ (B.weight.realSmooth b) y }
    label := fun j ↦ match pick j with
      | .inl a => U.label a
      | .inr (.inl c) => C.label c
      | .inr (.inr b) => B.label b }

omit [DecidableEq κ] in
theorem displacedModes_field (U B C : Weight) (x y : ℝ) :
    (displacedModes U B C x y).weight.field =
      U.weight.field + x • C.weight.field + y • B.weight.field := by
  let J := Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hsum : ∑ j : Fin (displacedModes U B C x y).weight.count,
      (displacedModes U B C x y).weight.realField j =
      (∑ a, U.weight.realField a) + x • (∑ c, C.weight.realField c) +
      y • (∑ b, B.weight.realField b) := by
    let g : J → M → Y := fun s ↦ match s with
      | .inl a => U.weight.realField a
      | .inr (.inl c) => x • C.weight.realField c
      | .inr (.inr b) => y • B.weight.realField b
    change ∑ j : Fin (Fintype.card J), g (e.symm j) = _
    rw [Equiv.sum_comp e.symm g]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [g, ← Finset.smul_sum]
    abel
  unfold QuarticWeight.field
  rw [hsum]
  change (U.weight.mean + x • C.weight.mean + y • B.weight.mean) +
    ((∑ a, U.weight.realField a) + x • (∑ c, C.weight.realField c) +
      y • (∑ b, B.weight.realField b)) =
    (U.weight.mean + ∑ a, U.weight.realField a) +
      x • (C.weight.mean + ∑ c, C.weight.realField c) +
      y • (B.weight.mean + ∑ b, B.weight.realField b)
  simp only [smul_add]
  abel

/-- Combined degree-0 forcing seed rate for `displacedModes U B C x y` across all three
polarization wings. -/
def displacedSeedRate (r₀ r₁ r₂ : ForcingSeedRate) : ForcingSeedRate :=
  ⟨r₀.coefficient + 2 * r₁.coefficient + 2 * r₂.coefficient,
    max r₀.loss (max r₁.loss r₂.loss)⟩

omit [DecidableEq κ] in
private theorem fullVel_linearComb3_mean {U B C : Weight} {x y : ℝ}
    (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (e : OpenPartialHomeomorph M X) (z : X) :
    let W := displacedModes U B C x y
    let TU := WeightCarrierTable.integer U.weight U.label φ «λ₀»
    let TB := WeightCarrierTable.integer B.weight B.label φ «λ₀»
    let TC := WeightCarrierTable.integer C.weight C.label φ «λ₀»
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    (fullIntegerVelocityOperators TW e z none).1 =
      (fullIntegerVelocityOperators TU e z none).1 +
      x • (fullIntegerVelocityOperators TC e z none).1 +
      y • (fullIntegerVelocityOperators TB e z none).1 ∧
    (fullIntegerVelocityOperators TW e z none).2 =
      (fullIntegerVelocityOperators TU e z none).2 +
      x • (fullIntegerVelocityOperators TC e z none).2 +
      y • (fullIntegerVelocityOperators TB e z none).2 := by
  intro W TU TB TC TW
  have hm := actualVelocity_linearComb3_smooth U.weight.meanSmooth C.weight.meanSmooth
    B.weight.meanSmooth x y (e.symm z)
  have hzero : (actualVelocity (I := IM) (0 : M → Y) (e.symm z)).comp (inverseChartTangent e z) = 0 := by
    have h0 : (0 : M → Y) = fun _ : M ↦ (0 : Y) := rfl
    unfold actualVelocity
    rw [h0, mfderiv_const, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
      inv_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero, neg_zero,
      sub_zero, add_zero, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hzero, W, displacedModes, hm]

private theorem fullVel_scaled_mode {W' : QuarticWeight n M} {TW' : WeightCarrierTable W'}
    {W : QuarticWeight n M} {TW : WeightCarrierTable W}
    (e : OpenPartialHomeomorph M X) (z : X) (a : Fin W.count) (a' : Fin W'.count) (c : ℝ)
    (hr : W.realField a = c • W'.realField a') (hi : W.imagField a = c • W'.imagField a')
    (hp : TW.phase a = TW'.phase a') :
    (fullIntegerVelocityOperators TW e z (some a)).1 =
      c • (fullIntegerVelocityOperators TW' e z (some a')).1 ∧
    (fullIntegerVelocityOperators TW e z (some a)).2 =
      c • (fullIntegerVelocityOperators TW' e z (some a')).2 := by
  have hre := actualVelocity_const_smul_unconditional (W'.realField a') c (e.symm z)
  have him := actualVelocity_const_smul_unconditional (W'.imagField a') c (e.symm z)
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, weightRealSlot, weightImagSlot,
      hr, hi, hp, hre, him, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_sub, smul_comm c]

/-- Slow-width `observedVelocityWindow` transfer for `displacedModes U B C x y`.
Works at *any* observation width `ell` (including `ell = √w`) and *any* derivative order `N`,
for every wing `Wing t x y` with `0 < t ≤ L.δ³`, producing a degree-0 `ForcingSeedRate`
with zero `h^(-1/40)` blowup and zero `(ell / δ)^N` blowup. -/
theorem displacedModes_observedVelocityWindow [Fintype idx] [DecidableEq idx]
    [CompactSpace M] [T2Space M]
    (L : Site) (U B C : Weight) (b : idx) (N : ℕ) (ell : {r : ℝ // 0 < r})
    (r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) (z : X)
    {t x y : ℝ} (ht : 0 < t) (ht_le : t ≤ L.δ ^ 3) (side : Wing t x y)
    (hU : L.observedVelocityWindow U b N ell r₀ τ 0 z)
    (hB : L.observedVelocityWindow B b N ell r₁ τ 1 z)
    (hC : L.observedVelocityWindow C b N ell r₂ τ 2 z) :
    L.observedVelocityWindow (displacedModes U B C x y) b N ell
      (displacedSeedRate r₀ r₁ r₂) τ 0 z := by
  obtain ⟨OU, fU, opU, zU, subU, tabU, payU⟩ := hU
  obtain ⟨OB, fB, opB, zB, subB, tabB, payB⟩ := hB
  obtain ⟨OC, fC, opC, zC, subC, tabC, payC⟩ := hC
  let O := OU ∩ (OB ∩ OC)
  have opO : IsOpen O := opU.inter (opB.inter opC)
  have zO : z ∈ O := ⟨zU, zB, zC⟩
  have subO : O ⊆ (L.chart b).target := Set.inter_subset_left.trans subU
  have sOU : O ⊆ OU := Set.inter_subset_left
  have sOB : O ⊆ OB := Set.inter_subset_right.trans Set.inter_subset_left
  have sOC : O ⊆ OC := Set.inter_subset_right.trans Set.inter_subset_right
  have singO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr zO
  let W := displacedModes U B C x y
  let J := Fin U.weight.count ⊕ (Fin C.weight.count ⊕ Fin B.weight.count)
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let feesW : Option (Fin W.weight.count) → ℝ
    | none => fU none + |x| * fC none + |y| * fB none
    | some j => match eqJ.symm j with
      | .inl a => fU (some a)
      | .inr (.inl c) => |x| * fC (some c)
      | .inr (.inr d) => |y| * fB (some d)
  have rest {U' : Set X} {g : X → (X →L[ℝ] Y)}
      {K : ℝ} (sub : O ⊆ U') (h : ForcingJet N ell U' {z} g K) : ForcingJet N ell O {z} g K :=
    ⟨h.smooth.mono sub, (h.budget.1.mono sub), h.budget.2.1, h.budget.2.2⟩
  refine ⟨O, feesW, opO, zO, subO, ?_, ?_⟩
  · intro s
    cases s with
    | none =>
      have c1 := forcingJet_linearComb3 opO singO x y
        (rest sOU (tabU none).1) (rest sOC (tabC none).1) (rest sOB (tabB none).1)
      have c2 := forcingJet_linearComb3 opO singO x y
        (rest sOU (tabU none).2) (rest sOC (tabC none).2) (rest sOB (tabB none).2)
      exact ⟨ForcingJet.congr opO singO c1 (fun w _ ↦ (fullVel_linearComb3_mean (L.phase b) (L.wavelength b) (L.chart b) w).1),
        ForcingJet.congr opO singO c2 (fun w _ ↦ (fullVel_linearComb3_mean (L.phase b) (L.wavelength b) (L.chart b) w).2)⟩
    | some j =>
      have hj : ∀ s : J, eqJ.symm j = s →
          ForcingJet N ell O {z}
            (fun w ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
              (L.chart b) w (some j)).1) (feesW (some j)) ∧
          ForcingJet N ell O {z}
            (fun w ↦ (fullIntegerVelocityOperators
              (WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
              (L.chart b) w (some j)).2) (feesW (some j)) := by
        intro s hs
        rcases s with a | c | d
        · have hf : feesW (some j) = fU (some a) := by simp [feesW, hs]
          rw [hf]
          have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin C.weight.count ⊕ Fin B.weight.count)).symm j =
              Sum.inl a := hs
          have h1 := rest sOU (tabU (some a)).1
          have h2 := rest sOU (tabU (some a)).2
          have hmatch (w : X) := fullVel_scaled_mode (TW' := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b))
            (TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
            (L.chart b) w j a 1
            (by simp only [W, displacedModes, hs', one_smul])
            (by simp only [W, displacedModes, hs', one_smul])
            (by simp only [W, displacedModes, WeightCarrierTable.integer, hs'])
          exact ⟨ForcingJet.congr opO singO h1 (fun w _ ↦ by simpa only [one_smul] using (hmatch w).1),
            ForcingJet.congr opO singO h2 (fun w _ ↦ by simpa only [one_smul] using (hmatch w).2)⟩
        · have hf : feesW (some j) = |x| * fC (some c) := by simp [feesW, hs]
          rw [hf]
          have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin C.weight.count ⊕ Fin B.weight.count)).symm j =
              Sum.inr (Sum.inl c) := hs
          have h1 := ForcingJet.scale opO singO x (rest sOC (tabC (some c)).1)
          have h2 := ForcingJet.scale opO singO x (rest sOC (tabC (some c)).2)
          have hmatch (w : X) := fullVel_scaled_mode (TW' := WeightCarrierTable.integer C.weight C.label (L.phase b) (L.wavelength b))
            (TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
            (L.chart b) w j c x
            (by simp only [W, displacedModes, hs'])
            (by simp only [W, displacedModes, hs'])
            (by simp only [W, displacedModes, WeightCarrierTable.integer, hs'])
          exact ⟨ForcingJet.congr opO singO h1 (fun w _ ↦ (hmatch w).1),
            ForcingJet.congr opO singO h2 (fun w _ ↦ (hmatch w).2)⟩
        · have hf : feesW (some j) = |y| * fB (some d) := by simp [feesW, hs]
          rw [hf]
          have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin C.weight.count ⊕ Fin B.weight.count)).symm j =
              Sum.inr (Sum.inr d) := hs
          have h1 := ForcingJet.scale opO singO y (rest sOB (tabB (some d)).1)
          have h2 := ForcingJet.scale opO singO y (rest sOB (tabB (some d)).2)
          have hmatch (w : X) := fullVel_scaled_mode (TW' := WeightCarrierTable.integer B.weight B.label (L.phase b) (L.wavelength b))
            (TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b))
            (L.chart b) w j d y
            (by simp only [W, displacedModes, hs'])
            (by simp only [W, displacedModes, hs'])
            (by simp only [W, displacedModes, WeightCarrierTable.integer, hs'])
          exact ⟨ForcingJet.congr opO singO h1 (fun w _ ↦ (hmatch w).1),
            ForcingJet.congr opO singO h2 (fun w _ ↦ (hmatch w).2)⟩
      exact hj (eqJ.symm j) rfl
  · have hsum : (∑ s, feesW s) = (∑ s, fU s) + |x| * (∑ s, fC s) + |y| * (∑ s, fB s) := by
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      have hmodes : (∑ j : Fin W.weight.count, feesW (some j)) =
          (∑ a, fU (some a)) + |x| * (∑ c, fC (some c)) + |y| * (∑ d, fB (some d)) := by
        let g : J → ℝ := fun s ↦ match s with
          | .inl a => fU (some a)
          | .inr (.inl c) => |x| * fC (some c)
          | .inr (.inr d) => |y| * fB (some d)
        change ∑ j : Fin (Fintype.card J), g (eqJ.symm j) = _
        rw [Equiv.sum_comp eqJ.symm g]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [g, ← Finset.mul_sum]
        ring
      rw [hmodes]
      change (fU none + |x| * fC none + |y| * fB none) + _ = _
      ring
    have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have fit := wing_abs_bounds ht side
    have hx_le : |x| ≤ 2 * L.δ ^ 3 := by
      have h1 := fit.1
      rw [Real.sq_sqrt ht.le] at h1
      linarith only [h1, ht_le]
    have hy_le : |y| ≤ 2 * L.δ ^ (3 / 2 : ℝ) := by
      have h2 := fit.2
      rw [pow_one] at h2
      have hsqrt : Real.sqrt t ≤ L.δ ^ (3 / 2 : ℝ) := by
        calc
          Real.sqrt t ≤ Real.sqrt (L.δ ^ 3) := Real.sqrt_le_sqrt ht_le
          _ = L.δ ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
            congr 1; norm_num
      linarith only [h2, hsqrt]
    let lmax : ℝ≥0 := max r₀.loss (max r₁.loss r₂.loss)
    have loss_mono (r : ForcingSeedRate) (hr : r.loss ≤ lmax) :
        L.amplitude ^ (-(r.loss : ℝ) * τ) ≤ L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have le : (r.loss : ℝ) ≤ (lmax : ℝ) := hr
      exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small
        (by nlinarith [mul_le_mul_of_nonneg_right le hτ])
    have bU : ∑ s, fU s ≤ (r₀.coefficient : ℝ) * L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have raw := payU.bound
      simp only [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] at raw
      exact raw.trans (mul_le_mul_of_nonneg_left (loss_mono r₀ (le_max_left _ _)) r₀.coefficient.2)
    have bC : |x| * (∑ s, fC s) ≤ (2 * (r₂.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have raw := payC.bound
      have dcancel : (2 * L.δ ^ 3) * L.δ ^ (-3 * ((2 : ℕ) : ℝ) / 2) = 2 := by
        rw [show -3 * ((2 : ℕ) : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg dp.le, Real.rpow_natCast]
        have nz : L.δ ^ 3 ≠ 0 := (pow_pos dp 3).ne'
        field_simp
      calc
        |x| * (∑ s, fC s)
          ≤ (2 * L.δ ^ 3) * r₂.value L.amplitude L.δ τ 2 :=
            mul_le_mul hx_le raw payC.nonneg (by positivity)
        _ = (r₂.coefficient : ℝ) * L.amplitude ^ (-(r₂.loss : ℝ) * τ) *
              ((2 * L.δ ^ 3) * L.δ ^ (-3 * ((2 : ℕ) : ℝ) / 2)) := by
            unfold ForcingSeedRate.value; ring
        _ = (2 * (r₂.coefficient : ℝ)) * L.amplitude ^ (-(r₂.loss : ℝ) * τ) := by
            rw [dcancel]; ring
        _ ≤ (2 * (r₂.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) :=
            mul_le_mul_of_nonneg_left (loss_mono r₂ ((le_max_right _ _).trans (le_max_right _ _)))
              (by positivity)
    have bB : |y| * (∑ s, fB s) ≤ (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) := by
      have raw := payB.bound
      have dcancel : (2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2) = 2 := by
        rw [show -3 * ((1 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg dp.le]
        have nz : L.δ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
        field_simp
      calc
        |y| * (∑ s, fB s)
          ≤ (2 * L.δ ^ (3 / 2 : ℝ)) * r₁.value L.amplitude L.δ τ 1 :=
            mul_le_mul hy_le raw payB.nonneg (by positivity)
        _ = (r₁.coefficient : ℝ) * L.amplitude ^ (-(r₁.loss : ℝ) * τ) *
              ((2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 * ((1 : ℕ) : ℝ) / 2)) := by
            unfold ForcingSeedRate.value; ring
        _ = (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(r₁.loss : ℝ) * τ) := by
            rw [dcancel]; ring
        _ ≤ (2 * (r₁.coefficient : ℝ)) * L.amplitude ^ (-(lmax : ℝ) * τ) :=
            mul_le_mul_of_nonneg_left (loss_mono r₁ ((le_max_left _ _).trans (le_max_right _ _)))
              (by positivity)
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact add_nonneg (add_nonneg payU.nonneg (mul_nonneg (abs_nonneg _) payC.nonneg))
        (mul_nonneg (abs_nonneg _) payB.nonneg)
    · rw [hsum]
      have total := add_le_add (add_le_add bU bC) bB
      refine total.trans_eq ?_
      simp only [ForcingSeedRate.value, displacedSeedRate, Nat.cast_zero, mul_zero, zero_div,
        Real.rpow_zero, mul_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, lmax]
      ring

end CarrierDisplaced

/-! ### Section 5: Self-contained polarization engine and end-to-end theorems -/

section Polarization

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- Quadratic forcing `D - g(V)` for an arbitrary smooth displacement `V : M → Y`. -/
def quadSource («D» : Demand) (V : M → Y) : Tensor :=
  «D».val - inducedMetric (I := IM) V

def plus (t : ℝ) (A B C : QuarticWeight n M) : M → Y :=
  A.field + (2 * t) • C.field + (2 * Real.sqrt t) • B.field

def reflected (t : ℝ) (A B C : QuarticWeight n M) : M → Y :=
  A.field + (2 * t) • C.field + (-2 * Real.sqrt t) • B.field

def axis (t : ℝ) (A C : QuarticWeight n M) : M → Y :=
  A.field + (-2 * t) • C.field

private def answerField (t : ℝ) (U V W : QuarticWeight n M) : QuarticMeanField n M where
  field := project t U.field V.field W.field
  smooth := contMDiff_const_rescale _
    (((weight_field_smooth U).add (contMDiff_const_rescale _ (weight_field_smooth V) 1)).add
      (contMDiff_const_rescale _ (weight_field_smooth W) (-2))) (8 * t)⁻¹

private theorem gram_line (A : M → Y) (hA : ContMDiff IM IY ∞ A) (C : QuarticWeight n M)
    (x : M) (u v : TangentSpace IM x) (c : ℝ) :
    inducedMetric (I := IM) (A + c • C.field) x u v =
      inducedMetric (I := IM) A x u v + c * metricCrossTerm (I := IM) A C.field x u v +
        c ^ 2 * inducedMetric (I := IM) C.field x u v := by
  have mov : actualVelocity (I := IM) (A + c • C.field) x =
      actualVelocity (I := IM) A x + c • actualVelocity (I := IM) C.field x := by
    unfold actualVelocity
    rw [ambientDerivative_add _ _ hA (contMDiff_const_rescale _ (weight_field_smooth C) c),
      ambientDerivative_const_rescale _ (weight_field_smooth C)]
  let val := fun (F : M → Y) (w : TangentSpace IM x) ↦ actualVelocity (I := IM) F x w
  change inner ℝ (val (A + c • C.field) u) (val (A + c • C.field) v) =
    inner ℝ (val A u) (val A v) +
    c * (inner ℝ (val A u) (val C.field v) + inner ℝ (val C.field u) (val A v)) +
    c ^ 2 * inner ℝ (val C.field u) (val C.field v)
  unfold val
  rw [mov]
  simp only [add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Pointwise algebraic polarization identity: holds for every `t > 0`. -/
theorem polarization_forcing_identity {t : ℝ} (pt : 0 < t) («D» : Demand)
    (A B C : QuarticWeight n M) (x : M) (u v : TangentSpace IM x) :
    quarticFourthForcing A B C x u v =
      project t (quadSource «D» (plus t A B C) x u v)
        (quadSource «D» (reflected t A B C) x u v)
        (quadSource «D» (axis t A C) x u v) := by
  let G := fun (F : M → Y) ↦ inducedMetric (I := IM) F x u v
  change -(metricCrossTerm (I := IM) A.field C.field x u v + G B.field) =
    (8 * t)⁻¹ * ((«D».val x u v - G (plus t A B C)) +
      1 * («D».val x u v - G (reflected t A B C)) +
      (-2) * («D».val x u v - G (axis t A C)))
  have mh : ContMDiff IM IY ∞ (A.field + (2 * t) • C.field) :=
    (weight_field_smooth A).add (contMDiff_const_rescale _ (weight_field_smooth C) _)
  unfold G plus reflected axis
  rw [gram_line _ mh B x u v (2 * Real.sqrt t), gram_line _ mh B x u v (-2 * Real.sqrt t),
    gram_line _ (weight_field_smooth A) C x u v (2 * t),
    gram_line _ (weight_field_smooth A) C x u v (-2 * t),
    mul_pow (2 : ℝ) (Real.sqrt t), mul_pow (-2 : ℝ) (Real.sqrt t), Real.sq_sqrt pt.le]
  field_simp
  ring

private theorem linearStrain_project (F : M → Y) (U V W : QuarticWeight n M) (σ t : ℝ)
    (x : M) (u v : TangentSpace IM x) :
    linearStrain (I := IM) σ F (answerField t U V W).field x u v =
      project t (linearStrain (I := IM) σ F U.field x u v)
        (linearStrain (I := IM) σ F V.field x u v)
        (linearStrain (I := IM) σ F W.field x u v) := by
  have hV := contMDiff_const_rescale _ (weight_field_smooth V) 1
  have hW := contMDiff_const_rescale _ (weight_field_smooth W) (-2)
  have hUV := (weight_field_smooth U).add hV
  have mov : actualVelocity (I := IM) (answerField t U V W).field x =
      project t (actualVelocity (I := IM) U.field x) (actualVelocity (I := IM) V.field x)
        (actualVelocity (I := IM) W.field x) := by
    change actualVelocity (I := IM)
      ((8 * t)⁻¹ • (U.field + (1 : ℝ) • V.field + (-2 : ℝ) • W.field)) x = _
    unfold actualVelocity project
    rw [ambientDerivative_const_rescale _ (hUV.add hW),
      ambientDerivative_add _ _ hUV hW, ambientDerivative_add _ _ (weight_field_smooth U) hV,
      ambientDerivative_const_rescale _ (weight_field_smooth V),
      ambientDerivative_const_rescale _ (weight_field_smooth W)]
  let op := fun (P : M → Y) (a : TangentSpace IM x) ↦ actualVelocity (I := IM) P x a
  let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F u) (op P v) + inner ℝ (op P u) (op F v))
  change S (answerField t U V W).field = project t (S U.field) (S V.field) (S W.field)
  unfold S op
  rw [mov]
  simp only [project, add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

private def chartResidual (e : OpenPartialHomeomorph M X) (u v : X) (H : Tensor)
    (F P : M → Y) (σ : ℝ) : X → ℝ :=
  fun y ↦ quarticPacketComponent e u v H y -
    quarticPacketComponent e u v (linearStrain (I := IM) σ F P) y

private theorem chartResidual_project {t : ℝ} (pt : 0 < t) («D» : Demand)
    (A B C U V W : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X) (F : M → Y) (σ : ℝ) :
    chartResidual e u v (quarticFourthForcing A B C) F (answerField t U V W).field σ =
      project t (chartResidual e u v (quadSource «D» (plus t A B C)) F U.field σ)
        (chartResidual e u v (quadSource «D» (reflected t A B C)) F V.field σ)
        (chartResidual e u v (quadSource «D» (axis t A C)) F W.field σ) := by
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  change quarticFourthForcing A B C x a d -
      linearStrain (I := IM) σ F (answerField t U V W).field x a d =
    project t (quadSource «D» (plus t A B C) x a d - linearStrain (I := IM) σ F U.field x a d)
      (quadSource «D» (reflected t A B C) x a d - linearStrain (I := IM) σ F V.field x a d)
      (quadSource «D» (axis t A C) x a d - linearStrain (I := IM) σ F W.field x a d)
  rw [polarization_forcing_identity pt «D», linearStrain_project]
  simp only [project, smul_eq_mul]
  ring

private theorem slot_residual {W : QuarticWeight n M} {H : Tensor}
    {F : M → Y} {μ δ : ℝ} {e : OpenPartialHomeomorph M X}
    {a d z : X} {k : ℕ} {fee : ℝ} (q : QuarticWeightSlot W H F μ δ e a d z k fee)
    (hF : ContMDiff IM IY ∞ F) (hμ : μ ≠ 0) (hδ : 0 ≤ δ) :
    ContDiffAt ℝ k (chartResidual e a d H F W.field μ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (chartResidual e a d H F W.field μ) z‖ ≤ fee * (‖a‖ * ‖d‖) := by
  classical
  let meanErr := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F W.mean) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ W.wavelength j * (q.carrier j y * q.transport j y).re
  let Y' := chartResidual e a d H F W.field μ
  have ident : EqOn Y' (meanErr - ∑ j, err j) q.window := by
    intro y hy
    let u := inverseChartTangent e y a
    let w := inverseChartTangent e y d
    have h := (finite_real_packet_strain Finset.univ F W.mean W.realField W.imagField
      hF W.meanSmooth (fun j _ ↦ W.realSmooth j) (e.symm y) u w hμ W.wavelength
      (fun j ↦ q.carrier j y) (fun j ↦ q.principal j y) (fun j ↦ q.transport j y)
      (fun j _ ↦ q.nonzero j y hy) (fun j _ ↦ q.demodulated y hy j)).2
    change Y' y = meanErr y - (∑ j, err j) y
    rw [Finset.sum_apply]
    change H (e.symm y) u w - linearStrain (I := IM) μ F W.field (e.symm y) u w =
      H (e.symm y) u w - linearStrain (I := IM) μ F W.mean (e.symm y) u w -
        (∑ j, (q.carrier j y * q.principal j y).re) -
        ∑ j, W.wavelength j * (q.carrier j y * q.transport j y).re
    rw [show linearStrain (I := IM) μ F W.field (e.symm y) u w = _ from h]
    ring
  have reg : ContDiffWithinAt ℝ k (∑ j, err j) q.window z := by
    rw [show (∑ j, err j) = (fun y ↦ ∑ j, err j y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s := Finset.univ) (f := err) (fun j _ ↦ q.transportRegular j)
  refine ⟨((q.meanRegular.sub reg).congr_of_mem (fun _ hy ↦ ident hy) q.mem).contDiffAt
    (q.isOpen.mem_nhds q.mem), ?_⟩
  change δ ^ k * ‖iteratedFDeriv ℝ k Y' z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen k q.isOpen q.mem,
    ident.iteratedFDerivWithin (𝕜 := ℝ) k q.mem,
    iteratedFDerivWithin_sub_apply q.meanRegular reg q.isOpen.uniqueDiffOn q.mem,
    iteratedFDerivWithin_sum_apply q.isOpen.uniqueDiffOn q.mem (fun j _ ↦ q.transportRegular j)]
  refine le_trans ?_ q.total
  calc
    _ ≤ δ ^ k * (‖iteratedFDerivWithin ℝ k meanErr q.window z‖ +
        ∑ j, ‖iteratedFDerivWithin ℝ k (err j) q.window z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        (pow_nonneg hδ _)
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add q.meanBound (Finset.sum_le_sum fun j _ ↦ q.transportBound j)

private structure QuadResponse (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ)
    (δ h σ α K L : ℝ) (F : M → Y) (H : Tensor) (W : QuarticWeight n M) : Prop where
  move : NativePacketBound e z (m + 2) δ W.field (K * (h ^ (1 - α) * δ ^ (-3 / 2 : ℝ)) / h)
  defect : ∀ k ≤ m, ∀ a d : X, ContDiffAt ℝ k (chartResidual e a d H F W.field σ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (chartResidual e a d H F W.field σ) z‖ ≤
      (L * h ^ (2 + 1 / 8 : ℝ) / h) * (‖a‖ * ‖d‖)

private theorem extract_quadResponse {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ h σ α K L : ℝ} {F : M → Y} {H : Tensor} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (dp : 0 < δ) (hp : 0 < h) (sn : σ ≠ 0) (hF : ContMDiff IM IY ∞ F)
    (q : TightWeightPrices 1 H W F e z m (Real.sqrt h) σ h δ α K L) :
    QuadResponse e z m δ h σ α K L F H W := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound 1 e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have fee : q.meanPrice + ∑ j, q.packetPrice j ≤ K * (h ^ (1 - α) * δ ^ (-3 / 2 : ℝ)) / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have deg := q.degree
    change |Real.sqrt h| ^ 2 * (q.meanPrice + ∑ j, q.packetPrice j) ≤
      K * (h ^ ((((1 : ℕ) : ℝ) + 1) / 2 - α) * δ ^ (-3 * ((1 : ℕ) : ℝ) / 2)) at deg
    rw [Nat.cast_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] at deg
    exact deg
  refine ⟨⟨bound.1.trans fee, ?_⟩, ?_⟩
  · intro j hj
    have d := bound.2.2 j hj
    rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz] at d
    exact d.trans fee
  · intro k hk a d
    obtain ⟨data⟩ := q.slot k hk a d
    have got := slot_residual data hF sn dp.le
    have cap : q.errorPrice k ≤ L * h ^ (2 + 1 / 8 : ℝ) / h := by
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      have err := q.error k hk
      change |Real.sqrt h| ^ 2 * q.errorPrice k ≤ L * h ^ (2 + 1 / 8 : ℝ) at err
      rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le] at err
    exact ⟨got.1, got.2.trans (mul_le_mul_of_nonneg_right cap (by positivity))⟩

private theorem combine_moves {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ t q : ℝ} {U V W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (pt : 0 < t) (dp : 0 < δ)
    (a : NativePacketBound e z m δ U.field q)
    (b : NativePacketBound e z m δ V.field q)
    (c : NativePacketBound e z m δ W.field q) :
    NativePacketBound e z m δ (answerField t U V W).field (price t q) := by
  constructor
  · change ‖project t (U.field (e.symm z)) (V.field (e.symm z)) (W.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using norm_project_le (U := U.field (e.symm z))
      (V' := V.field (e.symm z)) (W := W.field (e.symm z)) pt (zero_le_one : (0 : ℝ) ≤ 1)
      ((one_mul _).le.trans a.1) ((one_mul _).le.trans b.1) ((one_mul _).le.trans c.1)
  · intro j hj
    let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
    have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j + 1 : ℕ) (f P) z :=
      ((((weight_field_smooth P).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
        z hz).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
    have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
        δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f P) z‖ ≤ q := by
      rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
      exact p.2 j hj
    rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact (iteratedFDeriv_project_bound pt (pow_nonneg dp.le j) (reg U) (reg V) (reg W)
      (pay U a) (pay V b) (pay W c)).2

/-- Core parameter-stripped fourth-weight synthesis from three tight quadratic responses
at `t = h^γ * δ³` with `α_q + γ ≤ 1/40` and `h^(1 - γ) ≤ δ³`, narrowed to exit width `w ≤ δ`. -/
private theorem fourth_componentSolve_of_three_tight {idx : Type v}
    {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (maximal : ∀ b, chart b ∈ maximalAtlas IM ∞ M)
    (inTarget : ∀ b, ∀ z ∈ obs b, z ∈ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ w γ α_q K L : ℝ}
    (hp : 0 < h) (h1 : h ≤ 1) (hw : 0 < w) (fit : w ≤ δ) (sn : σ ≠ 0)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (sum_loss : α_q + γ ≤ 1 / 40) (ground : h ^ (1 - γ) ≤ δ ^ 3)
    (A B C : QuarticWeight n M)
    (pos : TightComponentSolve chart obs 1 (quadSource «D» (plus (h ^ γ * δ ^ 3) A B C))
      F m (Real.sqrt h) σ h δ α_q K L univ)
    (mid : TightComponentSolve chart obs 1 (quadSource «D» (reflected (h ^ γ * δ ^ 3) A B C))
      F m (Real.sqrt h) σ h δ α_q K L univ)
    (neg : TightComponentSolve chart obs 1 (quadSource «D» (axis (h ^ γ * δ ^ 3) A C))
      F m (Real.sqrt h) σ h δ α_q K L univ) :
    ∃ T : QuarticWeight n M,
      QuarticComponentSolve chart obs 3 (quarticFourthForcing A B C)
        F m (Real.sqrt h) σ h w K L {T} := by
  let t := h ^ γ * δ ^ 3
  obtain ⟨U, _, up⟩ := TightComponentSolve.exists_weight pos
  obtain ⟨V, _, vp⟩ := TightComponentSolve.exists_weight mid
  obtain ⟨W, _, wp⟩ := TightComponentSolve.exists_weight neg
  have dp : 0 < δ := hw.trans_le fit
  have pt : 0 < t := mul_pos (Real.rpow_pos_of_pos hp γ) (pow_pos dp 3)
  obtain ⟨movement, accuracy⟩ := polarized_quartic_charges hp h1 dp hK hL sum_loss ground
  let P := answerField t U V W
  let fee := price t (K * (h ^ (1 - α_q) * δ ^ (-3 / 2 : ℝ)) / h)
  let err := price t (L * h ^ (2 + 1 / 8 : ℝ) / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ ↦ fee,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ err, fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  let T := QuarticWeight.fromComponents data.wavelength P modes
  refine ⟨T, 0, data, {P}, fun _ j ↦ {modes j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro Z ⟨P', member, X', _, eq⟩
    have same : P' = P := member
    subst P'
    have unique : X' = modes := funext fun j ↦ Fin.elim0 j
    subst X'
    exact eq
  · intro i z _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change |Real.sqrt h| ^ 4 * fee ≤ K * (h ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * w ^ (-3 * (3 : ℝ) / 2))
    rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num, show -3 * (3 : ℝ) / 2 = -(9 / 2 : ℝ) by norm_num]
    refine movement.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg hp.le _)) hK)
    rw [neg_div, Real.rpow_neg hw.le, Real.rpow_neg dp.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by norm_num))
  · intro i z _ k _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change |Real.sqrt h| ^ 4 * err ≤ L * h ^ (2 + 1 / 8 : ℝ)
    exact accuracy
  · intro i z seen
    have inside := inTarget i z seen
    have he := maximal i
    have ru := extract_quadResponse he inside dp hp sn hF (up i z seen).some
    have rv := extract_quadResponse he inside dp hp sn hF (vp i z seen).some
    have rw' := extract_quadResponse he inside dp hp sn hF (wp i z seen).some
    have cap := combine_moves he inside pt dp ru.move rv.move rw'.move
    refine ⟨⟨cap.1, ?_⟩, ?_⟩
    · intro j hj
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit j)
        (norm_nonneg _)).trans (cap.2 j hj)
    · intro k hk a d
      have r1 := ru.defect k hk a d
      have r2 := rv.defect k hk a d
      have r3 := rw'.defect k hk a d
      have total := iteratedFDeriv_project_bound pt (pow_nonneg dp.le k) r1.1 r2.1 r3.1 r1.2 r2.2 r3.2
      rw [← chartResidual_project pt «D» A B C U V W] at total
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      change Nonempty (QuarticComponentJet
        (chartResidual (chart i) a d (quarticFourthForcing A B C) F P.field σ) z k w
        (err * (‖a‖ * ‖d‖)))
      refine ⟨⟨univ, isOpen_univ, mem_univ z, total.1.contDiffWithinAt, ?_⟩⟩
      rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit k)
        (norm_nonneg _)).trans (total.2.trans (le_of_eq ?_))
      unfold err price
      ring
  · intro _ _ _ j
    exact Fin.elim0 j

section PhysicalSite

variable {idx : Type v} [Fintype idx] {κ : Type*} [DecidableEq κ] [T2Space M]
  {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s : ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

private theorem site_ground_rpow {h e γ : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    (he : e ≤ 1 / 100) (hγ : γ ≤ 1 / 40) :
    h ^ (1 - γ) ≤ (h ^ e) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by push_cast; linarith)

/-- Generalized polarization theorem on `reachedMixedPhysicalSite` for any `t = h^γ * δ³`
with `γ ≤ 1/40` and `α_q + γ ≤ 1/40`. Specializes to `γ = 0, α_q = 1/40` (standard)
and `γ = 1/80, α_q = 1/80` (O(1) displaced mean). -/
theorem physical_packet_of_three_tight_quadratic_responses
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    {γ α_q : ℝ} (hγ : γ ≤ 1 / 40) (sum_loss : α_q + γ ≤ 1 / 40) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let t := h ^ γ * L.δ ^ 3
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    let tightQuad := fun X₀ : M → Y ↦
      TightComponentSolve L.chart L.obs 1 (quadSource L.demand X₀) L.reference m
        (Real.sqrt h) L.σ h L.δ α_q 5 5 univ
    ∀ A B C : QuarticWeight n M,
      solve 0 0 1 {A} →
      solve 1 (quarticSecondForcing L.demand A) 5 {B} →
      solve 2 (quarticThirdForcing A B) 5 {C} →
      tightQuad (plus t A B C) → tightQuad (reflected t A B C) → tightQuad (axis t A C) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h t solve tightQuad A B C first second third pos mid neg
  let w := h ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos L.positive _
  have fit : w ≤ L.δ :=
    Real.rpow_le_rpow_of_exponent_ge L.positive L.small (by
      change blockExponent r + 2 * sampling.β ≤ blockExponent r + 2 * (blockExponent r / 8192)
      linarith only [sampling.fine_width])
  have ground : h ^ (1 - γ) ≤ L.δ ^ 3 :=
    site_ground_rpow L.positive L.small L.exponent_small hγ
  obtain ⟨last, fourth⟩ := fourth_componentSolve_of_three_tight
    (fun i ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale)
    (fun i z hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz)
    L.smooth L.positive L.small hw fit (mul_ne_zero s.property.ne' hμ.ne')
    (by norm_num) (by norm_num) sum_loss ground A B C pos mid neg
  exact physicalQuarticPacketSolve_of_two_widths ag blocks c s hs g Fstar smooth μ hμ unit
    r sampling p windows A B C last book first second third fourth

/-- End-to-end polarization from a SINGLE uniform quadratic solver interface at `t = h^(1/80) * δ³`.
Any uniform quadratic solver handling displaced weights `V` sharing `U`'s cover with pure `O(1)`
native mean price `native.meanPrice + 20` and `ForcingJet` at width `δ` (no `h^(-1/40)` blowup)
automatically instantiates all three wings and proves `PhysicalQuarticPacketSolve`. -/
theorem physical_packet_of_uniform_displaced_quadratic_solver
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    ∀ (U : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M)
      (_cover : MixedPrimaryCover L U) (native : U.Native L.chart L.obs (m + 2) L.δ),
      QuarticComponentSolve L.chart L.obs 0 0 L.reference m (Real.sqrt h) L.σ h L.δ 1 1 {U.weight} →
      TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 160) 5 5 {B} →
      TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 80) 5 5 {C} →
      (∀ (V : MixedPhysicalWeight κ n M) (_ : MixedPrimaryCover L V)
        (P : V.Native L.chart L.obs (m + 2) L.δ),
        V.weight.count = U.weight.count →
        (∀ b z, P.meanPrice b z = native.meanPrice b z + 20) →
        (∀ b z, z ∈ L.obs b →
          ForcingJet (m + 2) ⟨L.δ, dp⟩ (L.chart b).target {z}
            (fderiv ℝ (V.weight.mean ∘ ((L.chart b).symm : X → M)))
            (native.meanPrice b z + 20)) →
        TightComponentSolve L.chart L.obs 1 (quadSource L.demand V.weight.field)
          L.reference m (Real.sqrt h) L.σ h L.δ (1 / 80) 5 5 univ) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h dp U B C cover native first second third uniformQuad
  let t := h ^ (1 / 80 : ℝ) * L.δ ^ 3
  have wingSolve (x y : ℝ) (side : Wing t x y) :
      TightComponentSolve L.chart L.obs 1
        (quadSource L.demand (U.weight.field + x • C.field + y • B.field))
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 80) 5 5 univ := by
    obtain ⟨P, _, hmean⟩ := displaced_native_tight (γ := 1 / 80) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) native second third side
    have hmean20 (b : idx) (z : X) : P.meanPrice b z = native.meanPrice b z + 20 := by
      rw [hmean b z]; norm_num
    have hjet (b : idx) (z : X) (hz : z ∈ L.obs b) :=
      displaced_mean_forcingJet_tight (γ := 1 / 80) le_rfl (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) native second third side b z hz
    have hjet20 (b : idx) (z : X) (hz : z ∈ L.obs b) :
        ForcingJet (m + 2) ⟨L.δ, dp⟩ (L.chart b).target {z}
          (fderiv ℝ ((displaced U B C x y).weight.mean ∘ ((L.chart b).symm : X → M)))
          (native.meanPrice b z + 20) := by
      simpa only [show (2 : ℝ) * (5 + 5) = 20 by norm_num] using hjet b z hz
    have res := uniformQuad (displaced U B C x y) (displacedCover cover B C x y) P rfl hmean20 hjet20
    rwa [displaced_field] at res
  have secondStd := second.toStandard L.positive L.small dp.le (by norm_num) (by norm_num)
  have thirdStd := third.toStandard L.positive L.small dp.le (by norm_num) (by norm_num)
  refine physical_packet_of_three_tight_quadratic_responses (c := c) (s := s) (hs := hs)
    (g := g) (p := p) blocks smooth μ hμ unit sampling windows book (γ := 1 / 80) (α_q := 1 / 80)
    (by norm_num) (by norm_num) U.weight B C first secondStd thirdStd
    (wingSolve _ _ .plus) (wingSolve _ _ .minus) ?_
  have last := wingSolve _ _ .axis
  rw [zero_smul, add_zero] at last
  exact last

/-- End-to-end polarization from a SINGLE uniform `MixedStageInput` producer at `t = h^(1/80) * δ³`.
Each displaced stage uses `loss ≤ 1/160`, mode discount `bill * h^(1/160) ≤ 1`, and tight mean
movement at loss `1/80` (with pure `O(1)` displaced mean price `native.meanPrice + 20`). -/
theorem physical_packet_of_uniform_displaced_stages
    {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    ∀ (U : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M)
      (_cover : MixedPrimaryCover L U) (native : U.Native L.chart L.obs (m + 2) L.δ),
      QuarticComponentSolve L.chart L.obs 0 0 L.reference m (Real.sqrt h) L.σ h L.δ 1 1 {U.weight} →
      TightComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 160) 5 5 {B} →
      TightComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 80) 5 5 {C} →
      (∀ (V : MixedPhysicalWeight κ n M) (Vcover : MixedPrimaryCover L V)
        (P : V.Native L.chart L.obs (m + 2) L.δ),
        V.weight.count = U.weight.count →
        (∀ b z, P.meanPrice b z = native.meanPrice b z + 20) →
        (∀ b z, z ∈ L.obs b →
          ForcingJet (m + 2) ⟨L.δ, dp⟩ (L.chart b).target {z}
            (fderiv ℝ (V.weight.mean ∘ ((L.chart b).symm : X → M)))
            (native.meanPrice b z + 20)) →
        ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ)
          (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0 Vcover),
          let bill := mixedChainPrices (q := q) j dual basis L R rate m d 2 Vcover.countRate
          rate.cutLoss + 2 * (Vcover.loss : ℝ) + rate.seedLoss ≤ 1 / 160 ∧
          bill.1 * h ^ (1 / 160 : ℝ) ≤ 1 ∧ bill.2 * h ^ (1 / 160 : ℝ) ≤ 1 ∧
          (rate.meanMovement : ℝ) ≤ 4 ∧ (rate.meanError : ℝ) ≤ 4 ∧
          ∀ b z, z ∈ L.obs b →
            (Real.sqrt h) ^ 2 * S₀.meanValue b z ≤
              (rate.meanMovement : ℝ) * (h ^ (1 - 1 / 80 : ℝ) * L.δ ^ (-3 / 2 : ℝ))) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h dp U B C cover native first second third stageSupply
  refine physical_packet_of_uniform_displaced_quadratic_solver (c := c) (s := s) (hs := hs)
    (g := g) (p := p) blocks smooth μ hμ unit sampling windows book U B C cover native
    first second third ?_
  intro V Vcover P hcnt hmean hjet
  obtain ⟨R, rate, d, S₀, res, d1, d2, hmM, hmE, htight⟩ := stageSupply V Vcover P hcnt hmean hjet
  have raw := tightComponentSolve_of_mixed_stage j dual basis S₀
    (loss := 1 / 160) (disc := 1 / 160) (α := 1 / 80)
    (by simpa only [Fin.val_zero, Nat.zero_add, Nat.cast_ofNat] using res)
    (by norm_num) (by norm_num) ⟨d1, d2⟩
    (fun b z hz ↦ by
      simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one,
        show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] using htight b z hz)
    (fun no ↦ by omega) (fun no ↦ by omega)
  exact raw.retain_field le_rfl L.positive.le dp.le (by linarith) (by linarith) (mem_univ _)

/-- Carrier-preserving end-to-end polarization at `t = δ³` using slow-width
`observedVelocityWindow` at arbitrary width `ell` and order `N`.
From slow-width velocity windows on `U`, `B`, `C` (`r₀, r₁, r₂`) and a SINGLE uniform
quadratic solver accepting any `V` with `observedVelocityWindow V b N ell (displacedSeedRate r₀ r₁ r₂) τ 0 z`,
automatically instantiates all three wings via `displacedModes` and proves `PhysicalQuarticPacketSolve`. -/
theorem physical_packet_of_uniform_carrier_displaced_solver
    [DecidableEq idx] [CompactSpace M]
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (N : ℕ) (ell : {x : ℝ // 0 < x}) (r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ (U B C : MixedPhysicalWeight κ n M),
      solve 0 0 1 {U.weight} →
      solve 1 (quarticSecondForcing L.demand U.weight) 5 {B.weight} →
      solve 2 (quarticThirdForcing U.weight B.weight) 5 {C.weight} →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow U b N ell r₀ τ 0 z) →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow B b N ell r₁ τ 1 z) →
      (∀ b z, z ∈ L.obs b → L.observedVelocityWindow C b N ell r₂ τ 2 z) →
      (∀ (V : MixedPhysicalWeight κ n M),
        (∀ b z, z ∈ L.obs b →
          L.observedVelocityWindow V b N ell (displacedSeedRate r₀ r₁ r₂) τ 0 z) →
        solve 1 (quadSource L.demand V.weight.field) 5 univ) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h solve U B C first second third winU winB winC uniformQuad
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have ht : 0 < L.δ ^ 3 := pow_pos dp 3
  have wingSolve (x y : ℝ) (side : Wing (L.δ ^ 3) x y) :
      TightComponentSolve L.chart L.obs 1
        (quadSource L.demand (U.weight.field + x • C.weight.field + y • B.weight.field))
        L.reference m (Real.sqrt h) L.σ h L.δ (1 / 40) 5 5 univ := by
    have winV (b : idx) (z : X) (hz : z ∈ L.obs b) :=
      displacedModes_observedVelocityWindow L U B C b N ell r₀ r₁ r₂ τ hτ z ht le_rfl side
        (winU b z hz) (winB b z hz) (winC b z hz)
    have raw := uniformQuad (displacedModes U B C x y) winV
    rw [displacedModes_field] at raw
    exact TightComponentSolve.ofStandard raw
  have ht_eq : L.amplitude ^ (0 : ℝ) * L.δ ^ 3 = L.δ ^ 3 := by
    rw [Real.rpow_zero, one_mul]
  refine physical_packet_of_three_tight_quadratic_responses (c := c) (s := s) (hs := hs)
    (g := g) (p := p) blocks smooth μ hμ unit sampling windows book (γ := 0) (α_q := 1 / 40)
    (by norm_num) (by norm_num) U.weight B.weight C.weight first second third ?_ ?_ ?_
  · dsimp only [plus]; rw [ht_eq]; exact wingSolve _ _ .plus
  · dsimp only [reflected]; rw [ht_eq]; exact wingSolve _ _ .minus
  · dsimp only [axis]; rw [ht_eq]
    have last := wingSolve _ _ .axis
    rwa [zero_smul, add_zero] at last

end PhysicalSite
end Polarization

end NeonFourthDisplaced
end CriticalEmbedding.Convergence
end

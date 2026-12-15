import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# Cubic stage elimination and five-point total quadratic collapse

Fix a demand tensor `D` and write the raw quadratic forcing `Q(X) = D - g(X)`.
For any nonzero shift `s`, both `D`, `g(A)`, and the quadratic term `s^2 g(B)`
cancel identically in the two-point difference

    (2 * s)⁻¹ • (Q(A + s • B) - Q(A - s • B)) = -cross(A, B) = quarticThirdForcing A B.

At `s = √(δ^3) = δ^(3/2)` (or any `s ≥ √(δ^3)`), this eliminates stage 2
(`quarticThirdForcing`) completely from two quadratic (`i = 1`) responses at the
exact same movement and comparison prices `(K, L)`, while the smooth mean shift
`± √(δ^3) • B` adds only `K * h^(-1/40)` (`5` primary units at `K = 5`) to the
native mean price on the unchanged `MixedPrimaryCover`.

Moreover, taking `s = 2 * √(δ^3)` halves the cubic price to `(K / 2, L / 2)`
and lets the same two quadratic responses `Up, Um` for `A ± 2 √(δ^3) • B`,
together with `B` (for `A`) and two further quadratic responses `Vp, Vm` for
`A ± 2 δ^3 • C` (shift cost only `K * h^(-1/40) = 5 * h^(-1/40)`), produce the
stage-3 quartic response

    T = (8 * δ^3)⁻¹ • (Up + Um - 2 • B + 2 • Vp - 2 • Vm)

with exact price `(K, L)` (`5` at `K = 5`) and `h ≤ δ^3`.  Thus all three
higher stages (`B`, `C`, `T`) reduce to five calls to a single quadratic
(`i = 1`) solver on `U` and single-term smooth mean shifts of cost at most
`10 * h^(-1/40)` on the exact same `MixedPrimaryCover`.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

namespace NeonCubicElimination

universe u v

/-! ## Section 1: Pure algebraic and normed-space polarization primitives -/

/-- Two-point antisymmetric polarization operator `(2 * s)⁻¹ • (Up - Um)`. -/
def cubicProject {V : Type*} [AddCommGroup V] [Module ℝ V] (s : ℝ) (Up Um : V) : V :=
  (2 * s)⁻¹ • (Up - Um)

/-- Amplification price of `cubicProject`: `(2 * s)⁻¹ * (Q + Q) = s⁻¹ * Q`. -/
def cubicPrice (s Q : ℝ) : ℝ := s⁻¹ * Q

/-- Five-point quartic polarization operator reusing `(B, Up, Um)` and two cubic-axis calls `(Vp, Vm)`. -/
def quarticFiveProject {V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : ℝ) (B Up Um Vp Vm : V) : V :=
  (8 * t)⁻¹ • (Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm)

/-- Amplification price of `quarticFiveProject`: `(8 * t)⁻¹ * (8 * Q) = t⁻¹ * Q`. -/
def quarticFivePrice (t Q : ℝ) : ℝ := t⁻¹ * Q

private theorem cubic_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s K Q : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    {Up Um : V} (a : K * ‖Up‖ ≤ Q) (b : K * ‖Um‖ ≤ Q) :
    K * ‖cubicProject s Up Um‖ ≤ cubicPrice s Q := by
  have tri : ‖Up - Um‖ ≤ ‖Up‖ + ‖Um‖ := norm_sub_le Up Um
  have hsum : K * ‖Up - Um‖ ≤ 2 * Q := by
    linarith only [mul_le_mul_of_nonneg_left tri hK, a, b]
  have hs0 : s ≠ 0 := hs.ne'
  unfold cubicProject cubicPrice
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * s)⁻¹), mul_left_comm]
  calc
    (2 * s)⁻¹ * (K * ‖Up - Um‖) ≤ (2 * s)⁻¹ * (2 * Q) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = s⁻¹ * Q := by field_simp

private theorem cubic_jet {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s K Q : ℝ} (hs : 0 < s) (hK : 0 ≤ K) {j : ℕ} {z : CriticalEmbedding.E n}
    {f g : CriticalEmbedding.E n → V}
    (df : ContDiffAt ℝ j f z) (dg : ContDiffAt ℝ j g z)
    (a : K * ‖iteratedFDeriv ℝ j f z‖ ≤ Q) (b : K * ‖iteratedFDeriv ℝ j g z‖ ≤ Q) :
    ContDiffAt ℝ j (cubicProject s f g) z ∧
      K * ‖iteratedFDeriv ℝ j (cubicProject s f g) z‖ ≤ cubicPrice s Q := by
  have hsub : ContDiffAt ℝ j (f - g) z := df.sub dg
  refine ⟨hsub.const_smul (2 * s)⁻¹, ?_⟩
  unfold cubicProject
  rw [iteratedFDeriv_const_smul_apply hsub, iteratedFDeriv_sub_apply df dg]
  exact cubic_norm_bound hs hK a b

private theorem quartic_five_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {B Up Um Vp Vm : V}
    (hB : K * ‖B‖ ≤ Q) (hUp : K * ‖Up‖ ≤ Q) (hUm : K * ‖Um‖ ≤ Q)
    (hVp : K * ‖Vp‖ ≤ Q) (hVm : K * ‖Vm‖ ≤ Q) :
    K * ‖quarticFiveProject t B Up Um Vp Vm‖ ≤ quarticFivePrice t Q := by
  have tri : ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖ ≤
      ‖Up‖ + ‖Um‖ + 2 * ‖B‖ + 2 * ‖Vp‖ + 2 * ‖Vm‖ := by
    have h1 := norm_add_le (Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp) ((-2 : ℝ) • Vm)
    have h2 := norm_add_le (Up + Um + (-2 : ℝ) • B) ((2 : ℝ) • Vp)
    have h3 := norm_add_le (Up + Um) ((-2 : ℝ) • B)
    have h4 := norm_add_le Up Um
    have sB : ‖(-2 : ℝ) • B‖ = 2 * ‖B‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have sVp : ‖(2 : ℝ) • Vp‖ = 2 * ‖Vp‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have sVm : ‖(-2 : ℝ) • Vm‖ = 2 * ‖Vm‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, h3, h4, sB, sVp, sVm]
  have hsum : K * ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖ ≤ 8 * Q := by
    linarith only [mul_le_mul_of_nonneg_left tri hK, hB, hUp, hUm, hVp, hVm]
  have ht0 : t ≠ 0 := ht.ne'
  unfold quarticFiveProject quarticFivePrice
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (8 * t)⁻¹), mul_left_comm]
  calc
    (8 * t)⁻¹ * (K * ‖Up + Um + (-2 : ℝ) • B + (2 : ℝ) • Vp + (-2 : ℝ) • Vm‖)
        ≤ (8 * t)⁻¹ * (8 * Q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = t⁻¹ * Q := by field_simp

private theorem quartic_five_jet {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (ht : 0 < t) (hK : 0 ≤ K) {j : ℕ} {z : CriticalEmbedding.E n}
    {fB fUp fUm fVp fVm : CriticalEmbedding.E n → V}
    (dB : ContDiffAt ℝ j fB z) (dUp : ContDiffAt ℝ j fUp z) (dUm : ContDiffAt ℝ j fUm z)
    (dVp : ContDiffAt ℝ j fVp z) (dVm : ContDiffAt ℝ j fVm z)
    (hB : K * ‖iteratedFDeriv ℝ j fB z‖ ≤ Q)
    (hUp : K * ‖iteratedFDeriv ℝ j fUp z‖ ≤ Q)
    (hUm : K * ‖iteratedFDeriv ℝ j fUm z‖ ≤ Q)
    (hVp : K * ‖iteratedFDeriv ℝ j fVp z‖ ≤ Q)
    (hVm : K * ‖iteratedFDeriv ℝ j fVm z‖ ≤ Q) :
    ContDiffAt ℝ j (quarticFiveProject t fB fUp fUm fVp fVm) z ∧
      K * ‖iteratedFDeriv ℝ j (quarticFiveProject t fB fUp fUm fVp fVm) z‖ ≤
        quarticFivePrice t Q := by
  have dB' : ContDiffAt ℝ j ((-2 : ℝ) • fB) z := dB.const_smul _
  have dVp' : ContDiffAt ℝ j ((2 : ℝ) • fVp) z := dVp.const_smul _
  have dVm' : ContDiffAt ℝ j ((-2 : ℝ) • fVm) z := dVm.const_smul _
  have s1 : ContDiffAt ℝ j (fUp + fUm) z := dUp.add dUm
  have s2 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB) z := s1.add dB'
  have s3 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB + (2 : ℝ) • fVp) z := s2.add dVp'
  have s4 : ContDiffAt ℝ j (fUp + fUm + (-2 : ℝ) • fB + (2 : ℝ) • fVp + (-2 : ℝ) • fVm) z :=
    s3.add dVm'
  refine ⟨s4.const_smul (8 * t)⁻¹, ?_⟩
  unfold quarticFiveProject
  rw [iteratedFDeriv_const_smul_apply s4, iteratedFDeriv_add_apply s3 dVm',
    iteratedFDeriv_add_apply s2 dVp', iteratedFDeriv_add_apply s1 dB',
    iteratedFDeriv_add_apply dUp dUm, iteratedFDeriv_const_smul_apply dB,
    iteratedFDeriv_const_smul_apply dVp, iteratedFDeriv_const_smul_apply dVm]
  exact quartic_five_norm_bound ht hK hB hUp hUm hVp hVm

/-! ## Section 2: Exact exponent and budget arithmetic -/

private def quadBudget (K h δ : ℝ) : ℝ := K * (h^(1 - 1 / 40 : ℝ) * δ^(-3 / 2 : ℝ))
private def quadEnergy (L h : ℝ) : ℝ := L * h^(2 + 1 / 8 : ℝ)

private theorem sqrt_cube_rpow {δ : ℝ} (dp : 0 < δ) :
    Real.sqrt (δ ^ 3) = δ ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
  exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num)

private theorem cubic_polar_charges {h δ K L c s : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : 0 < c)
    (fit : h ≤ δ ^ 3) (shift : c * Real.sqrt (δ ^ 3) ≤ s) :
    |Real.sqrt h| ^ 3 * cubicPrice s (quadBudget K h δ / h) ≤
      (K / c) * (h ^ (((2 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (2 : ℝ) / 2)) ∧
    |Real.sqrt h| ^ 3 * cubicPrice s (quadEnergy L h / h) ≤ (L / c) * h ^ (2 + 1 / 8 : ℝ) := by
  have hsqrt3 : |Real.sqrt h| ^ 3 = h * Real.sqrt h := by
    rw [abs_of_nonneg (Real.sqrt_nonneg h), pow_succ, Real.sq_sqrt hp.le]
  have hpos : 0 < c * Real.sqrt (δ ^ 3) := mul_pos hc (Real.sqrt_pos.2 (pow_pos dp 3))
  have hinv : s⁻¹ ≤ (c * Real.sqrt (δ ^ 3))⁻¹ := inv_anti₀ hpos shift
  rw [hsqrt3]
  constructor
  · have hq : 0 ≤ quadBudget K h δ / h := by unfold quadBudget; positivity
    have step : (h * Real.sqrt h) * cubicPrice s (quadBudget K h δ / h) ≤
        (h * Real.sqrt h) * cubicPrice (c * Real.sqrt (δ ^ 3)) (quadBudget K h δ / h) := by
      unfold cubicPrice
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hq) (by positivity)
    refine step.trans (le_of_eq ?_)
    unfold cubicPrice quadBudget
    rw [sqrt_cube_rpow dp, Real.sqrt_eq_rpow]
    have hpow : h ^ (1 / 2 : ℝ) * h ^ (1 - 1 / 40 : ℝ) = h ^ (((2 : ℝ) + 1) / 2 - 1 / 40) := by
      rw [← Real.rpow_add hp]
      exact congrArg (fun b : ℝ ↦ h ^ b) (by norm_num)
    have dpow : (δ ^ (3 / 2 : ℝ))⁻¹ * δ ^ (-3 / 2 : ℝ) = δ ^ (-3 * (2 : ℝ) / 2) := by
      rw [← Real.rpow_neg dp.le, ← Real.rpow_add dp]
      exact congrArg (fun b : ℝ ↦ δ ^ b) (by norm_num)
    have hh0 : h ≠ 0 := hp.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hd0 : δ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
    calc
      (h * h ^ (1 / 2 : ℝ)) * ((c * δ ^ (3 / 2 : ℝ))⁻¹ * (K * (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-3 / 2 : ℝ)) / h))
          = (K / c) * ((h ^ (1 / 2 : ℝ) * h ^ (1 - 1 / 40 : ℝ)) * ((δ ^ (3 / 2 : ℝ))⁻¹ * δ ^ (-3 / 2 : ℝ))) := by
            field_simp
      _ = (K / c) * (h ^ (((2 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (2 : ℝ) / 2)) := by
            rw [hpow, dpow]
  · have hq : 0 ≤ quadEnergy L h / h := by unfold quadEnergy; positivity
    have step : (h * Real.sqrt h) * cubicPrice s (quadEnergy L h / h) ≤
        (h * Real.sqrt h) * cubicPrice (c * Real.sqrt (δ ^ 3)) (quadEnergy L h / h) := by
      unfold cubicPrice
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hq) (by positivity)
    refine step.trans ?_
    have hEq : (h * Real.sqrt h) * cubicPrice (c * Real.sqrt (δ ^ 3)) (quadEnergy L h / h) =
        (Real.sqrt h / Real.sqrt (δ ^ 3)) * ((L / c) * h ^ (2 + 1 / 8 : ℝ)) := by
      unfold cubicPrice quadEnergy
      have hh0 : h ≠ 0 := hp.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have hd0 : Real.sqrt (δ ^ 3) ≠ 0 := (Real.sqrt_pos.2 (pow_pos dp 3)).ne'
      field_simp
    rw [hEq]
    have hrat : Real.sqrt h / Real.sqrt (δ ^ 3) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.2 (pow_pos dp 3))).2 (Real.sqrt_le_sqrt fit)
    exact mul_le_of_le_one_left (by positivity) hrat

private theorem quartic_five_charges {h δ K L : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hL : 0 ≤ L) (fit : h ≤ δ ^ 3) :
    |Real.sqrt h| ^ 4 * quarticFivePrice (δ ^ 3) (quadBudget K h δ / h) ≤
      K * (h ^ (((3 : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (3 : ℝ) / 2)) ∧
    |Real.sqrt h| ^ 4 * quarticFivePrice (δ ^ 3) (quadEnergy L h / h) ≤ L * h ^ (2 + 1 / 8 : ℝ) := by
  have paid (Q : ℝ) : h ^ 2 * quarticFivePrice (δ ^ 3) (Q / h) = h * Q / δ ^ 3 := by
    unfold quarticFivePrice
    have hh0 : h ≠ 0 := hp.ne'
    have hd0 : δ ^ 3 ≠ 0 := (pow_pos dp 3).ne'
    field_simp
  rw [abs_of_nonneg (Real.sqrt_nonneg h), show (Real.sqrt h) ^ 4 = ((Real.sqrt h) ^ 2) ^ 2 by ring,
    Real.sq_sqrt hp.le, paid, paid]
  constructor
  · apply le_of_eq
    unfold quadBudget
    rw [show (((3 : ℝ) + 1) / 2 - 1 / 40) = 1 + (1 - 1 / 40) by norm_num, Real.rpow_add hp,
      Real.rpow_one, show (-3 * (3 : ℝ) / 2) = -3 / 2 - ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_sub dp, Real.rpow_natCast]
    ring
  · unfold quadEnergy
    rw [div_le_iff₀ (pow_pos dp 3), mul_comm h]
    exact mul_le_mul_of_nonneg_left fit (by positivity)

private theorem shift_scale_fee {i : ℕ} {h δ K α P a : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hα : 0 ≤ α) (hP : 0 ≤ P)
    (degree : |Real.sqrt h| ^ (i + 1) * P ≤
      K * (h ^ (((i : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i : ℝ) / 2)))
    (small : |a| ≤ α * (Real.sqrt (δ ^ 3)) ^ i) :
    |a| * P ≤ (α * K) * h ^ (-(1 / 40 : ℝ)) := by
  have hp' : 0 < |Real.sqrt h| ^ (i + 1) := by positivity
  have hpw : |Real.sqrt h| ^ (i + 1) = h ^ (((i : ℝ) + 1) / 2) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun b : ℝ ↦ h ^ b) (by ring)
  have dpw : (Real.sqrt (δ ^ 3)) ^ i = δ ^ (3 * (i : ℝ) / 2) := by
    rw [sqrt_cube_rpow dp, ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
    exact congrArg (fun b : ℝ ↦ δ ^ b) (by ring)
  apply (mul_le_mul_of_nonneg_right small hP).trans
  apply le_of_mul_le_mul_left _ hp'
  calc
    |Real.sqrt h| ^ (i + 1) * (α * (Real.sqrt (δ ^ 3)) ^ i * P)
        = (α * (Real.sqrt (δ ^ 3)) ^ i) * (|Real.sqrt h| ^ (i + 1) * P) := by ring
    _ ≤ (α * (Real.sqrt (δ ^ 3)) ^ i) *
        (K * (h ^ (((i : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left degree (by positivity)
    _ = |Real.sqrt h| ^ (i + 1) * ((α * K) * h ^ (-(1 / 40 : ℝ))) := by
        rw [hpw, dpw, sub_eq_add_neg, Real.rpow_add hp, neg_mul, neg_div, Real.rpow_neg dp.le]
        have nz : δ ^ (3 * (i : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos dp _).ne'
        field_simp

/-! ## Section 3: Manifold tensor, forcing, and defect-error identities -/

section ManifoldIdentities

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- Raw quadratic source `D - g(V)` for an arbitrary smooth displacement `V`. -/
def quadSource («D» : Demand) (V : M → Y) : Tensor :=
  «D».val - inducedMetric (I := IM) V

/-- Positive displaced seed `A.field + s • B.field`. -/
def cubicPlus (s : ℝ) (A B : QuarticWeight n M) : M → Y :=
  A.field + s • B.field

/-- Negative displaced seed `A.field + (-s) • B.field`. -/
def cubicMinus (s : ℝ) (A B : QuarticWeight n M) : M → Y :=
  A.field + (-s) • B.field

private theorem weight_field_smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem velocity_scale (F : M → Y) (hF : ContMDiff IM IY ∞ F) (x : M) (c : ℝ) :
    actualVelocity (I := IM) (c • F) x = c • actualVelocity (I := IM) F x := by
  unfold actualVelocity
  rw [ambientDerivative_const_rescale F hF]

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem velocity_sub (F G : M → Y) (hF : ContMDiff IM IY ∞ F) (hG : ContMDiff IM IY ∞ G)
    (x : M) :
    actualVelocity (I := IM) (F - G) x =
      actualVelocity (I := IM) F x - actualVelocity (I := IM) G x := by
  have eq : F - G = F + (-1 : ℝ) • G := by
    funext y
    simp [sub_eq_add_neg]
  rw [eq]
  unfold actualVelocity
  rw [ambientDerivative_add F ((-1 : ℝ) • G) hF (contMDiff_const_rescale G hG (-1)),
    ambientDerivative_const_rescale G hG, neg_one_smul, sub_eq_add_neg]

private theorem gram_line (A : M → Y) (hA : ContMDiff IM IY ∞ A) (B : QuarticWeight n M)
    (x : M) (u v : TangentSpace IM x) (c : ℝ) :
    inducedMetric (I := IM) (A + c • B.field) x u v =
      inducedMetric (I := IM) A x u v + c * metricCrossTerm (I := IM) A B.field x u v +
        c ^ 2 * inducedMetric (I := IM) B.field x u v := by
  have mov : actualVelocity (I := IM) (A + c • B.field) x =
      actualVelocity (I := IM) A x + c • actualVelocity (I := IM) B.field x := by
    unfold actualVelocity
    rw [ambientDerivative_add _ _ hA (contMDiff_const_rescale _ (weight_field_smooth B) c),
      ambientDerivative_const_rescale _ (weight_field_smooth B)]
  let val := fun (F : M → Y) (w : TangentSpace IM x) ↦ actualVelocity (I := IM) F x w
  change inner ℝ (val (A + c • B.field) u) (val (A + c • B.field) v) =
    inner ℝ (val A u) (val A v) +
    c * (inner ℝ (val A u) (val B.field v) + inner ℝ (val B.field u) (val A v)) +
    c ^ 2 * inner ℝ (val B.field u) (val B.field v)
  unfold val
  rw [mov]
  simp only [add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Exact two-point polarization identity for the cubic forcing `quarticThirdForcing A B`.
Both `D`, `g(A)`, and `s^2 g(B)` cancel identically. -/
theorem cubic_polar_identity {s : ℝ} (hs : s ≠ 0) («D» : Demand)
    (A B : QuarticWeight n M) (x : M) (u v : TangentSpace IM x) :
    quarticThirdForcing A B x u v =
      cubicProject s (quadSource «D» (cubicPlus s A B) x u v)
        (quadSource «D» (cubicMinus s A B) x u v) := by
  let G := fun (F : M → Y) ↦ inducedMetric (I := IM) F x u v
  change -metricCrossTerm (I := IM) A.field B.field x u v =
    (2 * s)⁻¹ * ((«D».val x u v - G (cubicPlus s A B)) -
      («D».val x u v - G (cubicMinus s A B)))
  unfold G cubicPlus cubicMinus
  rw [gram_line A.field (weight_field_smooth A) B x u v s,
    gram_line A.field (weight_field_smooth A) B x u v (-s), neg_sq]
  field_simp
  ring

/-- Exact five-point polarization identity for `quarticFourthForcing A B C`. -/
theorem quartic_five_polar_identity {t : ℝ} (ht : 0 < t) («D» : Demand)
    (A B C : QuarticWeight n M) (x : M) (u v : TangentSpace IM x) :
    quarticFourthForcing A B C x u v =
      quarticFiveProject t
        (quadSource «D» A.field x u v)
        (quadSource «D» (cubicPlus (2 * Real.sqrt t) A B) x u v)
        (quadSource «D» (cubicMinus (2 * Real.sqrt t) A B) x u v)
        (quadSource «D» (cubicPlus (2 * t) A C) x u v)
        (quadSource «D» (cubicMinus (2 * t) A C) x u v) := by
  let G := fun (F : M → Y) ↦ inducedMetric (I := IM) F x u v
  change -(metricCrossTerm (I := IM) A.field C.field x u v + G B.field) =
    (8 * t)⁻¹ *
      ((«D».val x u v - G (cubicPlus (2 * Real.sqrt t) A B)) +
       («D».val x u v - G (cubicMinus (2 * Real.sqrt t) A B)) +
       (-2) * («D».val x u v - G A.field) +
       2 * («D».val x u v - G (cubicPlus (2 * t) A C)) +
       (-2) * («D».val x u v - G (cubicMinus (2 * t) A C)))
  unfold G cubicPlus cubicMinus
  rw [gram_line A.field (weight_field_smooth A) B x u v (2 * Real.sqrt t),
    gram_line A.field (weight_field_smooth A) B x u v (-(2 * Real.sqrt t)),
    gram_line A.field (weight_field_smooth A) C x u v (2 * t),
    gram_line A.field (weight_field_smooth A) C x u v (-(2 * t)),
    neg_sq, neg_sq, mul_pow (2 : ℝ) (Real.sqrt t), Real.sq_sqrt ht.le]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- Smooth mean field reconstructed by two-point cubic polarization. -/
def cubicAnswer (s : ℝ) (Up Um : QuarticWeight n M) : QuarticMeanField n M where
  field := cubicProject s Up.field Um.field
  smooth := contMDiff_const_rescale _ ((weight_field_smooth Up).sub (weight_field_smooth Um)) (2 * s)⁻¹

/-- Zero-mode `QuarticWeight` reconstructed by two-point cubic polarization. -/
def cubicWeight (s : ℝ) (Up Um : QuarticWeight n M) : QuarticWeight n M :=
  QuarticWeight.fromComponents (fun j : Fin 0 ↦ Fin.elim0 j)
    (cubicAnswer s Up Um) (fun j : Fin 0 ↦ Fin.elim0 j)

@[simp] theorem cubicWeight_count (s : ℝ) (Up Um : QuarticWeight n M) :
    (cubicWeight s Up Um).count = 0 := rfl

theorem cubicWeight_field (s : ℝ) (Up Um : QuarticWeight n M) :
    (cubicWeight s Up Um).field = cubicProject s Up.field Um.field := by
  change cubicProject s Up.field Um.field +
    ∑ j : Fin 0, (Fin.elim0 j : QuarticModeField n M).realField = cubicProject s Up.field Um.field
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Smooth mean field reconstructed by five-point quartic polarization. -/
def quarticFiveAnswer (t : ℝ) (B Up Um Vp Vm : QuarticWeight n M) : QuarticMeanField n M where
  field := quarticFiveProject t B.field Up.field Um.field Vp.field Vm.field
  smooth := contMDiff_const_rescale _
    ((((weight_field_smooth Up).add (weight_field_smooth Um)).add
        (contMDiff_const_rescale _ (weight_field_smooth B) (-2))).add
      (contMDiff_const_rescale _ (weight_field_smooth Vp) 2) |>.add
      (contMDiff_const_rescale _ (weight_field_smooth Vm) (-2))) (8 * t)⁻¹

/-- Zero-mode `QuarticWeight` reconstructed by five-point quartic polarization. -/
def quarticFiveWeight (t : ℝ) (B Up Um Vp Vm : QuarticWeight n M) : QuarticWeight n M :=
  QuarticWeight.fromComponents (fun j : Fin 0 ↦ Fin.elim0 j)
    (quarticFiveAnswer t B Up Um Vp Vm) (fun j : Fin 0 ↦ Fin.elim0 j)

@[simp] theorem quarticFiveWeight_count (t : ℝ) (B Up Um Vp Vm : QuarticWeight n M) :
    (quarticFiveWeight t B Up Um Vp Vm).count = 0 := rfl

private theorem cubic_linear (F : M → Y) (Up Um : QuarticWeight n M) (σ s : ℝ)
    (x : M) (u v : TangentSpace IM x) :
    linearStrain (I := IM) σ F (cubicAnswer s Up Um).field x u v =
      cubicProject s (linearStrain (I := IM) σ F Up.field x u v)
        (linearStrain (I := IM) σ F Um.field x u v) := by
  have hsub : ContMDiff IM IY ∞ (Up.field - Um.field) :=
    (weight_field_smooth Up).sub (weight_field_smooth Um)
  have mov : actualVelocity (I := IM) (cubicAnswer s Up Um).field x =
      cubicProject s (actualVelocity (I := IM) Up.field x)
        (actualVelocity (I := IM) Um.field x) := by
    change actualVelocity (I := IM) ((2 * s)⁻¹ • (Up.field - Um.field)) x = _
    rw [velocity_scale _ hsub, velocity_sub _ _ (weight_field_smooth Up) (weight_field_smooth Um)]
    rfl
  let op := fun (P : M → Y) (a : TangentSpace IM x) ↦ actualVelocity (I := IM) P x a
  let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F u) (op P v) + inner ℝ (op P u) (op F v))
  change S (cubicAnswer s Up Um).field = cubicProject s (S Up.field) (S Um.field)
  unfold S op
  rw [mov]
  simp only [cubicProject, sub_apply, smul_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

private theorem quartic_five_linear (F : M → Y) (B Up Um Vp Vm : QuarticWeight n M) (σ t : ℝ)
    (x : M) (u v : TangentSpace IM x) :
    linearStrain (I := IM) σ F (quarticFiveAnswer t B Up Um Vp Vm).field x u v =
      quarticFiveProject t
        (linearStrain (I := IM) σ F B.field x u v)
        (linearStrain (I := IM) σ F Up.field x u v)
        (linearStrain (I := IM) σ F Um.field x u v)
        (linearStrain (I := IM) σ F Vp.field x u v)
        (linearStrain (I := IM) σ F Vm.field x u v) := by
  have hB := contMDiff_const_rescale _ (weight_field_smooth B) (-2)
  have hVp := contMDiff_const_rescale _ (weight_field_smooth Vp) 2
  have hVm := contMDiff_const_rescale _ (weight_field_smooth Vm) (-2)
  have s1 := (weight_field_smooth Up).add (weight_field_smooth Um)
  have s2 := s1.add hB
  have s3 := s2.add hVp
  have s4 := s3.add hVm
  have mov : actualVelocity (I := IM) (quarticFiveAnswer t B Up Um Vp Vm).field x =
      quarticFiveProject t
        (actualVelocity (I := IM) B.field x)
        (actualVelocity (I := IM) Up.field x)
        (actualVelocity (I := IM) Um.field x)
        (actualVelocity (I := IM) Vp.field x)
        (actualVelocity (I := IM) Vm.field x) := by
    change actualVelocity (I := IM)
      ((8 * t)⁻¹ • (Up.field + Um.field + (-2 : ℝ) • B.field +
        (2 : ℝ) • Vp.field + (-2 : ℝ) • Vm.field)) x = _
    rw [velocity_scale _ s4]
    unfold actualVelocity quarticFiveProject
    rw [ambientDerivative_add _ _ s3 hVm, ambientDerivative_add _ _ s2 hVp,
      ambientDerivative_add _ _ s1 hB,
      ambientDerivative_add _ _ (weight_field_smooth Up) (weight_field_smooth Um),
      ambientDerivative_const_rescale _ (weight_field_smooth B),
      ambientDerivative_const_rescale _ (weight_field_smooth Vp),
      ambientDerivative_const_rescale _ (weight_field_smooth Vm)]
  let op := fun (P : M → Y) (a : TangentSpace IM x) ↦ actualVelocity (I := IM) P x a
  let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F u) (op P v) + inner ℝ (op P u) (op F v))
  change S (quarticFiveAnswer t B Up Um Vp Vm).field =
    quarticFiveProject t (S B.field) (S Up.field) (S Um.field) (S Vp.field) (S Vm.field)
  unfold S op
  rw [mov]
  simp only [quarticFiveProject, add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- Chart-level linear-strain defect of a field `P` against forcing `H`. -/
def defectError (e : OpenPartialHomeomorph M X) (u v : X) (H : Tensor) (F P : M → Y) (σ : ℝ) :
    X → ℝ :=
  fun y ↦ quarticPacketComponent e u v H y -
    quarticPacketComponent e u v (linearStrain (I := IM) σ F P) y

private theorem cubic_polar_error {s : ℝ} (hs : s ≠ 0) («D» : Demand)
    (A B Up Um : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X)
    (F : M → Y) (σ : ℝ) :
    defectError e u v (quarticThirdForcing A B) F (cubicAnswer s Up Um).field σ =
      cubicProject s
        (defectError e u v (quadSource «D» (cubicPlus s A B)) F Up.field σ)
        (defectError e u v (quadSource «D» (cubicMinus s A B)) F Um.field σ) := by
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  change quarticThirdForcing A B x a d -
      linearStrain (I := IM) σ F (cubicAnswer s Up Um).field x a d =
    cubicProject s
      (quadSource «D» (cubicPlus s A B) x a d - linearStrain (I := IM) σ F Up.field x a d)
      (quadSource «D» (cubicMinus s A B) x a d - linearStrain (I := IM) σ F Um.field x a d)
  rw [cubic_polar_identity hs «D», cubic_linear]
  simp only [cubicProject, smul_eq_mul]
  ring

private theorem quartic_five_polar_error {t : ℝ} (ht : 0 < t) («D» : Demand)
    (A B C Up Um Vp Vm : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X)
    (F : M → Y) (σ : ℝ) :
    defectError e u v (quarticFourthForcing A B C) F (quarticFiveAnswer t B Up Um Vp Vm).field σ =
      quarticFiveProject t
        (defectError e u v (quadSource «D» A.field) F B.field σ)
        (defectError e u v (quadSource «D» (cubicPlus (2 * Real.sqrt t) A B)) F Up.field σ)
        (defectError e u v (quadSource «D» (cubicMinus (2 * Real.sqrt t) A B)) F Um.field σ)
        (defectError e u v (quadSource «D» (cubicPlus (2 * t) A C)) F Vp.field σ)
        (defectError e u v (quadSource «D» (cubicMinus (2 * t) A C)) F Vm.field σ) := by
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  change quarticFourthForcing A B C x a d -
      linearStrain (I := IM) σ F (quarticFiveAnswer t B Up Um Vp Vm).field x a d =
    quarticFiveProject t
      (quadSource «D» A.field x a d - linearStrain (I := IM) σ F B.field x a d)
      (quadSource «D» (cubicPlus (2 * Real.sqrt t) A B) x a d - linearStrain (I := IM) σ F Up.field x a d)
      (quadSource «D» (cubicMinus (2 * Real.sqrt t) A B) x a d - linearStrain (I := IM) σ F Um.field x a d)
      (quadSource «D» (cubicPlus (2 * t) A C) x a d - linearStrain (I := IM) σ F Vp.field x a d)
      (quadSource «D» (cubicMinus (2 * t) A C) x a d - linearStrain (I := IM) σ F Vm.field x a d)
  rw [quartic_five_polar_identity ht «D», quartic_five_linear]
  simp only [quarticFiveProject, smul_eq_mul]
  ring

/-! ## Section 4: Extracting native and defect jets from quadratic responses -/

private theorem slot_defect_jet {W : QuarticWeight n M} {H : Tensor}
    {F : M → Y} {μ δ : ℝ} {e : OpenPartialHomeomorph M X}
    {a d z : X} {k : ℕ} {fee : ℝ} (q : QuarticWeightSlot W H F μ δ e a d z k fee)
    (hF : ContMDiff IM IY ∞ F) (hμ : μ ≠ 0) (hδ : 0 ≤ δ) :
    ContDiffAt ℝ k (defectError e a d H F W.field μ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (defectError e a d H F W.field μ) z‖ ≤ fee * (‖a‖ * ‖d‖) := by
  classical
  let meanErr := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F W.mean) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ W.wavelength j * (q.carrier j y * q.transport j y).re
  let Y' := defectError e a d H F W.field μ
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
    (δ h σ K L : ℝ) (F : M → Y) (H : Tensor) (W : QuarticWeight n M) : Prop where
  move : NativePacketBound e z (m + 2) δ W.field (quadBudget K h δ / h)
  defect : ∀ k ≤ m, ∀ a d : X, ContDiffAt ℝ k (defectError e a d H F W.field σ) z ∧
    δ ^ k * ‖iteratedFDeriv ℝ k (defectError e a d H F W.field σ) z‖ ≤
      (quadEnergy L h / h) * (‖a‖ * ‖d‖)

private theorem extract_quad_response {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ h σ K L : ℝ} {F : M → Y} {H : Tensor} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (dp : 0 < δ) (hp : 0 < h) (sn : σ ≠ 0) (hF : ContMDiff IM IY ∞ F)
    (q : QuarticWeightPrices 1 H W F e z m (Real.sqrt h) σ h δ K L) :
    QuadResponse e z m δ h σ K L F H W := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound 1 e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have fee : q.meanPrice + ∑ j, q.packetPrice j ≤ quadBudget K h δ / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have deg := q.degree
    change |Real.sqrt h| ^ 2 * (q.meanPrice + ∑ j, q.packetPrice j) ≤
      K * (h ^ ((((1 : ℕ) : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * ((1 : ℕ) : ℝ) / 2)) at deg
    rw [Nat.cast_one, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one] at deg
    exact deg
  refine ⟨⟨bound.1.trans fee, ?_⟩, ?_⟩
  · intro j hj
    have d := bound.2.2 j hj
    rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz] at d
    exact d.trans fee
  intro k hk a d
  obtain ⟨data⟩ := q.slot k hk a d
  have got := slot_defect_jet data hF sn dp.le
  have cap : q.errorPrice k ≤ quadEnergy L h / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have err := q.error k hk
    change |Real.sqrt h| ^ 2 * q.errorPrice k ≤ quadEnergy L h at err
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.le] at err
  exact ⟨got.1, got.2.trans (mul_le_mul_of_nonneg_right cap (by positivity))⟩

private theorem cubic_polar_moves {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ s q : ℝ} {Up Um : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (hs : 0 < s) (dp : 0 < δ)
    (a : NativePacketBound e z m δ Up.field q)
    (b : NativePacketBound e z m δ Um.field q) :
    NativePacketBound e z m δ (cubicAnswer s Up Um).field (cubicPrice s q) := by
  constructor
  · change ‖cubicProject s (Up.field (e.symm z)) (Um.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using cubic_norm_bound (Up := Up.field (e.symm z))
      (Um := Um.field (e.symm z)) hs (zero_le_one : (0 : ℝ) ≤ 1)
      ((one_mul _).le.trans a.1) ((one_mul _).le.trans b.1)
  intro j hj
  let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
  have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j + 1 : ℕ) (f P) z :=
    ((((weight_field_smooth P).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
      δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f P) z‖ ≤ q := by
    rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact p.2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (cubic_jet hs (pow_nonneg dp.le j) (reg Up) (reg Um) (pay Up a) (pay Um b)).2

private theorem quartic_five_moves {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ t q : ℝ} {B Up Um Vp Vm : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (ht : 0 < t) (dp : 0 < δ)
    (hB : NativePacketBound e z m δ B.field q)
    (hUp : NativePacketBound e z m δ Up.field q)
    (hUm : NativePacketBound e z m δ Um.field q)
    (hVp : NativePacketBound e z m δ Vp.field q)
    (hVm : NativePacketBound e z m δ Vm.field q) :
    NativePacketBound e z m δ (quarticFiveAnswer t B Up Um Vp Vm).field (quarticFivePrice t q) := by
  constructor
  · change ‖quarticFiveProject t (B.field (e.symm z)) (Up.field (e.symm z)) (Um.field (e.symm z))
      (Vp.field (e.symm z)) (Vm.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using quartic_five_norm_bound
      (B := B.field (e.symm z)) (Up := Up.field (e.symm z)) (Um := Um.field (e.symm z))
      (Vp := Vp.field (e.symm z)) (Vm := Vm.field (e.symm z)) ht (zero_le_one : (0 : ℝ) ≤ 1)
      ((one_mul _).le.trans hB.1) ((one_mul _).le.trans hUp.1) ((one_mul _).le.trans hUm.1)
      ((one_mul _).le.trans hVp.1) ((one_mul _).le.trans hVm.1)
  intro j hj
  let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
  have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j + 1 : ℕ) (f P) z :=
    ((((weight_field_smooth P).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
      δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f P) z‖ ≤ q := by
    rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact p.2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (quartic_five_jet ht (pow_nonneg dp.le j)
    (reg B) (reg Up) (reg Um) (reg Vp) (reg Vm)
    (pay B hB) (pay Up hUp) (pay Um hUm) (pay Vp hVp) (pay Vm hVm)).2

/-! ## Section 5: Parameter-stripped stage-elimination theorems -/

private theorem cubic_component_solve_of_weight_prices
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ K L c s : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : 0 < c)
    (fit : h ≤ δ ^ 3) (shift : c * Real.sqrt (δ ^ 3) ≤ s)
    {A B Up Um : QuarticWeight n M}
    (up : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicPlus s A B)) Up F (chart b) z m
        (Real.sqrt h) σ h δ K L))
    (um : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicMinus s A B)) Um F (chart b) z m
        (Real.sqrt h) σ h δ K L)) :
    QuarticComponentSolve chart obs 2 (quarticThirdForcing A B) F m (Real.sqrt h) σ h δ
      (K / c) (L / c) {cubicWeight s Up Um} := by
  have hs : 0 < s := (mul_pos hc (Real.sqrt_pos.2 (pow_pos dp 3))).trans_le shift
  obtain ⟨movement, accuracy⟩ := cubic_polar_charges hp dp hK hL hc fit shift
  let P := cubicAnswer s Up Um
  let fee := cubicPrice s (quadBudget K h δ / h)
  let err := cubicPrice s (quadEnergy L h / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun j ↦ Fin.elim0 j, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ ↦ fee,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ err, fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  refine ⟨0, data, {P}, fun _ j ↦ {modes j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro Z ⟨P', hP, V', _, eq⟩
    have eP : P' = P := hP
    subst P'
    have eV : V' = modes := funext fun j ↦ Fin.elim0 j
    subst V'
    exact eq
  · intro b z _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact movement
  · intro b z _ k _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact accuracy
  · intro b z hz
    have inside : z ∈ (chart b).target := hobs b hz
    have ru := extract_quad_response (hchart b) inside dp hp sn hF (up b z hz).some
    have rv := extract_quad_response (hchart b) inside dp hp sn hF (um b z hz).some
    refine ⟨cubic_polar_moves (hchart b) inside hs dp ru.move rv.move, ?_⟩
    intro k hk a d
    have r1 := ru.defect k hk a d
    have r2 := rv.defect k hk a d
    have total := cubic_jet hs (pow_nonneg dp.le k) r1.1 r2.1 r1.2 r2.2
    rw [← cubic_polar_error hs.ne' «D» A B Up Um] at total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change Nonempty (QuarticComponentJet
      (defectError (chart b) a d (quarticThirdForcing A B) F P.field σ) z k δ
      (err * (‖a‖ * ‖d‖)))
    refine ⟨⟨univ, isOpen_univ, mem_univ z, total.1.contDiffWithinAt, ?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    exact total.2.trans (le_of_eq (by unfold err cubicPrice; ring))
  · intro _ _ _ j
    exact Fin.elim0 j

/-- Eliminate stage 2 (`quarticThirdForcing A B`) from two quadratic (`i = 1`) responses
on `A ± s • B` with `c * √(δ^3) ≤ s`, yielding a zero-mode cubic solution at price `(K / c, L / c)`. -/
theorem cubic_solve_of_two_quadratic_responses_scaled
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ K L c s : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : 0 < c)
    (fit : h ≤ δ ^ 3) (shift : c * Real.sqrt (δ ^ 3) ≤ s)
    (A B : QuarticWeight n M)
    (pos : QuarticComponentSolve chart obs 1 (quadSource «D» (cubicPlus s A B)) F m
      (Real.sqrt h) σ h δ K L univ)
    (neg : QuarticComponentSolve chart obs 1 (quadSource «D» (cubicMinus s A B)) F m
      (Real.sqrt h) σ h δ K L univ) :
    ∃ C : QuarticWeight n M, C.count = 0 ∧
      QuarticComponentSolve chart obs 2 (quarticThirdForcing A B) F m
        (Real.sqrt h) σ h δ (K / c) (L / c) {C} := by
  obtain ⟨Up, _, up⟩ := QuarticComponentSolve.exists_weight pos
  obtain ⟨Um, _, um⟩ := QuarticComponentSolve.exists_weight neg
  exact ⟨cubicWeight s Up Um, rfl,
    cubic_component_solve_of_weight_prices hchart hobs hF sn hp dp hK hL hc fit shift up um⟩

/-- Exact stage-2 elimination from two quadratic (`i = 1`) responses on `A ± s • B` with
`√(δ^3) ≤ s`: preserves the exact movement and comparison prices `(K, L)` with zero modes. -/
theorem cubic_solve_of_two_quadratic_responses
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ K L s : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (fit : h ≤ δ ^ 3) (shift : Real.sqrt (δ ^ 3) ≤ s)
    (A B : QuarticWeight n M)
    (pos : QuarticComponentSolve chart obs 1 (quadSource «D» (cubicPlus s A B)) F m
      (Real.sqrt h) σ h δ K L univ)
    (neg : QuarticComponentSolve chart obs 1 (quadSource «D» (cubicMinus s A B)) F m
      (Real.sqrt h) σ h δ K L univ) :
    ∃ C : QuarticWeight n M, C.count = 0 ∧
      QuarticComponentSolve chart obs 2 (quarticThirdForcing A B) F m
        (Real.sqrt h) σ h δ K L {C} := by
  obtain ⟨C, hcnt, hsol⟩ := cubic_solve_of_two_quadratic_responses_scaled hchart hobs hF sn hp dp
    hK hL one_pos fit (by simpa only [one_mul] using shift) A B pos neg
  rw [div_one, div_one] at hsol
  exact ⟨C, hcnt, hsol⟩

private theorem quartic_five_component_solve_of_weight_prices
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ w K L : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hw : 0 < w) (fitw : w ≤ δ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (fit : h ≤ δ ^ 3)
    {A B C Up Um Vp Vm : QuarticWeight n M}
    (bP : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» A.field) B F (chart b) z m
        (Real.sqrt h) σ h δ K L))
    (upP : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicPlus (2 * Real.sqrt (δ ^ 3)) A B))
        Up F (chart b) z m (Real.sqrt h) σ h δ K L))
    (umP : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicMinus (2 * Real.sqrt (δ ^ 3)) A B))
        Um F (chart b) z m (Real.sqrt h) σ h δ K L))
    (vpP : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicPlus (2 * δ ^ 3) A C))
        Vp F (chart b) z m (Real.sqrt h) σ h δ K L))
    (vmP : ∀ b, ∀ z ∈ obs b,
      Nonempty (QuarticWeightPrices 1 (quadSource «D» (cubicMinus (2 * δ ^ 3) A C))
        Vm F (chart b) z m (Real.sqrt h) σ h δ K L)) :
    QuarticComponentSolve chart obs 3 (quarticFourthForcing A B C) F m (Real.sqrt h) σ h w
      K L {quarticFiveWeight (δ ^ 3) B Up Um Vp Vm} := by
  have pt : 0 < δ ^ 3 := pow_pos dp 3
  obtain ⟨movement, accuracy⟩ := quartic_five_charges hp dp hL fit
  let P := quarticFiveAnswer (δ ^ 3) B Up Um Vp Vm
  let fee := quarticFivePrice (δ ^ 3) (quadBudget K h δ / h)
  let err := quarticFivePrice (δ ^ 3) (quadEnergy L h / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun j ↦ Fin.elim0 j, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ ↦ fee,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ err, fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  refine ⟨0, data, {P}, fun _ j ↦ {modes j}, ?_, ?_, ?_, ⟨P, rfl, ?_⟩, ?_⟩
  · rintro Z ⟨P', hP, V', _, eq⟩
    have eP : P' = P := hP
    subst P'
    have eV : V' = modes := funext fun j ↦ Fin.elim0 j
    subst V'
    exact eq
  · intro b z _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have grow : δ ^ (-3 * (3 : ℝ) / 2) ≤ w ^ (-3 * (3 : ℝ) / 2) := by
      rw [show (-3 * (3 : ℝ) / 2) = -(9 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
        Real.rpow_neg dp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fitw (by norm_num))
    exact movement.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg hp.le _)) hK)
  · intro b z _ k _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact accuracy
  · intro b z hz
    have inside : z ∈ (chart b).target := hobs b hz
    have rB := extract_quad_response (hchart b) inside dp hp sn hF (bP b z hz).some
    have rUp := extract_quad_response (hchart b) inside dp hp sn hF (upP b z hz).some
    have rUm := extract_quad_response (hchart b) inside dp hp sn hF (umP b z hz).some
    have rVp := extract_quad_response (hchart b) inside dp hp sn hF (vpP b z hz).some
    have rVm := extract_quad_response (hchart b) inside dp hp sn hF (vmP b z hz).some
    have cap := quartic_five_moves (hchart b) inside pt dp
      rB.move rUp.move rUm.move rVp.move rVm.move
    refine ⟨⟨cap.1, fun j hj ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw j) (norm_nonneg _)).trans
        (cap.2 j hj)⟩, ?_⟩
    intro k hk a d
    have dB := rB.defect k hk a d
    have dUp := rUp.defect k hk a d
    have dUm := rUm.defect k hk a d
    have dVp := rVp.defect k hk a d
    have dVm := rVm.defect k hk a d
    have total := quartic_five_jet pt (pow_nonneg dp.le k)
      dB.1 dUp.1 dUm.1 dVp.1 dVm.1 dB.2 dUp.2 dUm.2 dVp.2 dVm.2
    rw [← quartic_five_polar_error pt «D» A B C Up Um Vp Vm] at total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change Nonempty (QuarticComponentJet
      (defectError (chart b) a d (quarticFourthForcing A B C) F P.field σ) z k w
      (err * (‖a‖ * ‖d‖)))
    refine ⟨⟨univ, isOpen_univ, mem_univ z, total.1.contDiffWithinAt, ?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw k) (norm_nonneg _)).trans
      (total.2.trans (le_of_eq (by unfold err quarticFivePrice; ring)))
  · intro _ _ _ j
    exact Fin.elim0 j

/-- Eliminate both stage 2 (`C`) and stage 3 (`T`) from five quadratic (`i = 1`) solves:
`B` on `A`, `Up, Um` on `A ± 2 √(δ^3) • B`, and `Vp, Vm` on `A ± 2 δ^3 • C`.
Works at any outgoing width `0 < w ≤ δ` (in particular `w = δ`). -/
theorem quartic_solve_of_five_quadratic_responses
    {idx : Type v} {chart : idx → OpenPartialHomeomorph M X} {obs : idx → Set X}
    (hchart : ∀ b, chart b ∈ maximalAtlas IM ∞ M) (hobs : ∀ b, obs b ⊆ (chart b).target)
    {«D» : Demand} {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    {m : ℕ} {σ h δ w K L : ℝ}
    (sn : σ ≠ 0) (hp : 0 < h) (dp : 0 < δ) (hw : 0 < w) (fitw : w ≤ δ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (fit : h ≤ δ ^ 3)
    (A B Up Um : QuarticWeight n M)
    (hB : QuarticComponentSolve chart obs 1 (quarticSecondForcing «D» A) F m
      (Real.sqrt h) σ h δ K L {B})
    (hUp : QuarticComponentSolve chart obs 1
      (quadSource «D» (cubicPlus (2 * Real.sqrt (δ ^ 3)) A B)) F m
      (Real.sqrt h) σ h δ K L {Up})
    (hUm : QuarticComponentSolve chart obs 1
      (quadSource «D» (cubicMinus (2 * Real.sqrt (δ ^ 3)) A B)) F m
      (Real.sqrt h) σ h δ K L {Um})
    (hVp : QuarticComponentSolve chart obs 1
      (quadSource «D» (cubicPlus (2 * δ ^ 3) A (cubicWeight (2 * Real.sqrt (δ ^ 3)) Up Um))) F m
      (Real.sqrt h) σ h δ K L univ)
    (hVm : QuarticComponentSolve chart obs 1
      (quadSource «D» (cubicMinus (2 * δ ^ 3) A (cubicWeight (2 * Real.sqrt (δ ^ 3)) Up Um))) F m
      (Real.sqrt h) σ h δ K L univ) :
    let C := cubicWeight (2 * Real.sqrt (δ ^ 3)) Up Um
    QuarticComponentSolve chart obs 2 (quarticThirdForcing A B) F m
      (Real.sqrt h) σ h δ (K / 2) (L / 2) {C} ∧
    ∃ T : QuarticWeight n M, T.count = 0 ∧
      QuarticComponentSolve chart obs 3 (quarticFourthForcing A B C) F m
        (Real.sqrt h) σ h w K L {T} := by
  intro C
  obtain ⟨B', eB, bP⟩ := QuarticComponentSolve.exists_weight hB
  obtain ⟨Up', eUp, upP⟩ := QuarticComponentSolve.exists_weight hUp
  obtain ⟨Um', eUm, umP⟩ := QuarticComponentSolve.exists_weight hUm
  have hBeq : B' = B := eB
  have hUpeq : Up' = Up := eUp
  have hUmeq : Um' = Um := eUm
  subst B' Up' Um'
  obtain ⟨Vp, _, vpP⟩ := QuarticComponentSolve.exists_weight hVp
  obtain ⟨Vm, _, vmP⟩ := QuarticComponentSolve.exists_weight hVm
  refine ⟨cubic_component_solve_of_weight_prices hchart hobs hF sn hp dp hK hL
      (by norm_num : (0 : ℝ) < 2) fit le_rfl upP umP,
    quarticFiveWeight (δ ^ 3) B Up Um Vp Vm, rfl,
    quartic_five_component_solve_of_weight_prices hchart hobs hF sn hp dp hw fitw hK hL fit
      bP upP umP vpP vmP⟩

end ManifoldIdentities

/-! ## Section 6: Native mean perturbations on the unchanged `MixedPrimaryCover` -/

section SiteDisplacements

variable {n : ℕ} {M : Type u} {idx : Type v} {κ : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [Fintype idx] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

omit [Fintype idx] [DecidableEq κ] in
/-- Every `MixedPhysicalSite` automatically satisfies `L.amplitude ≤ L.δ ^ 3` since `L.exponent ≤ 1/100`. -/
theorem site_amplitude_le_delta_cube (L : Site) : L.amplitude ≤ L.δ ^ 3 := by
  change L.amplitude ≤ (L.amplitude ^ L.exponent) ^ 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul L.positive.le]
  exact (Real.rpow_one L.amplitude).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      (by norm_num; linarith only [L.exponent_small]))

omit [Fintype idx] [DecidableEq κ] in
/-- Shift only the smooth mean of `U` by a smooth field `W`. Modes, supports, and labels are untouched. -/
def shiftMean (U : Weight) (W : M → Y) (hW : ContMDiff IM IY ∞ W) : Weight :=
  ⟨{ U.weight with
      mean := U.weight.mean + W
      meanSmooth := U.weight.meanSmooth.add hW }, U.label⟩

/-- The primary cover of `U` carries over unchanged to `shiftMean U W hW`. -/
def shiftMeanCover {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (W : M → Y) (hW : ContMDiff IM IY ∞ W) :
    MixedPrimaryCover L (shiftMean U W hW) :=
  ⟨cover.source, cover.body, cover.primary, cover.closed, cover.realBody, cover.imagBody,
    cover.label, cover.countRate, cover.loss, cover.count⟩

omit [DecidableEq κ] in
theorem shiftMean_field (U : Weight) (W : M → Y) (hW : ContMDiff IM IY ∞ W) :
    (shiftMean U W hW).weight.field = U.weight.field + W := by
  change (U.weight.mean + W) + ∑ j, U.weight.realField j =
    (U.weight.mean + ∑ j, U.weight.realField j) + W
  abel

/-- Displace `U` along `c • B.field` without altering any primary mode or label. -/
def cubicDisplaced (U : Weight) (B : QuarticWeight n M) (c : ℝ) : Weight :=
  shiftMean U (c • B.field) (contMDiff_const_rescale _ (weight_field_smooth B) c)

/-- The unchanged `MixedPrimaryCover` for `cubicDisplaced U B c`. -/
def cubicDisplacedCover {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (B : QuarticWeight n M) (c : ℝ) :
    MixedPrimaryCover L (cubicDisplaced U B c) :=
  shiftMeanCover cover (c • B.field) (contMDiff_const_rescale _ (weight_field_smooth B) c)

omit [DecidableEq κ] in
theorem cubicDisplaced_field (U : Weight) (B : QuarticWeight n M) (c : ℝ) :
    (cubicDisplaced U B c).weight.field = U.weight.field + c • B.field :=
  shiftMean_field U (c • B.field) (contMDiff_const_rescale _ (weight_field_smooth B) c)

private theorem price_scaled_weight {e : OpenPartialHomeomorph M X} {z : X}
    {m : ℕ} {i : Fin 4} {h δ μ K L α a : ℝ} {H : Tensor} {F : M → Y} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (hp : 0 < h) (dp : 0 < δ) (hα : 0 ≤ α)
    (q : QuarticWeightPrices i H W F e z m (Real.sqrt h) μ h δ K L)
    (fit : |a| ≤ α * (Real.sqrt (δ ^ 3)) ^ i.val) :
    NativePacketBound e z (m + 2) δ (a • W.field) ((α * K) * h ^ (-(1 / 40 : ℝ))) := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound i e he z hz (m + 2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have price := shift_scale_fee hp dp hα ((norm_nonneg _).trans bound.1) q.degree fit
  constructor
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left bound.1 (abs_nonneg _)).trans price
  intro j hj
  have pay := bound.2.2 j hj
  rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen _ e.open_target hz] at pay
  have reg : ContDiffAt ℝ (j + 1 : ℕ) (W.field ∘ (e.symm : X → M)) z :=
    ((((weight_field_smooth W).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (a • (W.field ∘ (e.symm : X → M))) e.target z‖ ≤ _
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz, iteratedFDeriv_const_smul_apply reg,
    norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left pay (abs_nonneg _)).trans price

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem native_add_bound {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ}
    (dp : 0 < δ) {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    {K T : ℝ} (a : NativePacketBound e z m δ f K) (b : NativePacketBound e z m δ g T) :
    NativePacketBound e z m δ (f + g) (K + T) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.1 b.1), ?_⟩
  intro j hj
  have regular (u : M → Y) (hu : ContMDiff IM IY ∞ u) : ContDiffWithinAt ℝ (j + 1 : ℕ)
      (u ∘ (e.symm : X → M)) e.target z :=
    (((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
      (by simp))
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ K + T
  rw [iteratedFDerivWithin_add_apply (regular f hf) (regular g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg dp.le _)).trans
    (by rw [mul_add]; exact add_le_add (a.2 j hj) (b.2 j hj))

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem native_enlarge {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {δ : ℝ}
    {f : M → Y} {P Q : ℝ} (bound : NativePacketBound e z m δ f P) (le : P ≤ Q) :
    NativePacketBound e z m δ f Q :=
  ⟨bound.1.trans le, fun j hj ↦ (bound.2 j hj).trans le⟩

omit [Fintype idx] [DecidableEq κ] in
/-- Native jet bounds for any single-term mean shift `U + c • W` where `W` solves stage `i`
at price `(K, E)` and `|c| ≤ α * (√(δ^3))^i`. Keeps `wordPrice` unchanged and adds only
`(α * K) * h^(-1/40)` to `meanPrice`. -/
theorem mean_shift_native_bounds {L : Site} {m : ℕ} {i : Fin 4} {H : Tensor}
    {K E α c : ℝ} (hα : 0 ≤ α)
    {U : Weight} {W : QuarticWeight n M}
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (solved : QuarticComponentSolve L.chart L.obs i H L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K E {W})
    (fit : |c| ≤ α * (Real.sqrt (L.δ ^ 3)) ^ i.val) :
    ∃ P : (shiftMean U (c • W.field)
        (contMDiff_const_rescale _ (weight_field_smooth W) c)).Native L.chart L.obs (m + 2) L.δ,
      P.wordPrice = native.wordPrice ∧
      ∀ b z, P.meanPrice b z = native.meanPrice b z + (α * K) * L.amplitude ^ (-(1 / 40 : ℝ)) := by
  obtain ⟨W', hW', pW⟩ := QuarticComponentSolve.exists_weight solved
  have eqW : W' = W := hW'
  subst W'
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  refine ⟨⟨fun b z ↦ native.meanPrice b z + (α * K) * L.amplitude ^ (-(1 / 40 : ℝ)),
    native.wordPrice, ?_, native.both⟩, rfl, fun _ _ ↦ rfl⟩
  intro b z seen
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hz : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale seen
  have bw := price_scaled_weight he hz L.positive dp hα (pW b z seen).some fit
  exact native_add_bound he hz dp U.weight.meanSmooth
    (contMDiff_const_rescale _ (weight_field_smooth W) c) (native.mean b z seen) bw

omit [Fintype idx] [DecidableEq κ] in
/-- Exact native jet bounds for the cubic-polarization displaced seeds `A ± c • B` on the
unchanged `MixedPrimaryCover L U`. For `c = ± √(δ^3)` (`α = 1`, `K = 5`), the shift adds
only `5 * h^(-1/40)` to `meanPrice` and leaves `wordPrice` untouched. -/
theorem cubic_displaced_native_bounds {L : Site} {m : ℕ} {K E α c : ℝ}
    (hα : 0 ≤ α)
    {U : Weight} {B : QuarticWeight n M}
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (second : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K E {B})
    (fit : |c| ≤ α * Real.sqrt (L.δ ^ 3)) :
    ∃ P : (cubicDisplaced U B c).Native L.chart L.obs (m + 2) L.δ,
      P.wordPrice = native.wordPrice ∧
      ∀ b z, P.meanPrice b z = native.meanPrice b z + (α * K) * L.amplitude ^ (-(1 / 40 : ℝ)) :=
  mean_shift_native_bounds (i := 1) hα native second
    (by change |c| ≤ α * Real.sqrt (L.δ ^ 3) ^ (1 : ℕ); rwa [pow_one])

omit [Fintype idx] [DecidableEq κ] in
/-- Site specialization of `cubic_solve_of_two_quadratic_responses`: on any `MixedPhysicalSite`,
`h ≤ δ^3` holds automatically, so two quadratic solves at price `5` produce a zero-mode cubic
solve at price `5`. -/
theorem site_cubic_solve_of_two_quadratic_responses (L : Site) (m : ℕ)
    (A B : QuarticWeight n M) {s : ℝ} (shift : Real.sqrt (L.δ ^ 3) ≤ s)
    (pos : QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (cubicPlus s A B))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ)
    (neg : QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (cubicMinus s A B))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ) :
    ∃ C : QuarticWeight n M, C.count = 0 ∧
      QuarticComponentSolve L.chart L.obs 2 (quarticThirdForcing A B)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {C} :=
  cubic_solve_of_two_quadratic_responses
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
    (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
    L.smooth (mul_ne_zero L.scale.property.ne' L.slope_ne) L.positive
    (Real.rpow_pos_of_pos L.positive _) (by norm_num) (by norm_num)
    (site_amplitude_le_delta_cube L) shift A B pos neg

/-- Connect two quadratic (`i = 0`) `MixedStageInput` solves on `cubicDisplaced U B (± √(δ^3))`
directly to a stage-2 cubic `QuarticComponentSolve` at price `5`. -/
theorem cubic_solve_of_two_displaced_mixed_stages
    {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (L : Site) (m : ℕ) (U : Weight) (B : QuarticWeight n M)
    (cover : MixedPrimaryCover L U) (native : U.Native L.chart L.obs (m + 2) L.δ)
    (second : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {B})
    (stage : ∀ c : ℝ, c = Real.sqrt (L.δ ^ 3) ∨ c = -Real.sqrt (L.δ ^ 3) →
      let V := cubicDisplaced U B c
      ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
        (∀ b z, P.meanPrice b z = native.meanPrice b z + 5 * L.amplitude ^ (-(1 / 40 : ℝ))) →
        ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
          let prices := mixedChainPrices (q := q) j dual basis L R rate m d 2 cover.countRate
          prices.1 ≤ 5 ∧ prices.2 ≤ 5 ∧
          Nonempty (MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0
            (cubicDisplacedCover cover B c))) :
    ∃ C : QuarticWeight n M, C.count = 0 ∧
      QuarticComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {C} := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hs : 0 < Real.sqrt (L.δ ^ 3) := Real.sqrt_pos.2 (pow_pos dp 3)
  have get (c : ℝ) (hc : c = Real.sqrt (L.δ ^ 3) ∨ c = -Real.sqrt (L.δ ^ 3)) :
      QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + c • B.field))
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
    have hcab : |c| ≤ 1 * Real.sqrt (L.δ ^ 3) := by
      rcases hc with rfl | rfl <;>
        simp only [one_mul, abs_neg, abs_of_pos hs, le_refl]
    obtain ⟨P, hw, hm⟩ := cubic_displaced_native_bounds (α := 1) (by norm_num) native second hcab
    obtain ⟨R, rate, d, h1, h2, ⟨s₀⟩⟩ := stage c hc P hw (fun b z ↦ by simpa only [one_mul] using hm b z)
    have raw := componentSolve_of_mixed_stage j dual basis s₀
      (fun no ↦ by omega) (fun no ↦ by omega)
    rw [← cubicDisplaced_field]
    exact quarticComponentSolve_retain_field raw le_rfl L.positive.le
      (Real.rpow_nonneg L.positive.le _) h1 h2 (mem_univ _)
  exact site_cubic_solve_of_two_quadratic_responses L m U.weight B le_rfl
    (get _ (Or.inl rfl)) (get _ (Or.inr rfl))

/-! ## Section 7: Grand collapse — all three higher stages from one quadratic solver -/

omit [Fintype idx] [DecidableEq κ] in
private theorem feedbackComponents_of_four_solves
    {L : Site} {m : ℕ} {K fee : Fin 4 → ℝ≥0} (W : Fin 4 → QuarticWeight n M)
    (solved : ∀ i, QuarticComponentSolve L.chart L.obs i
      ((QuarticPacketFamily.ofWeights W).forcing L.demand i) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (K i) (fee i) {W i}) :
    ∃ parts : FeedbackComponentWeights L m K fee, parts.weights = W := by
  classical
  choose count «D» means modes singleton movement comparison first modesReady using solved
  choose meansChosen inMean meanReady using first
  choose modesChosen inModes modeReady using fun i ↦ modesReady i (meansChosen i) (inMean i) (meanReady i)
  have exactWeights :
      (fun i ↦ QuarticWeight.fromComponents («D» i).wavelength (meansChosen i) (modesChosen i)) = W :=
    funext fun i ↦ singleton i ⟨meansChosen i, inMean i, modesChosen i, inModes i, rfl⟩
  refine ⟨{ count := count, data := «D», mean := meansChosen, modes := modesChosen,
            meanReady := ?_, modeReady := modeReady,
            movement := movement, comparison := comparison }, exactWeights⟩
  intro i
  change («D» i).MeanReady L.chart L.obs ((QuarticPacketFamily.ofWeights
    (fun t ↦ QuarticWeight.fromComponents («D» t).wavelength (meansChosen t) (modesChosen t))).forcing
      L.demand i) L.reference L.σ L.δ m (meansChosen i)
  rw [exactWeights]
  exact meanReady i

omit [DecidableEq κ] in
/-- Build complete `FeedbackComponentWeights` at price `5` on any `MixedPhysicalSite`
from a primary solve and five quadratic (`i = 1`) solves (`B`, `Up`, `Um`, `Vp`, `Vm`). -/
theorem feedback_components_of_five_quadratic_responses (L : Site) (m : ℕ)
    (A B Up Um : QuarticWeight n M)
    (hA : QuarticComponentSolve L.chart L.obs 0 0 L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 1 1 {A})
    (hB : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand A) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {B})
    (hUp : QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (cubicPlus (2 * Real.sqrt (L.δ ^ 3)) A B)) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {Up})
    (hUm : QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (cubicMinus (2 * Real.sqrt (L.δ ^ 3)) A B)) L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {Um})
    (hVp : QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (cubicPlus (2 * L.δ ^ 3) A (cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um)))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ)
    (hVm : QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (cubicMinus (2 * L.δ ^ 3) A (cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um)))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ) :
    ∃ parts : FeedbackComponentWeights L m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights 0 = A ∧ parts.weights 1 = B ∧
      (parts.weights 2).count = 0 ∧ (parts.weights 3).count = 0 := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  obtain ⟨hC, T, hTcnt, hT⟩ := quartic_solve_of_five_quadratic_responses
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
    (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
    L.smooth (mul_ne_zero L.scale.property.ne' L.slope_ne) L.positive dp dp le_rfl
    (by norm_num) (by norm_num) (site_amplitude_le_delta_cube L) A B Up Um hB hUp hUm hVp hVm
  let C := cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um
  let W : Fin 4 → QuarticWeight n M := ![A, B, C, T]
  obtain ⟨parts, hW⟩ := feedbackComponents_of_four_solves (K := fun _ ↦ 5) (fee := fun _ ↦ 5) W (by
    intro i
    fin_cases i
    · exact quarticComponentSolve_retain_field hA le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field hB le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field hC le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl
    · exact quarticComponentSolve_retain_field hT le_rfl L.positive.le dp.le
        (by norm_num) (by norm_num) rfl)
  refine ⟨parts, ?_, ?_, ?_, ?_⟩
  · rw [hW]; rfl
  · rw [hW]; rfl
  · rw [hW]; rfl
  · rw [hW]; exact hTcnt

/-- Produce `FeedbackComponentWeights` on any `MixedPhysicalSite` from a primary `U` and a
single quadratic (`i = 0`) `MixedStageInput` oracle on smooth mean shifts `shiftMean U W`
costing at most `10 * h^(-1/40)` in `meanPrice` with unchanged `wordPrice` and `MixedPrimaryCover`. -/
theorem feedback_components_of_quadratic_stage_oracle
    {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (L : Site) (m : ℕ) (U : Weight) (cover : MixedPrimaryCover L U)
    (native : U.Native L.chart L.obs (m + 2) L.δ)
    (first : QuarticComponentSolve L.chart L.obs 0 0 L.reference m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 1 1 {U.weight})
    (oracle : ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
      let V := shiftMean U W hW
      ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
        (∀ b z, P.meanPrice b z = native.meanPrice b z + 10 * L.amplitude ^ (-(1 / 40 : ℝ))) →
        ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
          let prices := mixedChainPrices (q := q) j dual basis L R rate m d 2 cover.countRate
          prices.1 ≤ 5 ∧ prices.2 ≤ 5 ∧
          Nonempty (MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0
            (shiftMeanCover cover W hW))) :
    ∃ parts : FeedbackComponentWeights L m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights 0 = U.weight ∧ (parts.weights 2).count = 0 ∧ (parts.weights 3).count = 0 := by
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have call (W : M → Y) (hW : ContMDiff IM IY ∞ W)
      (P : (shiftMean U W hW).Native L.chart L.obs (m + 2) L.δ)
      (hw : P.wordPrice = native.wordPrice)
      (hm : ∀ b z, P.meanPrice b z = native.meanPrice b z + 10 * L.amplitude ^ (-(1 / 40 : ℝ))) :
      ∃ Q : QuarticWeight n M,
        QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + W))
          L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {Q} := by
    obtain ⟨R, rate, d, h1, h2, ⟨s₀⟩⟩ := oracle W hW P hw hm
    have raw := componentSolve_of_mixed_stage j dual basis s₀
      (fun no ↦ by omega) (fun no ↦ by omega)
    rw [← shiftMean_field U W hW]
    exact ⟨(s₀.output j dual basis).weight,
      quarticComponentSolve_retain_field raw le_rfl L.positive.le dp.le h1 h2 rfl⟩
  -- Call 1: W = 0 gives B solving quarticSecondForcing L.demand U.weight
  have hZero : ContMDiff IM IY ∞ (0 : M → Y) := contMDiff_const
  let P0 : (shiftMean U 0 hZero).Native L.chart L.obs (m + 2) L.δ :=
    { meanPrice := fun b z ↦ native.meanPrice b z + 10 * L.amplitude ^ (-(1 / 40 : ℝ))
      wordPrice := native.wordPrice
      mean := fun b z hz ↦ by
        change NativePacketBound (L.chart b) z (m + 2) L.δ (U.weight.mean + 0) _
        rw [add_zero]
        exact native_enlarge (native.mean b z hz)
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.rpow_nonneg L.positive.le _)))
      both := native.both }
  obtain ⟨B, hBraw⟩ := call 0 hZero P0 rfl (fun _ _ ↦ rfl)
  have hB : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {B} := by
    simpa only [quadSource, quarticSecondForcing, add_zero] using hBraw
  -- Calls 2 & 3: W = ± 2 √(δ^3) • B.field give Up, Um
  have hs : 0 < Real.sqrt (L.δ ^ 3) := Real.sqrt_pos.2 (pow_pos dp 3)
  have callB (c : ℝ) (hc : |c| ≤ 2 * Real.sqrt (L.δ ^ 3)) :
      ∃ Q : QuarticWeight n M,
        QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + c • B.field))
          L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {Q} := by
    obtain ⟨P, hw, hm⟩ := mean_shift_native_bounds (i := 1) (α := 2) (by norm_num)
      native hB (by change |c| ≤ 2 * Real.sqrt (L.δ ^ 3) ^ (1 : ℕ); rwa [pow_one])
    exact call (c • B.field) (contMDiff_const_rescale _ (weight_field_smooth B) c) P hw
      (fun b z ↦ by simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using hm b z)
  obtain ⟨Up, hUp⟩ := callB (2 * Real.sqrt (L.δ ^ 3))
    (le_of_eq (abs_of_pos (by positivity)))
  obtain ⟨Um, hUm⟩ := callB (-(2 * Real.sqrt (L.δ ^ 3)))
    (le_of_eq (by rw [abs_neg, abs_of_pos (by positivity)]))
  -- Stage 2: C := cubicWeight (2 √(δ^3)) Up Um solves cubic at price (5/2, 5/2)
  let C := cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um
  have hC : QuarticComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ (5 / 2) (5 / 2) {C} := by
    obtain ⟨Up', eUp, upP⟩ := QuarticComponentSolve.exists_weight hUp
    obtain ⟨Um', eUm, umP⟩ := QuarticComponentSolve.exists_weight hUm
    have hUpeq : Up' = Up := eUp
    have hUmeq : Um' = Um := eUm
    subst Up' Um'
    exact cubic_component_solve_of_weight_prices
      (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
      (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
      L.smooth (mul_ne_zero L.scale.property.ne' L.slope_ne) L.positive dp
      (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (site_amplitude_le_delta_cube L) le_rfl upP umP
  -- Calls 4 & 5: W = ± 2 δ^3 • C.field (shift cost 5 * h^(-1/40) ≤ 10 * h^(-1/40)) give Vp, Vm
  have callC (c : ℝ) (hc : |c| ≤ 2 * L.δ ^ 3) :
      QuarticComponentSolve L.chart L.obs 1 (quadSource L.demand (U.weight.field + c • C.field))
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
    have hfit : |c| ≤ 2 * (Real.sqrt (L.δ ^ 3)) ^ (2 : Fin 4).val := by
      change |c| ≤ 2 * (Real.sqrt (L.δ ^ 3)) ^ (2 : ℕ)
      rwa [Real.sq_sqrt (pow_pos dp 3).le]
    obtain ⟨P, hw, hm⟩ := mean_shift_native_bounds (i := 2) (α := 2) (by norm_num)
      native hC hfit
    let P' : (shiftMean U (c • C.field)
        (contMDiff_const_rescale _ (weight_field_smooth C) c)).Native L.chart L.obs (m + 2) L.δ :=
      { meanPrice := fun b z ↦ native.meanPrice b z + 10 * L.amplitude ^ (-(1 / 40 : ℝ))
        wordPrice := P.wordPrice
        mean := fun b z hz ↦ native_enlarge (P.mean b z hz) (by
          rw [hm b z]
          have hpow : 0 ≤ L.amplitude ^ (-(1 / 40 : ℝ)) := Real.rpow_nonneg L.positive.le _
          linarith only [hpow])
        both := P.both }
    obtain ⟨V, hV⟩ := call (c • C.field) (contMDiff_const_rescale _ (weight_field_smooth C) c)
      P' hw (fun _ _ ↦ rfl)
    exact quarticComponentSolve_retain_field hV le_rfl L.positive.le dp.le le_rfl le_rfl (mem_univ _)
  have hVp := callC (2 * L.δ ^ 3) (le_of_eq (abs_of_pos (by positivity)))
  have hVm := callC (-(2 * L.δ ^ 3)) (le_of_eq (by rw [abs_neg, abs_of_pos (by positivity)]))
  obtain ⟨parts, h0, _, h2, h3⟩ := feedback_components_of_five_quadratic_responses L m
    U.weight B Up Um first hB hUp hUm hVp hVm
  exact ⟨parts, h0, h2, h3⟩

section ReachedPacket

variable [T2Space M]
  {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s : ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- Produce `PhysicalQuarticPacketSolve` at a reached state from a primary solve and
only five quadratic (`i = 1`) solves (`B`, `Up`, `Um`, `Vp`, `Vm`). -/
theorem physical_packet_of_five_quadratic_responses
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ A B Up Um : QuarticWeight n M,
      solve 0 0 1 {A} →
      solve 1 (quarticSecondForcing L.demand A) 5 {B} →
      solve 1 (quadSource L.demand (cubicPlus (2 * Real.sqrt (L.δ ^ 3)) A B)) 5 {Up} →
      solve 1 (quadSource L.demand (cubicMinus (2 * Real.sqrt (L.δ ^ 3)) A B)) 5 {Um} →
      let C := cubicWeight (2 * Real.sqrt (L.δ ^ 3)) Up Um
      solve 1 (quadSource L.demand (cubicPlus (2 * L.δ ^ 3) A C)) 5 univ →
      solve 1 (quadSource L.demand (cubicMinus (2 * L.δ ^ 3) A C)) 5 univ →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h solve A B Up Um first second hUp hUm C hVp hVm
  let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have fitw : w ≤ L.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
      (by linarith only [sampling.fine_width])
  have dp : 0 < L.δ := hw.trans_le fitw
  obtain ⟨hChalf, T, _, hT⟩ := quartic_solve_of_five_quadratic_responses
    (fun b ↦ nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale)
    (fun b _ hz ↦ nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz)
    L.smooth (mul_ne_zero s.property.ne' hμ.ne') L.positive dp hw fitw
    (by norm_num) (by norm_num) (site_amplitude_le_delta_cube L) A B Up Um second hUp hUm hVp hVm
  have hC : solve 2 (quarticThirdForcing A B) 5 {C} :=
    quarticComponentSolve_retain_field hChalf le_rfl L.positive.le dp.le
      (by norm_num) (by norm_num) rfl
  exact physicalQuarticPacketSolve_of_two_widths ag blocks c s hs g Fstar smooth μ hμ unit
    r sampling p windows A B C T book first second hC hT

/-- Grand collapse at a reached state: a primary `U` and a single quadratic (`i = 0`)
`MixedStageInput` oracle on smooth mean shifts `shiftMean U W` (costing at most
`10 * h^(-1/40)` in `meanPrice` with unchanged `wordPrice` and `MixedPrimaryCover`)
suffice to prove `PhysicalQuarticPacketSolve`. -/
theorem physical_packet_of_quadratic_stage_oracle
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
    ∀ (U : Weight) (cover : MixedPrimaryCover L U) (native : U.Native L.chart L.obs (m + 2) L.δ),
      QuarticComponentSolve L.chart L.obs 0 0 L.reference m (Real.sqrt h) L.σ h L.δ 1 1 {U.weight} →
      (∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
        let V := shiftMean U W hW
        ∀ P : V.Native L.chart L.obs (m + 2) L.δ, P.wordPrice = native.wordPrice →
          (∀ b z, P.meanPrice b z = native.meanPrice b z + 10 * h ^ (-(1 / 40 : ℝ))) →
          ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
            let prices := mixedChainPrices (q := q) j dual basis L R rate m d 2 cover.countRate
            prices.1 ≤ 5 ∧ prices.2 ≤ 5 ∧
            Nonempty (MixedStageInput (Cut := Cut) (q := q) j dual basis L R rate m d V V V 0
              (shiftMeanCover cover W hW))) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro L m h U cover native first oracle
  obtain ⟨parts, _⟩ := feedback_components_of_quadratic_stage_oracle j dual basis L m
    U cover native first oracle
  let w := p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192))
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have fitw : w ≤ L.δ := by
    change p.amplitude ^ (blockExponent r + 2 * (blockExponent r / 8192)) ≤
      p.amplitude ^ (blockExponent r + 2 * sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
      (by linarith only [sampling.fine_width])
  have dp : 0 < L.δ := hw.trans_le fitw
  refine ⟨QuarticPacketFamily.ofWeights parts.weights, ?_⟩
  intro b z hz
  change z ∈ L.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices parts.weights L.demand L.reference (L.chart b) z
    (blocks.block r) m (Real.sqrt L.amplitude) L.σ L.amplitude w 16 16 (by norm_num)
    book.1 book.2 ?_⟩
  intro i
  have bill : QuarticWeightPrices i ((QuarticPacketFamily.ofWeights parts.weights).forcing L.demand i)
      (parts.weights i) L.reference (L.chart b) z m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 16 16 :=
    ((parts.prices i b z hz).some).enlarge L.positive.le dp.le
      (show ((5 : ℝ≥0) : ℝ) ≤ 16 by norm_num) (show ((5 : ℝ≥0) : ℝ) ≤ 16 by norm_num)
  have jet {k : ℕ} {a₁ b₁ : ℝ} (ha : 0 ≤ a₁) (paid : L.δ ^ k * a₁ ≤ b₁) : w ^ k * a₁ ≤ b₁ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fitw k) ha).trans paid
  have nat {f : M → Y} {b₁ : ℝ} (paid : NativePacketBound (L.chart b) z (m + 2) L.δ f b₁) :
      NativePacketBound (L.chart b) z (m + 2) w f b₁ :=
    ⟨paid.1, fun k hk ↦ jet (norm_nonneg _) (paid.2 k hk)⟩
  have fee : L.δ ^ (-3 * (i.val : ℝ) / 2) ≤ w ^ (-3 * (i.val : ℝ) / 2) := by
    rw [neg_mul, neg_div, Real.rpow_neg hw.le, Real.rpow_neg dp.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fitw (by positivity))
  refine ⟨bill.meanPrice, bill.packetPrice, bill.errorPrice, nat bill.mean,
    fun a ↦ nat (bill.packet a), ?_, bill.error, ?_⟩
  · exact bill.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg L.positive.le _)) (by norm_num))
  · intro k hk a d
    obtain ⟨sl⟩ := bill.slot k hk a d
    exact ⟨⟨sl.window, sl.isOpen, sl.mem, sl.carrier, sl.principal, sl.transport,
      sl.nonzero, sl.demodulated, sl.meanFee, sl.transportFee, sl.meanRegular,
      sl.transportRegular, jet (norm_nonneg _) sl.meanBound,
      fun a' ↦ jet (norm_nonneg _) (sl.transportBound a'), sl.total⟩⟩

end ReachedPacket

end SiteDisplacements

end NeonCubicElimination
end CriticalEmbedding.Convergence
end

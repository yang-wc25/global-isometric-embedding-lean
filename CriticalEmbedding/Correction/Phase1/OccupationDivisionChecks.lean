module

public import CriticalEmbedding.Correction.Phase1.AlgebraChecks
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shifted curl on occupation coefficients

On the rotated occupation basis of TeX 2681–2700 the curl is diagonal.
This module treats the diagonal **after** this identification. It keeps the
factor `I * m` in the eigenvalue, and defines a single complex-linear solution
operator on coefficient arrays. The two-grade bound concerns the weighted
square sum itself, before estimating the derivative in the curl forcing.
-/

public section

noncomputable section

namespace CriticalEmbedding.Correction.Phase1

/-- The actual shifted curl multiplier for occupations `p,q`, including the
carrier factor. Positive labels have `m = 1,2,3,4` in the application. -/
@[expose] def occupationCurlMultiplier (m lambdaPlus lambdaMinus : ℝ) (p q : ℕ) : ℂ :=
  Complex.I * ((m * (((p : ℝ) + 1) * lambdaPlus + ((q : ℝ) + 1) * lambdaMinus) : ℝ) : ℂ)

/-- Public coefficient formula for downstream modules. -/
@[simp] theorem occupationCurlMultiplier_apply (m lp lm : ℝ) (p q : ℕ) :
    occupationCurlMultiplier m lp lm p q =
      Complex.I * ((m * (((p : ℝ)+1)*lp + ((q : ℝ)+1)*lm) : ℝ) : ℂ) := rfl

/-- Coefficientwise division by the indicated multipliers. The right inverse
and all estimates below are for this same complex-linear map. -/
@[expose] def occupationDivision {ι : Type*} (z : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := f i / z i
  map_add' f g := by funext i; exact add_div _ _ _
  map_smul' a f := by funext i; exact mul_div_assoc _ _ _

/-- Pointwise evaluation is part of the exported operator interface. -/
@[simp] theorem occupationDivision_apply {ι : Type*} (z f : ι → ℂ) (i : ι) :
    occupationDivision z f i = f i / z i := rfl

/-- Finite polynomial data only need a nonzero shifted eigenvalue up to their
own cutoff (TeX 2745–2749, 2773–2777). Division preserves the cutoff even
when some higher-degree denominator vanishes. -/
theorem occupationDivision_finite_degree {ι : Type*} {m lambdaPlus lambdaMinus : ℝ}
    (hm : m ≠ 0) (D : ℕ)
    (hfinite : ∀ p q : ℕ, p + q ≤ D →
      ((p : ℝ) + 1) * lambdaPlus + ((q : ℝ) + 1) * lambdaMinus ≠ 0)
    (p q degree : ι → ℕ) (hd : ∀ i, p i + q i ≤ degree i)
    (f : ι → ℂ) (hf : ∀ i, D < degree i → f i = 0) :
    let z := fun i ↦ occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
    let u := occupationDivision z f
    (∀ i, z i * u i = f i) ∧ (∀ i, D < degree i → u i = 0) := by
  let z := fun i ↦ occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
  change (∀ i, z i * (f i / z i) = f i) ∧ (∀ i, D < degree i → f i / z i = 0)
  refine ⟨fun i ↦ ?_, fun i hi ↦ by rw [hf i hi, zero_div]⟩
  by_cases hi : degree i ≤ D
  · have he := hfinite (p i) (q i) ((hd i).trans hi)
    exact mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm he)))
  · rw [hf i (lt_of_not_ge hi), zero_div, mul_zero]

/-- Lower bound with the full carrier and the total degree. -/
private theorem occupationCurl_margin {m ε r lambdaPlus lambdaMinus : ℝ}
    (hm : m ≠ 0) (hε : 0 < ε) (hneg : lambdaMinus < 0)
    (hr : r = lambdaPlus / |lambdaMinus|)
    (hA : ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * r - (i : ℝ)|)
    (p q d : ℕ) (hpd : p ≤ d) :
    0 < ‖occupationCurlMultiplier m lambdaPlus lambdaMinus p q‖ ∧
    |m| * (|lambdaMinus| * ε) ≤
      ‖occupationCurlMultiplier m lambdaPlus lambdaMinus p q‖ * ((d : ℝ) + 1)^2 := by
  obtain ⟨hfloor, hnonzero⟩ := shiftedCurlFloor_of_diophantine hε hneg hr hA
  have hfac : (0 : ℝ) < ((p : ℝ) + 1)^2 := by positivity
  have hp : (p : ℝ) + 1 ≤ (d : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hpd) 1
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1) hp 2
  have hscaled := (div_le_iff₀ hfac).mp (hfloor p q)
  simp only [occupationCurlMultiplier, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine ⟨mul_pos (abs_pos.mpr hm) (hnonzero p q), ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hscaled.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))) (abs_nonneg _)

/-- The same inverse solves every coefficient equation and incurs at most two
powers of `1 + degree`. The arbitrary nonnegative degree is only used to bound
the first active occupation. Spectator occupations can be included freely. -/
theorem occupationDivision_spec {ι : Type*} {m ε r lambdaPlus lambdaMinus : ℝ}
    (hm : m ≠ 0) (hε : 0 < ε) (hneg : lambdaMinus < 0)
    (hr : r = lambdaPlus / |lambdaMinus|)
    (hA : ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * r - (i : ℝ)|)
    (p q degree : ι → ℕ) (hp : ∀ i, p i ≤ degree i) :
    let z := fun i ↦ occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
    let K := (|m| * (|lambdaMinus| * ε))⁻¹
    ∀ (f : ι → ℂ) i, z i * occupationDivision z f i = f i ∧
      ‖occupationDivision z f i‖ ≤ K * (((degree i : ℝ) + 1)^2 * ‖f i‖) := by
  dsimp only
  intro f i
  let z := occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
  let a := |m| * (|lambdaMinus| * ε)
  let n := ((degree i : ℝ) + 1)^2
  have ha : 0 < a := mul_pos (abs_pos.mpr hm) (mul_pos (abs_pos.mpr hneg.ne) hε)
  obtain ⟨hz, hd⟩ := occupationCurl_margin hm hε hneg hr hA (p i) (q i) (degree i) (hp i)
  change z * (f i / z) = f i ∧ ‖f i / z‖ ≤ a⁻¹ * (n * ‖f i‖)
  refine ⟨mul_div_cancel₀ _ (norm_pos_iff.mp hz), ?_⟩
  rw [Complex.norm_div]
  calc
    ‖f i‖ / ‖z‖ ≤ (‖f i‖ * n) / a := by
      apply (div_le_div_iff₀ hz ha).mpr
      calc
        ‖f i‖ * a ≤ ‖f i‖ * (‖z‖ * n) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = (‖f i‖ * n) * ‖z‖ := by ring
    _ = a⁻¹ * (n * ‖f i‖) := by ring

/-- For an arbitrary occupation weight `w`, the weighted square sum of the
solution is bounded by the square sum of the forcing with two extra powers of
`1 + degree`. With `w = (1+degree)^l` this is the diagonal estimate at grade
`l`. Summability of the output is part of the conclusion. -/
theorem occupationDivision_weighted_square_sum {ι : Type*} {m ε r lambdaPlus lambdaMinus : ℝ}
    (hm : m ≠ 0) (hε : 0 < ε) (hneg : lambdaMinus < 0)
    (hr : r = lambdaPlus / |lambdaMinus|)
    (hA : ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * r - (i : ℝ)|)
    (p q degree : ι → ℕ) (hp : ∀ i, p i ≤ degree i)
    (f : ι → ℂ) (w : ι → ℝ)
    (hf : Summable fun i ↦ w i ^ 2 * (((degree i : ℝ) + 1)^2 * ‖f i‖)^2) :
    let z := fun i ↦ occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
    let K := (|m| * (|lambdaMinus| * ε))⁻¹
    let u := occupationDivision z f
    Summable (fun i ↦ w i ^ 2 * ‖u i‖^2) ∧
      (∑' i, w i ^ 2 * ‖u i‖^2) ≤
        K^2 * ∑' i, w i ^ 2 * (((degree i : ℝ) + 1)^2 * ‖f i‖)^2 := by
  let z := fun i ↦ occupationCurlMultiplier m lambdaPlus lambdaMinus (p i) (q i)
  let K := (|m| * (|lambdaMinus| * ε))⁻¹
  let u := occupationDivision z f
  let W := fun i ↦ w i ^ 2 * (((degree i : ℝ) + 1)^2 * ‖f i‖)^2
  let U := fun i ↦ w i ^ 2 * ‖u i‖^2
  have hW : Summable W := hf
  have hpoint (i : ι) : U i ≤ K^2 * W i := by
    have h := (occupationDivision_spec hm hε hneg hr hA p q degree hp f i).2
    have h2 := pow_le_pow_left₀ (norm_nonneg (u i)) h 2
    calc
      U i ≤ w i ^ 2 * (K * (((degree i : ℝ) + 1)^2 * ‖f i‖))^2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = K^2 * W i := by dsimp only [W]; ring
  have hmajor := hW.mul_left (K^2)
  have hU : Summable U := .of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    hpoint hmajor
  change Summable U ∧ (∑' i, U i) ≤ K^2 * ∑' i, W i
  exact ⟨hU, (hU.tsum_le_tsum hpoint hmajor).trans_eq (hW.tsum_mul_left _)⟩

#print axioms occupationDivision_finite_degree
#print axioms occupationDivision_spec
#print axioms occupationDivision_weighted_square_sum
#print axioms occupationCurlMultiplier_apply
#print axioms occupationDivision_apply

end CriticalEmbedding.Correction.Phase1

import CriticalEmbedding.NewBatch07.Sublevel.CoefficientInterpolation
import CriticalEmbedding.NewBatch07.Sublevel.Sublevel

/-!
# Actual polynomial coefficients from the length of small values

The first estimate allows arbitrary sets and uses their Lebesgue outer
measure. The polynomial, its evaluations at separated nodes and its tested
coefficient are the same throughout. A positive coefficient floor then gives
a power bound without any derivative-floor assumption.
-/

open MeasureTheory Set

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- The explicit constant furnished by the published spacing `L/(2*n+2)`.
It depends on the degree bound and the absolute location of the nodes. -/
def coefficientLengthConstant (n : ℕ) (R : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 2) ^ n * (1 + R) ^ n

theorem coefficientLengthConstant_pos (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 < coefficientLengthConstant n R := by
  unfold coefficientLengthConstant
  positivity

/-- Positive outer length of actual small values bounds every coefficient.
No measurability of `S` is assumed. The degree and threshold may be zero. -/
theorem length_pow_mul_abs_poly_coeff_le
    {n k : ℕ} {R L t : ℝ} {S : Set ℝ}
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n)
    (hR : 0 ≤ R) (hL : 0 < L) (ht : 0 ≤ t)
    (hvol : ENNReal.ofReal L ≤ volume S)
    (hS : ∀ x ∈ S, |x| ≤ R ∧ |p.eval x| ≤ t) :
    L ^ n * |p.coeff k| ≤ coefficientLengthConstant n R * t := by
  obtain ⟨x, hx, _, hsep⟩ := exists_separated_nodes_of_length_le n hL hvol
  have hden : 0 < 2 * (n : ℝ) + 2 := by positivity
  have hδ : 0 < L / (2 * (n : ℝ) + 2) := div_pos hL hden
  have hb := abs_poly_coeff_le_of_separated_nodes (k := k) p hdeg x hδ hR ht
    hsep (fun i => (hS (x i) (hx i)).1) (fun i => (hS (x i) (hx i)).2)
  have hb' := (le_div_iff₀ (pow_pos hδ n)).mp hb
  calc
    L ^ n * |p.coeff k| =
        (|p.coeff k| * (L / (2 * (n : ℝ) + 2)) ^ n) *
          (2 * (n : ℝ) + 2) ^ n := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hden.ne')]
      exact mul_comm _ _
    _ ≤ (((n + 1 : ℕ) : ℝ) * t * (1 + R) ^ n) *
          (2 * (n : ℝ) + 2) ^ n :=
      mul_le_mul_of_nonneg_right hb' (pow_nonneg hden.le n)
    _ = coefficientLengthConstant n R * t := by
      unfold coefficientLengthConstant
      ring

/-- A nonzero coefficient bounds the actual outer measure of any guarded
small-value set. The explicit power bound includes the zero threshold. -/
theorem volume_le_rpow_of_poly_coeff_floor
    {n k : ℕ} {R c t : ℝ} {S : Set ℝ}
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n) (hn : 0 < n)
    (hR : 0 ≤ R) (hc : 0 < c) (ht : 0 ≤ t) (hcoeff : c ≤ |p.coeff k|)
    (hS : ∀ x ∈ S, |x| ≤ R ∧ |p.eval x| ≤ t) :
    volume S ≤ ENNReal.ofReal
      ((coefficientLengthConstant n R / c) ^ ((n : ℝ)⁻¹) * t ^ ((n : ℝ)⁻¹)) := by
  have hsub : S ⊆ Icc (-R) R := by
    intro x hx
    exact abs_le.mp (hS x hx).1
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hsub)
  by_cases hz : volume S = 0
  · rw [hz]
    exact zero_le
  have hL : 0 < (volume S).toReal := ENNReal.toReal_pos hz hfin
  have hbound := length_pow_mul_abs_poly_coeff_le (k := k) p hdeg hR hL ht
    (ENNReal.ofReal_toReal hfin).le hS
  have hpow : (volume S).toReal ^ n ≤ coefficientLengthConstant n R / c * t := by
    have hmul : (volume S).toReal ^ n * c ≤ coefficientLengthConstant n R * t :=
      (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg ENNReal.toReal_nonneg n)).trans hbound
    have hd := (le_div_iff₀ hc).mpr hmul
    calc
      (volume S).toReal ^ n ≤ coefficientLengthConstant n R * t / c := hd
      _ = coefficientLengthConstant n R / c * t := by ring
  have hconst : 0 ≤ coefficientLengthConstant n R / c :=
    div_nonneg (coefficientLengthConstant_pos n hR).le hc.le
  have hroot : (volume S).toReal ≤
      (coefficientLengthConstant n R / c * t) ^ ((n : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos ENNReal.toReal_nonneg (mul_nonneg hconst ht)
      (by exact_mod_cast hn)).mpr
    simpa only [Real.rpow_natCast] using hpow
  rw [Real.mul_rpow hconst ht] at hroot
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hroot

/-- The standard interval sublevel uses the same actual polynomial. -/
theorem volume_polynomial_intervalSublevel_le
    {n k : ℕ} {R c t : ℝ} (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n)
    (hn : 0 < n) (hR : 0 ≤ R) (hc : 0 < c) (ht : 0 ≤ t)
    (hcoeff : c ≤ |p.coeff k|) :
    volume (intervalSublevel p.eval (-R) R t) ≤ ENNReal.ofReal
      ((coefficientLengthConstant n R / c) ^ ((n : ℝ)⁻¹) * t ^ ((n : ℝ)⁻¹)) := by
  apply volume_le_rpow_of_poly_coeff_floor p hdeg hn hR hc ht hcoeff
  intro x hx
  exact ⟨abs_le.mpr hx.1, hx.2⟩

/-- A degree-zero polynomial with a positive coefficient floor has no small
values below that floor. The strict cutoff is essential. -/
theorem polynomial_intervalSublevel_eq_empty_of_degree_zero
    {k : ℕ} {R c t : ℝ} (p : Polynomial ℝ) (hdeg : p.natDegree ≤ 0)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hcoeff : c ≤ |p.coeff k|) (hcut : t < c) :
    intervalSublevel p.eval (-R) R t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hsep : Pairwise fun i j : Fin (0 + 1) => (1 : ℝ) ≤ |x - x| := by
    intro i j hij
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
    have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
    exact (hij (Fin.ext (hi.trans hj.symm))).elim
  have hb := abs_poly_coeff_le_of_separated_nodes (k := k) p hdeg
    (fun _ => x) zero_lt_one hR ht hsep (fun _ => abs_le.mpr hx.1) (fun _ => hx.2)
  have hle : |p.coeff k| ≤ t := by simpa using hb
  exact (not_le_of_gt hcut) (hcoeff.trans hle)

end CriticalEmbedding.NewBatch07.Sublevel

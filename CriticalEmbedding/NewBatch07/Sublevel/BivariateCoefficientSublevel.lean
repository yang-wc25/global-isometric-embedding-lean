import CriticalEmbedding.NewBatch07.Sublevel.CoefficientSublevel
import CriticalEmbedding.NewBatch07.Sublevel.LargeFibers
import Mathlib.Topology.Algebra.Polynomial

/-!
# Two interpolation steps for one actual bivariate polynomial

The outer variable of the nested polynomial is the vertical coordinate.
After evaluating its coefficient polynomials at a horizontal coordinate,
its vertical coefficients are the actual evaluations of those same
coefficient polynomials. Vertical nodes may depend on the horizontal node.
-/

open MeasureTheory Set
open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- Evaluate the coefficient polynomials horizontally, then evaluate the
outer polynomial vertically. -/
noncomputable def bivariatePolynomialEval (p : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) : ℝ :=
  (p.map (Polynomial.evalRingHom z.1)).eval z.2

theorem continuous_bivariatePolynomialEval (p : Polynomial (Polynomial ℝ)) :
    Continuous (bivariatePolynomialEval p) := by
  change Continuous (fun z : ℝ × ℝ => (p.map (Polynomial.evalRingHom z.1)).eval z.2)
  simp_rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  apply continuous_finsetSum
  intro i _
  exact ((p.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

/-- Two interpolation steps may use different vertical nodes above each
horizontal node. No rectangular grid or coordinate-independence premise is
required. Only the selected coefficient polynomial needs the inner degree
bound. -/
theorem abs_bivariate_coeff_le_of_separated_nodes
    {n i j : ℕ} {Rx Ry δx δy t : ℝ} (p : Polynomial (Polynomial ℝ))
    (hdeg : p.natDegree ≤ n) (hinner : (p.coeff j).natDegree ≤ n)
    (x : Fin (n + 1) → ℝ) (y : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hδx : 0 < δx) (hδy : 0 < δy) (hRx : 0 ≤ Rx) (hRy : 0 ≤ Ry) (ht : 0 ≤ t)
    (hsepX : Pairwise fun a b => δx ≤ |x a - x b|)
    (hsepY : ∀ a, Pairwise fun b c => δy ≤ |y a b - y a c|)
    (hx : ∀ a, |x a| ≤ Rx) (hy : ∀ a b, |y a b| ≤ Ry)
    (hv : ∀ a b, |bivariatePolynomialEval p (x a, y a b)| ≤ t) :
    |(p.coeff j).coeff i| ≤ ((n + 1 : ℕ) : ℝ)^2 * t *
      (1 + Rx)^n * (1 + Ry)^n / (δx^n * δy^n) := by
  have hver (a) : |(p.coeff j).eval (x a)| ≤
      ((n + 1 : ℕ) : ℝ) * t * (1 + Ry)^n / δy^n := by
    have hb := abs_poly_coeff_le_of_separated_nodes (k := j)
      (p.map (Polynomial.evalRingHom (x a)))
      (Polynomial.natDegree_map_le.trans hdeg) (y a) hδy hRy ht
      (hsepY a) (hy a) (hv a)
    simpa using hb
  have hb := abs_poly_coeff_le_of_separated_nodes (k := i)
    (p.coeff j) hinner x hδx hRx (by positivity) hsepX hx hver
  convert hb using 1
  field_simp

/-- The explicit constant from the two length-to-coefficient estimates and
the rectangle's two large-fiber thresholds. -/
def bivariateCoefficientLengthConstant (n : ℕ) (Rx Ry : ℝ) : ℝ :=
  coefficientLengthConstant n Rx * coefficientLengthConstant n Ry *
    (4 * Rx)^n * (4 * Ry)^n

theorem bivariateCoefficientLengthConstant_pos (n : ℕ) {Rx Ry : ℝ}
    (hRx : 0 < Rx) (hRy : 0 < Ry) :
    0 < bivariateCoefficientLengthConstant n Rx Ry := by
  have hx := coefficientLengthConstant_pos n hRx.le
  have hy := coefficientLengthConstant_pos n hRy.le
  unfold bivariateCoefficientLengthConstant
  positivity

/-- Positive area of the actual small values bounds a coefficient of the
same nested polynomial. The measured set can be any measurable subset of
the rectangle, with no independence requirement on its coordinates. -/
theorem area_pow_mul_abs_bivariate_coeff_le
    {n i j : ℕ} {Rx Ry L t : ℝ} {S : Set (ℝ × ℝ)}
    (p : Polynomial (Polynomial ℝ)) (hdeg : p.natDegree ≤ n)
    (hinner : (p.coeff j).natDegree ≤ n)
    (hRx : 0 < Rx) (hRy : 0 < Ry) (hL : 0 < L) (ht : 0 ≤ t)
    (hS : MeasurableSet S) (hrect : S ⊆ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry)
    (hmass : ENNReal.ofReal L ≤ (volume.prod volume) S)
    (hv : ∀ z ∈ S, |bivariatePolynomialEval p z| ≤ t) :
    L^(2*n) * |(p.coeff j).coeff i| ≤ bivariateCoefficientLengthConstant n Rx Ry * t := by
  let dx := L / (4 * Ry)
  let dy := L / (4 * Rx)
  let G := {x | ENNReal.ofReal dy ≤ volume (Prod.mk x ⁻¹' S)}
  have hdx : 0 < dx := div_pos hL (by positivity)
  have hdy : 0 < dy := div_pos hL (by positivity)
  have hBx : volume (Icc (-Rx) Rx) ≤ ENNReal.ofReal (2 * Rx) := by
    simp [Real.volume_Icc, two_mul]
  have hIy : volume (Icc (-Ry) Ry) ≤ ENNReal.ofReal (2 * Ry) := by
    simp [Real.volume_Icc, two_mul]
  have hlarge := large_fibers_of_prod_measure_lower_bound volume volume hS hrect
    (by positivity : 0 < 2 * Rx) (by positivity : 0 < 2 * Ry) hL hBx hIy hmass
  have h2x : 2 * (2 * Rx) = 4 * Rx := by ring
  have h2y : 2 * (2 * Ry) = 4 * Ry := by ring
  have hG : MeasurableSet G ∧ G ⊆ Icc (-Rx) Rx ∧ ENNReal.ofReal dx ≤ volume G := by
    simpa only [G, dx, dy, h2x, h2y] using hlarge
  have hver (x) (hx : x ∈ G) : |(p.coeff j).eval x| ≤
      coefficientLengthConstant n Ry * t / dy^n := by
    have hlen := length_pow_mul_abs_poly_coeff_le (k := j)
      (p.map (Polynomial.evalRingHom x)) (Polynomial.natDegree_map_le.trans hdeg)
      hRy.le hdy ht (show ENNReal.ofReal dy ≤ volume (Prod.mk x ⁻¹' S) from hx)
      (fun y hy => ⟨abs_le.mpr (hrect hy).2, hv (x, y) hy⟩)
    apply (le_div_iff₀ (pow_pos hdy n)).mpr
    simpa [mul_comm] using hlen
  have hthreshold : 0 ≤ coefficientLengthConstant n Ry * t / dy^n :=
    div_nonneg (mul_nonneg (coefficientLengthConstant_pos n hRy.le).le ht)
      (pow_nonneg hdy.le n)
  have hcoeff := length_pow_mul_abs_poly_coeff_le (k := i) (p.coeff j) hinner
    hRx.le hdx hthreshold hG.2.2
    (fun x hx => ⟨abs_le.mpr (hG.2.1 hx), hver x hx⟩)
  have hscaled : (dx^n * |(p.coeff j).coeff i|) * dy^n ≤
      coefficientLengthConstant n Rx * coefficientLengthConstant n Ry * t := by
    have hm := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hdy.le n)
    calc
      (dx^n * |(p.coeff j).coeff i|) * dy^n ≤
        (coefficientLengthConstant n Rx * (coefficientLengthConstant n Ry * t / dy^n)) *
          dy^n := hm
      _ = coefficientLengthConstant n Rx * coefficientLengthConstant n Ry * t := by
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hdy.ne')]
        ring
  have hxpow : dx^n * (4*Ry)^n = L^n := by
    rw [← mul_pow]
    dsimp [dx]
    rw [div_mul_cancel₀ _ (by positivity : 4*Ry ≠ 0)]
  have hypow : dy^n * (4*Rx)^n = L^n := by
    rw [← mul_pow]
    dsimp [dy]
    rw [div_mul_cancel₀ _ (by positivity : 4*Rx ≠ 0)]
  calc
    L^(2*n) * |(p.coeff j).coeff i| =
        (dx^n * (4*Ry)^n) * (dy^n * (4*Rx)^n) * |(p.coeff j).coeff i| := by
      rw [hxpow, hypow, two_mul, pow_add]
    _ = ((dx^n * |(p.coeff j).coeff i|) * dy^n) * ((4*Rx)^n * (4*Ry)^n) := by ring
    _ ≤ (coefficientLengthConstant n Rx * coefficientLengthConstant n Ry * t) *
        ((4*Rx)^n * (4*Ry)^n) :=
      mul_le_mul_of_nonneg_right hscaled (by positivity)
    _ = bivariateCoefficientLengthConstant n Rx Ry * t := by
      unfold bivariateCoefficientLengthConstant
      ring

/-- The two-dimensional power bound includes `t=0`. The degree bound is
positive and the floor is on one actual coefficient of the given polynomial. -/
theorem area_le_rpow_of_bivariate_coeff_floor
    {n i j : ℕ} {Rx Ry c t : ℝ} {S : Set (ℝ × ℝ)}
    (p : Polynomial (Polynomial ℝ)) (hdeg : p.natDegree ≤ n)
    (hinner : (p.coeff j).natDegree ≤ n) (hn : 0 < n)
    (hRx : 0 < Rx) (hRy : 0 < Ry) (hc : 0 < c) (ht : 0 ≤ t)
    (hcoeff : c ≤ |(p.coeff j).coeff i|)
    (hS : MeasurableSet S) (hrect : S ⊆ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry)
    (hv : ∀ z ∈ S, |bivariatePolynomialEval p z| ≤ t) :
    (volume.prod volume) S ≤ ENNReal.ofReal
      ((bivariateCoefficientLengthConstant n Rx Ry / c) ^ (((2*n : ℕ) : ℝ)⁻¹) *
        t ^ (((2*n : ℕ) : ℝ)⁻¹)) := by
  have hboxfin : (volume.prod volume) (Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry) ≠ ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin : (volume.prod volume) S ≠ ⊤ :=
    ne_top_of_le_ne_top hboxfin (measure_mono hrect)
  by_cases hz : (volume.prod volume) S = 0
  · rw [hz]
    exact zero_le
  have hL : 0 < ((volume.prod volume) S).toReal := ENNReal.toReal_pos hz hfin
  have hbound := area_pow_mul_abs_bivariate_coeff_le (i := i) p hdeg hinner
    hRx hRy hL ht hS hrect (ENNReal.ofReal_toReal hfin).le hv
  have hpow : ((volume.prod volume) S).toReal^(2*n) ≤
      bivariateCoefficientLengthConstant n Rx Ry / c * t := by
    have hmul : ((volume.prod volume) S).toReal^(2*n) * c ≤
        bivariateCoefficientLengthConstant n Rx Ry * t :=
      (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg ENNReal.toReal_nonneg (2*n))).trans hbound
    calc
      ((volume.prod volume) S).toReal^(2*n) ≤
          bivariateCoefficientLengthConstant n Rx Ry * t / c := (le_div_iff₀ hc).mpr hmul
      _ = bivariateCoefficientLengthConstant n Rx Ry / c * t := by ring
  have hconst : 0 ≤ bivariateCoefficientLengthConstant n Rx Ry / c :=
    div_nonneg (bivariateCoefficientLengthConstant_pos n hRx hRy).le hc.le
  have hroot : ((volume.prod volume) S).toReal ≤
      (bivariateCoefficientLengthConstant n Rx Ry / c * t)^(((2*n : ℕ) : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos ENNReal.toReal_nonneg (mul_nonneg hconst ht)
      (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hn)).mpr
    simpa only [Real.rpow_natCast] using hpow
  rw [Real.mul_rpow hconst ht] at hroot
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hroot

/-- The actual rectangular sublevel set is measurable by joint polynomial
continuity, so the area estimate needs no extra measurability input. -/
theorem volume_bivariate_polynomial_sublevel_le
    {n i j : ℕ} {Rx Ry c t : ℝ} (p : Polynomial (Polynomial ℝ))
    (hdeg : p.natDegree ≤ n) (hinner : (p.coeff j).natDegree ≤ n) (hn : 0 < n)
    (hRx : 0 < Rx) (hRy : 0 < Ry) (hc : 0 < c) (ht : 0 ≤ t)
    (hcoeff : c ≤ |(p.coeff j).coeff i|) :
    (volume.prod volume)
      {z | z ∈ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry ∧ |bivariatePolynomialEval p z| ≤ t} ≤
      ENNReal.ofReal
        ((bivariateCoefficientLengthConstant n Rx Ry / c) ^ (((2*n : ℕ) : ℝ)⁻¹) *
          t ^ (((2*n : ℕ) : ℝ)⁻¹)) := by
  apply area_le_rpow_of_bivariate_coeff_floor p hdeg hinner hn hRx hRy hc ht hcoeff
  · exact (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le (continuous_bivariatePolynomialEval p).abs.measurable measurable_const)
  · exact fun _ hz => hz.1
  · exact fun z hz => hz.2

end CriticalEmbedding.NewBatch07.Sublevel

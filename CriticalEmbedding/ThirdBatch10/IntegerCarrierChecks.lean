import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

theorem integer_carrier_product_eq_exp {ι E : Type*} (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ) :
    (fun y : E => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)) =
    (fun y : E => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ)))
 := by
  classical
  funext y
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro l _
  rw [← Complex.exp_int_mul]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, div_eq_mul_inv]
  ac_rfl

theorem normalized_integer_carrier_product_jet_bound {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w : ℝ} (hw : 0 < w) (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (k : ℕ) (x : E)
    (hφ : ∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x)
    {H : ℝ} (hH : 0 ≤ H) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hjet : ∀ l ∈ m.support, ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ ≤ H) :
    let a : E → ℂ := fun y => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    ‖iteratedFDeriv ℝ k
      (fun y => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y) x‖ ≤ 4 * H
 := by
  classical
  let a : E → ℂ := fun y => ∏ l ∈ m.support,
    Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
  have ha : a = fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ)) := by
    funext y
    change (∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)) = _
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro l _
    rw [← Complex.exp_int_mul]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, div_eq_mul_inv]
    ac_rfl
  change ‖iteratedFDeriv ℝ k
    (fun y => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y) x‖ ≤ 4 * H
  rw [ha]
  apply (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast k x hφ).2.trans
  calc
    ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) *
        ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ ≤ ∑ l ∈ m.support, |(m l : ℝ)| * H := by
      apply Finset.sum_le_sum
      intro l hl
      have hratio : w / wavelength l ≤ 1 := (div_le_one₀ (hw.trans_le (hfast l hl))).2 (hfast l hl)
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hratio) (hjet l hl)
        (norm_nonneg _) (abs_nonneg _)
    _ = (∑ l ∈ m.support, |(m l : ℝ)|) * H := by rw [Finset.sum_mul]
    _ ≤ 4 * H := mul_le_mul_of_nonneg_right hm hH

end CriticalEmbedding.ThirdBatch10

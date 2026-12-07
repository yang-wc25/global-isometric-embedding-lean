import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

theorem normalized_integer_carrier_tree_jet_bound {Occ : Type*} {Label : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Occ →₀ ℤ) (label : Occ → Label) (φ : Label → E → ℝ) (wavelength : Label → ℝ)
    {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (k : ℕ) (x : E)
    (hp : (∑ i ∈ p.support, |(p i : ℝ)|) ≤ 4) :
    let m : Label →₀ ℤ := p.mapDomain label
    (∀ l ∈ m.support, w ≤ wavelength l) →
    (∀ l ∈ m.support, ContDiffAt ℝ (k + 1 : ℕ) (φ l) x) →
    (∀ l ∈ m.support, ‖iteratedFDeriv ℝ (k + 1) (φ l) x‖ ≤ H) →
    let a : E → ℂ := fun y => ∏ i ∈ p.support,
      Complex.exp (Complex.I * ((φ (label i) y / wavelength (label i) : ℝ) : ℂ)) ^ (p i)
    ‖iteratedFDeriv ℝ k
      (fun y => (-Complex.I * (w : ℂ) * (a y)⁻¹) • fderiv ℝ a y) x‖ ≤ 4 * H
 := by
  classical
  intro m hfast hφ hjet a
  have ha : a = fun y => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l : ℝ) : ℂ)) := by
    funext y
    let u (l : Label) : ℂ := Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ))
    calc
      a y = m.prod (fun l n => u l ^ n) :=
        (Finsupp.prod_mapDomain_index (f := label) (s := p) (h := fun l n => u l ^ n)
          (fun l => zpow_zero (u l))
          (fun l n₁ n₂ => zpow_add₀ (Complex.exp_ne_zero _) n₁ n₂)).symm
      _ = _ := by
        change (∏ l ∈ m.support,
          Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)) = _
        simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl ?_
        intro l _
        rw [← Complex.exp_int_mul]
        apply congrArg Complex.exp
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, div_eq_mul_inv]
        ac_rfl
  let sign (l : Label) : ℝ := if 0 ≤ (m l : ℝ) then 1 else -1
  have hbudget : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 := calc
    ∑ l ∈ m.support, |(m l : ℝ)| = m.sum (fun l n => sign l * (n : ℝ)) := by
      change _ = ∑ l ∈ m.support, sign l * (m l : ℝ)
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : 0 ≤ (m l : ℝ)
      · simp only [sign, if_pos hl, one_mul, abs_of_nonneg hl]
      · simp only [sign, if_neg hl, neg_one_mul, abs_of_neg (lt_of_not_ge hl)]
    _ = p.sum (fun i n => sign (label i) * (n : ℝ)) :=
      Finsupp.sum_mapDomain_index (f := label) (s := p) (h := fun l n => sign l * (n : ℝ))
        (fun _ => by simp) (fun _ _ _ => by simp [mul_add])
    _ ≤ ∑ i ∈ p.support, |(p i : ℝ)| := by
      change (∑ i ∈ p.support, sign (label i) * (p i : ℝ)) ≤ _
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 ≤ (m (label i) : ℝ)
      · simpa only [sign, if_pos hi, one_mul] using le_abs_self (p i : ℝ)
      · simpa only [sign, if_neg hi, neg_one_mul] using neg_le_abs (p i : ℝ)
    _ ≤ 4 := hp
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
    _ ≤ 4 * H := mul_le_mul_of_nonneg_right hbudget hH

end CriticalEmbedding.ThirdBatch10

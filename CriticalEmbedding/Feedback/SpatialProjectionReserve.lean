import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

/-!
# Separate movement and projected strain on the counted grid

The common factor from the selected weight is √h. The target exponent
for the projected residual is 17/8, whereas the movement exponent is
1/2−1/40. After paying 1/160 for the same count, these leave 59/160 and
3/160 respectively. The larger allowance is used only on the residual.
-/

noncomputable section
open scoped NNReal
namespace CriticalEmbedding.Convergence

private theorem spatial_projection_sum_of_cost
    {h loss A C v limit power discount goal : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (nn : 0 ≤ A * C)
    (upper : v ≤ A * (C * h^power) * h^(-loss))
    (price : A * C * h^discount ≤ limit)
    (slack : discount + goal ≤ 1/2 + power - loss) :
    |Real.sqrt h| * v ≤ limit * h^goal := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow]
  calc
    _ ≤ h^(1/2:ℝ) * (A * (C * h^power) * h^(-loss)) :=
      mul_le_mul_of_nonneg_left upper (Real.rpow_nonneg hp.le _)
    _ = A * C * h^(1/2 + power - loss : ℝ) := by
      rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_add hp]
      ring
    _ ≤ A * C * h^(discount + goal) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small slack) nn
    _ = A * C * h^discount * h^goal := by rw [Real.rpow_add hp,mul_assoc (A*C)]
    _ ≤ _ := mul_le_mul_of_nonneg_right price (Real.rpow_nonneg hp.le _)

/-- The same actual sums and the same final prices as the original
two-charge bound, with the full margin used separately on each term. -/
theorem spatialPrimary_split_charges {h loss A P E v e limit : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (ha : 0 ≤ A) (move : 0 ≤ P) (strain : 0 ≤ E)
    (reserve : loss ≤ 1/160)
    (movement : A * P * h^(3/160:ℝ) ≤ limit)
    (projection : A * E * h^(59/160:ℝ) ≤ limit)
    (values : v ≤ A * P * h^(-loss)) (error : e ≤ A * (E * h^(2:ℝ)) * h^(-loss)) :
    |Real.sqrt h| * v ≤ limit * h^(1/2-1/40:ℝ) ∧
      |Real.sqrt h| * e ≤ limit * h^(2+1/8:ℝ) := by
  constructor
  · have bound : v ≤ A * (P * h^(0:ℝ)) * h^(-loss) := by
      simpa only [Real.rpow_zero,mul_one] using values
    exact spatial_projection_sum_of_cost hp small (mul_nonneg ha move) bound movement
      (by linarith only [reserve])
  · exact spatial_projection_sum_of_cost hp small (mul_nonneg ha strain) error projection
      (by linarith only [reserve])

/-- Express the new source allowance in the old square-row units. -/
def spatialSquareRowPrice (h : ℝ) (hp : 0 < h) (fee : ℝ≥0) : ℝ≥0 :=
  ⟨(fee:ℝ)*h^(-7/20:ℝ),mul_nonneg fee.property (Real.rpow_nonneg hp.le _)⟩

theorem spatialSquareRowPrice_spec {h : ℝ} (hp : 0 < h) (fee : ℝ≥0) :
    (∀ u v : ℝ, h^(2:ℝ) * ((spatialSquareRowPrice h hp fee:ℝ) * u * v) =
      h^(33/20:ℝ) * ((fee:ℝ) * u * v)) ∧
    ∀ A factor : ℝ, A * (factor * (spatialSquareRowPrice h hp fee:ℝ)) * h^(59/160:ℝ) =
      A * (factor * (fee:ℝ)) * h^(3/160:ℝ) := by
  change (∀ u v : ℝ, h^(2:ℝ) * (((fee:ℝ)*h^(-7/20:ℝ)) * u * v) =
    h^(33/20:ℝ) * ((fee:ℝ) * u * v)) ∧
    ∀ A factor : ℝ, A * (factor * ((fee:ℝ)*h^(-7/20:ℝ))) * h^(59/160:ℝ) =
      A * (factor * (fee:ℝ)) * h^(3/160:ℝ)
  constructor
  · intro u v
    rw [show (33:ℝ)/20 = 2 + -7/20 by norm_num,Real.rpow_add hp]
    ring
  intro A factor
  rw [show (3:ℝ)/160 = -7/20 + 59/160 by norm_num,Real.rpow_add hp]
  ring

/-- Retain the previous sufficient condition for all nonnegative prices. -/
theorem spatial_projection_legacy {h A C limit : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (nn : 0 ≤ A*C) (paid : A * C * h^(3/160:ℝ) ≤ limit) :
    A * C * h^(59/160:ℝ) ≤ limit :=
  (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by norm_num : (3:ℝ)/160 ≤ 59/160)) nn).trans paid

#print axioms spatialPrimary_split_charges
#print axioms spatialSquareRowPrice_spec
#print axioms spatial_projection_legacy

end CriticalEmbedding.Convergence
end

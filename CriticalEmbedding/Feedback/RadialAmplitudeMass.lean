import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! Keep the actual angular weights when testing a frozen radial source.
The square sum is its original mass. A common mask and polarization floor
therefore control that mass by the sum of the actual quoted errors, without
a lower bound on an individual angular weight or a bound on the atom count. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped BigOperators NNReal

variable {I : Type*}

/-- The coefficient of each of the original real and imaginary positions. -/
def radialAtomAmplitude (jac strength : ℝ) (weight : I → ℝ) (i : I) : ℝ :=
  Real.sqrt jac * Real.sqrt (weight i * strength)

theorem radial_atom_amplitude_nonneg (jac strength : ℝ) (weight : I → ℝ) (i : I) :
    0 ≤ radialAtomAmplitude jac strength weight i :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Both zero Jacobian and zero physical strength are retained. -/
theorem radial_atom_amplitude_sq {jac strength : ℝ} (jac0 : 0 ≤ jac)
    (strength0 : 0 ≤ strength) (weight : I → ℝ) (weight0 : ∀ i, 0 ≤ weight i) (i : I) :
    (radialAtomAmplitude jac strength weight i)^2 = jac * (weight i * strength) := by
  unfold radialAtomAmplitude
  rw [mul_pow, Real.sq_sqrt jac0, Real.sq_sqrt (mul_nonneg (weight0 i) strength0)]

/-- The mass is that of the given quadrature rule, including an empty rule. -/
theorem radial_atom_amplitude_mass [Fintype I] {jac strength mass : ℝ}
    (jac0 : 0 ≤ jac) (strength0 : 0 ≤ strength) (weight : I → ℝ)
    (weight0 : ∀ i, 0 ≤ weight i) (same : ∑ i, weight i = mass) :
    ∑ i, (radialAtomAmplitude jac strength weight i)^2 = jac * strength * mass := by
  calc
    _ = ∑ i, jac * (weight i * strength) :=
      Finset.sum_congr rfl (fun i _ => radial_atom_amplitude_sq jac0 strength0 weight weight0 i)
    _ = jac * strength * ∑ i, weight i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [same]

private theorem radial_square_sum [Fintype I] (f : I → ℝ) (positive : ∀ i, 0 ≤ f i) :
    ∑ i, (f i)^2 ≤ (∑ i, f i)^2 := by
  have each (i : I) : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (fun j _ => positive j) (Finset.mem_univ i)
  calc
    _ = ∑ i, f i * f i := by simp only [pow_two]
    _ ≤ ∑ i, f i * (∑ j, f j) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (each i) (positive i))
    _ = _ := by rw [pow_two, Finset.sum_mul]

/-- Apply the scaled frozen test to every original angle at one spatial
center. Summation uses the actual charges and keeps the Jacobian, strength,
and angular mass. No division by an amplitude or a quoted rate occurs. -/
theorem radial_atom_payment_mass [Fintype I] {jac strength mass κ τ h : ℝ}
    (jac0 : 0 ≤ jac) (strength0 : 0 ≤ strength) (κ0 : 0 ≤ κ) (τ0 : 0 ≤ τ) (h0 : 0 ≤ h)
    (weight : I → ℝ) (weight0 : ∀ i, 0 ≤ weight i) (same : ∑ i, weight i = mass)
    (mask : I → ℝ) (floor : ∀ i, κ ≤ mask i) (fee : I → ℝ≥0)
    (paid : ∀ i, radialAtomAmplitude jac strength weight i * |2 * mask i| * τ ≤
      3 * h * (fee i : ℝ)) :
    (2 * κ * τ)^2 * (jac * strength * mass) ≤ (3 * h * ∑ i, (fee i : ℝ))^2 := by
  let amp := radialAtomAmplitude jac strength weight
  let cost := 2 * κ * τ
  have positive (i : I) : 0 ≤ amp i := radial_atom_amplitude_nonneg jac strength weight i
  have cost0 : 0 ≤ cost := mul_nonneg (mul_nonneg (by norm_num) κ0) τ0
  have each (i : I) : cost * amp i ≤ 3 * h * (fee i : ℝ) := by
    have lower : 2 * κ ≤ |2 * mask i| := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (κ0.trans (floor i)))]
      exact mul_le_mul_of_nonneg_left (floor i) (by norm_num)
    calc
      _ = amp i * (2 * κ) * τ := by dsimp only [cost]; ring
      _ ≤ amp i * |2 * mask i| * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower (positive i)) τ0
      _ ≤ _ := paid i
  have total : cost * ∑ i, amp i ≤ 3 * h * ∑ i, (fee i : ℝ) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  have exactMass : ∑ i, (amp i)^2 = jac * strength * mass :=
    radial_atom_amplitude_mass jac0 strength0 weight weight0 same
  calc
    _ = cost^2 * ∑ i, (amp i)^2 := by rw [exactMass]
    _ ≤ cost^2 * (∑ i, amp i)^2 :=
      mul_le_mul_of_nonneg_left (radial_square_sum amp positive) (sq_nonneg cost)
    _ = (cost * ∑ i, amp i)^2 := by ring
    _ ≤ _ := (sq_le_sq₀ (mul_nonneg cost0 (Finset.sum_nonneg (fun i _ => positive i)))
      (mul_nonneg (mul_nonneg (by norm_num) h0)
        (Finset.sum_nonneg (fun i _ => (fee i).property)))).mpr total

#print axioms radialAtomAmplitude
#print axioms radial_atom_amplitude_nonneg
#print axioms radial_atom_amplitude_sq
#print axioms radial_atom_amplitude_mass
#print axioms radial_atom_payment_mass

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

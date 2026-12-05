import CriticalEmbedding.NewBatch08.FiniteCorrectionTail
import CriticalEmbedding.NewBatch08.PacketFamilyJets

/-! # Scaled derivatives of the same finite higher correction

The coefficients can be signed and the positive degrees can repeat. The
estimate concerns the actual derivative of the assembled finite sum. Input
prices are charged before summation, with their prescribed slow-scale factor.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch08

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every finite-grade derivative of the actual higher correction is small
by one power of d/ell, from actual coefficient derivative prices. -/
theorem finite_correction_tail_jet_le (I : Finset ι) (degree : ι → ℕ)
    (r : ι → E → ℝ) (C : ι → ℝ) {O : Set E} {x : E} {k : ℕ}
    (hO : IsOpen O) (hx : x ∈ O) {d ell : ℝ} (hell : 0 < ell) (hd : 0 ≤ d)
    (hsmall : d / ell ≤ 1) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hr : ∀ a ∈ I, ContDiffOn ℝ k (r a) O)
    (hprice : ∀ a ∈ I,
      ell ^ degree a * (ell ^ k * ‖iteratedFDeriv ℝ k (r a) x‖) ≤ C a) :
    ell ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ a ∈ I, d ^ degree a * r a y) x‖ ≤
      (d / ell) * ∑ a ∈ I, C a := by
  let price (a : ι) : ℝ := ell ^ k * ‖iteratedFDeriv ℝ k (r a) x‖
  have hprice_nonneg (a : ι) : 0 ≤ price a := mul_nonneg (pow_nonneg hell.le _) (norm_nonneg _)
  have hscaled := finite_positive_degree_tail_abs_le I degree price C hell hd hsmall hdegree
    (fun a ha ↦ by simpa only [abs_of_nonneg (hprice_nonneg a)] using hprice a ha)
  have hsum_nonneg : 0 ≤ ∑ a ∈ I, d ^ degree a * price a :=
    Finset.sum_nonneg (fun a _ ↦ mul_nonneg (pow_nonneg hd _) (hprice_nonneg a))
  rw [abs_of_nonneg hsum_nonneg] at hscaled
  have hterm (a : ι) (ha : a ∈ I) :
      ell ^ k * ‖iteratedFDerivWithin ℝ k (fun y ↦ d ^ degree a • r a y) O x‖ ≤
        d ^ degree a * price a := by
    have hderiv : iteratedFDerivWithin ℝ k (fun y ↦ d ^ degree a • r a y) O x =
        d ^ degree a • iteratedFDerivWithin ℝ k (r a) O x :=
      iteratedFDerivWithin_const_smul_apply (a := d ^ degree a)
        ((hr a ha) x hx) hO.uniqueDiffOn hx
    rw [hderiv,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _),
      iteratedFDerivWithin_of_isOpen k hO hx]
    dsimp [price]
    exact le_of_eq (mul_left_comm _ _ _)
  have hfinite := weighted_finset_sum_jet_le I hO.uniqueDiffOn hx
    (fun a y ↦ d ^ degree a • r a y)
    (fun a ha ↦ ((hr a ha).const_smul (d ^ degree a)) x hx) hell.le
    (fun a ↦ d ^ degree a * price a) hterm
  rw [iteratedFDerivWithin_of_isOpen k hO hx] at hfinite
  exact hfinite.trans hscaled

#print axioms finite_correction_tail_jet_le

end CriticalEmbedding.NewBatch08

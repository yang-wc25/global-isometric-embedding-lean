import CriticalEmbedding.Feedback.RadialAmplitudeMass
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! Pay the measured strain of the newly purchased physical columns.
The coefficients are their actual square roots, and the count is the
actual active count. No cancellation of the older frozen fields is used.
The thresholds are fixed before the amplitude, the register and its gains.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped BigOperators

local notation "Pos" => {x : ℝ // 0 < x}

/-- The same angular coefficient is retained, including a zero mass.
The upper envelope is applied to its physical weight times strength. -/
theorem radial_original_amplitude_bound {I : Type*} (weight : I → ℝ) (i : I)
    {jac strength gain radius : ℝ} (jac0 : 0 ≤ jac) (jac1 : jac ≤ 1)
    (gain0 : 0 ≤ gain) (gain2 : gain ≤ 2) (rn : 0 ≤ radius)
    (bought : weight i * strength ≤ radius^2) :
    Real.sqrt gain * radialAtomAmplitude jac strength weight i ≤ 2*radius := by
  have sg : Real.sqrt gain ≤ 2 :=
    (Real.sqrt_le_sqrt (gain2.trans (by norm_num : (2:ℝ) ≤ 2^2))).trans_eq
      (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2))
  have sj : Real.sqrt jac ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt jac1
  have sw : Real.sqrt (weight i*strength) ≤ radius :=
    (Real.sqrt_le_sqrt bought).trans_eq (Real.sqrt_sq rn)
  unfold radialAtomAmplitude
  have inner := mul_le_mul sj sw (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have outer := mul_le_mul sg inner
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)
  simpa only [one_mul] using outer

/-- Charge a finite active set without dividing by an angular weight.
A zero count forces the set to be empty, so the statement includes it. -/
theorem radial_scalar_overlap {I : Type*} (A : Finset I)
    (amplitude fee : I → ℝ) {count radius price : ℝ}
    (rn : 0 ≤ radius) (pn : 0 ≤ price) (active : (A.card:ℝ) ≤ count)
    (nonnegative : ∀ i ∈ A, 0 ≤ fee i)
    (scaled : ∀ i ∈ A, |amplitude i| ≤ radius)
    (bought : ∀ i ∈ A, count*fee i ≤ price) :
    (∑ i ∈ A, |amplitude i| * fee i) ≤ radius*price := by
  by_cases positive : 0 < count
  · have each (i) (hi : i ∈ A) : fee i ≤ price/count :=
      (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using bought i hi)
    calc
      _ ≤ ∑ i ∈ A, radius*(price/count) :=
        Finset.sum_le_sum fun i hi => mul_le_mul (scaled i hi) (each i hi)
          (nonnegative i hi) rn
      _ = (A.card:ℝ)*(radius*(price/count)) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ count*(radius*(price/count)) := mul_le_mul_of_nonneg_right active
        (mul_nonneg rn (div_nonneg pn positive.le))
      _ = radius*price := by field_simp [positive.ne'] <;> ring
  have zero : A.card = 0 := by
    have bound : (A.card:ℝ) ≤ 0 := active.trans (le_of_not_gt positive)
    exact_mod_cast le_antisymm bound (Nat.cast_nonneg A.card)
  rw [Finset.card_eq_zero.mp zero]
  simpa only [Finset.sum_empty] using mul_nonneg rn pn

/-- This is the signed derivative sum of the selected fields. Its
norm is taken after summation; the paid estimate needs no sign condition. -/
theorem radial_weighted_projection {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset I) (amplitude : I → ℝ) (jet : I → V) (k : ℕ)
    {δ count radius price : ℝ} (dn : 0 ≤ δ) (rn : 0 ≤ radius) (pn : 0 ≤ price)
    (active : (A.card:ℝ) ≤ count)
    (scaled : ∀ i ∈ A, |amplitude i| ≤ radius)
    (bought : ∀ i ∈ A, count*(δ^k*‖jet i‖) ≤ price) :
    δ^k * ‖∑ i ∈ A, amplitude i • jet i‖ ≤ radius*price := by
  calc
    _ ≤ δ^k * ∑ i ∈ A, ‖amplitude i • jet i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg dn k)
    _ = ∑ i ∈ A, |amplitude i| * (δ^k*‖jet i‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      ring
    _ ≤ _ := radial_scalar_overlap A amplitude (fun i => δ^k*‖jet i‖) rn pn active
      (fun i _ => mul_nonneg (pow_nonneg dn k) (norm_nonneg _)) scaled bought

/-- The actual fourth source gain has a very small fixed exponent. -/
theorem radial_fourth_gain_sqrt (stage : ℕ) {h : ℝ} (hp : 0 < h) :
    Real.sqrt ((h^blockExponent stage)^(-3:ℝ)*h^(-(blockExponent stage/32))) =
      h^(-((3/2+1/64:ℝ)*blockExponent stage)) := by
  rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
  congr 1
  ring

theorem radial_fourth_gain_rate (stage : ℕ) :
    (3/2+1/64:ℝ)*blockExponent stage ≤ 1/320 := by
  linarith only [blockExponent_le stage]

/-- Absorb a fixed material coefficient before any live register is
chosen. The exponent may be selected later within the same allowance. -/
theorem radial_amplitude_entry (K : ℝ) (kn : 0 ≤ K) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      ∀ q : ℝ, q ≤ 1/320 → 2*K*h^(-q) ≤ h^(-(1:ℝ)/160) := by
  have spec := fixedSourceThreshold_spec (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) kn)
    (by norm_num : (0:ℝ) < 1/320) one_pos
  refine ⟨⟨fixedSourceThreshold (2*K) (1/320) 1,spec.1⟩,?_⟩
  intro h hp small enter q fit
  have paid : (2*K)*h^((1:ℝ)/320) ≤ 1 := by
    simpa only [one_mul,pow_one,mul_comm] using
      spec.2.2 h 1 hp enter one_pos le_rfl 1 le_rfl (2*K)
        (mul_nonneg (by norm_num) kn) le_rfl
  calc
    _ ≤ 2*K*h^(-(1:ℝ)/320) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [fit]))
      (mul_nonneg (by norm_num) kn)
    _ = ((2*K)*h^((1:ℝ)/320))*h^(-(1:ℝ)/160) := by
      rw [mul_assoc (2*K) _ (h^(-(1:ℝ)/160)),← Real.rpow_add hp,
        show (1:ℝ)/320 + -(1:ℝ)/160 = -(1:ℝ)/320 by norm_num]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) paid

/-- The measured h² strain leaves a uniform quarter-power after
paying the true amplitudes. Neither the physical width nor a test vector
is divided out, so their zero values cause no exception. -/
theorem radial_purchased_strain_entry (K error : ℝ) (kn : 0 ≤ K) (en : 0 ≤ error) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      ∀ q : ℝ, q ≤ 1/8 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        2*K*error*δ*h^((2:ℝ)-q) ≤ 11*h^(13/8:ℝ) := by
  have nn : 0 ≤ 2*K*error := mul_nonneg (mul_nonneg (by norm_num) kn) en
  have spec := fixedSourceThreshold_spec nn (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (0:ℝ) < 11)
  refine ⟨⟨fixedSourceThreshold (2*K*error) (1/4) 11,spec.1⟩,?_⟩
  intro h hp small enter q fit δ dn unit
  have paid : (2*K*error)*h^((1:ℝ)/4) ≤ 11 := by
    simpa only [one_mul,pow_one,mul_comm] using
      spec.2.2 h 1 hp enter one_pos le_rfl 1 le_rfl (2*K*error) nn le_rfl
  calc
    _ ≤ (2*K*error)*h^((2:ℝ)-q) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right nn unit) (Real.rpow_nonneg hp.le _)
    _ ≤ (2*K*error)*h^(15/8:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [fit])) nn
    _ = ((2*K*error)*h^((1:ℝ)/4))*h^(13/8:ℝ) := by
      rw [mul_assoc (2*K*error) _ (h^(13/8:ℝ)),← Real.rpow_add hp,
        show (1:ℝ)/4 + 13/8 = 15/8 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg hp.le _)

/-- Use the actual active set and coefficients of the rebuilt field.
Every derivative read retains its original h² observation invoice. -/
theorem radial_purchased_strain_sum (K error : ℝ) (kn : 0 ≤ K) (en : 0 ≤ error) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      ∀ q : ℝ, q ≤ 1/8 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ (I V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
        (A : Finset I) (amplitude : I → ℝ) (jet : I → V) (k : ℕ) (count test : ℝ),
      0 ≤ test → (A.card:ℝ) ≤ count →
      (∀ i ∈ A, |amplitude i| ≤ 2*K*h^(-q)) →
      (∀ i ∈ A, count*(δ^k*‖jet i‖) ≤ h^(2:ℝ)*error*δ*test) →
        δ^k*‖∑ i ∈ A, amplitude i • jet i‖ ≤ (11*h^(13/8:ℝ))*test := by
  obtain ⟨gate,pay⟩ := radial_purchased_strain_entry K error kn en
  refine ⟨gate,?_⟩
  intro h hp small enter q fit δ dn unit I V _ _ A amplitude jet k count test tn active scaled bought
  have radius : 0 ≤ 2*K*h^(-q) := mul_nonneg (mul_nonneg (by norm_num) kn)
    (Real.rpow_nonneg hp.le _)
  have price : 0 ≤ h^(2:ℝ)*error*δ*test :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) en) dn) tn
  have total := radial_weighted_projection A amplitude jet k dn radius price active scaled bought
  have identity : (2*K*h^(-q))*(h^(2:ℝ)*error*δ*test) =
      (2*K*error*δ*h^((2:ℝ)-q))*test := by
    rw [sub_eq_add_neg,Real.rpow_add hp]
    ring
  exact total.trans (identity.le.trans (mul_le_mul_of_nonneg_right
    (pay h hp small enter q fit δ dn unit) tn))

/-- A strengthened observation may use count·h⁻ˡ and error·h⁻ˡ.
The fixed error, rather than this amplitude-dependent tariff, is used
to choose the gate. The extra loss is paid once in the final exponent. -/
theorem radial_purchased_scaled_strain_sum (K error : ℝ) (kn : 0 ≤ K) (en : 0 ≤ error) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      ∀ q loss : ℝ, q ≤ 1/320 → loss ≤ 1/160 →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∀ (I V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
        (A : Finset I) (amplitude : I → ℝ) (jet : I → V) (k : ℕ) (count test : ℝ),
      0 ≤ test → (A.card:ℝ) ≤ count →
      (∀ i ∈ A, |amplitude i| ≤ 2*K*h^(-q)) →
      (∀ i ∈ A, count*(δ^k*‖jet i‖) ≤ h^(2:ℝ)*(error*h^(-loss))*δ*test) →
        δ^k*‖∑ i ∈ A, amplitude i • jet i‖ ≤ (11*h^(13/8:ℝ))*test := by
  obtain ⟨gate,pay⟩ := radial_purchased_strain_entry K error kn en
  refine ⟨gate,?_⟩
  intro h hp small enter q loss qbound lbound δ dn unit I V _ _ A amplitude jet k count test
    tn active scaled bought
  have radius : 0 ≤ 2*K*h^(-q) := mul_nonneg (mul_nonneg (by norm_num) kn)
    (Real.rpow_nonneg hp.le _)
  have price : 0 ≤ h^(2:ℝ)*(error*h^(-loss))*δ*test :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _)
      (mul_nonneg en (Real.rpow_nonneg hp.le _))) dn) tn
  have total := radial_weighted_projection A amplitude jet k dn radius price active scaled bought
  have exponent : q+loss ≤ 1/8 := by linarith only [qbound,lbound]
  have powers : h^((2:ℝ)-(q+loss)) = h^(2:ℝ)*h^(-q)*h^(-loss) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    ring
  have identity : (2*K*h^(-q))*(h^(2:ℝ)*(error*h^(-loss))*δ*test) =
      (2*K*error*δ*h^((2:ℝ)-(q+loss)))*test := by
    rw [powers]
    ring
  exact total.trans (identity.le.trans (mul_le_mul_of_nonneg_right
    (pay h hp small enter (q+loss) exponent δ dn unit) tn))

#print axioms radial_original_amplitude_bound
#print axioms radial_scalar_overlap
#print axioms radial_weighted_projection
#print axioms radial_fourth_gain_sqrt
#print axioms radial_fourth_gain_rate
#print axioms radial_amplitude_entry
#print axioms radial_purchased_strain_entry
#print axioms radial_purchased_strain_sum
#print axioms radial_purchased_scaled_strain_sum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

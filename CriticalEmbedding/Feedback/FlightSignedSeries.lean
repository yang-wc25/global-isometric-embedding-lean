import CriticalEmbedding.Feedback.FlightTaylor

/-! Weighted jets of finite signed polynomials. Multiplication by d^j
exactly cancels j powers of the previous band width, leaving (d/v)^j.
On an active ray this restores the full Taylor order. Off the physical
support the envelope pays an arbitrary power of the cutoff radius. -/

noncomputable section
open Set Filter Metric MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint.GaussianPrimary

local notation "Pos" => {s : ℝ // 0 < s}
variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An exact rescaling for arbitrary signed rows. Only their local
regularity and the derivative of the requested order are used. -/
theorem flight_signed_series (v d : Pos) (ℓ k q : ℕ) (z : Z)
    (f : ℕ → Z → V) (fee : ℕ → ℝ)
    (reg : ∀ j ≤ q, ContDiffAt ℝ ∞ (f j) z)
    (paid : ∀ j ≤ q, ((v:ℝ)^(ℓ+j)*(v:ℝ)^k)*‖iteratedFDeriv ℝ k (f j) z‖ ≤ fee j) :
    let row := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j • f j x
    ContDiffAt ℝ ∞ row z ∧ ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k row z‖ ≤
      ∑ j ∈ Finset.range (q+1), ((d:ℝ)/(v:ℝ))^j * fee j := by
  intro row
  have sr (j : ℕ) (hj : j ∈ Finset.range (q+1)) :=
    (reg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).const_smul ((d:ℝ)^j)
  refine ⟨ContDiffAt.sum sr,?_⟩
  unfold row
  rw [iteratedFDeriv_fun_sum_apply (fun j hj => (sr j hj).of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (mul_nonneg (pow_nonneg v.property.le _) (pow_nonneg v.property.le _))).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [iteratedFDeriv_const_smul_apply' ((reg j le).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.property.le j)]
  have eq : (v:ℝ)^ℓ*(v:ℝ)^k*(d:ℝ)^j = ((d:ℝ)/(v:ℝ))^j*((v:ℝ)^(ℓ+j)*(v:ℝ)^k) := by
    rw [div_pow,pow_add]
    field_simp [v.property.ne']
  rw [← mul_assoc,eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (paid j le) (pow_nonneg (div_nonneg d.property.le v.property.le) _)

/-- Collapsing a finite coefficient block on the inactive part of
the physical kernel spends no derivative beyond the remaining degree. -/
theorem flight_bounded_series (v d : Pos) (small : (d:ℝ)/(v:ℝ) ≤ 1) (ℓ k q : ℕ) (z : Z)
    (f : ℕ → Z → V) {B : ℝ} (nn : 0 ≤ B)
    (reg : ∀ j ≤ q, ContDiffAt ℝ ∞ (f j) z)
    (paid : ∀ j ≤ q, ((v:ℝ)^(ℓ+j)*(v:ℝ)^k)*‖iteratedFDeriv ℝ k (f j) z‖ ≤ B) :
    let row := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j • f j x
    ContDiffAt ℝ ∞ row z ∧ ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k row z‖ ≤
      ((q+1:ℕ):ℝ)*B := by
  intro row
  have both := flight_signed_series v d ℓ k q z f (fun _ => B) reg paid
  refine ⟨both.1,both.2.trans ?_⟩
  have sum : ∑ _j ∈ Finset.range (q+1), B = ((q+1:ℕ):ℝ)*B := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left nn (pow_le_one₀ (div_nonneg d.property.le v.property.le) small)

#print axioms flight_signed_series
#print axioms flight_bounded_series

/-- A fixed polynomial price paid by half the angular damping. -/
def flightPowerFee (r : ℕ) (c : ℝ) : ℝ := (r.factorial:ℝ)*Real.exp (1+1/(2*c))

theorem flight_power_nonneg (r : ℕ) (c : ℝ) : 0 ≤ flightPowerFee r c :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

/-- Absorb the offset after joining the width and centre orders. -/
theorem flight_centre_series (v d : Pos) (ℓ k q : ℕ) (z : Z) (f : ℕ → Z → V)
    {t c B : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (nn : 0 ≤ B)
    (reg : ∀ j ≤ q, ContDiffAt ℝ ∞ (f j) z)
    (paid : ∀ j ≤ q, ((v:ℝ)^(ℓ+j)*(v:ℝ)^k)*‖iteratedFDeriv ℝ k (f j) z‖ ≤
      (B*Real.exp (-c*t^2))*(((d:ℝ)/(v:ℝ))*t)^(q-j+1)) :
    let row := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j • f j x
    ContDiffAt ℝ ∞ row z ∧ ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k row z‖ ≤
      (((q+1:ℕ):ℝ)*(B*flightPowerFee (q+1) c))*((d:ℝ)/(v:ℝ))^(q+1)*Real.exp (-(c/2)*t^2) := by
  intro row
  let δ := (d:ℝ)/(v:ℝ)
  have hd : 0 ≤ δ := div_nonneg d.property.le v.property.le
  have both := flight_signed_series v d ℓ k q z f
    (fun j => (B*Real.exp (-c*t^2))*(δ*t)^(q-j+1)) reg paid
  refine ⟨both.1,both.2.trans ?_⟩
  have gain : (1+t)^(q+1)*Real.exp (-c*t^2) ≤ flightPowerFee (q+1) c*Real.exp (-(c/2)*t^2) :=
    absorb_gaussian_power (q+1) hc t ht
  have sum : ∑ _j ∈ Finset.range (q+1), B*δ^(q+1)*(flightPowerFee (q+1) c*Real.exp (-(c/2)*t^2)) =
      (((q+1:ℕ):ℝ)*(B*flightPowerFee (q+1) c))*δ^(q+1)*Real.exp (-(c/2)*t^2) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [← sum]
  apply Finset.sum_le_sum
  intro j hj
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have combine : δ^j*δ^(q-j+1) = δ^(q+1) := by rw [← pow_add]; congr 1; omega
  have cost : t^(q-j+1) ≤ (1+t)^(q+1) :=
    (pow_le_pow_left₀ ht (le_add_of_nonneg_left zero_le_one) (q-j+1)).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right ht) (by omega))
  calc
    δ^j*((B*Real.exp (-c*t^2))*(δ*t)^(q-j+1)) =
        B*(δ^j*δ^(q-j+1))*(t^(q-j+1)*Real.exp (-c*t^2)) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [combine]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans gain)
        (mul_nonneg nn (pow_nonneg hd _))

/-- The physical amplitude is zero on the remote branch, but the
diagonal polynomial remains. Absorb its missing cutoff factor. -/
theorem flight_remote_power (N : ℕ) {B c t ρ : ℝ} (nn : 0 ≤ B) (hc : 0 < c)
    (ht : 0 ≤ t) (hr : 0 ≤ ρ) (outside : 1 ≤ ρ*t) :
    B*Real.exp (-c*t^2) ≤ (B*flightPowerFee N c)*ρ^N*Real.exp (-(c/2)*t^2) := by
  have one : 1 ≤ ρ^N*(1+t)^N := by
    rw [← mul_pow]
    exact one_le_pow₀ (outside.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hr))
  calc
    _ ≤ (ρ^N*(1+t)^N)*(B*Real.exp (-c*t^2)) :=
      le_mul_of_one_le_left (mul_nonneg nn (Real.exp_pos _).le) one
    _ = (B*ρ^N)*((1+t)^N*Real.exp (-c*t^2)) := by ring
    _ ≤ (B*ρ^N)*(flightPowerFee N c*Real.exp (-(c/2)*t^2)) :=
      mul_le_mul_of_nonneg_left (absorb_gaussian_power N hc t ht) (mul_nonneg nn (pow_nonneg hr _))
    _ = _ := by ring

#print axioms flight_power_nonneg
#print axioms flight_centre_series
#print axioms flight_remote_power

end CriticalEmbedding.Endpoint.SpatialGaussianFamily

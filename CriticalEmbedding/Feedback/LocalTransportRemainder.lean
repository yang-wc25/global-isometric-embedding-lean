import CriticalEmbedding.Feedback.LocalOffsetRectangle
import CriticalEmbedding.Feedback.MovingOffsetSymbol

/-!
# Material transport on a chart segment

Only the actual segment from the packet center to the offset point is
charged. Both divided differences retain the original center values.
The connection is read at the displaced point and costs no derivative
outside the open coefficient chart.
-/

noncomputable section
open Set Function Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Axis" => (fun i : Fin n ↦ EuclideanSpace.single i (1:ℝ))
local notation "Pos" => {r : ℝ // 0 < r}

private theorem transport_positive_cost {v : Model} {t d m K : ℝ}
    (ht : 0 < t) (unit : t ≤ 1) (hd : 0 < d) (hK : 0 ≤ K) :
    let fee := (d/t)*(1+|m|)*K
    0 ≤ fee ∧
    |m|*(K*(d/t)*(max 1 ‖v‖)^2) ≤ fee*(1+‖v‖)^2 ∧
    d*(K*max 1 ‖v‖) ≤ fee*(1+‖v‖)^2 ∧
    d*(K/t) ≤ fee*(1+‖v‖)^2 := by
  intro fee
  have pos := div_nonneg hd.le ht.le
  have more : d ≤ d/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hd.le unit)
  have one : 1 ≤ 1+‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
  have top : max 1 ‖v‖ ≤ 1+‖v‖ := max_le one (le_add_of_nonneg_left zero_le_one)
  have square : 1+‖v‖ ≤ (1+‖v‖)^2 := by rw [sq];exact le_mul_of_one_le_right (by positivity) one
  have gain : (d/t)*K ≤ fee := by
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right pos (le_add_of_nonneg_right (abs_nonneg m))) hK
  have nn := mul_nonneg pos hK
  refine ⟨nn.trans gain,?_,?_,?_⟩
  · calc
      _ = ((d/t)*|m|*K)*(max 1 ‖v‖)^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) pos) hK)
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) top 2)
        (sq_nonneg _) (nn.trans gain)
  · rw [← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right more hK).trans gain)
      (top.trans square) (zero_le_one.trans (le_max_left _ _)) (nn.trans gain)
  · rw [show d*(K/t) = d/t*K by ring]
    exact gain.trans (le_mul_of_one_le_right (nn.trans gain) (one.trans square))

private theorem transport_offset_jet {O : Set Model} (op : IsOpen O)
    (A : Model → ℂ) (smooth : ContDiffOn ℝ ∞ A O) (z v : Model) (t d : Pos)
    (fit : (d:ℝ) ≤ t) (J p : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    let path := segment ℝ z (z+(d:ℝ) • v)
    let U := (fun w : Model ↦ z+(d:ℝ) • w) ⁻¹' O
    let H := fun w ↦ (d:ℝ)⁻¹ • (A (z+(d:ℝ) • w) - frechetTaylor A p z ((d:ℝ) • w))
    path ⊆ O →
    (∀ i, 1 ≤ i → i ≤ max J (p+1) → ∀ x ∈ path,
      (t:ℝ)^(i-1)*‖iteratedFDeriv ℝ i A x‖ ≤ K) →
    ContDiffOn ℝ ∞ H U ∧ ∀ i ≤ J, ‖iteratedFDeriv ℝ i H v‖ ≤
      K*((d:ℝ)/t)^p*(max 1 ‖v‖)^(p+1) := by
  intro path U H inside paid
  have affine : ContDiff ℝ ∞ (fun w : Model ↦ z+(d:ℝ) • w) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have original := smooth.comp (affine.contDiffOn (s:=U)) (fun _ hx ↦ hx)
  have polynomial : ContDiff ℝ ∞ (frechetTaylor A p z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k A z).contDiff.comp (contDiff_pi.mpr (fun _ ↦ contDiff_id))).const_smul _
  refine ⟨(original.sub (polynomial.comp (contDiff_id.const_smul (d:ℝ))).contDiffOn).const_smul _,
    moving_offset_remainder_jet op smooth J p z v t d fit K hK inside paid⟩

private theorem transport_scalar_cancel {d : ℝ} (hd : 0 < d) (a b c : ℂ) :
    (d:ℂ)*(a*((d⁻¹)^2 • b)*c) = (a • (d⁻¹ • b))*c := by
  rw [Complex.real_smul,Complex.real_smul,smul_eq_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hd.ne'] <;> ring

private theorem transport_symbol_one (A : Model → ℂ) (z w : Model) (d : ℝ) :
    frechetTaylor A 1 z (d • w) = A z + d • fderiv ℝ A z w := by
  unfold frechetTaylor
  rw [Finset.sum_range_succ]
  simp [iteratedFDeriv_one_apply]

/-- The signed first-order transport error in the physical offset.
The two extra polynomial weights and the one extra derivative are
recorded by the same finite Schwartz seminorm. -/
theorem local_transport_remainder (z v : Model) (t d : Pos) (fit : (d:ℝ) ≤ t)
    (unit : (t:ℝ) ≤ 1) (J : ℕ) (K m : ℝ) (hK : 0 ≤ K)
    (A : Model → ℂ) (dir : Fin n → Model → ℂ) (Γ : Model → ℂ)
    (f : SchwartzMap Model ℂ) {O : Set Model} (op : IsOpen O)
    (sa : ContDiffOn ℝ ∞ A O) (sd : ∀ i, ContDiffOn ℝ ∞ (dir i) O) :
    let path := segment ℝ z (z+(d:ℝ) • v)
    path ⊆ O →
    (∀ i, 1 ≤ i → i ≤ max J 2 → ∀ x ∈ path,
      (t:ℝ)^(i-1)*‖iteratedFDeriv ℝ i A x‖ ≤ K) →
    (∀ a, ∀ i, 1 ≤ i → i ≤ max J 1 → ∀ x ∈ path,
      (t:ℝ)^(i-1)*‖iteratedFDeriv ℝ i (dir a) x‖ ≤ K) →
    ForcingJet J t O path Γ (K/(t:ℝ)) →
    ∀ k ≤ J, ∀ j ≤ J,
    (1+‖v‖)^k*‖iteratedFDeriv ℝ j (fun w ↦
      let x := z+(d:ℝ) • w
      let symbol := ((d:ℝ)⁻¹)^2 • (A x - A z - (d:ℝ) • fderiv ℝ A z w)
      let field := fun i ↦ (d:ℝ)⁻¹ • (dir i x - dir i z)
      ((d:ℝ):ℂ)*(Complex.I*(m:ℂ)*symbol*f w +
        (∑ i, field i*fderiv ℝ (f : Model → ℂ) w (Axis i)) + Γ x*f w)) v‖ ≤
      ((d:ℝ)/t)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^j*K*
        (2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f) := by
  intro path inside symbol directions connection k hk j hj
  let U := (fun w : Model ↦ z+(d:ℝ) • w) ⁻¹' O
  have affine : ContDiff ℝ ∞ (fun w : Model ↦ z+(d:ℝ) • w) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have openU : IsOpen U := op.preimage affine.continuous
  have seen : v ∈ U := inside (right_mem_segment ℝ z _)
  let fee := ((d:ℝ)/t)*(1+|m|)*K
  obtain ⟨nn,first,second,last⟩ := transport_positive_cost (v:=v) (m:=m)
    t.property unit d.property hK
  let phase := fun w ↦ (d:ℝ)⁻¹ • (A (z+(d:ℝ) • w) - frechetTaylor A 1 z ((d:ℝ) • w))
  let drift := fun i w ↦ (d:ℝ)⁻¹ • (dir i (z+(d:ℝ) • w) -
    frechetTaylor (dir i) 0 z ((d:ℝ) • w))
  let gamma := fun w ↦ Γ (z+(d:ℝ) • w)
  let buy := fun g : Model → ℂ ↦ ContDiffOn ℝ ∞ g U ∧
    ∀ i ≤ J, ‖iteratedFDeriv ℝ i g v‖ ≤ fee*(1+‖v‖)^2
  have paidA : buy (fun w ↦ (Complex.I*(m:ℂ)) • phase w) := by
    have priced := transport_offset_jet op A sa z v t d fit J 1 K hK inside symbol
    refine ⟨priced.1.const_smul _,?_⟩
    intro i hi
    have reg : ContDiffAt ℝ i phase v := (priced.1.contDiffAt (openU.mem_nhds seen)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    have raw := priced.2 i hi
    rw [pow_one] at raw
    exact (mul_le_mul_of_nonneg_left raw (abs_nonneg m)).trans first
  have paidD (a : Fin n) : buy (fun w ↦ (d:ℝ) • drift a w) := by
    have priced := transport_offset_jet op (dir a) (sd a) z v t d fit J 0 K hK
      inside (directions a)
    refine ⟨priced.1.const_smul _,?_⟩
    intro i hi
    have reg : ContDiffAt ℝ i (drift a) v :=
      (priced.1.contDiffAt (openU.mem_nhds seen)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_of_nonneg d.property.le]
    have raw := priced.2 i hi
    simp only [pow_zero,mul_one,Nat.zero_add,pow_one] at raw
    exact (mul_le_mul_of_nonneg_left raw d.property.le).trans second
  have paidG : buy (fun w ↦ (d:ℝ) • gamma w) := by
    have regular : ContDiffOn ℝ ∞ gamma U :=
      connection.smooth.comp (affine.contDiffOn (s:=U)) (fun _ hx ↦ hx)
    refine ⟨regular.const_smul _,?_⟩
    intro i hi
    have reg : ContDiffAt ℝ i gamma v := (regular.contDiffAt (openU.mem_nhds seen)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_of_nonneg d.property.le]
    have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling Γ z
      (inv_ne_zero d.property.ne') i v
    simp only [inv_inv] at scale
    have bound : ‖iteratedFDeriv ℝ i gamma v‖ ≤ K/(t:ℝ) := by
      unfold gamma
      rw [scale,norm_smul,Real.norm_of_nonneg (pow_nonneg d.property.le _)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le fit i) (norm_nonneg _)).trans
        (connection.budget.2.2 i hi _ (right_mem_segment ℝ z _))
    exact (mul_le_mul_of_nonneg_left bound d.property.le).trans last
  have estimate := local_offset_rectangle openU seen J fee nn
    (fun w ↦ (Complex.I*(m:ℂ)) • phase w) (fun i w ↦ (d:ℝ) • drift i w)
    (fun w ↦ (d:ℝ) • gamma w) f paidA paidD paidG k hk j hj
  let physical := fun w : Model ↦
    let x := z+(d:ℝ) • w
    let residual := ((d:ℝ)⁻¹)^2 • (A x - A z - (d:ℝ) • fderiv ℝ A z w)
    let field := fun i ↦ (d:ℝ)⁻¹ • (dir i x - dir i z)
    ((d:ℝ):ℂ)*(Complex.I*(m:ℂ)*residual*f w +
      (∑ i, field i*fderiv ℝ (f : Model → ℂ) w (Axis i)) + Γ x*f w)
  have total : physical = fun w ↦ ((Complex.I*(m:ℂ)) • phase w)*f w +
      (∑ i, ((d:ℝ) • drift i w)*fderiv ℝ (f : Model → ℂ) w (Axis i)) +
      ((d:ℝ) • gamma w)*f w := by
    funext w
    dsimp only [physical,phase,drift,gamma]
    rw [mul_add,mul_add,Finset.mul_sum,transport_scalar_cancel d.property,
      transport_symbol_one,sub_add_eq_sub_sub]
    have constant (i : Fin n) :
        frechetTaylor (dir i) 0 z ((d:ℝ) • w) = dir i z := by simp [frechetTaylor]
    simp only [constant,Complex.real_smul,mul_assoc]
  change (1+‖v‖)^k*‖iteratedFDeriv ℝ j physical v‖ ≤ _
  rw [total]
  apply estimate.trans_eq
  dsimp only [fee]
  ring

#print axioms local_transport_remainder
end CriticalEmbedding.Convergence
end

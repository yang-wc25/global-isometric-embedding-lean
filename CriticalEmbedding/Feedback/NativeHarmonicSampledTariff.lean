import CriticalEmbedding.Feedback.FineValues

/-!
# Early prices for all edges of the sampled owner

There are two different uses of the gain. At an arrival it pays for
all preceding inverse losses. Inside the new finite chain the same
comparison applies to its own prefix. Only the current solve costs an
additional inverse loss. No bound on the summed high moments occurs.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation
open scoped BigOperators Classical

variable {n stage r : ℕ}

private theorem sampled_values_multiple {length : ℕ} (fee : Fin length → ℝ)
    (h η gain a : ℝ) (k : ℕ) :
    registeredFineValues fee h η gain a k =
      registeredFineValues fee h η gain 1 k * a := by
  induction k with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    rw [registeredFineValues,registeredFineValues]
    split
    · rw [ih]
      exact (mul_assoc _ _ _).symm
    · rw [zero_mul]

private theorem sampled_arrival (par : PhysicalFeedbackParameters n stage)
    (h : ℝ) (hp : 0 < h) (small : h ≤ 1) (p : ℕ) (price : ℝ) (j : ℕ) :
    let gain := 7*(blockExponent stage/5120)
    let power := (j:ℝ)*gain-((j+1:ℕ):ℝ)*par.η
    |(4:ℝ)^p*(price*h^((n:ℝ)*par.β+power-par.η))| ≤
      |(4:ℝ)^p*price| * h^((n:ℝ)*par.β-2*par.η) := by
  intro gain power
  have margin : par.η ≤ physicalFeedbackMargin stage/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  have paid : par.η ≤ gain := by
    unfold physicalFeedbackMargin at margin
    unfold gain
    linarith only [margin,blockExponent_pos stage]
  rw [← mul_assoc,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small ?_) (abs_nonneg _)
  unfold power
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left paid (show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg _)]

/-- The last chain receives the last two arrivals. Their two absolute
prices enter the account even if they cancel in the actual field. -/
def nativeSampledProfilePrice (η gain : ℝ)
    (p : Fin (r+1+1) → ℕ) (price : Fin (r+1+1) → ℝ)
    (fee solve : ∀ i : Fin (r+1), Fin (r-i.val) → ℝ) : ℝ :=
  let base := fun j => |(4:ℝ)^(p j)*price j|
  let both := fun i : Fin (r+1) => base i.castSucc+
    (if i = Fin.last r then base (Fin.last (r+1)) else 0)
  ∑ i, ∑ k, |solve i k| * registeredFineValues (fee i) 1 η gain 1 k.val * both i

/-- The order and the solution coefficients may vary along every
edge. The constant on the right is fixed before the amplitude. -/
theorem native_sampled_profile_tariff (par : PhysicalFeedbackParameters n stage)
    (p : Fin (r+1+1) → ℕ) (price : Fin (r+1+1) → ℝ)
    (fee solve : ∀ i : Fin (r+1), Fin (r-i.val) → ℝ) (nn : ∀ i k, 0 ≤ fee i k)
    (h : ℝ) (hp : 0 < h) (small : h ≤ 1) :
    let gain := 7*(blockExponent stage/5120)
    let power := fun j : ℕ => (j:ℝ)*gain-((j+1:ℕ):ℝ)*par.η
    let charge := fun j => (4:ℝ)^(p j)*(price j*h^((n:ℝ)*par.β+power j.val-par.η))
    let amount := fun i : Fin (r+1) => charge i.castSucc+
      (if i = Fin.last r then charge (Fin.last (r+1)) else 0)
    let vals := fun i => registeredFineValues (fee i) h par.η gain (amount i)
    let budget := nativeSampledProfilePrice par.η gain p price fee solve
    0 ≤ budget ∧
      (∑ i, ∑ k, |solve i k*h^(-par.η)*vals i k.val|) ≤ budget*h^((n:ℝ)*par.β-3*par.η) := by
  intro gain power charge amount vals budget
  let base := fun j => |(4:ℝ)^(p j)*price j|
  let both := fun i : Fin (r+1) => base i.castSucc+
    (if i = Fin.last r then base (Fin.last (r+1)) else 0)
  let unit := fun i => registeredFineValues (fee i) 1 par.η gain 1
  let H := h^((n:ℝ)*par.β-2*par.η)
  have loaded (j : Fin (r+1+1)) : |charge j| ≤ base j*H :=
    sampled_arrival par h hp small (p j) (price j) j.val
  have initial (i : Fin (r+1)) : |amount i| ≤ both i*H := by
    unfold amount both
    rw [add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add (loaded i.castSucc)
    split
    · exact loaded _
    · simpa only [abs_zero,zero_mul] using (le_refl (0:ℝ))
  have start (i : Fin (r+1)) : 0 ≤ both i := by
    apply add_nonneg (abs_nonneg _)
    split
    · exact abs_nonneg _
    · exact le_rfl
  have fixed (i : Fin (r+1)) (k : Fin (r-i.val)) : 0 ≤ unit i k.val :=
    (registered_fine_prefix (fee i) (nn i) 1 par.η gain 1 zero_le_one k.val k.isLt.le).1
  change 0 ≤ (∑ i, ∑ k, |solve i k| * unit i k.val * both i) ∧
    _ ≤ (∑ i, ∑ k, |solve i k| * unit i k.val * both i)*_
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (fixed i k)) (start i))),?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have sharp := registered_fine_values_sharp par (fee i) (fun _ => 0)
    (nn i) (fun _ => le_rfl) h 1 hp small zero_le_one
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  let u := registeredFineValues (fee i) h par.η gain 1 k.val
  have pos : 0 ≤ u := (sharp.1 k.val).1
  have limit : u ≤ unit i k.val := (sharp.1 k.val).2
  have eq : vals i k.val = u*amount i := sampled_values_multiple _ _ _ _ _ _
  have bn := Real.rpow_nonneg hp.le (-par.η)
  rw [eq,abs_mul,abs_mul,abs_mul,abs_of_nonneg bn,abs_of_nonneg pos]
  calc
    _ ≤ |solve i k| * h^(-par.η)*(unit i k.val*(both i*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul limit (initial i) (abs_nonneg _) (fixed i k))
        (mul_nonneg (abs_nonneg _) bn)
    _ = |solve i k| * unit i k.val*both i*(h^(-par.η)*H) := by ring
    _ = _ := by
      unfold H
      rw [← Real.rpow_add hp,show -par.η+((n:ℝ)*par.β-2*par.η) = (n:ℝ)*par.β-3*par.η by ring]

/-- The registered fine width squares to the actual site scale.
The profile loses three powers of the width. The two primary
velocity losses occur only on the forced row, whose two powers
of the width leave half a block exponent to pay for them. -/
private theorem sampled_width_loss (par : PhysicalFeedbackParameters n stage)
    {g : ℕ} (order : 2 ≤ g) {loss : ℝ} (reserve : 2*loss ≤ blockExponent stage/2)
    (h : ℝ) (hp : 0 < h) (small : h ≤ 1) :
    let δ := h^(blockExponent stage+2*par.β)
    let d := Real.sqrt δ
    let rate := h^(-((g+1:ℕ):ℝ)*par.η)*δ^(-3*(1:ℝ)/2)
    h^((n:ℝ)*par.β-3*par.η)/d^3 ≤ rate ∧ h^(-2*loss)/d^2 ≤ rate := by
  intro δ d rate
  have dp : 0 < δ := Real.rpow_pos_of_pos hp _
  have positive : 0 ≤ ((g+1:ℕ):ℝ)*par.η :=
    mul_nonneg (Nat.cast_nonneg _) par.eta_pos.le
  constructor
  · have cube : (d^3)⁻¹ = δ^(-3*(1:ℝ)/2) := by
      unfold d
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast dp.le,← Real.rpow_neg dp.le]
      congr 1
      norm_num
    rw [div_eq_mul_inv,cube]
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp small ?_) (Real.rpow_nonneg dp.le _)
    have enough : (3:ℝ) ≤ ((g+1:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ g+1 by omega)
    linarith only [mul_le_mul_of_nonneg_right enough par.eta_pos.le,
      mul_nonneg (Nat.cast_nonneg n) par.beta_pos.le]
  · have scale : d^2 = δ := Real.sq_sqrt dp.le
    rw [scale]
    unfold rate δ
    rw [← Real.rpow_sub hp,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    refine Real.rpow_le_rpow_of_exponent_ge hp small ?_
    linarith only [positive,par.beta_pos,reserve]

private theorem sampled_sum_cost
    {Edges : Type*} [Fintype Edges] [DecidableEq Edges]
    (first : Edges) (f v : Edges → ℝ) (lift normal : ℝ)
    {d loss rate profile amount factor : ℝ}
    (dp : 0 < d) (ln : 0 ≤ loss) (pn : 0 ≤ profile) (fn : 0 ≤ factor)
    (edge : amount/d^3 ≤ rate) (head : loss/d^2 ≤ rate)
    (paid : (∑ l, |f l*v l|) ≤ profile*amount) :
    factor*(∑ l, (lift*(f l*(v l/d^3))+(if l = first then normal*loss else 0)/d^2)) ≤
      factor*(|lift| * profile+|normal|)*rate := by
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [mul_assoc factor (|lift| * profile+|normal|),add_mul]
  apply mul_le_mul_of_nonneg_left _ fn
  apply add_le_add
  · calc
      _ ≤ ∑ l, |lift| * (|f l*v l|/d^3) := by
        apply Finset.sum_le_sum
        intro l _
        rw [← mul_div_assoc]
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul,abs_div,abs_of_pos (pow_pos dp _)]
      _ = |lift| * ((∑ l, |f l*v l|)/d^3) := by rw [← Finset.mul_sum,Finset.sum_div]
      _ ≤ |lift| * (profile*amount/d^3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right paid (pow_pos dp _).le) (abs_nonneg _)
      _ = |lift| * profile*(amount/d^3) := by rw [← mul_div_assoc,← mul_assoc,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left edge (mul_nonneg (abs_nonneg _) pn)
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self normal) (div_nonneg ln (pow_pos dp _).le)).trans
      (mul_le_mul_of_nonneg_left head (abs_nonneg _))

/-- Price both velocity readings with one early constant. The
finite edge set can contain many members, but the forced term
enters only once. The coefficient is fixed before the amplitude,
the first edge, and all physical fields. -/
theorem native_sampled_velocity_tariff (par : PhysicalFeedbackParameters n stage)
    (p : Fin (r+1+1) → ℕ) (price : Fin (r+1+1) → ℝ)
    (fee solve : ∀ i : Fin (r+1), Fin (r-i.val) → ℝ) (nn : ∀ i k, 0 ≤ fee i k)
    (lift normal : ℝ) {g : ℕ} (order : 2 ≤ g) {loss : ℝ}
    (reserve : 2*loss ≤ blockExponent stage/2)
    (J : ℕ) {freq : ℝ} (hf : 0 ≤ freq) :
    let gain := 7*(blockExponent stage/5120)
    let profile := nativeSampledProfilePrice par.η gain p price fee solve
    let factor := 1+(2:ℝ)^J*(2*freq)
    let owner := factor*(|lift| * profile+|normal|)
    0 ≤ owner ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 →
    let δ := h^(blockExponent stage+2*par.β)
    let d := Real.sqrt δ
    let power := fun j : ℕ => (j:ℝ)*gain-((j+1:ℕ):ℝ)*par.η
    let charge := fun j => (4:ℝ)^(p j)*(price j*h^((n:ℝ)*par.β+power j.val-par.η))
    let amount := fun i : Fin (r+1) => charge i.castSucc+
      (if i = Fin.last r then charge (Fin.last (r+1)) else 0)
    let vals := fun i => registeredFineValues (fee i) h par.η gain (amount i)
    let Edges := Σ i : Fin (r+1), Fin (r-i.val)
    ∀ first : Edges,
    let speed := fun l : Edges => lift*(solve l.1 l.2*h^(-par.η)*(vals l.1 l.2.val/d^3))+
      (if l = first then normal*h^(-2*loss) else 0)/d^2
    factor*(∑ l, speed l) ≤ owner*h^(-((g+1:ℕ):ℝ)*par.η)*δ^(-3*(1:ℝ)/2) := by
  intro gain profile factor owner
  have fn : 0 ≤ factor := by unfold factor; positivity
  have pn : 0 ≤ profile :=
    (native_sampled_profile_tariff par p price fee solve nn 1 one_pos le_rfl).1
  refine ⟨mul_nonneg fn (add_nonneg (mul_nonneg (abs_nonneg _) pn) (abs_nonneg _)),?_⟩
  intro h hp small δ d power charge amount vals Edges first speed
  have dp : 0 < d := Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)
  have pair := sampled_width_loss par order reserve h hp small
  let f := fun l : Edges => solve l.1 l.2*h^(-par.η)
  let v := fun l : Edges => vals l.1 l.2.val
  have booked : (∑ l, |f l*v l|) ≤ profile*h^((n:ℝ)*par.β-3*par.η) := by
    unfold f v Edges
    rw [Fintype.sum_sigma]
    exact (native_sampled_profile_tariff par p price fee solve nn h hp small).2
  rw [mul_assoc owner]
  exact sampled_sum_cost first f v lift normal dp (Real.rpow_nonneg hp.le _) pn fn
    pair.1 pair.2 booked

#print axioms nativeSampledProfilePrice
#print axioms native_sampled_profile_tariff
#print axioms native_sampled_velocity_tariff

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

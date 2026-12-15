import CriticalEmbedding.Feedback.RegisteredBandOrders

/-! Prepay the finite Schwartz orders for the actual owner visits.
No extra derivative order is chosen in response to a later amplitude. -/
noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Feedback
set_option backward.isDefEq.respectTransparency false

/-- Pay a visit-loss power on the support of a derivative of the physical
cut. The only coefficient left over is a power of four at a pre-paid order. -/
theorem registered_visit_shell {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    {q₀ : ℕ} {need : ℕ → ℕ} {degree : Fin (refinement_depth r).choose → ℕ} {order : ℕ}
    (bought : RegisteredBandOrdersAt par q₀ need degree order)
    {h t val cost : ℝ} (ph : 0 < h) (small : h ≤ 1) (positive : 0 ≤ val)
    (outer : (1/4 : ℝ) * (h ^ par.β)⁻¹ ≤ t)
    (paid : (1 + t)^(2*q₀) * val ≤ cost) :
    val ≤ (4:ℝ)^(2*q₀) * h^(7*(blockExponent r/5120)) * cost := by
  let depth := (refinement_depth r).choose
  have live : 0 < depth := (refinement_depth r).choose_spec.1
  have p := par.beta_pos
  have q := (step_range par live).2
  have upper : stepExponent par depth ≤ 2*par.β := by linarith only [q,p]
  have moments : blockExponent r/640 ≤ 2*par.β * (q₀:ℝ) :=
    bought.2.1.trans (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg q₀))
  have power : 7*(blockExponent r/5120) ≤ par.β*((2*q₀:ℕ):ℝ) := by
    push_cast
    linarith only [moments,blockExponent_pos r]
  have pos : 0 < h ^ par.β := Real.rpow_pos_of_pos ph _
  have scale : 1 ≤ (4 * h^par.β) * (1+t) := by
    rw [← div_eq_mul_inv, div_le_iff₀ pos] at outer
    linarith only [outer,pos]
  have ht : 0 ≤ t := le_trans (by positivity) outer
  have hc : 0 ≤ cost :=
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one ht) (2*q₀)) positive).trans paid
  calc
    val = (1:ℝ)^(2*q₀) * val := by rw [one_pow,one_mul]
    _ ≤ (4*h^par.β * (1+t))^(2*q₀) * val :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one scale _) positive
    _ = (4*h^par.β)^(2*q₀) * ((1+t)^(2*q₀) * val) := by rw [mul_pow, mul_assoc]
    _ ≤ (4*h^par.β)^(2*q₀) * cost := mul_le_mul_of_nonneg_left paid (by positivity)
    _ = (4:ℝ)^(2*q₀) * h^(par.β*((2*q₀:ℕ):ℝ)) * cost := by
      rw [mul_pow,Real.rpow_mul_natCast ph.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ph small power) (by positivity)) hc

def registeredVisitLift (inverseNeed : ℕ → ℕ) (q₀ terminal : ℕ) : ℕ → ℕ
  | 0 => terminal
  | t+1 =>
    let g := registeredVisitLift inverseNeed q₀ terminal t
    max g (inverseNeed g + 2*q₀ + 3)

/-- The inverse estimate is charged at the *following* visit's order;
the current visit additionally funds the shell, two differences and
the covector derivative. No monotonicity of the inverse law is needed. -/
theorem registered_owner_orders {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    {q₀ : ℕ} {need : ℕ → ℕ} {degree : Fin (refinement_depth r).choose → ℕ} {order : ℕ}
    (bought : RegisteredBandOrdersAt par q₀ need degree order)
    (m other : ℕ) (inverseNeed : ℕ → ℕ) :
    let ℓ := ⌈4096 / blockExponent r⌉₊
    let gradeGrid := historyGrade (refinement_depth r).choose (firstMeanOrder n r) need
    let terminal := max (max (8*(gradeGrid 0+1)+1) (m+3*ℓ+6)) other
    let gradeOwner := fun i : ℕ => registeredVisitLift inverseNeed q₀ terminal (ℓ-i)
    let needOwner := gradeOwner 0
    let actual := max order (needOwner+2)
    4096 / blockExponent r ≤ ((ℓ+1:ℕ):ℝ) ∧
    gradeOwner ℓ = terminal ∧
    (∀ i, terminal ≤ gradeOwner i ∧ gradeOwner i ≤ needOwner) ∧
    (∀ t : Fin (refinement_depth r).choose, ∀ i,
      8*(gradeGrid t.succ+1)+1 ≤ gradeOwner i) ∧
    (∀ i < ℓ, gradeOwner (i+1) ≤ gradeOwner i ∧
      inverseNeed (gradeOwner (i+1)) + 2*q₀ + 3 ≤ gradeOwner i) ∧
    needOwner + 2 ≤ actual ∧ order ≤ actual ∧
    RegisteredBandOrdersAt par q₀ need degree actual := by
  intro ℓ gradeGrid terminal gradeOwner needOwner actual
  have mono : Monotone (registeredVisitLift inverseNeed q₀ terminal) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [registeredVisitLift]
    exact le_max_left _ _
  have low (i : ℕ) : terminal ≤ gradeOwner i :=
    mono (show 0 ≤ ℓ-i from Nat.zero_le _)
  have middle : gradeGrid 0 ≤ terminal := by
    unfold terminal
    omega
  have hi : order ≤ actual := le_max_left _ _
  obtain ⟨pos,step,mom,top,n₀,deg,budget,paid,cover,room⟩ := bought
  refine ⟨?_,?_,fun i => ⟨low i,mono (by omega : ℓ-i ≤ ℓ-0)⟩,?_,?_,
    le_max_right _ _,hi,pos,step,mom,top.trans hi,n₀.trans hi,deg,budget,
    fun t => (paid t).trans hi,cover,fun i => (room i).trans hi⟩
  · have length : 4096 / blockExponent r ≤ (ℓ:ℝ) := Nat.le_ceil _
    exact length.trans (Nat.cast_le.mpr (Nat.le_succ ℓ))
  · simp only [gradeOwner,Nat.sub_self,registeredVisitLift]
  · exact fun t i => (cover t i).trans (middle.trans (low i))
  · intro i hi'
    have recur : gradeOwner i =
        max (gradeOwner (i+1)) (inverseNeed (gradeOwner (i+1)) + 2*q₀ + 3) := by
      unfold gradeOwner
      rw [show ℓ-i=ℓ-(i+1)+1 by omega,registeredVisitLift]
    exact ⟨(le_max_left _ _).trans recur.ge,(le_max_right _ _).trans recur.ge⟩

#print axioms registered_visit_shell
#print axioms registered_owner_orders
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge

/-!
# Taylor error in the actual observing coordinates

The positive jet of a moving coefficient contains a saved width.
The error retains it at every observed order, including orders above
the Taylor truncation. The segment condition is imposed on the whole
translation from the center to the observed point.
-/

noncomputable section
open Set Function Filter Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {x : ℝ // 0 < x}

universe u

/-- The Taylor polynomial has zero higher derivatives at every
increment. Smoothness is required only near the original center. -/
private theorem moving_polynomial_high (p : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : Model → V} {O : Set Model}, IsOpen O → ContDiffOn ℝ ∞ f O →
      ∀ z ∈ O, ∀ k : ℕ, p < k → ∀ v : Model,
        ‖iteratedFDeriv ℝ k (frechetTaylor f p z) v‖ = 0 := by
  induction p with
  | zero =>
    intro V _ _ f O op smooth z hz k high v
    have constant : frechetTaylor f 0 z = fun _ ↦ f z := by
      funext y
      simp [frechetTaylor]
    rw [constant,iteratedFDeriv_const_of_ne high.ne' (f z),Pi.zero_apply,norm_zero]
  | succ p ih =>
    intro V _ _ f O op smooth z hz k high v
    cases k with
    | zero => omega
    | succ j =>
      have gradient : fderiv ℝ (frechetTaylor f (p+1) z) =
          frechetTaylor (fderiv ℝ f) p z := by
        funext y
        exact (primaryTaylor_hasFDerivAt op smooth hz p y).fderiv
      rw [← norm_iteratedFDeriv_fderiv,gradient]
      exact ih op (smooth.fderiv_of_isOpen op (by simp)) z hz j (by omega) v

private theorem moving_taylor_small_order {t d r C X₀ : ℝ} {p k : ℕ}
    (ht : 0 < t) (hd : 0 ≤ d) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (paid : X₀ ≤ C/t^p*d^(p+1)*r^(p-k+1)/((p-k).factorial:ℝ)) :
    X₀ ≤ C*t*(d/t)^(p+1)*(max 1 r)^(p+1) := by
  have gain : C/t^p*d^(p+1) = C*t*(d/t)^(p+1) := by
    rw [div_pow,pow_succ t]
    field_simp [ht.ne'] <;> ring
  have nonnegative : 0 ≤ C/t^p*d^(p+1) :=
    mul_nonneg (div_nonneg hC (pow_nonneg ht.le _)) (pow_nonneg hd _)
  apply paid.trans
  refine (div_le_self (mul_nonneg nonnegative (pow_nonneg hr _))
    (show 1 ≤ ((p-k).factorial:ℝ) by exact_mod_cast Nat.factorial_pos (p-k))).trans ?_
  rw [← gain]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr (le_max_right 1 r) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (by omega))) nonnegative

private theorem moving_taylor_high_order {t d r C X₀ : ℝ} {p k : ℕ}
    (ht : 0 < t) (hd : 0 ≤ d) (fit : d ≤ t) (hC : 0 ≤ C) (large : p < k)
    (paid : t^(k-1)*X₀ ≤ C) :
    d^k*X₀ ≤ C*t*(d/t)^(p+1)*(max 1 r)^(p+1) := by
  have ratio := div_nonneg hd ht.le
  have unit := (div_le_one ht).mpr fit
  have cancel : d^k*X₀ = ((t^(k-1)*X₀)*t)*(d/t)^k := by
    rw [mul_right_comm (t^(k-1)) X₀ t,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k),
      div_pow]
    field_simp [ht.ne'] <;> ring
  rw [cancel]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right paid ht.le)
    (pow_le_pow_of_le_one ratio unit large) (pow_nonneg ratio _) (mul_nonneg hC ht.le)).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC ht.le) (pow_nonneg ratio _))
        (one_le_pow₀ (le_max_left _ _)))

private theorem moving_segment {z v : Model} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    z+u • v ∈ segment ℝ z (z+v) := by
  refine ⟨1-u,u,sub_nonneg.mpr hu.2,hu.1,sub_add_cancel 1 u,?_⟩
  rw [sub_smul,one_smul,smul_add]
  abel

/-- An exact bound at all requested derivative orders. The observer
can use any smaller width, including the squared sampling width. -/
theorem moving_taylor_remainder_jet {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : Model → V} {O : Set Model}
    (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O) (J p : ℕ)
    (z v : Model) (t d δ : Pos) (observe : (δ:ℝ) ≤ d) (fit : (d:ℝ) ≤ t)
    (C : ℝ) (hC : 0 ≤ C) :
    let x := z+(d:ℝ) • v
    let path := segment ℝ z x
    path ⊆ O →
    (∀ k, 1 ≤ k → k ≤ max J (p+1) → ∀ y ∈ path,
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f y‖ ≤ C) →
    ForcingJet J δ O {x} (fun y ↦ f y - frechetTaylor f p z (y-z))
      (C*(t:ℝ)*((d:ℝ)/t)^(p+1)*(max 1 ‖v‖)^(p+1)) := by
  intro x path inside paid
  let err := fun y ↦ f y - frechetTaylor f p z (y-z)
  let shifted := fun w ↦ f (z+w)-frechetTaylor f p z w
  have poly : ContDiff ℝ ∞ (frechetTaylor f p z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k f z).contDiff.comp (contDiff_pi.mpr (fun _ ↦ contDiff_id))).const_smul _
  have regular : ContDiffOn ℝ ∞ err O := smooth.sub (poly.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have tr : err = fun y ↦ shifted (-z+y) := by
    funext y
    simp only [err,shifted,show z+(y-z)=y by abel,show -z+y=y-z by abel]
  have spot : -z+x = (d:ℝ) • v := by dsimp only [x]; abel
  have ratio := div_nonneg d.property.le t.property.le
  refine ⟨regular,regular.of_le (by simp),mul_nonneg
    (mul_nonneg (mul_nonneg hC t.property.le) (pow_nonneg ratio _))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _),?_⟩
  intro k hk y hy
  have point : y = x := mem_singleton_iff.mp hy
  subst y
  change (δ:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤ _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le observe k)
    (norm_nonneg _)).trans
  rw [tr,iteratedFDeriv_comp_add_left k (-z) x,spot]
  by_cases low : k ≤ p
  · have track (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : z+u • ((d:ℝ) • v) ∈ path :=
      moving_segment hu
    apply moving_taylor_small_order (p:=p) (k:=k) t.property d.property.le (norm_nonneg v) hC
    apply primaryTaylor_scaled_coefficient op smooth p k low z v (d:ℝ) (C/(t:ℝ)^p)
      d.property.le (fun u hu ↦ inside (track u hu))
    intro u hu
    apply (le_div_iff₀ (pow_pos t.property p)).mpr
    rw [mul_comm]
    exact paid (p+1) (Nat.succ_pos p) (le_max_right _ _) _ (track u hu)
  have atPoint : x ∈ path := right_mem_segment ℝ z x
  have translate : ContDiffAt ℝ ∞ (fun y : Model ↦ z+y) ((d:ℝ) • v) :=
    contDiffAt_const.add contDiffAt_id
  have input : ContDiffAt ℝ k (fun w ↦ f (z+w)) ((d:ℝ) • v) :=
    ((smooth.contDiffAt (op.mem_nhds (inside atPoint))).comp ((d:ℝ) • v) translate).of_le
      (by simp)
  have vanish := norm_eq_zero.mp (moving_polynomial_high p op smooth z
    (inside (left_mem_segment ℝ z x)) k (by omega) ((d:ℝ) • v))
  have split : shifted = (fun w ↦ f (z+w)) - frechetTaylor f p z := rfl
  rw [split,iteratedFDeriv_sub_apply input (poly.contDiffAt.of_le (by simp)),vanish,sub_zero,
    iteratedFDeriv_comp_add_left k z]
  exact moving_taylor_high_order (r:=‖v‖) t.property d.property.le fit hC (by omega : p < k)
    (paid k (by omega) (hk.trans (le_max_left _ _)) x atPoint)

#print axioms moving_taylor_remainder_jet

end CriticalEmbedding.Convergence
end

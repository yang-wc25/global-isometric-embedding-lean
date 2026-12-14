import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport

/-! Joint Taylor expansion in the normalized width and the moving
centre. The expansion uses the uncut jet at the actual base point.
Along the moving segment only the cut integrand has to be controlled.
This distinction allows arbitrarily large offsets. -/

noncomputable section
open Set Filter Metric MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 210000
namespace CriticalEmbedding.Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint.GaussianPrimary

section Exchange
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem flight_jet_swap (f : Z → B) (sf : ContDiff ℝ ∞ f)
    (x w : Z) (j k : ℕ) :
    iteratedFDeriv ℝ k (fun a => iteratedFDeriv ℝ j f a (fun _ => w)) x =
      iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) x (fun _ => w) := by
  have swap := material_mixed_slices isOpen_univ f sf.contDiffOn (mem_univ x)
    (ContinuousLinearMap.id ℝ Z) (ContinuousLinearMap.id ℝ Z) j k (fun _ => w)
  let H := fun a => iteratedFDeriv ℝ j f a (fun _ => w)
  let L := ContinuousLinearMap.id ℝ Z
  have first : (fun a : Z => iteratedFDeriv ℝ k (fun b : Z => f (x+L a+L b)) 0) =
      (fun a => iteratedFDeriv ℝ k f (x+a)) := by
    funext a
    simpa only [add_zero] using! (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) k (x+a) 0)
  have second : (fun b : Z => iteratedFDeriv ℝ j (fun a : Z => f (x+L b+L a)) 0 (fun _ => w)) =
      (fun b => H (x+b)) := by
    funext b
    simpa only [add_zero] using! congrArg (fun R : Z [×j]→L[ℝ] B => R (fun _ => w))
      (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) j (x+b) 0)
  rw [first,second,iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=iteratedFDeriv ℝ k f) j x 0,
    iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=H) k x 0,add_zero] at swap
  exact swap.symm

theorem flight_taylor_smooth (f : Z → B) (sf : ContDiff ℝ ∞ f)
    (w : Z) (q : ℕ) :
    ContDiff ℝ ∞ (fun x => frechetTaylor f q x w) := by
  unfold frechetTaylor
  apply ContDiff.sum
  intro j _
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Z) B (fun _ => w)
  exact (ev.contDiff.comp (sf.iteratedFDeriv_right (i:=j) (m:=∞) (by simp))).const_smul _

/-- The observer slots may all be taken before expanding in the
signed width direction. The direction is held fixed. -/
theorem flight_taylor_jet (f : Z → B) (sf : ContDiff ℝ ∞ f)
    (x w : Z) (q k : ℕ) :
    iteratedFDeriv ℝ k (fun a => frechetTaylor f q a w) x =
      frechetTaylor (iteratedFDeriv ℝ k f) q x w := by
  have reg (j : ℕ) : ContDiff ℝ ∞ (fun a => iteratedFDeriv ℝ j f a (fun _ => w)) := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Z) B (fun _ => w)
    exact ev.contDiff.comp (sf.iteratedFDeriv_right (i:=j) (m:=∞) (by simp))
  unfold frechetTaylor
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => ((reg j).const_smul _).contDiffAt.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedFDeriv_const_smul_apply' ((reg j).contDiffAt.of_le (by simp)),flight_jet_swap f sf]

#print axioms flight_jet_swap
#print axioms flight_taylor_smooth
#print axioms flight_taylor_jet

theorem flight_taylor_difference (f g : Z → B) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (q k : ℕ) (x w : Z) {R T : ℝ} (unit : 1 ≤ R) (hw : ‖w‖ ≤ R) (nd : 0 ≤ T)
    (base : ∀ j ≤ q, ‖iteratedFDeriv ℝ (k+j) (f-g) x‖ ≤ T) :
    ‖frechetTaylor (iteratedFDeriv ℝ k f) q x w -
      frechetTaylor (iteratedFDeriv ℝ k g) q x w‖ ≤
      ((q:ℝ)+1)*(T*R^(q+1)) := by
  have eq : frechetTaylor (iteratedFDeriv ℝ k (f-g)) q x w =
      frechetTaylor (iteratedFDeriv ℝ k f) q x w -
      frechetTaylor (iteratedFDeriv ℝ k g) q x w := by
    have sub : iteratedFDeriv ℝ k (f-g) = iteratedFDeriv ℝ k f - iteratedFDeriv ℝ k g :=
      funext (fun _ => iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp))
        (sg.contDiffAt.of_le (by simp)))
    have rf := sf.iteratedFDeriv_right (i:=k) (m:=∞) (by simp)
    have rg := sg.iteratedFDeriv_right (i:=k) (m:=∞) (by simp)
    rw [sub]
    unfold frechetTaylor
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedFDeriv_sub_apply (rf.contDiffAt.of_le (by simp : (j:ℕ∞ω) ≤ ∞))
      (rg.contDiffAt.of_le (by simp))]
    simp only [ContinuousMultilinearMap.sub_apply,smul_sub]
  rw [← eq]
  unfold frechetTaylor
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (q+1), T*R^(q+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have h : j ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have fac : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.factorial_pos)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ fac)).trans
      apply ((iteratedFDeriv ℝ j (iteratedFDeriv ℝ k (f-g)) x).le_opNorm (fun _ => w)).trans
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,spatial_nested_derivative_norm]
      exact mul_le_mul (base j h) ((pow_le_pow_left₀ (norm_nonneg _) hw j).trans
        (pow_le_pow_right₀ unit (by omega))) (by positivity) nd
    _ = _ := by simp

/-- The arbitrary inverse-radius gain comes entirely from the
difference of the two jets at the base point. -/
theorem flight_taylor_error [CompleteSpace B] (f g : Z → B) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (q k : ℕ) (x w : Z) {δ R A T : ℝ} (nd : 0 ≤ δ) (sd : δ ≤ 1)
    (unit : 1 ≤ R) (hw : ‖w‖ ≤ δ*R) (na : 0 ≤ A) (nb : 0 ≤ T)
    (track : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k+(q+1)) f (x+t • w)‖ ≤ A)
    (base : ∀ j ≤ q, ‖iteratedFDeriv ℝ (k+j) (f-g) x‖ ≤ T) :
    ‖iteratedFDeriv ℝ k (fun a => f (w+a) - frechetTaylor g q a w) x‖ ≤
      (A*δ^(q+1)+((q:ℝ)+1)*T)*R^(q+1) := by
  have rf : ContDiff ℝ ∞ (fun a => f (w+a)) := sf.comp (contDiff_const.add contDiff_id)
  have rg := flight_taylor_smooth g sg w q
  change ‖iteratedFDeriv ℝ k ((fun a => f (w+a)) - (fun a => frechetTaylor g q a w)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (rf.contDiffAt.of_le (by simp)) (rg.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_add_left,add_comm w x,flight_taylor_jet g sg]
  have regular := sf.iteratedFDeriv_right (i:=k) (m:=∞) (by simp)
  have raw := norm_sub_frechetTaylor_le_of_contDiffAt (n:=q) (u:=iteratedFDeriv ℝ k f) x w A
    (fun _ _ => regular.contDiffAt.of_le (by simp))
    (fun t ht => by rw [spatial_nested_derivative_norm]; exact track t ht)
  have fac : (1:ℝ) ≤ (q.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt q.factorial_pos)
  have paid := (raw.trans (div_le_self (by positivity) fac)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) na)
  have tail := flight_taylor_difference f g sf sg q k x w unit
    (hw.trans (mul_le_of_le_one_left (zero_le_one.trans unit) sd)) nb base
  apply (norm_sub_le_norm_sub_add_norm_sub _ (frechetTaylor (iteratedFDeriv ℝ k f) q x w) _).trans
  exact (add_le_add paid tail).trans_eq (by rw [mul_pow]; ring)

#print axioms flight_taylor_difference
#print axioms flight_taylor_error

/-- At a physical displacement w the expansion gains (‖w‖ / v)^(q+1),
where v is the previous width. The signed history factor s stays on
the same row through all observer derivatives and the Taylor expansion.
No smallness of the unscaled displacement is required. -/
theorem flight_previous_taylor [CompleteSpace B] (f : Z → B) (sf : ContDiff ℝ ∞ f)
    (q k : ℕ) (x w : Z) {v s A : ℝ} (hv : 0 < v) (hs : 0 < s) (ha : 0 ≤ A)
    (track : ∀ t ∈ Icc (0:ℝ) 1, (s*v^(k+(q+1))) *
      ‖iteratedFDeriv ℝ (k+(q+1)) f (x+t • w)‖ ≤ A) :
    (s*v^k) * ‖iteratedFDeriv ℝ k (fun a => f (w+a) - frechetTaylor f q a w) x‖ ≤
      A*(‖w‖/v)^(q+1) := by
  have rf : ContDiff ℝ ∞ (fun a => f (w+a)) := sf.comp (contDiff_const.add contDiff_id)
  have rg := flight_taylor_smooth f sf w q
  change (s*v^k) * ‖iteratedFDeriv ℝ k
    ((fun a => f (w+a)) - (fun a => frechetTaylor f q a w)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (rf.contDiffAt.of_le (by simp)) (rg.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_add_left,add_comm w x,flight_taylor_jet f sf]
  let R := s*v^(k+(q+1))
  have pos : 0 < R := mul_pos hs (pow_pos hv _)
  have smooth := sf.iteratedFDeriv_right (i:=k) (m:=∞) (by simp)
  have estimate := norm_sub_frechetTaylor_le_of_contDiffAt (n:=q) (u:=iteratedFDeriv ℝ k f)
    x w (R⁻¹*A) (fun _ _ => smooth.contDiffAt.of_le (by simp)) (fun t ht => by
      rw [spatial_nested_derivative_norm]
      exact (le_inv_mul_iff₀ pos).mpr (track t ht))
  have fac : (1:ℝ) ≤ (q.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt q.factorial_pos)
  have paid := estimate.trans (div_le_self (by positivity) fac)
  apply (mul_le_mul_of_nonneg_left paid (mul_pos hs (pow_pos hv k)).le).trans_eq
  unfold R
  rw [pow_add,div_pow]
  field_simp

#print axioms flight_previous_taylor
end Exchange

/-- Integrable price for all normalized derivatives through the
chosen observer order. The offset may be arbitrarily far away. -/
theorem flight_taylor_gaussian {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f g : Z → B) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (q k N : ℕ) (x w : Z) (y : CriticalEmbedding.E n)
    {δ ρ c A T : ℝ} (nd : 0 ≤ δ) (sd : δ ≤ 1) (nr : 0 ≤ ρ) (hc : 0 < c)
    (hw : ‖w‖ ≤ δ*(1+‖y‖)) (na : 0 ≤ A) (nb : 0 ≤ T)
    (track : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k+(q+1)) f (x+t • w)‖ ≤
      A*Real.exp (-c*‖y‖^2))
    (base : ∀ j ≤ q, ‖iteratedFDeriv ℝ (k+j) (f-g) x‖ ≤ ρ^N*(T*Real.exp (-c*‖y‖^2))) :
    ‖iteratedFDeriv ℝ k (fun a => f (w+a) - frechetTaylor g q a w) x‖ ≤
      ((A+((q:ℝ)+1)*T)*(((q+1).factorial:ℝ)*Real.exp (1+1/(2*c)))) *
        (δ^(q+1)+ρ^N)*Real.exp (-(c/2)*‖y‖^2) := by
  have main := flight_taylor_error f g sf sg q k x w nd sd
    (le_add_of_nonneg_right (norm_nonneg y)) hw (mul_nonneg na (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg nr N) (mul_nonneg nb (Real.exp_pos _).le)) track base
  have scale : A*δ^(q+1)+((q:ℝ)+1)*T*ρ^N ≤ (A+((q:ℝ)+1)*T)*(δ^(q+1)+ρ^N) := by
    rw [add_mul A (((q:ℝ)+1)*T)]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg nr N)) na)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg nd (q+1)))
        (by positivity : 0 ≤ ((q:ℝ)+1)*T))
  calc
    _ ≤ _ := main
    _ = (A*δ^(q+1)+((q:ℝ)+1)*T*ρ^N)*((1+‖y‖)^(q+1)*Real.exp (-c*‖y‖^2)) := by ring
    _ ≤ _ := mul_le_mul scale (absorb_gaussian_power (q+1) hc ‖y‖ (norm_nonneg y))
      (by positivity) (by positivity)
    _ = _ := by ring

#print axioms flight_taylor_gaussian

end CriticalEmbedding.Endpoint.SpatialGaussianFamily

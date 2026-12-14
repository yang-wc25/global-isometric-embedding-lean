import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
An absolute column estimate at the native offset width. The weights of
the sampled columns may have arbitrary signs. Neither a parity hypothesis
nor any regularity in the discrete node is required.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation Installation.NativeAccelerationJets
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option maxHeartbeats 1500000

variable {n J : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Ix" => Fin n → ℤ

theorem first_gaussian_moment_pay {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (1+t) * Real.exp (-c*t^2) ≤
      (2+(c/2)⁻¹) * Real.exp (-(c/2)*t^2) := by
  have hp := half_pos hc
  have high := Real.add_one_le_exp (c/2*t^2)
  have one : 1 ≤ Real.exp (c/2*t^2) := Real.one_le_exp (mul_nonneg hp.le (sq_nonneg _))
  have wt : t^2 ≤ (c/2)⁻¹ * Real.exp (c/2*t^2) := by
    apply (le_inv_mul_iff₀ hp).mpr
    linarith only [high]
  have lt : 1+t ≤ 2+t^2 := by nlinarith [sq_nonneg (t-1)]
  have bill : 1+t ≤ (2+(c/2)⁻¹)*Real.exp (c/2*t^2) := by
    rw [add_mul]
    linarith only [one,wt,lt]
  apply (mul_le_mul_of_nonneg_right bill (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem spatial_weight_difference (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (d w : Pos) (le : (d:ℝ) ≤ w) {P : ℝ}
    (paid : WeightedJetBound (J+1) w univ W P) (z x : X) :
    JetBudget J d univ {x} (fun t => W t - W z)
      (((d:ℝ)/w) * P * (1+‖siteOffset d x z‖)) := by
  have dp : 0 < (d:ℝ) := d.property
  have wp : 0 < (w:ℝ) := w.property
  have nn := paid.1
  have slope (t : X) : ‖fderiv ℝ W t‖ ≤ P/w := by
    have price := paid.2 1 (by omega) t (mem_univ _)
    rw [pow_one,norm_iteratedFDeriv_one] at price
    exact (le_div_iff₀ wp).mpr (by rwa [mul_comm])
  have estimate := (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => sw.differentiable (by simp) t) (fun t _ => slope t) (mem_univ z) (mem_univ x)
  refine ⟨(sw.sub contDiff_const).contDiffOn.of_le (by simp),by positivity,?_⟩
  intro k hk t ht
  rw [mem_singleton_iff.mp ht]
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    apply estimate.trans
    have eq : (P/(w:ℝ))*‖x-z‖ = (d:ℝ)/w * P * ‖siteOffset d x z‖ := by
      unfold siteOffset
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)]
      field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  | succ k =>
    change (d:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) (W - fun _ => W z) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (sw.contDiffAt.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,sub_zero]
    have old := paid.2 (k+1) (by omega) x (mem_univ _)
    calc
      _ = ((d:ℝ)/w)^(k+1) * ((w:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) W x‖) := by
        rw [←mul_assoc,←mul_pow,div_mul_cancel₀ _ wp.ne']
      _ ≤ ((d:ℝ)/w) * P :=
        mul_le_mul (pow_le_of_le_one (div_nonneg dp.le wp.le)
          ((div_le_one wp).mpr le) (by omega)) old (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

#print axioms first_gaussian_moment_pay
#print axioms spatial_weight_difference
/-- Centre the weight at exactly the node used by the profile.
The derivative of the profile is tested only in its offset variable. -/
def physicalColumn (W : X → ℝ) (r d : ℝ) (i : Fin n → ℤ) (F : X → V) (x : X) : V :=
  let z := physicalLatticeSite r i
  (r/d)^n • ((W x - W z) • F (siteOffset d x z))

theorem offset_profile_bound (F : X → V) (sf : ContDiff ℝ ∞ F) (d : Pos)
    (z x : X) {p : ℝ} (np : 0 ≤ p)
    (paid : ∀ k ≤ J, ‖iteratedFDeriv ℝ k F (siteOffset d x z)‖ ≤ p) :
    JetBudget J d univ {x} (fun t => F (siteOffset d t z)) p := by
  have reg : ContDiff ℝ ∞ (fun t => F (siteOffset d t z)) :=
    sf.comp ((contDiff_id.sub contDiff_const).const_smul _)
  refine ⟨reg.contDiffOn.of_le (by simp), np,?_⟩
  intro k hk t ht
  rw [mem_singleton_iff.mp ht]
  have affine (y : X) : siteOffset d y z = -((d:ℝ)⁻¹ • z) + (d:ℝ)⁻¹ • y := by
    rw [siteOffset,smul_sub,sub_eq_add_neg,add_comm]
  simp only [affine]
  rw [GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling F _ d.property.ne',
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr d.property.le) _),
    ←mul_assoc,←mul_pow,mul_inv_cancel₀ d.property.ne',one_pow,one_mul]
  simpa only [affine] using paid k hk

theorem physical_column_jet (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (r d w : Pos) (narrow : (d:ℝ) ≤ w) {P : ℝ}
    (weight : WeightedJetBound (J+1) w univ W P)
    (i : Fin n → ℤ) (F : X → V) (sf : ContDiff ℝ ∞ F)
    {M c : ℝ} (nn : 0 ≤ M) (hc : 0 < c)
    (cost : ∀ y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k F y‖ ≤ M * Real.exp (-c * ‖y‖^2))
    (x : X) (k : ℕ) (hk : k ≤ J) :
    let z := physicalLatticeSite (r:ℝ) i
    let y := siteOffset d x z
    (d:ℝ)^k * ‖iteratedFDeriv ℝ k (physicalColumn W r d i F) x‖ ≤
      ((r:ℝ)/d)^n * (((2:ℝ)^J*P*M*(2+(c/2)⁻¹)*((d:ℝ)/w)) *
        Real.exp (-(c/2)*‖y‖^2)) := by
  intro z y
  have lhs := spatial_weight_difference W sw d w narrow weight z x
  have rhs := offset_profile_bound F sf d z x (mul_nonneg nn (Real.exp_pos _).le) (cost y)
  have prod := JetBudget.smul isOpen_univ (subset_univ _) lhs rhs
  have all := JetBudget.const_smul isOpen_univ (subset_univ _) (((r:ℝ)/d)^n) prod
  have test := all.2.2 k hk x rfl
  have pos := div_nonneg r.property.le d.property.le
  have pp := weight.1
  apply test.trans
  rw [abs_of_nonneg (pow_nonneg pos _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg pos _)
  calc
    _ = (2:ℝ)^J*P*M*((d:ℝ)/w) * ((1+‖y‖)*Real.exp (-c*‖y‖^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (first_gaussian_moment_pay hc ‖y‖)
      (show 0 ≤ (2:ℝ)^J*P*M*((d:ℝ)/w) from mul_nonneg (by positivity)
        (div_nonneg d.property.le w.property.le))).trans_eq (by ring)

#print axioms offset_profile_bound
#print axioms physical_column_jet
/-- Absolute row control without assuming cancellation between different
nodes, and without paying the size of the lattice box. -/
theorem physical_column_total (n J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ (W : E n → ℝ), ContDiff ℝ ∞ W →
      ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      ∀ P : ℝ, WeightedJetBound (J+1) w univ W P →
      ∀ (S : Finset (Fin n → ℤ)) (F : (Fin n → ℤ) → E n → V), (∀ i ∈ S, ContDiff ℝ ∞ (F i)) →
      ∀ M ≥ (0:ℝ), (∀ i ∈ S, ∀ y, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ k (F i) y‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ∀ (x : E n), ∀ k ≤ J,
        (∑ i ∈ S, (d:ℝ)^k * ‖iteratedFDeriv ℝ k (physicalColumn W r d i (F i)) x‖)
          ≤ C*P*M*((d:ℝ)/w) := by
  obtain ⟨C,hC,pay⟩ := exists_original_gaussian_grid_mass n _ (half_pos hc)
  have b : 0 < 2 + (c/2)⁻¹ := by positivity
  refine ⟨(2:ℝ)^J*(2+(c/2)⁻¹)*C,by positivity,?_⟩
  intro W sw r d w fine narrow P weight S F sf M nn cost x k hk
  let G := fun i : Fin n → ℤ =>
    Real.exp (-(c/2) * ‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2)
  let K := (2:ℝ)^J*P*M*(2+(c/2)⁻¹)*((d:ℝ)/w)
  have np := weight.1
  have nonneg : 0 ≤ K := mul_nonneg (by positivity) (div_nonneg d.property.le w.property.le)
  calc
    _ ≤ ∑ i ∈ S, ((r:ℝ)/d)^n * (K*G i) :=
      Finset.sum_le_sum (fun i hi => physical_column_jet W sw r d w narrow weight i
        (F i) (sf i hi) nn hc (cost i hi) x k hk)
    _ = K * (((r:ℝ)/d)^n * ∑ i ∈ S,G i) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,mul_left_comm]
    _ ≤ K * C := mul_le_mul_of_nonneg_left ((pay r d x d.property fine).2.2 S) nonneg
    _ = _ := by unfold K; ring

#print axioms physical_column_total

/-- A single physical response may read every derivative direction and
every order up to J. The estimate uses the sum of the actual operator
norms of these readings and is uniform in the number of centres. -/
theorem physical_signed_row (n J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ (W : E n → ℝ), ContDiff ℝ ∞ W →
      ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      ∀ P : ℝ, WeightedJetBound (J+1) w univ W P →
      ∀ (S : Finset (Fin n → ℤ)) (F : (Fin n → ℤ) → E n → V), (∀ i ∈ S, ContDiff ℝ ∞ (F i)) →
      ∀ M ≥ (0:ℝ), (∀ i ∈ S, ∀ y, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ k (F i) y‖ ≤ M * Real.exp (-c*‖y‖^2)) →
      ∀ (x : E n) (L : ∀ k : Fin (J+1), ((E n) [×k.val]→L[ℝ] V) →L[ℝ] ℝ),
      let row := fun i => ∑ k : Fin (J+1), (d:ℝ)^k.val *
        L k (iteratedFDeriv ℝ k.val (physicalColumn W r d i (F i)) x)
      (∑ i ∈ S, |row i|) ≤ (∑ k, ‖L k‖) * (C*P*M*((d:ℝ)/w)) := by
  obtain ⟨C,hC,all⟩ := physical_column_total (V:=V) n J c hc
  refine ⟨C,hC,?_⟩
  intro W sw r d w fine narrow P weight S F sf M nn cost x L row
  let jet := fun i k => iteratedFDeriv ℝ k (physicalColumn W r d i (F i)) x
  calc
    _ ≤ ∑ i ∈ S, ∑ k : Fin (J+1), ‖L k‖*((d:ℝ)^k.val * ‖jet i k.val‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (pow_nonneg d.property.le k.val),mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (L k).le_opNorm (jet i k.val))
        (pow_nonneg d.property.le _)
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (all W sw r d w fine narrow P weight S F sf M nn cost x k.val (Nat.le_of_lt_succ k.isLt))
        (norm_nonneg (L k))

#print axioms physical_signed_row

end CriticalEmbedding.Feedback

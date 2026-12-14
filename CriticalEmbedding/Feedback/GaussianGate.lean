import CriticalEmbedding.Feedback.VisitPlateau
import CriticalEmbedding.Feedback.GroundCarrier

/-! Pay for the scalar cutoff away from the original centre. The
multiplicity is the one at the centre of the packet. -/

noncomputable section
open Set Filter Metric Function
open scoped Topology BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback
open Endpoint Endpoint.GaussianPrimary Convergence Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ} {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 190000

def gaussianCutPrice (N : ℕ) (α ρ : ℝ) : ℝ :=
  (N.factorial:ℝ)/(α*ρ^2/2)^N

theorem gaussian_exterior {α ρ h β γ : ℝ} (N : ℕ)
    (ap : 0 < α) (rp : 0 < ρ) (hp : 0 < h) (hs : h ≤ 1)
    (high : γ ≤ 2*β*(N:ℝ)) (y : X) (edge : ρ*h^(-β) ≤ ‖y‖)
    {weight : ℝ} (bound : α*‖y‖^2 ≤ weight) :
    Real.exp (-weight/2) ≤ gaussianCutPrice N α ρ * h^γ := by
  let D₀ := α*ρ^2/2
  have dp : 0 < D₀ := by unfold D₀; positivity
  have gap : D₀ ≤ (weight/2)*h^(2*β) := by
    have small : ρ ≤ ‖y‖ * h^β := by
      rw [Real.rpow_neg hp.le,← div_eq_mul_inv] at edge
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp edge
    rw [two_mul,Real.rpow_add hp,←sq]
    calc
      _ ≤ α*(‖y‖*h^β)^2/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le small 2)
          ap.le) (by norm_num)
      _ = (α*‖y‖^2/2)*(h^β)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [bound]) (sq_nonneg _)
  have pos : 0 ≤ weight/2 := div_nonneg ((mul_nonneg ap.le (sq_nonneg _)).trans bound) (by norm_num)
  have exp : (weight/2)^N ≤ Real.exp (weight/2)*(N.factorial:ℝ) :=
    (div_le_iff₀ (by positivity : (0:ℝ) < N.factorial)).mp (Real.pow_div_factorial_le_exp (weight/2) pos N)
  have multi : D₀^N ≤ (Real.exp (weight/2)*(N.factorial:ℝ)) * h^γ := by
    apply (pow_le_pow_left₀ dp.le gap N).trans
    rw [mul_pow,←Real.rpow_mul_natCast hp.le]
    exact mul_le_mul exp (Real.rpow_le_rpow_of_exponent_ge hp hs high)
      (Real.rpow_nonneg hp.le _) (by positivity)
  change _ ≤ (N.factorial:ℝ)/D₀^N*h^γ
  rw [neg_div,Real.exp_neg,← one_div,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (Real.exp_pos _) (pow_pos dp _),one_mul]
  exact multi.trans_eq (by ring)

theorem gaussian_core_and_exterior
    {α ρ h β γ : ℝ} (N : ℕ)
    (ap : 0 < α) (rp : 0 < ρ) (hp : 0 < h) (hs : h ≤ 1)
    (high : γ ≤ 2*β*(N:ℝ)) (w : Pos) (c x : X)
    {weight : ℝ} (bound : α*‖GaussianPrimary.offset c w x‖^2 ≤ weight) :
    Real.exp (-weight/2) ≤ 1 ∧
      (x ∉ ball c ((w:ℝ)*(ρ*h^(-β))) →
        Real.exp (-weight/2) ≤ gaussianCutPrice N α ρ * h^γ) := by
  have nn := (mul_nonneg ap.le (sq_nonneg _)).trans bound
  refine ⟨Real.exp_le_one_iff.mpr (by linarith only [nn]),?_⟩
  intro away
  apply gaussian_exterior N ap rp hp hs high (GaussianPrimary.offset c w x) _ bound
  rw [GaussianPrimary.offset,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr w.property.le),
    ← div_eq_inv_mul,le_div_iff₀ w.property,mul_comm]
  rw [mem_ball,dist_eq_norm] at away
  exact le_of_not_gt away

#print axioms gaussian_exterior
#print axioms gaussian_core_and_exterior

theorem weighted_support_sum (u : I → V) (live : Finset I) (count : ℕ)
    (card : live.card ≤ count) (off : ∀ i, i ∉ live → u i = 0)
    {P : ℝ} (np : 0 ≤ P) (price : ∀ i ∈ live, ‖u i‖ ≤ P) :
    ‖∑ i, u i‖ ≤ (count:ℝ)*P := by
  rw [← Finset.sum_subset (Finset.subset_univ live) (fun i _ hi => off i hi)]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum price).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) np

#print axioms weighted_support_sum

/-- Apply the same gain to all active representatives, before taking
their Gram. In the annulus there is no plateau assumption. -/
theorem local_visit_average
    (χ : I → X → ℝ) (w : Pos) (c x : X)
    {α ρ h β γ : ℝ} (N : ℕ) (ap : 0 < α) (rp : 0 < ρ) (hp : 0 < h) (hs : h ≤ 1)
    (high : γ ≤ 2*β*(N:ℝ))
    (smooth : ∀ i, Continuous (χ i))
    (plateau : ∀ i, ∀ y : X, c + (w:ℝ) • y ∈ tsupport (χ i) → ‖y‖ < ρ*h^(-β) →
      χ i =ᶠ[𝓝 (c + (w:ℝ) • y)] fun _ => 1)
    (a : ℝ) (size : |a| ≤ 1) (hit : a ≠ 0 → ∃ i, c ∈ tsupport (χ i))
    (weight : ℝ) (bound : α*‖GaussianPrimary.offset c w x‖^2 ≤ weight)
    (target : ℝ) (unit : |target| ≤ 1)
    {B C E₀ L : ℝ} (bn : 0 ≤ B) (cn : 0 ≤ C) (en : 0 ≤ E₀) (ln : 0 ≤ L)
    (live : Finset I) (count : ℕ) (card : live.card ≤ count)
    (mask : ∀ i ∈ live, |χ i x| ≤ L)
    (close : x ∈ ball c ((w:ℝ)*(ρ*h^(-β))) → |a-target| ≤ B*h^γ)
    (P : V) (U : I → V) (amplitude : ‖P‖ ≤ C*(w:ℝ)^2*Real.exp (-weight/2))
    (tail : ∀ i ∈ live, ‖U i - χ i x • P‖ ≤ E₀*(w:ℝ)^2*h^γ)
    (off : ∀ i, i ∉ live → χ i x = 0 ∧ U i = 0) :
    let K := (count : ℝ)
    let price := K*E₀ + (B+(K*L+1)*gaussianCutPrice N α ρ)*C
    ‖visitGain χ c a • (∑ i, U i) - target • P‖ ≤ price*(w:ℝ)^2*h^γ := by
  intro K price
  let gain := visitGain χ c a
  let total := ∑ i, χ i x
  let X₀ := gaussianCutPrice N α ρ
  have np : 0 ≤ X₀ := by unfold X₀ gaussianCutPrice;positivity
  have kp : 0 ≤ K := Nat.cast_nonneg _
  obtain ⟨g,core⟩ := visitGain_spec χ w.property
    (mul_pos rp (Real.rpow_pos_of_pos hp _)) smooth plateau a hit
  have ok : |gain| ≤ 1 := g.trans size
  have error : ‖gain • (∑ i, U i) - (gain * total) • P‖ ≤ K*(E₀*(w:ℝ)^2*h^γ) := by
    rw [mul_smul,← smul_sub]
    unfold total
    rw [Finset.sum_smul,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) ok).trans
    exact weighted_support_sum (fun i => U i - χ i x • P) live count card (fun i hi => by
      rw [(off i hi).1,(off i hi).2,zero_smul,sub_zero]) (by positivity) tail
  have spread : |gain * total - target| ≤ K*L+1 := by
    have mag : |total| ≤ K*L := by
      have sum := weighted_support_sum (fun i => χ i x) live count card
        (fun i hi => (off i hi).1) ln (fun i hi => by rw [Real.norm_eq_abs];exact mask i hi)
      rwa [Real.norm_eq_abs] at sum
    exact (abs_sub ..).trans (add_le_add (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ok).trans mag) unit)
  obtain ⟨cut,outer⟩ := gaussian_core_and_exterior N ap rp hp hs high w c x bound
  have scalar : |gain*total-target| * Real.exp (-weight/2) ≤
      (B+(K*L+1)*X₀)*h^γ := by
    by_cases inside : x ∈ ball c ((w:ℝ)*(ρ*h^(-β)))
    · apply (mul_le_of_le_one_right (abs_nonneg _) cut).trans
      have same : gain*total = a := core x inside
      rw [same]
      exact (close inside).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hp.le _))
    · refine (mul_le_mul spread (outer inside) (Real.exp_pos _).le (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bn) (Real.rpow_nonneg hp.le _)
  have centre : ‖(gain*total) • P-target • P‖ ≤
      (B+(K*L+1)*X₀)*h^γ*(C*(w:ℝ)^2) := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left amplitude (abs_nonneg _)).trans
      ((le_of_eq (by ring : |gain*total-target| * (C*(w:ℝ)^2 * Real.exp (-weight/2)) =
        |gain*total-target| * Real.exp (-weight/2) * (C*(w:ℝ)^2))).trans
        (mul_le_mul_of_nonneg_right scalar (by positivity)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((gain*total) • P) _).trans
    ((add_le_add error centre).trans_eq ?_)
  unfold price X₀
  ring

#print axioms local_visit_average

end CriticalEmbedding.Feedback

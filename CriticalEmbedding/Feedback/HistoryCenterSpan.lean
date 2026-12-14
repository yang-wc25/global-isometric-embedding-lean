import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Feedback.HistoryLayerVisibility

/-! # One comparison collar for the grid ball and both Gaussian bodies

At the exact coarse mesh, charge a full receiver diameter, then the
actual flight to the first lattice point. Moving the second owner uses
the same atlas comparison once more and includes its own flight.
-/
noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

def historyCenterSpan (n : ℕ) (A : ℝ) : ℝ :=
  A*(2*(Real.sqrt (n:ℝ)+1))+2

theorem history_center_span (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    let S := historyCenterSpan n A
    1 ≤ S ∧ ∃ limit : Pos,
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    let power := h^(e/2-par.β)
    let step := S*power
    0 < u ∧ u ≤ 1 ∧ 0 ≤ step ∧ step ≤ δ ∧ step ≤ 4*u ∧ A*step+step ≤ 4*u ∧
    ∀ b : Pos, (b:ℝ) = Real.sqrt (h^e) →
      2*materialGridRadius n b ≤ δ ∧ ∀ d : Pos, (d:ℝ) ≤ (b:ℝ) →
        A*(2*materialGridRadius n b)+(d:ℝ)*(2/h^par.β) ≤ step := by
  intro S
  have hp : 0 < A := zero_lt_one.trans_le big
  have one : 1 ≤ S := by
    unfold S historyCenterSpan
    exact (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_left (by positivity))
  have sp := zero_lt_one.trans_le one
  let K := (A+1)*S
  have large : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (by linarith only [hp]) one
  obtain ⟨limit,collar⟩ := history_cluster_collar par (div_pos dp sp) K large
  refine ⟨one,limit,?_⟩
  intro h pos unit small e u power step
  obtain ⟨narrow,inside,_,flight⟩ := collar h pos small
  have pp : 0 < power := Real.rpow_pos_of_pos pos _
  have sn : 0 ≤ step := mul_nonneg sp.le pp.le
  have strong : step ≤ δ := by
    have half : power ≤ δ/S := (show power ≤ 2*power by linarith only [pp]).trans narrow
    rw [show step = power*S from mul_comm S power]
    exact (le_div_iff₀ sp).mp half
  have up : 0 < u := by unfold u; positivity
  have short : A*step+step ≤ 4*u := by
    have quoted : (K+1)*2*power ≤ u := inside
    have fit : K*power ≤ u :=
      (mul_le_mul_of_nonneg_right (show K ≤ (K+1)*2 by linarith only [large]) pp.le).trans quoted
    rw [show A*step+step = K*power by unfold step K; ring]
    exact fit.trans (by linarith only [up])
  refine ⟨up,?_,sn,strong,(le_add_of_nonneg_left (mul_nonneg hp.le sn)).trans short,short,?_⟩
  · have pow : h^(e/2-e/640) ≤ 1 :=
      Real.rpow_le_one pos.le unit (by linarith only [show 0 < e from blockExponent_pos stage])
    unfold u
    linarith only [pow]
  · intro b width
    have coarse : (b:ℝ) ≤ power := by
      rw [width,Real.sqrt_eq_rpow,← Real.rpow_mul pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge pos unit
        (by linarith only [par.beta_pos] : e/2-par.β ≤ e*(1/2))
    have size : 2*materialGridRadius n b ≤ 2*(Real.sqrt (n:ℝ)+1)*power := by
      unfold materialGridRadius
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left coarse (by positivity)
    have total : A*(2*materialGridRadius n b)+2*power ≤ step := by
      refine (add_le_add (mul_le_mul_of_nonneg_left size hp.le) le_rfl).trans_eq ?_
      unfold step S historyCenterSpan
      ring
    have diam : 0 ≤ 2*materialGridRadius n b := by
      unfold materialGridRadius
      have hb := b.property
      positivity
    exact ⟨(le_mul_of_one_le_left diam big).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*power)).trans (total.trans strong)),
      fun d hd => (add_le_add le_rfl (flight d (hd.trans_eq width))).trans total⟩

#print axioms historyCenterSpan
#print axioms history_center_span

end CriticalEmbedding.Feedback.PhysicalBand

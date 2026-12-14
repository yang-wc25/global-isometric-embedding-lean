import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! In the original integer register a fixed sum or difference pairs
each left label with at most one right label and conversely. The
result below allows all such pairs at once, including the full
diagonal for the neutral difference. -/
noncomputable section
open Set Function
open scoped BigOperators Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : ℕ} {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq G]
local notation "Y" => CriticalEmbedding.E k

private theorem owner_one_charge (key : I → J → G) (unique : ∀ i, Injective (key i))
    (m : G) (fee : I → ℝ) (nn : ∀ i, 0 ≤ fee i) :
    (∑ i, ∑ j, if key i j = m then fee i else 0) ≤ ∑ i, fee i := by
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hit : ∃ j, key i j = m
  · obtain ⟨j,hj⟩ := hit
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),if_pos hj]
    intro a _ ne
    exact if_neg (fun ha => ne (unique i (ha.trans hj.symm)))
  · have empty (j : J) : (if key i j = m then fee i else 0) = 0 :=
      if_neg (fun hj => hit ⟨j,hj⟩)
    simpa only [empty,Finset.sum_const_zero] using nn i

theorem owner_matching_loss (K : Submodule ℝ Y) (v : I → Y) (w : J → Y)
    (key : I → J → G) (left : ∀ i, Injective (key i))
    (right : ∀ j, Injective (fun i => key i j)) (m : G) {B : ℝ}
    (first : (∑ i, ‖v i-K.starProjection (v i)‖^2) ≤ B)
    (second : (∑ j, ‖w j-K.starProjection (w j)‖^2) ≤ B) :
    let loss := fun i j => inner ℝ (v i) (w j) -
      inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    |∑ i, ∑ j, (if key i j = m then loss i j else 0)| ≤ B := by
  intro loss
  let a := fun i => ‖v i-K.starProjection (v i)‖^2
  let b := fun j => ‖w j-K.starProjection (w j)‖^2
  have x : (∑ i, ∑ j, if key i j = m then a i else 0) ≤ B :=
    (owner_one_charge key left m a (fun _ => sq_nonneg _)).trans first
  have y : (∑ i, ∑ j, if key i j = m then b j else 0) ≤ B := by
    rw [Finset.sum_comm]
    exact (owner_one_charge (fun j i => key i j) right m b (fun _ => sq_nonneg _)).trans second
  calc
    _ ≤ ∑ i, ∑ j, ((if key i j = m then a i else 0)+(if key i j = m then b j else 0))/2 := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
      intro i _
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
      intro j _
      by_cases h : key i j = m
      · rw [if_pos h,if_pos h,if_pos h]
        unfold loss a b
        rw [owner_projection_remainder]
        exact (abs_real_inner_le_norm _ _).trans (by
          nlinarith only [sq_nonneg (‖v i-K.starProjection (v i)‖-‖w j-K.starProjection (w j)‖)])
      · simp only [if_neg h,abs_zero,add_zero,zero_div,le_refl]
    _ ≤ B := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      linarith only [x,y]

#print axioms owner_matching_loss

theorem owner_matching_channel [AddCommGroup G]
    (K : Submodule ℝ Y) (v : I → Y) (w : J → Y)
    (p : I → G) (q : J → G) (hp : Injective p) (hq : Injective q)
    (m : G) {B : ℝ}
    (first : (∑ i, ‖v i-K.starProjection (v i)‖^2) ≤ B)
    (second : (∑ j, ‖w j-K.starProjection (w j)‖^2) ≤ B) :
    let loss := fun i j => inner ℝ (v i) (w j) -
      inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    |∑ i, ∑ j, (if p i-q j = m then loss i j else 0)| ≤ B ∧
    |∑ i, ∑ j, (if p i+q j = m then loss i j else 0)| ≤ B := by
  intro loss
  constructor
  · exact owner_matching_loss K v w (fun i j => p i-q j)
      (fun _ _ _ h => hq (by
        simp only [sub_eq_add_neg] at h
        exact neg_injective (add_left_cancel h)))
      (fun _ _ _ h => hp (by
        simp only [sub_eq_add_neg] at h
        exact add_right_cancel h)) m first second
  · exact owner_matching_loss K v w (fun i j => p i+q j)
      (fun _ _ _ h => hq (add_left_cancel h))
      (fun _ _ _ h => hp (add_right_cancel h)) m first second

#print axioms owner_matching_channel
end CriticalEmbedding.Feedback.PhysicalBand

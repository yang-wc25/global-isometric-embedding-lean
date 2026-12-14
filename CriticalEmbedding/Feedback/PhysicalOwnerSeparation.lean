import CriticalEmbedding.Feedback.PhysicalOwnerGlobal
import CriticalEmbedding.Feedback.PhysicalOwnerDiagonal

/-! The same signed estimates control the complete Gram sum, the
absolute diagonal loss and the off-diagonal loss separately. The
diagonal estimate prevents cancellation between the last two bounds. -/
noncomputable section
open Set Function
open scoped Classical BigOperators InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Convergence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k stage : ℕ} {Room J : Type*} [Fintype Room] [Fintype J]
local notation "Y" => CriticalEmbedding.E k

theorem owner_cross_separation (K : Submodule ℝ Y) (v w : J → Y) (B : ℝ)
    (left : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • v j
      ‖y-K.starProjection y‖ ≤ B)
    (right : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • w j
      ‖y-K.starProjection y‖ ≤ B) :
    let loss := fun i j => inner ℝ (v i) (w j)-inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    |∑ i, ∑ j, loss i j| ≤ B^2 ∧
    (∑ i, |loss i i|) ≤ B^2 ∧ |∑ i, ∑ j ∈ Finset.univ.erase i, loss i j| ≤ 2*B^2 := by
  intro loss
  have full : |∑ i, ∑ j, loss i j| ≤ B^2 := by
    rw [pow_two]
    refine owner_full_cross K v w ?_ ?_
    · simpa only [one_smul] using left (fun _ => 1) (fun _ => by simp)
    · simpa only [one_smul] using right (fun _ => 1) (fun _ => by simp)
  have diag : (∑ i, |loss i i|) ≤ B^2 := owner_diagonal_mixed K v w B left right
  refine ⟨full,diag,?_⟩
  have split : (∑ i, ∑ j ∈ Finset.univ.erase i, loss i j) =
      (∑ i, ∑ j, loss i j) - ∑ i, loss i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ (loss i) (Finset.mem_univ i))
  rw [split,two_mul]
  exact (abs_sub ..).trans (add_le_add full ((Finset.abs_sum_le_sum_abs ..).trans diag))

#print axioms owner_cross_separation

theorem owner_room_cross (K : Submodule ℝ Y) (owner : J → Room)
    (v w : J → Y) (live : Finset Room) (overlap : ℕ) (few : live.card ≤ overlap)
    (off : ∀ j, owner j ∉ live → v j = 0 ∧ w j = 0)
    {h : ℝ} (hp : 0 < h)
    (bound : ∀ i ∈ live, ∀ a : {j : J // owner j = i} → ℝ,
      (∀ j, |a j| ≤ 1) →
      let row := fun g : J → Y => ∑ j, a j • g j.val
      ‖row v - K.starProjection (row v)‖ ≤ 2*h^(blockExponent stage/8192) ∧
      ‖row w - K.starProjection (row w)‖ ≤ 2*h^(blockExponent stage/8192)) :
    let loss := fun i j => inner ℝ (v i) (w j)-inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    let bill := 4*(overlap:ℝ)^2*h^(blockExponent stage/4096)
    |∑ i, ∑ j, loss i j| ≤ bill ∧
    (∑ i, |loss i i|) ≤ bill ∧ |∑ i, ∑ j ∈ Finset.univ.erase i, loss i j| ≤ 2*bill := by
  intro loss bill
  have nn : 0 ≤ 2*h^(blockExponent stage/8192) := by positivity
  have left := owner_signed_rooms K owner v live overlap few
    (fun j h' => (off j h').1) nn (fun i hi a ha => (bound i hi a ha).1)
  have right := owner_signed_rooms K owner w live overlap few
    (fun j h' => (off j h').2) nn (fun i hi a ha => (bound i hi a ha).2)
  have both := owner_cross_separation K v w _ left right
  rw [owner_rooms_power (stage:=stage) overlap hp] at both
  exact both

#print axioms owner_room_cross
end CriticalEmbedding.Feedback.PhysicalBand

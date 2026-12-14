import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! Regroup the installed labels without filling in missing sites.
Only rooms containing the observation contribute. The common normal
projection is taken *after* the whole real and imaginary sum. -/
noncomputable section
open Set Function
open scoped Classical BigOperators InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Convergence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {k stage : ℕ} {Room J : Type*} [Fintype Room] [Fintype J]
local notation "Y" => CriticalEmbedding.E k

theorem owner_room_sum (owner : J → Room) (v : J → Y) :
    (∑ j, v j) = ∑ i, ∑ j : {j : J // owner j = i}, v j.val := by
  rw [← (Equiv.sigmaFiberEquiv owner).sum_comp v, Fintype.sum_sigma]
  rfl

#print axioms owner_room_sum

theorem owner_signed_rooms (K : Submodule ℝ Y) (owner : J → Room)
    (v : J → Y) (live : Finset Room) (overlap : ℕ)
    (few : live.card ≤ overlap) (off : ∀ j, owner j ∉ live → v j = 0)
    {B : ℝ} (bn : 0 ≤ B)
    (bound : ∀ i ∈ live, ∀ a : {j : J // owner j = i} → ℝ,
      (∀ j, |a j| ≤ 1) →
      let row := ∑ j, a j • v j.val
      ‖row - K.starProjection row‖ ≤ B) :
    ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let out := ∑ j, a j • v j
      ‖out-K.starProjection out‖ ≤ (overlap:ℝ)*B := by
  intro a ha out
  let row := fun i => ∑ j : {j : J // owner j = i}, a j.val • v j.val
  have remove : out = ∑ i ∈ live, row i := by
    unfold out
    rw [owner_room_sum owner]
    refine (Finset.sum_subset (Finset.subset_univ live) ?_).symm
    intro i _ absent
    apply Finset.sum_eq_zero
    intro j _
    rw [off j.val (by rw [j.property]; exact absent),smul_zero]
  rw [remove,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ live, B := Finset.sum_le_sum (fun i hi =>
      bound i hi (fun j => a j.val) (fun j => ha j.val))
    _ = (live.card:ℝ)*B := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) bn

#print axioms owner_signed_rooms

theorem owner_full_cross {I : Type*} [Fintype I] (K : Submodule ℝ Y)
    (v : J → Y) (w : I → Y) {A B : ℝ}
    (left : ‖(∑ j, v j)-K.starProjection (∑ j, v j)‖ ≤ A)
    (right : ‖(∑ i, w i)-K.starProjection (∑ i, w i)‖ ≤ B) :
    |∑ j, ∑ i, (inner ℝ (v j) (w i) -
      inner ℝ (K.starProjection (v j)) (K.starProjection (w i)))| ≤ A*B := by
  have held : |inner ℝ (∑ j, v j) (∑ i, w i) -
      inner ℝ (K.starProjection (∑ j, v j)) (K.starProjection (∑ i, w i))| ≤ A*B := by
    rw [owner_projection_remainder]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul left right (norm_nonneg _)
      ((norm_nonneg _).trans left))
  simp only [map_sum,sum_inner] at held
  simpa only [inner_sum,Finset.sum_sub_distrib] using held

#print axioms owner_full_cross

theorem owner_rooms_power (overlap : ℕ) {h : ℝ} (hp : 0 < h) :
    ((overlap:ℝ)*(2*h^(blockExponent stage/8192)))^2 =
      4*(overlap:ℝ)^2*h^(blockExponent stage/4096) := by
  have eq : (h^(blockExponent stage/8192))^2 = h^(blockExponent stage/4096) := by
    rw [pow_two,← Real.rpow_add hp]
    congr 1
    ring
  rw [mul_pow,mul_pow,eq]
  ring

#print axioms owner_rooms_power
end CriticalEmbedding.Feedback.PhysicalBand

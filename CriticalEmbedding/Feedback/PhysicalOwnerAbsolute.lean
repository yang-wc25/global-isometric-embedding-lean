import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! Absolute variation of the entire ordered Gram array. Sign tests are
performed inside the very same word. A test in each ambient coordinate
pays for the first vector sum. A test on a whole row then pays for all
its entries together, including all coincidences of carrier labels. -/
noncomputable section
open Set Function
open scoped Classical BigOperators InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} {I J : Type*} [Fintype I] [Fintype J]
local notation "Y" => CriticalEmbedding.E k

theorem owner_absolute_row (v : J → Y) (B : ℝ)
    (paid : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) → ‖∑ j, a j • v j‖ ≤ B)
    (x : Y) :
    (∑ j, |inner ℝ x (v j)|) ≤ ‖x‖*B := by
  let a := fun j => if 0 ≤ inner ℝ x (v j) then (1:ℝ) else -1
  have unit (j : J) : |a j| ≤ 1 := by
    unfold a
    split <;> norm_num
  have test : (∑ j, |inner ℝ x (v j)|) = inner ℝ x (∑ j, a j • v j) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [real_inner_smul_right]
    unfold a
    split
    · rename_i h
      rw [abs_of_nonneg h,one_mul]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  rw [test]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (paid a unit) (norm_nonneg _)))

#print axioms owner_absolute_row

theorem owner_absolute_sum (v : I → Y) (B : ℝ)
    (paid : ∀ a : I → ℝ, (∀ i, |a i| ≤ 1) → ‖∑ i, a i • v i‖ ≤ B) :
    (∑ i, ‖v i‖) ≤ (k:ℝ)*B := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have unit (l : Fin k) : ‖b l‖ = 1 := b.orthonormal.1 l
  have axes (x : Y) : ‖x‖ ≤ ∑ l, |inner ℝ (b l) x| := by
    calc
      _ = ‖∑ l, b.repr x l • b l‖ := congrArg norm (b.sum_repr x).symm
      _ ≤ ∑ l, ‖b.repr x l • b l‖ := norm_sum_le _ _
      _ = _ := by
        simp only [norm_smul,Real.norm_eq_abs,unit,mul_one,OrthonormalBasis.repr_apply_apply]
  calc
    _ ≤ ∑ i, ∑ l, |inner ℝ (b l) (v i)| := Finset.sum_le_sum (fun i _ => axes (v i))
    _ = ∑ l, ∑ i, |inner ℝ (b l) (v i)| := Finset.sum_comm
    _ ≤ ∑ _l : Fin k, B := by
      refine Finset.sum_le_sum ?_
      intro l _
      simpa only [unit,one_mul] using owner_absolute_row v B paid (b l)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms owner_absolute_sum

theorem owner_absolute_gram (K : Submodule ℝ Y) (v : I → Y) (w : J → Y)
    (A B : ℝ) (hn : 0 ≤ B)
    (left : ∀ a : I → ℝ, (∀ i, |a i| ≤ 1) →
      let x := ∑ i, a i • v i
      ‖x-K.starProjection x‖ ≤ A)
    (right : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • w j
      ‖y-K.starProjection y‖ ≤ B) :
    (∑ i, ∑ j, |inner ℝ (v i) (w j)-inner ℝ (K.starProjection (v i))
      (K.starProjection (w j))|) ≤ (k:ℝ)*A*B := by
  let u := fun i => v i-K.starProjection (v i)
  let r := fun j => w j-K.starProjection (w j)
  have first : (∑ i, ‖u i‖) ≤ (k:ℝ)*A := by
    apply owner_absolute_sum
    intro a ha
    simpa only [u,smul_sub,Finset.sum_sub_distrib,map_sum,map_smul] using left a ha
  have rest (x : Y) : (∑ j, |inner ℝ x (r j)|) ≤ ‖x‖*B := by
    refine owner_absolute_row r B ?_ x
    intro a ha
    simpa only [r,smul_sub,Finset.sum_sub_distrib,map_sum,map_smul] using right a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right first hn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  simp only [owner_projection_remainder]
  exact rest (u i)

#print axioms owner_absolute_gram
end CriticalEmbedding.Feedback.PhysicalBand

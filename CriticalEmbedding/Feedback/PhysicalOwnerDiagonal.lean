import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! Separate the diagonal without any assumption of orthogonality of
the columns. Testing the already installed sum at both signs of one
coefficient removes that coefficient by the parallelogram identity. -/
noncomputable section
open Set Function
open scoped Classical BigOperators InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} {J : Type*} [Fintype J]
local notation "Y" => CriticalEmbedding.E k

theorem owner_sign_square (v : J → Y) (I : Finset J) (B : ℝ)
    (paid : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) → ‖∑ j ∈ I, a j • v j‖^2 ≤ B) :
    (∑ j ∈ I, ‖v j‖^2) ≤ B := by
  induction I using Finset.induction_on generalizing B with
  | empty => simpa using paid (fun _ => 0) (fun _ => by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have rest : (∑ j ∈ s, ‖v j‖^2) ≤ B-‖v i‖^2 := by
      apply ih
      intro a ha
      let w := ∑ j ∈ s, a j • v j
      have step (c : ℝ) (hc : |c| ≤ 1) : ‖c • v i+w‖^2 ≤ B := by
        let b := fun j => if j = i then c else a j
        have hb (j : J) : |b j| ≤ 1 := by
          unfold b
          split
          · exact hc
          · exact ha j
        have same : ∑ j ∈ s, b j • v j = w := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have diff : j ≠ i := fun h => hi (h ▸ hj)
          simp only [b,if_neg diff]
        have bill := paid b hb
        rw [Finset.sum_insert hi,same,show b i = c by simp [b]] at bill
        exact bill
      have plus := step 1 (by norm_num)
      have minus := step (-1) (by norm_num)
      rw [one_smul,add_comm] at plus
      rw [neg_smul,one_smul,add_comm,← sub_eq_add_neg] at minus
      have both := parallelogram_law_with_norm ℝ w (v i)
      change ‖w‖^2 ≤ B-‖v i‖^2
      linarith only [both,plus,minus]
    linarith only [rest]

#print axioms owner_sign_square

theorem owner_diagonal_energy (K : Submodule ℝ Y) (v : J → Y) (B : ℝ)
    (paid : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • v j
      ‖y-K.starProjection y‖ ≤ B) :
    (∑ j, ‖v j-K.starProjection (v j)‖^2) ≤ B^2 := by
  refine owner_sign_square (fun j => v j-K.starProjection (v j)) Finset.univ _ ?_
  intro a ha
  have row := paid a ha
  have sq := pow_le_pow_left₀ (norm_nonneg _) row 2
  simpa only [smul_sub,Finset.sum_sub_distrib,map_sum,map_smul] using sq

#print axioms owner_diagonal_energy

theorem owner_diagonal_mixed (K : Submodule ℝ Y) (v w : J → Y) (B : ℝ)
    (left : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • v j
      ‖y-K.starProjection y‖ ≤ B)
    (right : ∀ a : J → ℝ, (∀ j, |a j| ≤ 1) →
      let y := ∑ j, a j • w j
      ‖y-K.starProjection y‖ ≤ B) :
    (∑ j, |inner ℝ (v j) (w j)-inner ℝ (K.starProjection (v j)) (K.starProjection (w j))|) ≤
      B^2 := by
  have a := owner_diagonal_energy K v B left
  have b := owner_diagonal_energy K w B right
  let u := fun j => v j-K.starProjection (v j)
  let z := fun j => w j-K.starProjection (w j)
  calc
    _ ≤ ∑ j, (‖u j‖^2+‖z j‖^2)/2 := by
      refine Finset.sum_le_sum ?_
      intro j _
      rw [owner_projection_remainder]
      exact (abs_real_inner_le_norm (u j) (z j)).trans
        (by nlinarith only [sq_nonneg (‖u j‖-‖z j‖)])
    _ ≤ _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      unfold u z
      linarith only [a,b]

#print axioms owner_diagonal_mixed
end CriticalEmbedding.Feedback.PhysicalBand

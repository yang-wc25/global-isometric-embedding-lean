import CriticalEmbedding.Installation.FourierMeanDebit

/-! Absolute coefficient variation under arbitrary frequency collisions.
A sign chosen once at the output frequency reads all of its original
summands. Both difference and sum characters contribute. -/
noncomputable section
open Function
open scoped BigOperators Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open Installation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {G I : Type*} [Fintype I] [DecidableEq G]

private theorem owner_sign_probe (S : Finset G) (x y : G →₀ ℝ) :
    ∃ (T : (G →₀ ℝ) →+ ℝ) (f : G → ℝ),
      (∀ m, |f m| ≤ 1) ∧
      (∀ (m : G) (r : ℝ), T (Finsupp.single m r) = f m*r) ∧
      T x - T y = ∑ m ∈ S, |x m-y m| := by
  let sign := fun m => if 0 ≤ x m-y m then (1:ℝ) else -1
  let T : (G →₀ ℝ) →+ ℝ := {
    toFun := fun v => ∑ m ∈ S, sign m * v m
    map_zero' := by simp
    map_add' := fun a b => by simp only [Finsupp.add_apply,mul_add,Finset.sum_add_distrib] }
  refine ⟨T,fun m => if m ∈ S then sign m else 0,?_,?_,?_⟩
  · intro m
    change |(if m ∈ S then sign m else (0 : ℝ))| ≤ 1
    unfold sign
    split_ifs <;> norm_num
  · intro m r
    change (∑ a ∈ S, sign a * (Finsupp.single m r) a) =
      (if m ∈ S then sign m else (0 : ℝ))*r
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single_of_mem m hm,Finsupp.single_apply,ite_eq_left rfl,ite_eq_left hm]
      intro a _ ne
      rw [Finsupp.single_apply,ite_eq_right ne.symm,mul_zero]
    · rw [ite_eq_right hm,zero_mul]
      refine Finset.sum_eq_zero ?_
      intro a ha
      have ne : m ≠ a := fun eq => hm (eq.symm ▸ ha)
      rw [Finsupp.single_apply,ite_eq_right ne,mul_zero]
  · change (∑ m ∈ S, sign m*x m) - (∑ m ∈ S, sign m*y m) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [← mul_sub]
    unfold sign
    split
    · rename_i h
      rw [one_mul,abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

private theorem owner_pair_variation (s t x y : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |(s*(x+y)+t*(x-y))/2| ≤ |x|+|y| := by
  have a : |s*(x+y)| ≤ |x|+|y| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_add_le ..)
  have b : |t*(x-y)| ≤ |x|+|y| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (abs_sub ..)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [(abs_add_le (s*(x+y)) (t*(x-y))).trans (add_le_add a b)]

variable [AddCommGroup G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem owner_gram_variation (p : I → G) (a b c d r s t u : I → V) (B : ℝ) :
    let loss := fun (x y x' y' : I → V) i j =>
      inner ℝ (x i) (y j)-inner ℝ (x' i) (y' j)
    let cost := fun x y x' y' => ∑ i, ∑ j, |loss x y x' y' i j|
    cost a c r t ≤ B → cost b d s u ≤ B →
    cost b c s t ≤ B → cost a d r u ≤ B →
    let raw := trigGramCoefficients Finset.univ p a b c d
    let other := trigGramCoefficients Finset.univ p r s t u
    ∀ S : Finset G,
      (∑ m ∈ S, |raw.1 m-other.1 m|) ≤ 2*B ∧
      (∑ m ∈ S, |raw.2 m-other.2 m|) ≤ 2*B := by
  intro loss cost ac bd bc ad raw other S
  obtain ⟨R,f,hf,probeR,re⟩ := owner_sign_probe S raw.1 other.1
  obtain ⟨L,g,hg,probeL,im⟩ := owner_sign_probe S raw.2 other.2
  let first : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun x => R x.1, map_zero' := map_zero R, map_add' := fun _ _ => map_add R _ _ }
  let second : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun x => L x.2, map_zero' := map_zero L, map_add' := fun _ _ => map_add L _ _ }
  have firstPair (x y : G →₀ ℝ) : first (x,y) = R x := rfl
  have secondPair (x y : G →₀ ℝ) : second (x,y) = L y := rfl
  rw [← re,← im,two_mul]
  change first raw-first other ≤ B+B ∧ second raw-second other ≤ B+B
  constructor
  · refine le_trans ?_ (add_le_add ac bd)
    simp only [cost,raw,other,trigGramCoefficients,map_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    simp only [firstPair,map_add,probeR]
    have pair := owner_pair_variation (f (p i-p j)) (f (p i+p j))
      (loss a c r t i j) (loss b d s u i j) (hf _) (hf _)
    refine le_trans ?_ ((le_abs_self _).trans pair)
    unfold loss
    exact le_of_eq (by ring)
  · refine le_trans ?_ (add_le_add bc ad)
    simp only [cost,raw,other,trigGramCoefficients,map_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    refine Finset.sum_le_sum ?_
    intro j _
    simp only [secondPair,map_add,probeL]
    have pair := owner_pair_variation (g (p i+p j)) (g (p i-p j))
      (loss b c s t i j) (loss a d r u i j) (hg _) (hg _)
    refine le_trans ?_ ((le_abs_self _).trans pair)
    unfold loss
    exact le_of_eq (by ring)

#print axioms owner_gram_variation
end CriticalEmbedding.Feedback.PhysicalBand

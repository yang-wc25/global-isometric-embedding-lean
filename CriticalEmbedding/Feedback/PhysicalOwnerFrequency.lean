import CriticalEmbedding.Feedback.PhysicalOwnerMatching
import CriticalEmbedding.Installation.FourierMeanDebit

/-! The two quadratures of an original Gram frequency use both
channels of the product-to-sum formula. Estimate the accumulated
loss at a fixed label, with no dependence on the number of modes. -/
noncomputable section
open Set Function
open scoped BigOperators Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open Installation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {k : ℕ} {I G : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G]
local notation "Y" => CriticalEmbedding.E k

theorem owner_registered_frequency (K : Submodule ℝ Y) (p : I → G) (hp : Injective p)
    (a b c d : I → Y) {B : ℝ}
    (ha : (∑ i, ‖a i-K.starProjection (a i)‖^2) ≤ B)
    (hb : (∑ i, ‖b i-K.starProjection (b i)‖^2) ≤ B)
    (hc : (∑ i, ‖c i-K.starProjection (c i)‖^2) ≤ B)
    (hd : (∑ i, ‖d i-K.starProjection (d i)‖^2) ≤ B)
    (m : G) :
    let raw := trigGramCoefficients Finset.univ p a b c d
    let project := fun v : I → Y => fun i => K.starProjection (v i)
    let projected := trigGramCoefficients Finset.univ p (project a) (project b) (project c) (project d)
    |raw.1 m-projected.1 m| ≤ 2*B ∧ |raw.2 m-projected.2 m| ≤ 2*B := by
  intro raw project projected
  let debit := fun (key : I → I → G) (v w : I → Y) =>
    ∑ i, ∑ j, if key i j = m then
      inner ℝ (v i) (w j) - inner ℝ (project v i) (project w j) else 0
  let diff := fun i j => p i-p j
  let both := fun i j => p i+p j
  let re : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun x => x.1 m, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let im : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ :=
    { toFun := fun x => x.2 m, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have real : re raw-re projected =
      ((debit diff a c+debit diff b d)+(debit both a c-debit both b d))/2 := by
    simp only [raw,projected,trigGramCoefficients,map_sum,debit,Finset.sum_div,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases t : p i-p j = m <;> by_cases s : p i+p j = m <;>
      simp [re,diff,both,Finsupp.single_apply,t,s] <;> ring
  have imag : im raw-im projected =
      ((debit diff b c-debit diff a d)+(debit both b c+debit both a d))/2 := by
    simp only [raw,projected,trigGramCoefficients,map_sum,debit,Finset.sum_div,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases t : p i-p j = m <;> by_cases s : p i+p j = m <;>
      simp [im,diff,both,Finsupp.single_apply,t,s] <;> ring
  have ac : |debit diff a c| ≤ B ∧ |debit both a c| ≤ B :=
    owner_matching_channel K a c p p hp hp m ha hc
  have bd : |debit diff b d| ≤ B ∧ |debit both b d| ≤ B :=
    owner_matching_channel K b d p p hp hp m hb hd
  have bc : |debit diff b c| ≤ B ∧ |debit both b c| ≤ B :=
    owner_matching_channel K b c p p hp hp m hb hc
  have ad : |debit diff a d| ≤ B ∧ |debit both a d| ≤ B :=
    owner_matching_channel K a d p p hp hp m ha hd
  change |re raw-re projected| ≤ 2*B ∧ |im raw-im projected| ≤ 2*B
  rw [real,imag]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ac.1,abs_le.mp ac.2,abs_le.mp bd.1,abs_le.mp bd.2]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp bc.1,abs_le.mp bc.2,abs_le.mp ad.1,abs_le.mp ad.2]

#print axioms owner_registered_frequency
end CriticalEmbedding.Feedback.PhysicalBand

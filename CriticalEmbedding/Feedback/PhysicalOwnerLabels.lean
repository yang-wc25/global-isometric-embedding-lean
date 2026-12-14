import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass

/-! Recover exactly the labels of an installed layer in one room. An
embedding into the preselected product suffices for summation, since
the installation may omit columns with zero charge. -/
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint
set_option maxHeartbeats 900000
variable {n : ℕ} {Room J : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_room_labels (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (r : Pos) :
    let S := fun i => physicalLatticeSites (K i) (compact i) r
    let label := fun i => Fin (sheets i) × ↥(S i) × Fin (slots i)
    ∀ (locate : J ↪ Σ i, label i) (i : Room),
      ∃ tag : {j : J // (locate j).1 = i} ↪ label i,
        ∀ j, locate j.val = ⟨i,tag j⟩ := by
  intro S label locate i
  let live := {j : J // (locate j).1 = i}
  have split (j : live) : ∃ l : label i, locate j.val = ⟨i,l⟩ := by
    have same : (locate j.val).1 = i := j.property
    generalize locate j.val = a at same ⊢
    rcases a with ⟨t,l⟩
    change t = i at same
    subst t
    exact ⟨l,rfl⟩
  choose tag hit using split
  have inj : Function.Injective tag := by
    intro a b eq
    apply Subtype.ext
    apply locate.injective
    rw [hit a,hit b,eq]
  exact ⟨⟨tag,inj⟩,hit⟩

#print axioms owner_room_labels

theorem owner_room_weight [Fintype J] {sheets slots first second : ℕ}
    (ns : sheets ≤ first) (nt : slots ≤ second)
    {S : Finset (Fin n → ℤ)} (tag : J ↪ Fin sheets × ↥S × Fin slots)
    (v : J → ℝ) (f : ↥S → ℝ) (nn : ∀ i, 0 ≤ f i)
    (paid : ∀ j, v j ≤ f (tag j).2.1) :
    (∑ j, v j) ≤ (first:ℝ)*second*(∑ i, f i) := by
  let read := fun t : Fin sheets × ↥S × Fin slots => f t.2.1
  calc
    _ ≤ ∑ j, read (tag j) := Finset.sum_le_sum (fun j _ => paid j)
    _ = ∑ t ∈ Finset.univ.map tag, read t := (Finset.sum_map _ tag read).symm
    _ ≤ ∑ t, read t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun t _ _ => nn t.2.1)
    _ = (sheets:ℝ)*slots*(∑ i, f i) := by
      simp only [Fintype.sum_prod_type,read,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr ns) (Nat.cast_le.mpr nt) (by positivity) (by positivity))
      (Finset.sum_nonneg (fun i _ => nn i))

#print axioms owner_room_weight
end CriticalEmbedding.Feedback.PhysicalBand

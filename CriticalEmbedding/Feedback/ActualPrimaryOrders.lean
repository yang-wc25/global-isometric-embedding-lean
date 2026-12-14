import CriticalEmbedding.Feedback.PaidPalette

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open scoped Classical

/-- Adding the Gaussian singleton to every inverse request only adds
indices from the two output rectangles. -/
theorem registered_actual_primary_request_subset
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (m : ℕ) :
    let slots := registeredFineSlots ids
    registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) m ⊆
      registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) m ∪
        Finset.Iic (m+2,m+2) := by
  intro slots
  have expand (b : ℕ × ℕ) (small : b ≤ (m+2,m+2)) {z : ℕ × ℕ}
      (hz : z ∈ ((Finset.Iic b).biUnion fun p => slots p.1 p.2)) :
      z ∈ ((Finset.Iic b).biUnion fun p => ids p.1 p.2) ∨ z ∈ Finset.Iic (m+2,m+2) := by
    obtain ⟨p,hp,hit⟩ := Finset.mem_biUnion.mp hz
    change z ∈ insert p (ids p.1 p.2) at hit
    rcases Finset.mem_insert.mp hit with eq | old
    · subst z
      exact Or.inr (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hp).trans small))
    exact Or.inl (Finset.mem_biUnion.mpr ⟨p,hp,old⟩)
  intro z hz
  rcases Finset.mem_union.mp hz with active | direct
  · rcases Finset.mem_union.mp active with scalar | sectionHit
    · rcases expand (m+2,m+1) ⟨le_rfl,Nat.le_succ _⟩ scalar with old | added
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ old))
      exact Finset.mem_union_right _ added
    rcases expand (m+1,m+2) ⟨Nat.le_succ _,le_rfl⟩ sectionHit with old | added
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ old))
    exact Finset.mem_union_right _ added
  exact Finset.mem_union_left _ (Finset.mem_union_right _ direct)

/-- The previous order pays both coordinates of the enlarged request.
Its cost is bounded by the first-coordinate reserve of the same visit.
The last rectangle remains available for the terminal reading. -/
theorem registered_actual_primary_orders
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J ℓ : ℕ) (i : Fin ℓ) :
    let grade := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
    let prev := grade (ℓ-i.val)
    let m := grade (ℓ-(i.val+1))
    let slots := registeredFineSlots ids
    let request := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) m
    let rect := registeredPrimaryRectangles ids 7 J ℓ
    m+2 ≤ prev ∧ request.sup Prod.fst ≤ prev ∧ request.sup Prod.snd ≤ prev ∧
      prev ≤ (rect i.castSucc).sup Prod.fst ∧
      (rect i.castSucc).sup Prod.fst ≤ registeredPrimaryReserve ids 7 J ℓ := by
  intro grade prev m slots request rect
  let old := registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) m
  have step : prev = max (old.sup Prod.fst + 7) (old.sup Prod.snd) := by
    change registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J (ℓ-i.val) = _
    rw [show ℓ-i.val = ℓ-(i.val+1)+1 by omega,registeredPrimaryOrder] <;> rfl
  have head : (m,m+1) ∈ old := Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have base : m ≤ old.sup Prod.fst := Finset.le_sup (f:=Prod.fst) head
  have width : old.sup Prod.fst + 7 ≤ prev := by rw [step]; exact le_max_left _ _
  have height : old.sup Prod.snd ≤ prev := by rw [step]; exact le_max_right _ _
  have room : m+2 ≤ prev := (Nat.add_le_add base (by decide : 2 ≤ 7)).trans width
  have bound (z : ℕ × ℕ) (hz : z ∈ request) : z.1 ≤ prev ∧ z.2 ≤ prev := by
    have sub := registered_actual_primary_request_subset ids m
    rcases Finset.mem_union.mp (sub hz) with original | added
    · have low : old.sup Prod.fst ≤ prev := (Nat.le_add_right _ 7).trans width
      exact ⟨(Finset.le_sup (f:=Prod.fst) original).trans low,
        (Finset.le_sup (f:=Prod.snd) original).trans height⟩
    exact ⟨(Finset.mem_Iic.mp added).1.trans room,(Finset.mem_Iic.mp added).2.trans room⟩
  have witness : (prev,prev+1) ∈ rect i.castSucc :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  exact ⟨room,Finset.sup_le (fun z hz => (bound z hz).1),
    Finset.sup_le (fun z hz => (bound z hz).2),Finset.le_sup (f:=Prod.fst) witness,
    Finset.single_le_sum (f:=fun j => (rect j).sup Prod.fst)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)⟩

#print axioms registered_actual_primary_request_subset
#print axioms registered_actual_primary_orders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

import CriticalEmbedding.Feedback.HistoryLayerWindow

/-! # The two physical rectangles bought for every Hermite step

The initial Gaussian can use the requested index itself. Later visits
use the precomputed finite list for that index. The material order
pays every entry of both lists, including the extra direct derivative
and annular moments, before the initial tensor is assigned.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation CriticalEmbedding.Feedback.PhysicalBand
variable {n r : ℕ}

def historyOnsiteSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (a b : ℕ) :=
  insert (a,b) (ids a b)

def historyOnsiteRequest (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ) :=
  let all := historyOnsiteSlots ids
  ((Finset.Iic (J+2,J+1)).biUnion fun p => all p.1 p.2) ∪
    ((Finset.Iic (J+1,J+2)).biUnion fun p => all p.1 p.2)

theorem history_onsite_slots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ) :
    let body := historyProfileRectangle (historyOnsiteRequest ids) J
    (∀ a b : ℕ, (a ≤ J+2 ∧ b ≤ J+1) ∨ (a ≤ J+1 ∧ b ≤ J+2) →
      (a,b) ∈ body ∧ ids a b ⊆ body) ∧
    (∀ a ≤ J, ∀ b ≤ J+1, (a,b) ∈ body) := by
  intro body
  refine ⟨?_,fun a ha b hb => Finset.mem_union_right _
    (Finset.mem_Iic.mpr (show (a,b) ≤ (J,J+1) from ⟨ha,hb⟩))⟩
  intro a b slot
  have cover : historyOnsiteSlots ids a b ⊆ body := by
    intro p hp
    apply Finset.mem_union_left
    rcases slot with low|high
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(a,b),Finset.mem_Iic.mpr (show (a,b) ≤ (J+2,J+1) from low),hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(a,b),Finset.mem_Iic.mpr (show (a,b) ≤ (J+1,J+2) from high),hp⟩)
  exact ⟨cover (Finset.mem_insert_self _ _),fun _ hp => cover (Finset.mem_insert.mpr (Or.inr hp))⟩

#print axioms historyOnsiteSlots
#print axioms historyOnsiteRequest
#print axioms history_onsite_slots

theorem history_hermite_demand (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n r) (levels N q degree : ℕ) :
    let request := historyOnsiteRequest ids
    let extra := fun J => historyLayerOrder n N q J + degree
    let grade := historyGrade levels N (historyProfileDemand request par extra)
    let moments := historyProfileMoments par
    let L := 2*nativeGridFeedbackDepth n r+1
    ∀ i : Fin levels,
    let base := 8*(grade i.succ+1)+1
    let profile := fun p => historyProfileOrder request moments base (L+1-p)
    let need := historyProfileOrder request moments base (L+1+1)
    let rect := fun p => historyProfileRectangle request (profile p)
    need+1 ≤ grade i.castSucc ∧ grade i.castSucc ≤ grade 0 ∧
    profile (L+1) = base ∧
    ∀ p : ℕ, base ≤ profile p ∧ profile p+1 ≤ need ∧
      (∀ a b : ℕ, (a ≤ profile p+2 ∧ b ≤ profile p+1) ∨ (a ≤ profile p+1 ∧ b ≤ profile p+2) →
        (a,b) ∈ rect p ∧ ids a b ⊆ rect p) ∧
      ∀ v ∈ rect p, v.1+moments ≤ need ∧ v.2 ≤ need := by
  intro request extra grade moments L i base profile need rect
  have paid := (history_layer_orders request par levels N q degree).2 i
  have chain := history_profile_chain request moments base (L+1)
  refine ⟨paid.1,paid.2.2.1,chain.1,?_⟩
  intro p
  have step := chain.2.1 p
  refine ⟨step.1,step.2.1,(history_onsite_slots ids (profile p)).1,?_⟩
  intro v hv
  have mono : Monotone (historyProfileOrder request moments base) := by
    apply monotone_nat_of_le_succ
    intro j
    exact (Nat.le_succ _).trans (history_profile_step request moments base j).1
  have cost := (history_profile_step request moments base (L+1-p)).2.2.2.2
  have high : historyProfileOrder request moments base (L+1-p+1) ≤ need :=
    mono (Nat.succ_le_succ (Nat.sub_le _ _))
  exact ⟨(Nat.add_le_add_right (Finset.le_sup (f:=Prod.fst) hv) _).trans (cost.1.trans high),
    (Finset.le_sup (f:=Prod.snd) hv).trans (cost.2.trans high)⟩

#print axioms history_hermite_demand

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

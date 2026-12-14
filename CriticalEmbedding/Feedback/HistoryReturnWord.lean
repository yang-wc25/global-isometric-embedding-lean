import CriticalEmbedding.Feedback.HistorySelectedWord

/-! # Read the original signed word after two support enlargements

Each incident letter has a single installed address on the whole
current mask. Restrict the signed word to those addresses and keep
the witness where its actual folded forcing is nonzero.
-/

noncomputable section
open Set Function Metric Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Correction.IntegerCarriers
local notation "Reg" => (ℕ⊕ℕ)

theorem history_return_word {n N : ℕ} (i : Fin 3)
    {alphabet : Finset Reg} {K : Set (E n)}
    {source : E n → E n → E n → ((Reg →₀ ℤ) →₀ ℝ) × ((Reg →₀ ℤ) →₀ ℝ)}
    (visit : Fin N → E n → Prop)
    (address : ∀ l ∈ alphabet, ∃ j : Fin N, (Sum.inl j.val : Reg) = l ∧ ∀ y ∈ K, visit j y)
    (l : Reg →₀ ℤ) (selected : l ∈ selectedReturnWordSet alphabet (i.val+2) K source) :
    let index := historyRegister N
    ∃ y ∈ K, (∃ u v, foldedIntegerSource (source u v y) l ≠ 0) ∧
      ∃ m : Fin N →₀ ℤ, m.embDomain index = l ∧ m.support.card = l.support.card ∧
        (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 ∧
        ∀ a ∈ m.support, m a = l (index a) ∧ visit a y := by
  intro index
  obtain ⟨_,active,mass,y,hy,nonzero⟩ := selectedReturnWordSet_spec selected
  let m : Fin N →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun a => l (index a))
  have read (a) : m a = l (index a) := rfl
  have signed : m.embDomain index = l := by
    ext p
    by_cases yes : ∃ a, index a = p
    · obtain ⟨a,rfl⟩ := yes
      simpa using read a
    · have miss : p ∉ l.support := by
        intro hp
        obtain ⟨a,eq,_⟩ := address p (active hp)
        exact yes ⟨a,eq⟩
      have gone : p ∉ (m.embDomain index).support := by
        intro hp
        obtain ⟨a,_,eq⟩ := Finset.mem_map.mp (show p ∈ m.support.map index from hp)
        exact yes ⟨a,eq⟩
      exact (Finsupp.notMem_support_iff.mp gone).trans (Finsupp.notMem_support_iff.mp miss).symm
  have support : l.support = m.support.map index := by rw [← signed]; rfl
  refine ⟨y,hy,nonzero,m,signed,by rw [support,Finset.card_map],?_,?_⟩
  · rw [support,Finset.sum_map] at mass
    exact mass.trans (by exact_mod_cast (show i.val+2 ≤ 4 by omega))
  · intro a ha
    have hit : index a ∈ l.support := by
      rw [support]
      exact Finset.mem_map.mpr ⟨a,ha,rfl⟩
    obtain ⟨j,eq,atPoint⟩ := address (index a) (active hit)
    have same : j = a := index.injective eq
    exact ⟨read a,same ▸ atPoint y hy⟩

#print axioms history_return_word

end CriticalEmbedding.Feedback.PhysicalBand

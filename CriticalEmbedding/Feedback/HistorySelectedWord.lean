import CriticalEmbedding.Feedback.BandPacket

/-! # The primary letters in a selected physical return

The observed return word is a finitely supported function on the full
integer register. Its support lies in the actual primary labels. Restrict
it to the installed labels without changing signed multiplicities,
and recover a single physical point in all surviving bodies.
-/

noncomputable section
open Set Function Metric Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Correction.IntegerCarriers
variable {n levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n

def historyRegister (N : ℕ) : Fin N ↪ (ℕ⊕ℕ) where
  toFun a := Sum.inl a.val
  inj' _ _ eq := Fin.ext (Sum.inl.inj eq)

#print axioms historyRegister

theorem history_selected_word (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
    (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = sampledPrimaryLabel a)
    (b : L) (alphabet : Finset (ℕ⊕ℕ)) (K : Set X) (inside : K ⊆ (site.chart b).target)
    (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
    (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1))
    (l : (ℕ⊕ℕ) →₀ ℤ)
    (selected : l ∈ selectedReturnWordSet alphabet (i.val+2) K (site.forcing U V Z i b)) :
    let index := historyRegister U.weight.count
    ∃ z ∈ K, ∃ m : Fin U.weight.count →₀ ℤ,
      m.embDomain index = l ∧ m.support.card = l.support.card ∧
      (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 ∧
      ∀ a ∈ m.support, cover.primary a = index a ∧ m a = l (index a) ∧
        (site.chart b).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  intro index
  have labels (a) : cover.primary a = index a := by
    change cover.primary a = Sum.inl a.val
    by_contra diff
    rcases cover.label a with eq|eq
    · have wrong := congrArg (fun f : (ℕ⊕ℕ) →₀ ℤ => f (Sum.inl a.val))
        ((named a).symm.trans eq)
      simp [sampledPrimaryLabel,Finsupp.single_apply,diff,Ne.symm diff] at wrong
    · have wrong := congrArg (fun f : (ℕ⊕ℕ) →₀ ℤ => f (Sum.inl a.val))
        ((named a).symm.trans eq)
      simp [sampledPrimaryLabel,Finsupp.single_apply,diff,Ne.symm diff] at wrong
  obtain ⟨z,hz,touch⟩ := selected_word_common_primary_point site U V Z i cover b alphabet K
    inside priorB priorC l selected
  let m : Fin U.weight.count →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun a => l (index a))
  have read (a) : m a = l (index a) := rfl
  have signed : m.embDomain index = l := by
    ext p
    by_cases yes : ∃ a, index a = p
    · obtain ⟨a,rfl⟩ := yes
      simpa using read a
    · have miss : p ∉ l.support := by
        intro hp
        obtain ⟨a,eq,_⟩ := touch p hp
        exact yes ⟨a,(labels a).symm.trans eq⟩
      have gone : p ∉ (m.embDomain index).support := by
        intro hp
        obtain ⟨a,_,eq⟩ := Finset.mem_map.mp
          (show p ∈ m.support.map index from hp)
        exact yes ⟨a,eq⟩
      exact (Finsupp.notMem_support_iff.mp gone).trans (Finsupp.notMem_support_iff.mp miss).symm
  have support : l.support = m.support.map index := by rw [← signed]; rfl
  refine ⟨z,hz,m,signed,by rw [support,Finset.card_map],?_,?_⟩
  · have bound := (selectedReturnWordSet_spec selected).2.2.1
    rw [support,Finset.sum_map] at bound
    have small : ((i.val+2:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show i.val+2 ≤ 4 by omega)
    exact bound.trans small
  · intro a ha
    obtain ⟨j,eq,atPoint⟩ := touch (index a) (by rw [support]; exact Finset.mem_map.mpr ⟨a,ha,rfl⟩)
    have same : j = a := index.injective ((labels j).symm.trans eq)
    subst j
    exact ⟨labels a,read a,atPoint⟩

#print axioms history_selected_word

end CriticalEmbedding.Feedback.PhysicalBand

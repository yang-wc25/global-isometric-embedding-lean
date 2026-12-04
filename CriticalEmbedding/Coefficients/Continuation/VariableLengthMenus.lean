import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs

/-! The number and names of sites may be known only after a compact cover is
chosen. The countable collection is selected first, across all finite lengths.
The color bound does not bound the number of sites. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold
open scoped ContDiff

/-- Tagging entries of countably many countable menus gives a countable menu
even when the data types at different tags are entirely different. -/
theorem countableTaggedMenus {K : Type*} [Countable K] {A : K → Type*}
    (menu : ∀ k, Set (A k)) (hc : ∀ k, (menu k).Countable) :
    {z : Sigma A | z.2 ∈ menu z.1}.Countable := by
  letI : ∀ k, Countable (menu k) := fun k => (hc k).to_subtype
  let pack : (Σ k, menu k) → Sigma A := fun z => ⟨z.1, z.2.val⟩
  apply (countable_range pack).mono
  rintro ⟨k, a⟩ ha
  let w : Σ k, ↥(menu k) := ⟨k, ⟨a, ha⟩⟩
  exact Set.mem_range.mpr ⟨w, rfl⟩

universe u

/-- Choose one inventory before even the number of sites and their finite name
type are known. After a core family is given, a reindexed array in that same
inventory realizes the smooth masks and all closed-support incidence patterns. -/
theorem existsVariableLengthSiteMenu {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    ∃ menu : Set (Σ k : ℕ, Fin k → M → ℝ), menu.Countable ∧
      (∀ z ∈ menu, ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (z.2 j) ∧
        Set.range (z.2 j) ⊆ Icc 0 1 ∧ HasCompactSupport (z.2 j)) ∧
      ∀ (D : Type u) [Fintype D] (K U : D → Set M),
        (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i) →
        ∃ (k : ℕ) (e : D ≃ Fin k) (f : Fin k → M → ℝ), Sigma.mk k f ∈ menu ∧
          (∀ i, K i ⊆ interior {x | f (e i) x = 1} ∧ tsupport (f (e i)) ⊆ U i ∧
            (K i = ∅ → f (e i) = 0)) ∧
          ∀ s : Finset D, (⋂ i ∈ s, tsupport (f (e i))) = ∅ ↔ (⋂ i ∈ s, K i) = ∅ := by
  classical
  choose C hc hregular hchoice using fun k : ℕ =>
    existsPreselectedIncidenceSiteCutoffs (D := Fin k) (M := M) I
  refine ⟨{z | z.2 ∈ C z.1}, countableTaggedMenus C hc, ?_, ?_⟩
  · rintro ⟨k, f⟩ hf j
    exact hregular k f hf j
  · intro D _ K U hKU
    let k := Fintype.card D
    let e : D ≃ Fin k := Fintype.equivFin D
    let K' : Fin k → Set M := fun j => K (e.symm j)
    let U' : Fin k → Set M := fun j => U (e.symm j)
    obtain ⟨V, f, hf, hV, _, hm, hinc⟩ := hchoice k K' U' (fun j => hKU (e.symm j))
    refine ⟨k, e, f, hf, ?_, ?_⟩
    · intro i
      have h := hm (e i)
      have hout := h.2.1.trans (subset_closure.trans (hV (e i)).2.2.1)
      simpa only [K', U', e.symm_apply_apply] using And.intro h.1 (And.intro hout h.2.2)
    · intro s
      have reindex (A : Fin k → Set M) :
          (⋂ j ∈ s.map e.toEmbedding, A j) = ⋂ i ∈ s, A (e i) := by
        ext x
        constructor
        · intro h
          exact mem_iInter₂.mpr fun i hi =>
            mem_iInter₂.mp h (e i) (Finset.mem_map_of_mem e.toEmbedding hi)
        · intro h
          apply mem_iInter₂.mpr
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
          exact mem_iInter₂.mp h i hi
      have h := hinc (s.map e.toEmbedding)
      rw [reindex, reindex] at h
      simpa only [K', e.symm_apply_apply] using h

#print axioms countableTaggedMenus
#print axioms existsVariableLengthSiteMenu

end CriticalEmbedding.Coefficients.Continuation

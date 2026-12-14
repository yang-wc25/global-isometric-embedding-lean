import CriticalEmbedding.Feedback.ActualPrimaryCover

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Convergence Endpoint
open scoped Classical ContDiff Manifold Topology

variable {n : ℕ} {L M Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)

/-- One index per occupied cell and unsigned primary slot. Both signs
give witnesses of the same proposition on that pair. -/
abbrev registeredFineSlotsUsed :=
  {p : Cut × Fin W.weight.count // ∃ a, mixedGridCell G.labels a = p.1 ∧
    (mixedGridLabel G.labels a = Finsupp.single (Sum.inl p.2.val) (2:ℤ) ∨
      mixedGridLabel G.labels a = -Finsupp.single (Sum.inl p.2.val) (2:ℤ))}

/-- The unsigned used slot is an actually occupied old mode in its cell.
Both signs of the selected word recover the same sampled primary label. -/
theorem registered_used_slot_occupied
    (named : W.label = sampledPrimaryLabel) (room : Cut → Set M)
    (palette : ∀ c, G.palette c = occupiedFeedbackPalette W W W 0 (room c))
    (p : registeredFineSlotsUsed G) : p.val.2 ∈ W.occupiedModes (room p.val.1) := by
  obtain ⟨a,cell,sign⟩ := p.property
  let c := mixedGridCell G.labels a
  let actual := site.withMaterialPhases phase wave
  have chosen : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
      ((0:Fin 3).val+2) (G.body c) (actual.forcing W W W 0 (G.origin c)) :=
    (mixedGridIndex G.labels a).2.property
  have inPal : Sum.inl p.val.2.val ∈ G.palette c :=
    (selectedReturnWordSet_spec chosen).2.1 (by
      rw [Finsupp.mem_support_iff]
      rcases sign with eq | eq <;> rw [eq] <;> simp)
  change Sum.inl p.val.2.val ∈ G.palette (mixedGridCell G.labels a) at inPal
  rw [cell,palette] at inPal
  have letters : Sum.inl p.val.2.val ∈ W.occupiedLetters (room p.val.1) := by
    simpa [occupiedFeedbackPalette] using inPal
  obtain ⟨j,hj,key⟩ := Finset.mem_biUnion.mp letters
  rw [named,sampledPrimaryLabel,Finsupp.support_single _ (one_ne_zero : (1:ℤ) ≠ 0),
    Finset.mem_singleton] at key
  have same : p.val.2 = j := Fin.ext (Sum.inl.inj key)
  simpa only [← same] using hj

/-- A new slot meeting a region comes from one old occupied slot in
the region pulled back through its actual placed cell, and one angle. -/
theorem registered_actual_primary_occupied_subset
    (named : W.label = sampledPrimaryLabel) (room window : Cut → Set M)
    (palette : ∀ c, G.palette c = occupiedFeedbackPalette W W W 0 (room c))
    (R : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slots : ℕ)
    (expand : Fin W.weight.count × Fin slots → Fin R.weight.count)
    (hit : ∀ s, ∀ x ∈ tsupport (R.weight.realField s) ∪ tsupport (R.weight.imagField s),
      ∃ p : registeredFineSlotsUsed G, x ∈ window p.val.1 ∧
        ∃ t : Fin slots, expand (p.val.2,t) = s)
    (A : Set M) :
    R.occupiedModes A ⊆
      ((W.occupiedModes (returnSourceRegion room window A) ×ˢ
        (Finset.univ : Finset (Fin slots))).image expand) := by
  intro s hs
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp hs
  obtain ⟨p,placed,t,eq⟩ := hit s x active
  have old := registered_used_slot_occupied G named room palette p
  obtain ⟨_,y,hy,live⟩ := Finset.mem_filter.mp old
  have pulled : p.val.2 ∈ W.occupiedModes (returnSourceRegion room window A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Or.inr ⟨p.val.1,hy,x,hx,placed⟩,live⟩
  exact Finset.mem_image.mpr
    ⟨(p.val.2,t),Finset.mem_product.mpr ⟨pulled,Finset.mem_univ _⟩,eq⟩

theorem registered_actual_primary_occupied_count
    (named : W.label = sampledPrimaryLabel) (room window : Cut → Set M)
    (palette : ∀ c, G.palette c = occupiedFeedbackPalette W W W 0 (room c))
    (R : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slots : ℕ)
    (expand : Fin W.weight.count × Fin slots → Fin R.weight.count)
    (hit : ∀ s, ∀ x ∈ tsupport (R.weight.realField s) ∪ tsupport (R.weight.imagField s),
      ∃ p : registeredFineSlotsUsed G, x ∈ window p.val.1 ∧
        ∃ t : Fin slots, expand (p.val.2,t) = s)
    (A : Set M) :
    (R.occupiedModes A).card ≤
      (W.occupiedModes (returnSourceRegion room window A)).card * slots := by
  have bound := (Finset.card_le_card
    (registered_actual_primary_occupied_subset G named room window palette R slots expand hit A)).trans
      Finset.card_image_le
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin] using bound

#print axioms registered_used_slot_occupied
#print axioms registered_actual_primary_occupied_subset
#print axioms registered_actual_primary_occupied_count

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

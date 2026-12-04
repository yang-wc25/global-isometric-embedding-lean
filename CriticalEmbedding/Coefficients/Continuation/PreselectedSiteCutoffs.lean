import CriticalEmbedding.Coefficients.Continuation.CountableCutoffLibrary
import CriticalEmbedding.Incidence.SiteCutoffs

/-! Preselect countably many site-mask arrays, then use the actual common
incidence buffers of the site-cover construction at manuscript lines 634–636
and 688–735. The later core choice can depend on the elected raw data. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Function Manifold
open scoped ContDiff

variable {D E H M : Type*} [Fintype D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- One preselected countable menu serves all subsequent compact cores. Each
chosen array is one near its cores, stays in the *same* incidence-preserving
buffers, vanishes identically for empty cores, and preserves all finite
intersection patterns on its actual closed supports. -/
theorem existsPreselectedIncidenceSiteCutoffs :
    ∃ menu : Set (D → M → ℝ), menu.Countable ∧
      (∀ f ∈ menu, ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i) ∧ range (f i) ⊆ Icc 0 1 ∧
        HasCompactSupport (f i)) ∧
      ∀ K U : D → Set M, (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i) →
        ∃ (V : D → Set M) (f : D → M → ℝ), f ∈ menu ∧
          (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ closure (V i) ⊆ U i ∧ (K i = ∅ → V i = ∅)) ∧
          (∀ t : Finset D, (⋂ i ∈ t, closure (V i)) = ∅ ↔ (⋂ i ∈ t, K i) = ∅) ∧
          (∀ i, K i ⊆ interior {x | f i x = 1} ∧ tsupport (f i) ⊆ V i ∧
            (K i = ∅ → f i = 0)) ∧
          ∀ t : Finset D, (⋂ i ∈ t, tsupport (f i)) = ∅ ↔ (⋂ i ∈ t, K i) = ∅ := by
  letI : SecondCountableTopology H := I.secondCountableTopology
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨menu, hc, hs, hselect⟩ := existsCountableNamedMaskLayouts (D := D) (M := M) I
  refine ⟨menu, hc, hs, ?_⟩
  intro K U hKU
  obtain ⟨V, hV, hinc⟩ := CriticalEmbedding.Incidence.exists_material_buffers_preserving_all_incidence
    (H := H) K U (fun i => (hKU i).1) (fun i => (hKU i).2.1) (fun i => (hKU i).2.2)
  obtain ⟨f, hf, hmask, _⟩ :=
    hselect K V (fun i => ⟨(hKU i).1, (hV i).1, (hV i).2.1⟩)
  have hcore (i : D) : K i ⊆ tsupport (f i) := by
    intro x hx
    have hxone : f i x = 1 :=
      interior_subset (s := {y : M | f i y = 1}) ((hmask i).1 hx)
    exact subset_tsupport _ (hxone.trans_ne one_ne_zero)
  have hzero (i : D) (hempty : K i = ∅) : f i = 0 := by
    funext x
    by_contra h
    have hx := (hmask i).2 (subset_tsupport (f i) h)
    rw [(hV i).2.2.2 hempty] at hx
    exact hx
  refine ⟨V, f, hf, hV, hinc, (fun i => ⟨(hmask i).1, (hmask i).2, hzero i⟩), ?_⟩
  intro t
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply eq_empty_iff_forall_notMem.mp hs x
    exact mem_iInter₂.mpr fun i hi => hcore i (mem_iInter₂.mp hx i hi)
  · intro hk
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply eq_empty_iff_forall_notMem.mp ((hinc t).mpr hk) x
    exact mem_iInter₂.mpr fun i hi => subset_closure ((hmask i).2 (mem_iInter₂.mp hx i hi))

/-- For the same preselected array the actual aggregate for an eligible name
detects the marked coefficient, and the number of sites at every mark,
including support boundaries, satisfies the given color bound. -/
theorem existsPreselectedDetectableColoredSites {N C : Type*} [Fintype C] :
    ∃ menu : Set (D → M → ℝ), menu.Countable ∧
      ∀ (K U : D → Set M) (Z : Set M) (target : D → N) (color : D → C) (w : M → N → ℝ),
        (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i) → Z ⊆ ⋃ i, K i →
        (∀ i x, x ∈ K i → w x (target i) ≠ 0) →
        (∀ i j, i ≠ j → color i = color j → Disjoint (K i) (K j)) →
        ∃ f ∈ menu,
          (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i) ∧ K i ⊆ interior {x | f i x = 1} ∧
            tsupport (f i) ⊆ U i) ∧
          (∀ x ∈ Z, ∃ n, w x n * CriticalEmbedding.Incidence.siteAmplitude target f n x ≠ 0) ∧
          ∀ x, (CriticalEmbedding.Incidence.activeSiteNames f x).card ≤ Fintype.card C := by
  obtain ⟨menu, hc, hs, hselect⟩ := existsPreselectedIncidenceSiteCutoffs (D := D) (M := M) I
  refine ⟨menu, hc, ?_⟩
  intro K U Z target color w hKU hcover helig hcolor
  obtain ⟨V, f, hf, hV, _, hmask, hinc⟩ := hselect K U hKU
  have h₀ (i : D) (x : M) : 0 ≤ f i x := ((hs f hf i).2.1 (mem_range_self x)).1
  have h₁ (i : D) (x : M) (hx : x ∈ K i) : f i x = 1 :=
      interior_subset (s := {y : M | f i y = 1}) ((hmask i).1 hx)
  refine ⟨f, hf, (fun i => ⟨(hs f hf i).1, (hmask i).1,
    (hmask i).2.1.trans (subset_closure.trans (hV i).2.2.1)⟩), ?_, ?_⟩
  · exact CriticalEmbedding.Incidence.exists_detectable_siteAmplitude Z K target f w hcover h₀ h₁ helig
  · exact CriticalEmbedding.Incidence.colored_site_tsupport_card_le K f color hcolor (fun t => (hinc t).mpr)

#print axioms existsPreselectedIncidenceSiteCutoffs
#print axioms existsPreselectedDetectableColoredSites

end CriticalEmbedding.Coefficients.Continuation

import CriticalEmbedding.Incidence.SiteCutoffs

/-!
# Common buffers and copy weights from the same incidence data

The distinguished core `K none` is the receiving region. For each copy `c`,
`K (some c)` is the compact set on which that copy must be weak. The absence
of their total intersection is M2 when the copy index has two elements.
One simultaneous buffering first preserves this relation on the closures.
The complements of those same closed bad buffers then cover the entire
buffered receiving region. One smooth partition works for every later
coefficient supported there. This is the actual construction in TeX 681–719,
conditional only on the already selected cores and their incidence relation.
-/

set_option autoImplicit false

open Set Function
open scoped Manifold ContDiff

namespace CriticalEmbedding.Incidence

variable {κ E H M F : Type*} [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The buffers and the copy partition are selected once from the same
compact cores, before quantification over all later smooth coefficients.
Every original finite incidence pattern is retained on the closed buffers.
There is no nonempty-source or nonempty-copy assumption. -/
theorem exists_buffered_common_copy_data
    (K U : Option κ → Set M) (hK : ∀ i, IsCompact (K i))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, K i ⊆ U i)
    (hnoCommon : (⋂ i, K i) = ∅) :
    ∃ V : Option κ → Set M,
      (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ closure (V i) ⊆ U i ∧
        (K i = ∅ → V i = ∅)) ∧
      (∀ f : Finset (Option κ), (⋂ i ∈ f, closure (V i)) = ∅ ↔
        (⋂ i ∈ f, K i) = ∅) ∧
      ∃ χ : SmoothPartitionOfUnity κ I M (closure (V none)),
        (∀ c, tsupport (χ c) ⊆ (closure (V (some c)))ᶜ) ∧
        ∀ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g → support g ⊆ closure (V none) →
          (∀ c, ContMDiff I 𝓘(ℝ, F) ∞ (fun x => χ c x • g x) ∧
            tsupport (fun x => χ c x • g x) ⊆ (closure (V (some c)))ᶜ) ∧
          ∀ x, ∑ c, χ c x • g x = g x := by
  classical
  letI : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨V, hV, hinc⟩ := exists_material_buffers_preserving_all_incidence (H := H)
    K U hK hU hKU
  have hclosedEmpty : (⋂ i, closure (V i)) = ∅ := by
    have h := (hinc Finset.univ).mpr (by simpa using hnoCommon)
    simpa using h
  have hcover : closure (V none) ⊆ ⋃ c, (closure (V (some c)))ᶜ := by
    intro x hx
    by_contra hmiss
    have hall (c : κ) : x ∈ closure (V (some c)) := by
      by_contra hc
      exact hmiss (mem_iUnion.mpr ⟨c, hc⟩)
    apply eq_empty_iff_forall_notMem.mp hclosedEmpty x
    exact mem_iInter.mpr (fun i => Option.rec hx hall i)
  obtain ⟨χ, hχ, hpieces⟩ := exists_common_smooth_copy_partition (I := I) (F := F)
    isClosed_closure (fun c => (closure (V (some c)))ᶜ)
    (fun _ => isClosed_closure.isOpen_compl) hcover
  exact ⟨V, hV, hinc, χ, hχ, hpieces⟩

end CriticalEmbedding.Incidence

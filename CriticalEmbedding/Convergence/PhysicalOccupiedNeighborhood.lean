import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# A common neighbourhood for the actual occupied letters

Each physical weight has finitely many modes. The union of the two
quadrature supports of a mode is closed. Excluding the modes absent at
one point therefore gives one open neighbourhood, independent of the
derivative order, on which no new mode is charged.
-/

noncomputable section
open Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- A single neighbourhood has exactly the modes occupied at its centre.
Closed supports retain boundary modes, and an empty mode family is allowed. -/
theorem MixedPhysicalWeight.exists_open_occupied_modes
    (W : MixedPhysicalWeight κ n M) (x : M) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ W.occupiedModes O = W.occupiedModes {x} := by
  classical
  let body := fun a : Fin W.weight.count =>
    tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
  let O : Set M := ⋂ a : {a : Fin W.weight.count // x ∉ body a}, (body a.1)ᶜ
  have opened : IsOpen O := isOpen_iInter_of_finite
    (fun a => ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl)
  have center : x ∈ O := Set.mem_iInter.mpr (fun a => a.2)
  refine ⟨O, opened, center, Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨_, y, hy, active⟩ := Finset.mem_filter.mp ha
    have hx : x ∈ body a := by
      by_contra absent
      exact (Set.mem_iInter.mp hy ⟨a, absent⟩) active
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hx⟩
  · intro a ha
    obtain ⟨_, y, hy, active⟩ := Finset.mem_filter.mp ha
    have same : y = x := hy
    subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, center, active⟩

/-- The same neighbourhood pays every letter of both quadratures, with
no dependence on the derivative order. -/
theorem MixedPhysicalWeight.exists_open_occupied_letters
    (W : MixedPhysicalWeight κ n M) (x : M) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ W.occupiedLetters O ⊆ W.occupiedLetters {x} := by
  obtain ⟨O, opened, center, same⟩ := W.exists_open_occupied_modes x
  refine ⟨O, opened, center, ?_⟩
  simp only [MixedPhysicalWeight.occupiedLetters, same, Finset.Subset.refl]

/-- The three incoming weights use one neighbourhood and one alphabet.
The second and third weights may already contain returned modes. -/
theorem exists_open_feedback_palette
    (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3) (x : M) :
    let P := occupiedFeedbackPalette U V Z i {x}
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ U.occupiedLetters O ⊆ P ∧
      (1 ≤ i.val → V.occupiedLetters O ⊆ P) ∧
      (2 ≤ i.val → Z.occupiedLetters O ⊆ P) := by
  intro P
  obtain ⟨A, oa, xa, first⟩ := U.exists_open_occupied_letters x
  obtain ⟨B, ob, xb, second⟩ := V.exists_open_occupied_letters x
  obtain ⟨C, oc, xc, third⟩ := Z.exists_open_occupied_letters x
  let O := A ∩ (B ∩ C)
  have ha : O ⊆ A := inter_subset_left
  have hb : O ⊆ B := inter_subset_right.trans inter_subset_left
  have hc : O ⊆ C := inter_subset_right.trans inter_subset_right
  refine ⟨O, oa.inter (ob.inter oc), ⟨xa, xb, xc⟩, ?_, ?_, ?_⟩
  · intro l h
    exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (first (U.occupiedLetters_mono ha h)))))
  · intro hi l h
    unfold P occupiedFeedbackPalette
    rw [if_pos hi]
    exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (second (V.occupiedLetters_mono hb h)))))
  · intro hi l h
    unfold P occupiedFeedbackPalette
    rw [if_pos hi]
    exact Finset.mem_union.mpr (Or.inr (third (Z.occupiedLetters_mono hc h)))

#print axioms MixedPhysicalWeight.exists_open_occupied_modes
#print axioms MixedPhysicalWeight.exists_open_occupied_letters
#print axioms exists_open_feedback_palette

end CriticalEmbedding.Convergence
end

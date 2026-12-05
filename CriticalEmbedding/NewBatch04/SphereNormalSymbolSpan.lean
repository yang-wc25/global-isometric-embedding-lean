module

public import CriticalEmbedding.NewBatch04.SphereCoordinateWords
public import CriticalEmbedding.NewBatch04.SphereCoordinateDensity

/-! The exact linear span and uniform density of mixed sphere coordinate words. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped Pointwise

private theorem sphereCoordinateProducts_eq_normalSymbols (m : ℕ) :
    (Submonoid.closure (Set.range (sphereCoordinate m) ∪ star (Set.range (sphereCoordinate m))) :
      Set C(ComplexUnitSphere m, ℂ)) = Set.range
      (fun p : List (Fin m) × List (Fin m) =>
        star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2) := by
  let s := Set.range (sphereCoordinate m)
  let P := Submonoid.closure (s ∪ star s)
  let R := Set.range (fun p : List (Fin m) × List (Fin m) =>
    star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2)
  change (P : Set C(ComplexUnitSphere m, ℂ)) = R
  ext f
  constructor
  · intro hf
    refine Submonoid.closure_induction (s := s ∪ star s) (motive := fun x _ => x ∈ R)
      ?_ ?_ ?_ hf
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨j, rfl⟩ := hx
        exact ⟨([], [j]), by simp [sphereCoordinateWord]⟩
      · obtain ⟨j, hj⟩ := Set.mem_star.mp hx
        refine ⟨([j], []), ?_⟩
        simpa [sphereCoordinateWord] using (congrArg star hj).trans (star_star x)
    · exact ⟨([], []), by simp [sphereCoordinateWord]⟩
    · rintro _ _ _ _ ⟨⟨b, a⟩, rfl⟩ ⟨⟨d, c⟩, rfl⟩
      refine ⟨(b ++ d, a ++ c), ?_⟩
      simp only [sphereCoordinateWord, List.map_append, List.prod_append, star_mul]
      ac_rfl
  · rintro ⟨⟨b, a⟩, rfl⟩
    have words (l : List (Fin m)) :
        sphereCoordinateWord l ∈ P ∧ star (sphereCoordinateWord l) ∈ P := by
      induction l with
      | nil =>
        change (1 : C(ComplexUnitSphere m, ℂ)) ∈ P ∧ star (1 : C(ComplexUnitSphere m, ℂ)) ∈ P
        exact ⟨P.one_mem, by rw [star_one]; exact P.one_mem⟩
      | cons j l ih =>
        have hj : sphereCoordinate m j ∈ s := ⟨j, rfl⟩
        have hz : sphereCoordinate m j ∈ P := Submonoid.subset_closure (Or.inl hj)
        have hstar : star (sphereCoordinate m j) ∈ P :=
          Submonoid.subset_closure (Or.inr (Set.star_mem_star.mpr hj))
        change sphereCoordinate m j * sphereCoordinateWord l ∈ P ∧
          star (sphereCoordinate m j * sphereCoordinateWord l) ∈ P
        rw [star_mul]
        exact ⟨P.mul_mem hz ih.1, P.mul_mem ih.2 hstar⟩
    exact P.mul_mem (words b).2 (words a).1

theorem sphereCoordinates_adjoin_eq_span_normalSymbols (m : ℕ) :
    (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range
        (fun p : List (Fin m) × List (Fin m) =>
          star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2)) := by
  rw [StarAlgebra.adjoin_eq_span, sphereCoordinateProducts_eq_normalSymbols]

theorem sphereNormalSymbolSpan_dense (m : ℕ) :
    (Submodule.span ℂ (Set.range
      (fun p : List (Fin m) × List (Fin m) =>
        star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2))).topologicalClosure = ⊤ := by
  rw [← sphereCoordinates_adjoin_eq_span_normalSymbols]
  apply SetLike.coe_injective
  exact congrArg (fun A : StarSubalgebra ℂ C(ComplexUnitSphere m, ℂ) =>
    (A : Set C(ComplexUnitSphere m, ℂ))) (sphereCoordinates_starAlgebra_dense m)

end CriticalEmbedding.NewBatch04

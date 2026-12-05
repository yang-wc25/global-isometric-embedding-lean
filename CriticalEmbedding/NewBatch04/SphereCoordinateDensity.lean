module

public import CriticalEmbedding.NewBatch04.PolynomialSphereEvaluation
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The actual sphere coordinates generate a dense complex star algebra. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

/-- Coordinates and their conjugates uniformly generate all continuous sphere symbols. -/
theorem sphereCoordinates_starAlgebra_dense (m : ℕ) :
    (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).topologicalClosure = ⊤ := by
  classical
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro u v huv
  obtain ⟨j, hj⟩ : ∃ j : Fin m, u.val j ≠ v.val j := by
    by_contra! h
    apply huv
    apply Subtype.ext
    apply PiLp.ext
    exact h
  refine ⟨_, ⟨sphereCoordinate m j, ?_, rfl⟩, hj⟩
  exact StarAlgebra.subset_adjoin ℂ (Set.range (sphereCoordinate m)) ⟨j, rfl⟩

end CriticalEmbedding.NewBatch04

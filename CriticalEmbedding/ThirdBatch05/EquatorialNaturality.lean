module

public import CriticalEmbedding.ThirdBatch05.EquatorialRetraction
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public section

/-!
# Equatorial deformation commutes with linear isometries

The height and the norm of the perpendicular component are unchanged
under an isometric linear map, so both inputs to the scalar factor agree.
-/

open scoped InnerProductSpace

namespace CriticalEmbedding.ThirdBatch05

theorem equatorialRetraction_map_linearIsometry
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (t : ℝ) (u a : E) :
    L (equatorialRetraction t u a) =
      equatorialRetraction t (L u) (L a) := by
  have hperp : L (a - ⟪u, a⟫_ℝ • u) = L a - ⟪u, a⟫_ℝ • L u := by
    rw [map_sub, map_smul]
  have hnorm : ‖L a - ⟪u, a⟫_ℝ • L u‖ = ‖a - ⟪u, a⟫_ℝ • u‖ := by
    rw [← hperp, L.norm_map]
  simp only [equatorialRetraction, L.inner_map_map, hnorm, map_add, map_smul, hperp]

end CriticalEmbedding.ThirdBatch05

module

public import CriticalEmbedding.NewBatch01.CoordinateGerm
public import Mathlib.Analysis.Matrix.Normed
public import CriticalEmbedding.NewBatch01.LowRankCone

/-!
# The actual Schur-cone coordinate-germ consumer

All low-rank and ray inputs are produced from the concrete matrix cone. Only the
realized chart and vanishing on its open low-rank neighborhood remain inputs.
-/

public noncomputable section

open Filter Topology

open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {r d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A real affine quadratic cannot vanish on the low-rank cone in a genuine
Schur coordinate neighborhood with an invertible derivative, unless all its
coefficients vanish. The chosen neighborhood can be arbitrarily small. -/
theorem affine_parts_eq_zero_on_schur_coordinate_germ
    (hr : 4 ≤ r)
    (φ : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) → F)
    (A : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ≃L[ℝ] F)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0) (h0 : φ 0 = 0)
    (U : Set (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)))
    (hU : IsOpen U) (hU0 : (0 : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ∈ U)
    (c : ℝ) (L : F →L[ℝ] ℝ) (Q : QuadraticForm ℝ F)
    (hz : ∀ v ∈ U, v ∈ schurCone r d → c + L (φ v) + Q (φ v) = 0) :
    c = 0 ∧ L = 0 ∧ Q = 0 := by
  refine affine_parts_eq_zero_of_coordinate_rays (schurBasis r d) (schurCone r d)
    (zero_mem_schurCone r d) ?_ ?_ φ A hφ h0 c L Q
    (continuous_quadratic_of_finiteDimensional Q) ?_
  · intro i
    simpa using schurBasis_pair_mem_schurCone hr i i 1 0
  · intro i j
    simpa using schurBasis_pair_mem_schurCone hr i j 1 1
  · intro v hv
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have hct : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      have hca : ContinuousAt (fun t : ℝ => t • v) 0 := hct.continuousAt
      simpa only [zero_smul] using hca.tendsto
    filter_upwards [ht (hU.mem_nhds hU0)] with t htv
    exact hz (t • v) htv (smul_mem_schurCone hv t)

end CriticalEmbedding.NewBatch01

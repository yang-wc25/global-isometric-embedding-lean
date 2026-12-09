import CriticalEmbedding.Foundations.Phase1.StressGeometry
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.NewBatch05.AngleAtlas
import GlobalEmbedding.Paper.FreeFiniteProductManifold
import CriticalEmbedding.Coefficients.RewrittenRowBudget

/-!
# Shared scoped instances for native coefficient and shape modules

Consolidates the recurring `SymmetricSquare`, `Real.Angle`, `Fin p → Real.Angle`,
and `stressBundleCore` fiber instances that were previously duplicated as
`private local instance` declarations across 220–290 `Coefficients/` files.

Use `open scoped CriticalEmbedding.Coefficients.NativeShapePrelude` to bring
all of them into scope without re-proving them per file.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeShapePrelude

open Set Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open Stress Incidence.OldRows CriticalEmbedding.Phase1
open scoped Classical Topology InnerProductSpace TensorProduct Bundle ContDiff

attribute [scoped instance]
  squareSemi squareTopology squareAddMonoid squareNS squareModule
  CriticalEmbedding.NewBatch05.realAngleChartedSpace
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

scoped instance relClosed {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

scoped instance sqNorm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _

scoped instance compactAngle : CompactSpace Real.Angle := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

scoped instance oldNorm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))

scoped instance oldSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

scoped instance oldFinite {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

scoped instance sprayTorusChart (p : ℕ) :
    ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

end CriticalEmbedding.Coefficients.NativeShapePrelude

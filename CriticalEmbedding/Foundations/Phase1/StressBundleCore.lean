import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapComposition
import GlobalEmbedding.Paper.SymmetricSquareMapIdentity
import GlobalEmbedding.Paper.SymmetricSquareMapProduct
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The symmetric square of the tangent bundle core

For TeX 25, 29–35 and 772–775, the contravariant stress fiber is the binary
symmetric square of the actual tangent space. The charts below apply the
symmetric-square functor to the existing tangent changes of coordinates.
The norm on the model fiber is the finite-dimensional Hilbert tensor quotient
norm. The orthogonality in TeX 1939 and 2514–2527 additionally uses a chosen
smooth fiber metric.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff TensorProduct
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance squareRelationsClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

section Core

variable {E B ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B]

/-- The symmetric-square core has the same chart domains and index at each
point. Its transition operator sends both tensor factors through the given
transition operator. -/
def symmetricSquareCore (Z : VectorBundleCore ℝ B E ι) :
    VectorBundleCore ℝ B (SymmetricSquare E) ι where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := symmetricSquareMapL (Z.coordChange i j x)
  coordChange_self i x hx q := by
    have hId : Z.coordChange i i x = ContinuousLinearMap.id ℝ E := by
      ext v
      exact Z.coordChange_self i x hx v
    simp only [symmetricSquareMapL_apply, hId, symmetricSquareMap_id]
  continuousOn_coordChange i j :=
    (smooth_symmetric_square_transport (E := E) (F := E) (n := ∞)).continuous.comp_continuousOn
      (Z.continuousOn_coordChange i j)
  coordChange_comp i j k x hx q := by
    simp only [symmetricSquareMapL_apply, symmetricSquareMap_comp,
      Z.coordChange_linear_comp i j k x hx]

/-- Smoothness is preserved to the same order in every transition chart. -/
theorem symmetricSquareCore_isContMDiff {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] [ChartedSpace HB B] (IB : ModelWithCorners ℝ EB HB)
    (Z : VectorBundleCore ℝ B E ι) {k : ℕ∞ω} [Z.IsContMDiff IB k] :
    (symmetricSquareCore Z).IsContMDiff IB k where
  contMDiffOn_coordChange i j :=
    (smooth_symmetric_square_transport (E := E) (F := E) (n := k)).contMDiff.comp_contMDiffOn
      (Z.contMDiffOn_coordChange IB i j)

end Core

section Tangent

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The stress core inherits the full tangent atlas, including its preferred
index at each point. -/
abbrev stressBundleCore : VectorBundleCore ℝ M (SymmetricSquare E) (atlas H M) :=
  symmetricSquareCore (tangentBundleCore I M)

theorem stressBundleCore_isContMDiff : (stressBundleCore I M).IsContMDiff I ∞ := by
  have : IsManifold I (∞ + 1) M := ‹IsManifold I ∞ M›
  let : (tangentBundleCore I M).IsContMDiff I ∞ := tangentBundleCore.isContMDiff
  exact symmetricSquareCore_isContMDiff I (tangentBundleCore I M)

/-- Mathlib represents each tangent fiber by a copy of its model at the point.
The inherited algebraic operations identify the stress core fiber with the
symmetric square of that tangent fiber. The chart formula below records the
geometric coordinate changes on this carrier. -/
def stressFiberEquiv (x : M) :
    (stressBundleCore I M).Fiber x ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x) :=
  LinearEquiv.refl ℝ _

/-- In a tangent chart, the chart of a pure stress acts by the actual tangent
chart in both slots. This is the formula on its chart domain. -/
theorem stressBundleCore_localTriv_product (i : atlas H M) (x : M) (v w : TangentSpace I x) :
    ((stressBundleCore I M).localTriv i
      ⟨x, (stressFiberEquiv I M x).symm (symmetricSquareProduct (TangentSpace I x) v w)⟩).2 =
      symmetricSquareProduct E (((tangentBundleCore I M).localTriv i ⟨x, v⟩).2)
        (((tangentBundleCore I M).localTriv i ⟨x, w⟩).2) := by
  exact symmetricSquareMapL_product ((tangentBundleCore I M).coordChange
    ((tangentBundleCore I M).indexAt x) i x) (show E from v) (show E from w)

end Tangent

end CriticalEmbedding.Phase1

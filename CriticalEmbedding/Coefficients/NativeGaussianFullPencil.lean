import CriticalEmbedding.Coefficients.NativeFullShapePencilReadings

noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open scoped Classical BigOperators ContDiff Topology TensorProduct InnerProductSpace Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


local notation "Cov" => (Model →L[ℝ] ℝ)
variable {«S» : Type*} [NormedAddCommGroup «S»] [InnerProductSpace ℝ «S»] [FiniteDimensional ℝ «S»]

/-- Covectors at an actual material point in any terminal chart. -/
def originalChartCotangentEquiv {c x : M} (hx : x∈(extChartAt IM c).source) :
    StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] Cov :=
  let E := (chart_tangent_equiv hx).choose
  { toFun := fun u => u.comp E.symm.toContinuousLinearMap
    invFun := fun u => u.comp E.toContinuousLinearMap
    left_inv := fun u => ContinuousLinearMap.ext fun a => congrArg u (E.symm_apply_apply a)
    right_inv := fun u => ContinuousLinearMap.ext fun a => congrArg u (E.apply_symm_apply a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem original_polar_ext (j : «S» ≃ₗ[ℝ] SymmetricSquare Model) {c x : M}
    (hx : x∈(extChartAt IM c).source) {Q R : Old x}
    (same : ∀ u : StrongDual ℝ (TangentSpace IM x),pencilPolarRow x u u Q=pencilPolarRow x u u R) :
    Q=R := by
  apply (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).1
  apply DFunLike.ext
  intro u
  exact (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M x) Q u).symm.trans
    ((same u).trans (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M x) R u))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

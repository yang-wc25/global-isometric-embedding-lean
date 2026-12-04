import CriticalEmbedding.Foundations.Phase1.StressGeometry

/-! # The Riesz dual of the given metric on the stress bundle -/

noncomputable section

open Bundle Manifold
open scoped ContDiff TensorProduct Topology
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance dualStressRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance dualStressSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

private local instance dualStressModelNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance dualStressModelSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance dualStressModelFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private local instance stressDualBundleSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

/-- The dual Riemannian metric on the stress bundle for the original tangent metric. -/
def stressDualRiemannianMetric :
    ContMDiffRiemannianMetric I ∞ (StrongDual ℝ (SymmetricSquare E))
      (fun x => StrongDual ℝ ((stressBundleCore I M).Fiber x)) where
  inner := stressDualMetricCLM g
  symm x f h := by
    obtain ⟨q, rfl⟩ := (stressMetricFlat g x).surjective f
    obtain ⟨r, rfl⟩ := (stressMetricFlat g x).surjective h
    simp only [stressDualMetricCLM_flat]
    exact stressMetricForm_symm g x q r
  pos x f hf := by
    obtain ⟨q, rfl⟩ := (stressMetricFlat g x).surjective f
    rw [stressDualMetricCLM_flat]
    exact stressMetricForm_pos g x q ((stressMetricFlat g x).map_ne_zero_iff.mp hf)
  isVonNBounded x := by
    refine ((stressMetricForm_isVonNBounded g x).image (stressMetricFlat g x).toContinuousLinearMap).subset ?_
    intro f hf
    obtain ⟨q, rfl⟩ := (stressMetricFlat g x).surjective f
    refine ⟨q, ?_, rfl⟩
    change stressDualMetricCLM g x (stressMetricFlat g x q) (stressMetricFlat g x q) < 1 at hf
    change stressMetricForm g x q q < 1
    simpa only [stressDualMetricCLM_flat] using hf
  contMDiff := by
    let C := stressBundleCore I M
    let D := fun x => StrongDual ℝ (C.Fiber x)
    let V := SymmetricSquare E
    have sharp := contMDiff_stressMetricSharp g
    intro x₀
    let d := trivializationAt (StrongDual ℝ V) D x₀
    have hx : x₀ ∈ d.baseSet := mem_baseSet_trivializationAt _ _ x₀
    apply contMDiffAt_bilinear_bundle_of_chart_evaluations (V := StrongDual ℝ V) (F := D)
      (stressDualMetricCLM g) x₀
    intro v w
    have hv := contMDiffAt_inverse_frame_vector (IB := I) (k := ∞) d hx v
    have hw := contMDiffAt_inverse_frame_vector (IB := I) (k := ∞) d hx w
    apply (contMDiffAt_dualPairing_of_sharp (F := V) (U := C.Fiber) (sharp x₀) hv hw).congr_of_eventuallyEq
    filter_upwards [d.open_baseSet.mem_nhds hx] with y hy
    change (d.symm y v) ((stressMetricFlat g y).symm (d.symm y w)) =
      (d.symmL ℝ y v) ((stressMetricFlat g y).symm (d.symmL ℝ y w))
    simp only [d.symmL_apply hy]

@[simp] theorem stressDualRiemannianMetric_inner_flat (x : M)
    (q r : (stressBundleCore I M).Fiber x) :
    (stressDualRiemannianMetric g).inner x (stressMetricFlat g x q) (stressMetricFlat g x r) =
      (stressRiemannianMetric g).inner x q r :=
  stressDualMetricCLM_flat g x q r

end CriticalEmbedding.Phase1

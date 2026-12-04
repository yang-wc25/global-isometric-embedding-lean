import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.Foundations.Phase1.StressMetric

/-!
# Physical readings at a material point for the prescribed tangent metric

Both marked arguments are covectors on the actual tangent fiber. Their
contraction uses the contravariant symmetric tensor. The independently supplied
metric enters only through the stress Riesz map used to compute the row
coefficient. The base variable of a local derivative parametrizes actual rows
and their kernel sections in a fixed fiber representation at the material mark.
-/

noncomputable section
open Bundle Manifold Filter GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped ContDiff TensorProduct Topology

namespace CriticalEmbedding.Phase1

/-- For a nonzero marked covector, the full symmetric mixed reading detects
the second covector. Test first on a square and then on all products with its
first factor fixed. -/
theorem mixedStressCovector_eq_zero_iff {S V : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ b : StrongDual ℝ V) (hξ : ξ ≠ 0) :
    mixedStressCovector j ξ b = 0 ↔ b = 0 := by
  constructor
  · intro hb
    obtain ⟨z, hz⟩ : ∃ z : V, ξ z ≠ 0 := by
      by_contra! hz
      apply hξ
      ext z
      exact hz z
    have hvw (v w : V) : b v * ξ w + b w * ξ v = 0 := by
      have h := congrArg (fun L : StrongDual ℝ S ↦ L (j.symm (symmetricSquareProduct V v w))) hb
      change ξ (contractionKernelCovectorEval (j (j.symm (symmetricSquareProduct V v w))) b) = 0 at h
      simp only [LinearEquiv.apply_symm_apply, contractionKernelCovectorEval_apply,
        contractionKernelQuotientMap_product, map_smul, map_add, smul_eq_mul] at h
      change (1 / 2 : ℝ) * (b v * ξ w + b w * ξ v) = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hbz : b z = 0 := by
      have h := hvw z z
      have hp : b z * ξ z = 0 := by linarith
      exact (mul_eq_zero.mp hp).resolve_right hz
    ext v
    have h := hvw z v
    rw [hbz, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hz
  · rintro rfl
    ext q
    change ξ (contractionKernelCovectorEval (j q) 0) = 0
    rw [map_zero, map_zero]

section NormedLift

variable {S V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private def normedPhysicalLift (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W) (ξ : StrongDual ℝ V) :
    (normedMixedStressPencil j B ξ).ker →L[ℝ] StrongDual ℝ W :=
  let L : StrongDual ℝ V →L[ℝ] StrongDual ℝ S :=
    ((ContinuousLinearMap.compL ℝ S V ℝ) ξ).comp (contractionKernelCovectorOperator j.toLinearMap)
  (ContinuousLinearMap.precomp ℝ (metricRowRightInverse H B)).comp
    (L.comp (normedMixedStressPencil j B ξ).ker.subtypeL)

private theorem normedPhysicalLift_injective (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (B : S →L[ℝ] W) (hs : Function.Surjective B) (ξ : StrongDual ℝ V) (hξ : ξ ≠ 0) :
    Function.Injective (normedPhysicalLift j H B ξ) := by
  intro b c he
  have hrepr (d : (normedMixedStressPencil j B ξ).ker) :
      (normedPhysicalLift j H B ξ d).comp B = mixedStressCovector j ξ d.val :=
    (mixedStressCovector_coefficient_iff j B hs H hH ξ d.val d.property _).mpr rfl
  have heq : mixedStressCovector j ξ b.val = mixedStressCovector j ξ c.val :=
    (hrepr b).symm.trans ((congrArg (fun e : StrongDual ℝ W ↦ e.comp B) he).trans (hrepr c))
  have hz : mixedStressCovector j ξ (b.val - c.val) = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    change ξ (contractionKernelCovectorEval (j q) (b.val - c.val)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact congrArg (fun l : StrongDual ℝ S ↦ l q) heq
  apply Subtype.ext
  exact sub_eq_zero.mp ((mixedStressCovector_eq_zero_iff j ξ (b.val - c.val) hξ).mp hz)

end NormedLift

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance physicalRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance physicalSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance physicalTangentNormed (m : M) : NormedAddCommGroup (TangentSpace I m) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance physicalTangentSpace (m : M) : NormedSpace ℝ (TangentSpace I m) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance physicalTangentFinite (m : M) : FiniteDimensional ℝ (TangentSpace I m) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private local instance physicalStressNormed (m : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance physicalStressSpace (m : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance physicalStressFinite (m : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber m) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (m : M)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "C" => VectorBundleCore.Fiber (stressBundleCore I M)

/-- The canonical physical coefficient on the row target at the mark. -/
def stressPhysicalCoefficient (B : C m →L[ℝ] W) (ξ b : StrongDual ℝ (TangentSpace I m)) :
    StrongDual ℝ W :=
  metricRowCoefficient (stressMetricFlat g m) B (mixedStressCovector (stressFiberEquiv I M m) ξ b)

/-- The coefficient for the prescribed metric is characterized by representing
the actual mixed covector on every stress. -/
theorem stressPhysicalCoefficient_iff (B : C m →L[ℝ] W) (hs : Function.Surjective B)
    (ξ b : StrongDual ℝ (TangentSpace I m))
    (hb : b ∈ (normedMixedStressPencil (stressFiberEquiv I M m) B ξ).ker) (e : StrongDual ℝ W) :
    e.comp B = mixedStressCovector (stressFiberEquiv I M m) ξ b ↔
      e = stressPhysicalCoefficient g m B ξ b :=
  mixedStressCovector_coefficient_iff (stressFiberEquiv I M m) B hs
    (stressMetricFlat g m) (stressMetricForm_pos g m) ξ b hb e

/-- Every differentiable local kernel continuation has the marked reading
determined by the stress metric induced by the original tangent metric. -/
theorem stressPhysicalCoefficient_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → C m →L[ℝ] W) (Q : X → C m) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0) (hs : Function.Surjective (B x))
    (ξ b : StrongDual ℝ (TangentSpace I m))
    (hb : b ∈ (normedMixedStressPencil (stressFiberEquiv I M m) (B x) ξ).ker) (k : X) :
    -ξ (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (stressFiberEquiv I M m (Q y))) x) k) b) =
      stressPhysicalCoefficient g m (B x) ξ b (fderiv ℝ B x k (Q x)) :=
  metricRowCoefficient_mixedStress_derivative (stressFiberEquiv I M m) B Q hB hQ hzero hs
    (stressMetricFlat g m) (stressMetricForm_pos g m) ξ b hb k

/-- The full physical coefficient is a continuous linear function of the
right-kernel covector. The row target carries its original strong dual. -/
def stressPhysicalLift (B : C m →L[ℝ] W) (ξ : StrongDual ℝ (TangentSpace I m)) :
    (normedMixedStressPencil (stressFiberEquiv I M m) B ξ).ker →L[ℝ] StrongDual ℝ W :=
  normedPhysicalLift (stressFiberEquiv I M m) (stressMetricFlat g m) B ξ

@[simp] theorem stressPhysicalLift_apply (B : C m →L[ℝ] W) (ξ : StrongDual ℝ (TangentSpace I m))
    (b : (normedMixedStressPencil (stressFiberEquiv I M m) B ξ).ker) :
    stressPhysicalLift g m B ξ b = stressPhysicalCoefficient g m B ξ b.val := rfl

/-- If the marked covector is nonzero, every independent pair of right
directions remains independent in the full row dual. This uses the actual
surjective row at the mark and makes no assertion about limiting weak rows. -/
theorem stressPhysicalLift_injective (B : C m →L[ℝ] W) (hs : Function.Surjective B)
    (ξ : StrongDual ℝ (TangentSpace I m)) (hξ : ξ ≠ 0) :
    Function.Injective (stressPhysicalLift g m B ξ) :=
  normedPhysicalLift_injective (stressFiberEquiv I M m) (stressMetricFlat g m)
    (stressMetricForm_pos g m) B hs ξ hξ

end CriticalEmbedding.Phase1

import CriticalEmbedding.Foundations.Phase1.StressGeometry
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import GlobalEmbedding.Paper.UpgradeLocalTrueFormCoefficients

/-!
# The actual second fundamental form on the stress bundle

This is a bridge from the pinned upstream normal-valued true second form to
the nontrivial stress core. Its ambient-valued Hom section is proved smooth;
surjectivity of any selected row family is a separate geometric obligation.
The source in the fixed paper is TeX 29--35 and 2523--2527.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff TensorProduct Topology
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance trueFormRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance trueFormSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance trueFormFiberNormed (x : M) :
    NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance trueFormFiberSpace (x : M) :
    NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance trueFormFiberFinite (x : M) :
    FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

/-- The actual inverse core chart is the algebraic symmetric-square map of
the tangent inverse chart, on every tensor and on the original chart domain. -/
theorem stressInverseChart_eq_symmetricSquareLinearMap (x₀ x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (q : SymmetricSquare E) :
    stressFiberEquiv I M x
      ((trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀).symmL ℝ x q) =
    symmetricSquareLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap q := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    induction a using TensorProduct.inductionOn with
    | tmul u v =>
      change stressFiberEquiv I M x
        ((trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀).symmL ℝ x
          (symmetricSquareProduct E u v)) =
        symmetricSquareLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap
          (symmetricSquareProduct E u v)
      rw [stressBundleCore_trivializationAt_symmL_product x₀ x hx,
        LinearEquiv.apply_symm_apply, symmetricSquareLinearMap_product]
      rfl
    | add a b ha hb =>
      change stressFiberEquiv I M x
        ((trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀).symmL ℝ x
          (symmetricSquareQuotient E (a + b))) =
        symmetricSquareLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap
          (symmetricSquareQuotient E (a + b))
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb

variable [BoundarylessManifold I M] {N : ℕ}
  (F : M → EuclideanSpace ℝ (Fin N))
  (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)

/-- The codomain is the actual normal-space subtype, before choosing any
normal-bundle charts or asserting rank of the second form. -/
def stressTrueSecondFormNormal (x : M) :
    (stressBundleCore I M).Fiber x →L[ℝ] normalSpace (I := I) F x :=
  LinearMap.toContinuousLinearMap ((trueSecondForm F hF x).comp (stressFiberEquiv I M x).toLinearMap)

/-- The original normal-valued second form, included into its actual ambient
Euclidean space and continuousized in the existing stress-core topology. -/
def stressTrueSecondFormAmbient (x : M) :
    (stressBundleCore I M).Fiber x →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap ((normalSpace (I := I) F x).subtype.comp
    ((trueSecondForm F hF x).comp (stressFiberEquiv I M x).toLinearMap))

@[simp] theorem stressTrueSecondFormAmbient_apply (x : M) (q : (stressBundleCore I M).Fiber x) :
    stressTrueSecondFormAmbient F hF x q =
      (trueSecondForm F hF x (stressFiberEquiv I M x q) : EuclideanSpace ℝ (Fin N)) := rfl

theorem stressTrueSecondFormAmbient_mem_normal (x : M) (q : (stressBundleCore I M).Fiber x) :
    stressTrueSecondFormAmbient F hF x q ∈ normalSpace (I := I) F x :=
  (trueSecondForm F hF x (stressFiberEquiv I M x q)).property

/-- Inclusion into the ambient space does not alter the actual stress kernel.
In particular, ambient-valued smoothness does not assert ambient surjectivity. -/
theorem stressTrueSecondFormAmbient_ker (x : M) :
    (stressTrueSecondFormAmbient F hF x).ker = (stressTrueSecondFormNormal F hF x).ker := by
  ext q
  change ((stressTrueSecondFormNormal F hF x q : normalSpace (I := I) F x) :
    EuclideanSpace ℝ (Fin N)) = 0 ↔ stressTrueSecondFormNormal F hF x q = 0
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]
    rfl

/-- Smoothness belongs to the entire actual Hom-bundle section, with no chosen
global tangent or normal frame. Injectivity is that of the same map `F`. -/
theorem contMDiff_stressTrueSecondFormAmbient
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F x)) :
    ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] EuclideanSpace ℝ (Fin N))) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] EuclideanSpace ℝ (Fin N))
        x (stressTrueSecondFormAmbient F hF x)) := by
  intro x₀
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (manifold_finite_operator_smooth_iff _ x₀).mpr
  intro q
  have h := (upgrade_true_form_fixed_tensor_smooth F hF himm x₀ q).contMDiffAt
    ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, stressTrueSecondFormAmbient_apply,
    stressInverseChart_eq_symmetricSquareLinearMap x₀ x hx]

end CriticalEmbedding.Phase1

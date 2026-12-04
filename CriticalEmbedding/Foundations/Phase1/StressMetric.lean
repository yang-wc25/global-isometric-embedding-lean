import CriticalEmbedding.Foundations.Phase1.StressBundleCore
import Mathlib.Geometry.Manifold.Algebra.Structures
import GlobalEmbedding.Paper.SymmetricSquareHilbertPairing
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The metric induced by the prescribed tangent metric on stress fibers

The fiber form is the real Hilbert symmetric-square form, transported to the
stress core by `stressFiberEquiv`. Its continuity uses the original finite-
dimensional core fiber topology. Its dual is defined by the resulting Riesz
identification. The smooth scalar formula evaluates the form on pairs of
products of smooth tangent sections (TeX 25 and 29–35).
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff TensorProduct
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance stressMetricRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance stressMetricSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

private local instance stressModelNormed (x : M) :
    NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance stressModelSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance stressModelFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private def tangentStressMetricForm (x : M) :
    LinearMap.BilinForm ℝ (SymmetricSquare (TangentSpace I x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact innerₗ (SymmetricSquare (TangentSpace I x))

/-- The given `g` induces a positive symmetric bilinear form on each stress core fiber. -/
def stressMetricForm (x : M) : LinearMap.BilinForm ℝ ((stressBundleCore I M).Fiber x) :=
  (tangentStressMetricForm g x).comp (stressFiberEquiv I M x).toLinearMap
    (stressFiberEquiv I M x).toLinearMap

theorem stressMetricForm_symm (x : M) (q r : (stressBundleCore I M).Fiber x) :
    stressMetricForm g x q r = stressMetricForm g x r q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact real_inner_comm ((stressFiberEquiv I M x) r) ((stressFiberEquiv I M x) q)

theorem stressMetricForm_pos (x : M) (q : (stressBundleCore I M).Fiber x) (hq : q ≠ 0) :
    0 < stressMetricForm g x q q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact real_inner_self_pos.mpr ((stressFiberEquiv I M x).map_ne_zero_iff.mpr hq)

/-- Pure products have the normalized two-term formula with the actual `g` in all four slots. -/
theorem stressMetricForm_product (x : M) (u v w z : TangentSpace I x) :
    stressMetricForm g x ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ u v))
        ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ w z)) =
      (1 / 2 : ℝ) * (g.inner x u w * g.inner x v z + g.inner x u z * g.inner x v w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact symmetricSquare_inner_product_product u v w z

/-- Continuous in the core topology by finite dimensionality in both arguments. -/
def stressMetricCLM (x : M) :
    (stressBundleCore I M).Fiber x →L[ℝ] (stressBundleCore I M).Fiber x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (stressMetricForm g x))

@[simp] theorem stressMetricCLM_apply (x : M) (q r : (stressBundleCore I M).Fiber x) :
    stressMetricCLM g x q r = stressMetricForm g x q r := rfl

/-- The `g`-unit ball is bounded in the original topology of the core fiber. -/
theorem stressMetricForm_isVonNBounded (x : M) :
    Bornology.IsVonNBounded ℝ {q : (stressBundleCore I M).Fiber x | stressMetricForm g x q q < 1} := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e : (stressBundleCore I M).Fiber x ≃L[ℝ] SymmetricSquare (TangentSpace I x) :=
    (stressFiberEquiv I M x).toContinuousLinearEquiv
  refine ((NormedSpace.isVonNBounded_ball ℝ (SymmetricSquare (TangentSpace I x)) 1).image
    e.symm.toContinuousLinearMap).subset ?_
  intro q hq
  refine ⟨e q, ?_, e.symm_apply_apply q⟩
  rw [Metric.mem_ball, dist_zero_right]
  change inner ℝ (e q) (e q) < 1 at hq
  rw [real_inner_self_eq_norm_sq] at hq
  nlinarith [sq_nonneg (‖e q‖ - 1)]

theorem stressMetricForm_nondegenerate (x : M) : (stressMetricForm g x).Nondegenerate := by
  constructor <;> intro q hq <;> by_contra h
  all_goals exact (ne_of_gt (stressMetricForm_pos g x q h)) (hq q)

/-- The Riesz identification for the chosen stress metric, on the algebraic dual. -/
def stressMetricRiesz (x : M) : (stressBundleCore I M).Fiber x ≃ₗ[ℝ]
    Module.Dual ℝ ((stressBundleCore I M).Fiber x) :=
  (stressMetricForm g x).toDual (stressMetricForm_nondegenerate g x)

@[simp] theorem stressMetricRiesz_apply (x : M) (q r : (stressBundleCore I M).Fiber x) :
    stressMetricRiesz g x q r = stressMetricForm g x q r := rfl

/-- Transporting `g`'s stress metric through Riesz gives the chosen metric on dual stresses. -/
def stressDualMetricForm (x : M) : LinearMap.BilinForm ℝ (Module.Dual ℝ ((stressBundleCore I M).Fiber x)) :=
  (stressMetricForm g x).comp (stressMetricRiesz g x).symm.toLinearMap
    (stressMetricRiesz g x).symm.toLinearMap

@[simp] theorem stressDualMetricForm_riesz (x : M) (q r : (stressBundleCore I M).Fiber x) :
    stressDualMetricForm g x (stressMetricRiesz g x q) (stressMetricRiesz g x r) =
      stressMetricForm g x q r := by
  simp [stressDualMetricForm, LinearMap.BilinForm.comp_apply]

theorem stressDualMetricForm_pos (x : M) (f : Module.Dual ℝ ((stressBundleCore I M).Fiber x))
    (hf : f ≠ 0) : 0 < stressDualMetricForm g x f f := by
  obtain ⟨q, rfl⟩ := (stressMetricRiesz g x).surjective f
  rw [stressDualMetricForm_riesz]
  exact stressMetricForm_pos g x q ((stressMetricRiesz g x).map_ne_zero_iff.mp hf)

/-- Riesz equivalence with the strong dual, for the topologies on the actual core fibers. -/
def stressMetricFlat (x : M) : (stressBundleCore I M).Fiber x ≃L[ℝ]
    StrongDual ℝ ((stressBundleCore I M).Fiber x) :=
  ((stressMetricRiesz g x).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem stressMetricFlat_toContinuousLinearMap (x : M) :
    (stressMetricFlat g x).toContinuousLinearMap = stressMetricCLM g x := by
  ext q r
  rfl

/-- The dual metric on pairs of continuous stress covectors is `f (sharp h)`. -/
def stressDualMetricCLM (x : M) : StrongDual ℝ ((stressBundleCore I M).Fiber x) →L[ℝ]
    StrongDual ℝ ((stressBundleCore I M).Fiber x) →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ (stressMetricFlat g x).symm.toContinuousLinearMap

theorem stressDualMetricCLM_apply (x : M) (f h : StrongDual ℝ ((stressBundleCore I M).Fiber x)) :
    stressDualMetricCLM g x f h = stressDualMetricForm g x f.toLinearMap h.toLinearMap := by
  change f ((stressMetricRiesz g x).symm h.toLinearMap) =
    (stressMetricRiesz g x) ((stressMetricRiesz g x).symm f.toLinearMap)
      ((stressMetricRiesz g x).symm h.toLinearMap)
  rw [LinearEquiv.apply_symm_apply]
  rfl

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In fixed coordinates the dual metric is evaluation after the inverse Riesz map. -/
def dualMetricInCoordinates (A : V →L[ℝ] StrongDual ℝ V) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ A.inverse

/-- A change of frame transports covectors by precomposition with the inverse frame change.
The resulting dual pairing is invariant under this action for every continuous linear frame. -/
theorem dualMetricInCoordinates_change {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (A : V ≃L[ℝ] StrongDual ℝ V) (f h : StrongDual ℝ V) :
    let d := e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    dualMetricInCoordinates ((e.symm.trans A).trans d).toContinuousLinearMap (d f) (d h) =
      dualMetricInCoordinates A.toContinuousLinearMap f h := by
  dsimp only
  simp only [dualMetricInCoordinates, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply]

end Coordinates

section BundleInverse

open scoped Topology

variable {B EB HB F G : Type*} {U W : B → Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [∀ b, AddCommGroup (U b)] [∀ b, Module ℝ (U b)] [∀ b, TopologicalSpace (U b)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [∀ b, IsTopologicalAddGroup (U b)] [∀ b, ContinuousSMul ℝ (U b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] [∀ b, TopologicalSpace (W b)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]

/-- Inversion of any smooth section of fiberwise continuous linear equivalences is smooth
in the reverse Hom bundle. The proof uses the original independent bundle charts. -/
theorem contMDiff_bundle_inverse {k : ℕ∞ω} (A : (x : B) → U x ≃L[ℝ] W x)
    (h : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] G)) k (fun x =>
      TotalSpace.mk' (F →L[ℝ] G) x (A x).toContinuousLinearMap)) :
    ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] F)) k (fun x =>
      TotalSpace.mk' (G →L[ℝ] F) x (A x).symm.toContinuousLinearMap) := by
  intro x
  let e := trivializationAt F U x
  let d := trivializationAt G W x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F U x
  have hd : x ∈ d.baseSet := mem_baseSet_trivializationAt G W x
  let a (y : B) := ContinuousLinearMap.inCoordinates F U G W x y x y (A y).toContinuousLinearMap
  have ha (y : B) (hy : y ∈ e.baseSet) (hy' : y ∈ d.baseSet) :
      a y = (((e.continuousLinearEquivAt ℝ y hy).symm.trans (A y)).trans
        (d.continuousLinearEquivAt ℝ y hy')).toContinuousLinearMap := by
    exact ContinuousLinearMap.inCoordinates_eq hy hy'
  have hs : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] G) k a x :=
    ((contMDiffAt_hom_bundle _).mp (h x)).2
  have hi : (a x).IsInvertible := ⟨_, (ha x he hd).symm⟩
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (hi.contDiffAt_map_inverse.contMDiffAt.comp x hs).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he, d.open_baseSet.mem_nhds hd] with y hy hy'
  change ContinuousLinearMap.inCoordinates G W F U x y x y (A y).symm.toContinuousLinearMap = (a y).inverse
  rw [ha y hy hy', ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inCoordinates_eq hy' hy]
  rfl

end BundleInverse

section DualSections

open scoped Topology

variable {B EB HB F : Type*} {U : B → Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, AddCommGroup (U b)] [∀ b, Module ℝ (U b)] [∀ b, TopologicalSpace (U b)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [∀ b, IsTopologicalAddGroup (U b)] [∀ b, ContinuousSMul ℝ (U b)]

/-- Evaluating the inverse Riesz map against two local smooth covector sections is smooth. -/
theorem contMDiffAt_dualPairing_of_sharp {k : ℕ∞ω} {x₀ : B}
    {A : (x : B) → StrongDual ℝ (U x) →L[ℝ] U x}
    {f h : (x : B) → StrongDual ℝ (U x)}
    (hA : ContMDiffAt IB (IB.prod 𝓘(ℝ, StrongDual ℝ F →L[ℝ] F)) k
      (fun x => TotalSpace.mk' (StrongDual ℝ F →L[ℝ] F) x (A x)) x₀)
    (hf : ContMDiffAt IB (IB.prod 𝓘(ℝ, StrongDual ℝ F)) k
      (fun x => TotalSpace.mk' (StrongDual ℝ F) x (f x)) x₀)
    (hh : ContMDiffAt IB (IB.prod 𝓘(ℝ, StrongDual ℝ F)) k
      (fun x => TotalSpace.mk' (StrongDual ℝ F) x (h x)) x₀) :
    ContMDiffAt IB 𝓘(ℝ) k (fun x => f x (A x (h x))) x₀ := by
  have hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) k
      (fun x => TotalSpace.mk' F x (A x (h x))) x₀ :=
    ContMDiffAt.clm_bundle_apply (F₁ := StrongDual ℝ F) hA hh
  have ht : ContMDiffAt IB (IB.prod 𝓘(ℝ)) k
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) x (f x (A x (h x)))) x₀ :=
    ContMDiffAt.clm_bundle_apply (F₁ := F) hf hs
  exact (contMDiffAt_totalSpace.mp ht).2

end DualSections

theorem stressDualMetricCLM_eq_dualMetricInCoordinates (x : M) :
    stressDualMetricCLM g x = dualMetricInCoordinates (stressMetricCLM g x) := by
  rw [← stressMetricFlat_toContinuousLinearMap g x]
  unfold dualMetricInCoordinates
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

@[simp] theorem stressDualMetricCLM_flat (x : M) (q r : (stressBundleCore I M).Fiber x) :
    stressDualMetricCLM g x (stressMetricFlat g x q) (stressMetricFlat g x r) = stressMetricForm g x q r := by
  change (stressMetricFlat g x q) ((stressMetricFlat g x).symm (stressMetricFlat g x r)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Local smoothness on any common domain, including the domain of an individual tangent frame. -/
theorem contMDiffOn_stressMetricForm_product {s : Set M}
    (u v w z : (x : M) → TangentSpace I x)
    (hu : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (u x)) s)
    (hv : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (v x)) s)
    (hw : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (w x)) s)
    (hz : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (z x)) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => stressMetricForm g x
      ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ (u x) (v x)))
      ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ (w x) (z x)))) s := by
  simp only [stressMetricForm_product]
  have pair (a b : (x : M) → TangentSpace I x)
      (ha : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (a x)) s)
      (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (b x)) s) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x => g.inner x (a x) (b x)) s := by
    have hs : ContMDiffOn I (I.prod 𝓘(ℝ)) ∞ (fun x =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (g.inner x (a x) (b x))) s :=
      g.contMDiff.contMDiffOn.clm_bundle_apply₂ ha hb
    exact fun x hx => (contMDiffWithinAt_totalSpace.mp (hs x hx)).2
  exact contMDiffOn_const.mul (((pair u w hu hw).mul (pair v z hv hz)).add
    ((pair u z hu hz).mul (pair v w hv hw)))

/-- Pairing two product stresses obtained from four smooth tangent sections gives a smooth scalar. -/
theorem contMDiff_stressMetricForm_product
    (u v w z : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (u x)))
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (v x)))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (w x)))
    (hz : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (z x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => stressMetricForm g x
      ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ (u x) (v x)))
      ((stressFiberEquiv I M x).symm (symmetricSquareProduct _ (w x) (z x)))) :=
  contMDiffOn_univ.mp (contMDiffOn_stressMetricForm_product g u v w z
    hu.contMDiffOn hv.contMDiffOn hw.contMDiffOn hz.contMDiffOn)

end CriticalEmbedding.Phase1

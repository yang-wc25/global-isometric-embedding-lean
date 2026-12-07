import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Hardy compression of continuous sphere symbols

We construct the operator of TeX 1675–1680 on a closed subspace of an
actual `L²` space. Multiplication by a holomorphic polynomial leaves the
Hardy space invariant. This gives the exact identity for mixed monomials
used before compact perturbations enter in TeX 1696–1704.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open MeasureTheory Metric
open scoped ENNReal ComplexConjugate

section Compression

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Pointwise multiplication by a continuous symbol, acting on genuine
almost-everywhere classes of square-integrable functions. -/
def lTwoMultiplier : C(X, ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2).comp (ContinuousMap.toLp ⊤ μ ℂ)

theorem lTwoMultiplier_ae (f : C(X, ℂ)) (x : Lp ℂ 2 μ) :
    lTwoMultiplier μ f x =ᵐ[μ] fun t => f t * x t := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (ContinuousMap.toLp ⊤ μ ℂ f) x
    (r := 2)
  filter_upwards [h, ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ f] with t ht hs
  change (lTwoMultiplier μ f x) t = (ContinuousMap.toLp ⊤ μ ℂ f) t * x t at ht
  rwa [hs] at ht

theorem lTwoMultiplier_norm_le (f : C(X, ℂ)) (x : Lp ℂ 2 μ) :
    ‖lTwoMultiplier μ f x‖ ≤ ‖f‖ * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lTwoMultiplier_ae μ f x] with t ht
  rw [ht, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)

theorem lTwoMultiplier_continuous_function (f g : C(X, ℂ)) :
    lTwoMultiplier μ f (ContinuousMap.toLp 2 μ ℂ g) =
      ContinuousMap.toLp 2 μ ℂ (f*g) := by
  apply Lp.ext
  filter_upwards [lTwoMultiplier_ae μ f (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f*g)] with t ht hg hfg
  rw [ht, hg, hfg, ContinuousMap.mul_apply]

variable (A : Subalgebra ℂ C(X, ℂ))

/-- Closure in `L²` of the given algebra of continuous holomorphic
functions. The sphere specialization below uses the coordinate polynomials. -/
abbrev hardySpaceOfAlgebra : Submodule ℂ (Lp ℂ 2 μ) :=
  (A.toSubmodule.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure

theorem lTwoMultiplier_mem_hardy {p : C(X, ℂ)} (hp : p ∈ A) {x : Lp ℂ 2 μ}
    (hx : x ∈ hardySpaceOfAlgebra μ A) :
    lTwoMultiplier μ p x ∈ hardySpaceOfAlgebra μ A := by
  let D := A.toSubmodule.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let H := hardySpaceOfAlgebra μ A
  have hD : D ≤ H.comap (lTwoMultiplier μ p).toLinearMap := by
    rintro _ ⟨g,hg,rfl⟩
    change lTwoMultiplier μ p (ContinuousMap.toLp 2 μ ℂ g) ∈ D.topologicalClosure
    rw [lTwoMultiplier_continuous_function]
    exact D.le_topologicalClosure ⟨p*g, A.mul_mem hp hg, rfl⟩
  have hcl : IsClosed (H.comap (lTwoMultiplier μ p).toLinearMap : Set (Lp ℂ 2 μ)) :=
    D.isClosed_topologicalClosure.preimage (lTwoMultiplier μ p).continuous
  exact D.topologicalClosure_minimal hD hcl hx

/-- Orthogonal compression with the sup-normed space of symbols as its
continuous linear parameter. -/
def hardyToeplitz : C(X, ℂ) →L[ℂ]
    (hardySpaceOfAlgebra μ A →L[ℂ] hardySpaceOfAlgebra μ A) :=
  let H := hardySpaceOfAlgebra μ A
  ((H.orthogonalProjectionOnto.postcomp H).comp
    (H.subtypeL.precomp (Lp ℂ 2 μ))).comp (lTwoMultiplier μ)

theorem hardyToeplitz_norm_le (f : C(X, ℂ)) : ‖hardyToeplitz μ A f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact ((hardySpaceOfAlgebra μ A).norm_orthogonalProjectionOnto_apply_le _).trans
    (lTwoMultiplier_norm_le μ f x.val)

theorem hardyToeplitz_polynomial {p : C(X, ℂ)} (hp : p ∈ A) (x : hardySpaceOfAlgebra μ A) :
    (hardyToeplitz μ A p x : Lp ℂ 2 μ) = lTwoMultiplier μ p x.val := by
  let y : hardySpaceOfAlgebra μ A := ⟨_, lTwoMultiplier_mem_hardy μ A hp x.property⟩
  exact congrArg Subtype.val ((hardySpaceOfAlgebra μ A).orthogonalProjectionOnto_mem_subspace_eq_self y)

theorem hardyToeplitz_one : hardyToeplitz μ A 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [hardyToeplitz_polynomial μ A A.one_mem]
  apply Lp.ext
  filter_upwards [lTwoMultiplier_ae μ 1 x.val] with t ht
  simpa using ht

/-- The exact mixed-polynomial compression identity, with complex conjugation
on the antiholomorphic factor and the actual Hilbert-space adjoint. -/
theorem hardyToeplitz_star_mul_polynomial {p q : C(X, ℂ)} (hp : p ∈ A) (hq : q ∈ A) :
    hardyToeplitz μ A (star p * q) = (hardyToeplitz μ A p).adjoint.comp (hardyToeplitz μ A q) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x ((hardySpaceOfAlgebra μ A).orthogonalProjectionOnto
    (lTwoMultiplier μ (star p * q) y.val)) =
    inner ℂ x ((hardyToeplitz μ A p).adjoint (hardyToeplitz μ A q y))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x.val (lTwoMultiplier μ (star p * q) y.val) =
    inner ℂ (hardyToeplitz μ A p x : Lp ℂ 2 μ) (hardyToeplitz μ A q y : Lp ℂ 2 μ)
  rw [hardyToeplitz_polynomial μ A hp, hardyToeplitz_polynomial μ A hq,
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lTwoMultiplier_ae μ (star p*q) y.val, lTwoMultiplier_ae μ p x.val,
    lTwoMultiplier_ae μ q y.val] with t ht hx hy
  rw [ht,hx,hy]
  change inner ℂ (x.val t) ((star (p t) * q t) * y.val t) =
    inner ℂ (p t * x.val t) (q t * y.val t)
  simp only [RCLike.inner_apply, map_mul, starRingEnd_apply]
  ring

end Compression

abbrev HardySphere (m : ℕ) := sphere (0 : EuclideanSpace ℂ (Fin m)) 1

def hardySphereCoordinate (m : ℕ) (j : Fin m) : C(HardySphere m, ℂ) :=
  ⟨fun z => z.val j, ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)⟩

def sphereHolomorphicPolynomials (m : ℕ) : Subalgebra ℂ C(HardySphere m, ℂ) :=
  Algebra.adjoin ℂ (Set.range (hardySphereCoordinate m))

/-- Use the finite polar surface measure associated with a Haar measure on
the ambient complex space. Multipliers and compression need no normalization. -/
abbrev sphereHardySpace (m : ℕ) :=
  hardySpaceOfAlgebra (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere
    (sphereHolomorphicPolynomials m)

theorem sphereToeplitz_mixed_coordinates (m : ℕ) (i j : Fin m) :
    let T := hardyToeplitz (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere
      (sphereHolomorphicPolynomials m)
    let z := hardySphereCoordinate m
    T (star (z i) * z j) = (T (z i)).adjoint.comp (T (z j)) :=
  hardyToeplitz_star_mul_polynomial _ _ (Algebra.subset_adjoin ⟨i, rfl⟩)
    (Algebra.subset_adjoin ⟨j, rfl⟩)

theorem sphereCoordinate_norm_identity (m : ℕ) :
    ∑ j, star (hardySphereCoordinate m j) * hardySphereCoordinate m j = 1 := by
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.sum_apply]
  change ∑ j, star (x.val j) * x.val j = 1
  calc
    _ = inner ℂ x.val x.val := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => (RCLike.inner_apply' (x.val j) (x.val j)).symm
    _ = 1 := by simp [inner_self_eq_norm_sq_to_K]

/-- Before any compact perturbation the tuple of genuine coordinate shifts
already satisfies the isometry identity used in the Koszul square. -/
theorem sphereToeplitz_sum_adjoint_comp (m : ℕ) :
    let T := hardyToeplitz (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere
      (sphereHolomorphicPolynomials m)
    let z := hardySphereCoordinate m
    ∑ j, (T (z j)).adjoint.comp (T (z j)) = 1 := by
  let μ := (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin m))).toSphere
  let T := hardyToeplitz μ (sphereHolomorphicPolynomials m)
  let z := hardySphereCoordinate m
  change ∑ j, (T (z j)).adjoint.comp (T (z j)) = 1
  calc
    _ = ∑ j, T (star (z j) * z j) :=
      Finset.sum_congr rfl fun j _ => (sphereToeplitz_mixed_coordinates m j j).symm
    _ = T (∑ j, star (z j) * z j) := (map_sum T _ _).symm
    _ = 1 := by
      rw [show ∑ j, star (z j) * z j = 1 from sphereCoordinate_norm_identity m]
      exact hardyToeplitz_one μ _

end CriticalEmbedding.SignedPencils.P02

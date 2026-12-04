import CriticalEmbedding.Foundations.Phase1.BundleKernel
import CriticalEmbedding.Foundations.Phase1.Interfaces
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Ranks of the actual kernel fibers in the three row counts

The row maps live in smooth bundles over the base. Each conclusion uses
surjectivity of that row at the point and the stated dimensions of the source
and target models. The held, residual and full normal row inventories are
those of TeX 29, 35 and 48–50.
-/

noncomputable section
open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.Phase1

/-- Reading the output in any basis of its algebraic dual expresses
surjectivity exactly as independence of the corresponding source rows. -/
theorem row_independent_iff_surjective {Y Z ι : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (L : Y →ₗ[ℝ] Z) (β : Module.Basis ι ℝ (Module.Dual ℝ Z)) :
    LinearIndependent ℝ (L.dualMap ∘ β) ↔ Function.Surjective L := by
  constructor
  · intro h
    exact LinearMap.dualMap_injective_iff.mp (LinearMap.injective_of_linearIndependent β.span_eq h)
  · intro h
    exact β.linearIndependent.map' L.dualMap
      (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective h))

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (x : M) (honto : Function.Surjective (L x))

include I hL honto

/-- The actual kernel has the dimension of its locally constructed model, even
when no separate finite-dimensionality instance is supplied for the fibers. -/
theorem bundleKernel_finrank :
    Module.finrank ℝ (L x).ker = Module.finrank ℝ S - Module.finrank ℝ W := by
  let c := bundleKernelChart S W I V T L hL x honto
  have hr := (c.fiberEquiv x c.center_mem).toLinearEquiv.finrank_eq
  exact hr.symm.trans (Module.finrank_fin_fun ℝ)

/-- TeX 29 and 2523–2527. Independent full normal shapes give an n-dimensional
annihilator at dimension N, with N = n(n+1)/2. -/
theorem fullNormalKernel_finrank (n : ℕ) (hn : n ≤ criticalDim n)
    (hS : Module.finrank ℝ S = criticalDim n)
    (hW : Module.finrank ℝ W = criticalDim n - n) :
    Module.finrank ℝ (L x).ker = n := by
  rw [bundleKernel_finrank I S W V T L hL x honto, hS, hW]
  omega

/-- TeX 35, 48–50, 772–775. The q held rows in the full symmetric tensor
space leave exactly 2n-1 dimensions. -/
theorem heldKernel_finrank (n : ℕ) (hn : 2 ≤ n)
    (hS : Module.finrank ℝ S = criticalDim n)
    (hW : Module.finrank ℝ W = (n - 1) * (n - 2) / 2) :
    Module.finrank ℝ (L x).ker = 2 * n - 1 := by
  rw [bundleKernel_finrank I S W V T L hL x honto, hS, hW]
  have hN := (dimension_split n hn).1
  omega

/-- TeX 35. The remaining h=n-1 rows, restricted to the held kernel of
dimension 2n-1, cut out an n-dimensional actual kernel when they are onto. -/
theorem residualKernel_finrank (n : ℕ) (hn : 1 ≤ n)
    (hS : Module.finrank ℝ S = 2 * n - 1)
    (hW : Module.finrank ℝ W = n - 1) :
    Module.finrank ℝ (L x).ker = n := by
  rw [bundleKernel_finrank I S W V T L hL x honto, hS, hW]
  omega

end CriticalEmbedding.Phase1

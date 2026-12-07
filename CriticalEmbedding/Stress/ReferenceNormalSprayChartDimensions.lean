import CriticalEmbedding.Foundations.Phase1.StressBundleCore
import CriticalEmbedding.Foundations.Phase1.Interfaces
import GlobalEmbedding.Paper.ImmersionNormalRank
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Dimensions of the actual held fiber, residual kernel and fixed kernel
graph at one material mark in the critical dimension. -/

noncomputable section

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped ContDiff InnerProductSpace TensorProduct

namespace CriticalEmbedding.Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance chartDimensionsRelationsClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance chartDimensionsSquareNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

local notation "En" n:arg => EuclideanSpace ℝ (Fin n)

/-- The pointwise chart used by the signed-pencil election has target dimension
`n * (n - 1)`. The source chart for the held kernel and the anchor compression
are the ones supplied by the geometric construction. The last inequality is
the numerical input for a bad-fiber sheet on a pulse chart. -/
theorem referenceNormalSpray_physical_signedKernel_chart_finranks
    (n : ℕ) (hn : 2 ≤ n) {M : Type*} [TopologicalSpace M] [ChartedSpace (En n) M]
    [IsManifold (𝓘(ℝ, En n)) ∞ M] (f : M → En (2 * n - 1)) (x : M)
    (hi : Function.Injective (mfderiv (𝓘(ℝ, En n)) 𝓘(ℝ, En (2 * n - 1)) f x))
    (held : (CriticalEmbedding.Phase1.stressBundleCore (𝓘(ℝ, En n)) M).Fiber x →ₗ[ℝ]
      (Fin ((n - 2) * (n - 1) / 2) → ℝ)) (hh : Function.Surjective held)
    {W₀ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    (eW : W₀ ≃ₗ[ℝ] held.ker) (B : W₀ →L[ℝ] normalSpace (I := 𝓘(ℝ, En n)) f x)
    (hB : Function.Surjective B) :
    Module.finrank ℝ held.ker = 2 * n - 1 ∧
    Module.finrank ℝ (normalSpace (I := 𝓘(ℝ, En n)) f x) = n - 1 ∧
    Module.finrank ℝ B.ker = n ∧
    Module.finrank ℝ (B.ker →L[ℝ] B.kerᗮ) = n * (n - 1) ∧
    (∀ C : held.ker →ₗ[ℝ] normalSpace (I := 𝓘(ℝ, En n)) f x,
      Function.Surjective C → Module.finrank ℝ C.ker = n) ∧
    ∀ p m e : ℕ, m + e ≤ n * (n - 1) → n + 1 + p < e →
      n + 1 + p + m < Module.finrank ℝ (B.ker →L[ℝ] B.kerᗮ) := by
  let v := CriticalEmbedding.Phase1.stressFiberEquiv (𝓘(ℝ, En n)) M x
  letI : FiniteDimensional ℝ ((CriticalEmbedding.Phase1.stressBundleCore (𝓘(ℝ, En n)) M).Fiber x) :=
    Module.Finite.equiv v.symm
  have hT : Module.finrank ℝ (TangentSpace (𝓘(ℝ, En n)) x) = n :=
    (tangentSpaceCastModel (𝓘(ℝ, En n)) x).toLinearEquiv.finrank_eq.trans (by simp)
  have hV : Module.finrank ℝ ((CriticalEmbedding.Phase1.stressBundleCore (𝓘(ℝ, En n)) M).Fiber x) =
      criticalDim n :=
    v.finrank_eq.trans (by
      simpa only [hT, criticalDim] using symmetricSquare_finrank (TangentSpace (𝓘(ℝ, En n)) x))
  have hrow := held.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, Module.finrank_fin_fun, hV] at hrow
  have hsplit := (CriticalEmbedding.Phase1.dimension_split n hn).1
  rw [Nat.mul_comm (n - 1) (n - 2)] at hsplit
  have hheld : Module.finrank ℝ held.ker = 2 * n - 1 := by omega
  have hW := eW.finrank_eq.trans hheld
  have hnormal : Module.finrank ℝ (normalSpace (I := 𝓘(ℝ, En n)) f x) = n - 1 := by
    have h := immersion_normal_rank f x hi
    rw [finrank_euclideanSpace_fin] at h
    omega
  have hr := B.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB, finrank_top, hnormal, hW] at hr
  have hk : Module.finrank ℝ B.ker = n := by omega
  have hs := B.ker.finrank_add_finrank_orthogonal
  rw [hk, hW] at hs
  have hperp : Module.finrank ℝ B.kerᗮ = n - 1 := by omega
  let toCL : (B.ker →ₗ[ℝ] B.kerᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.kerᗮ) :=
    LinearMap.toContinuousLinearMap
  have hJ : Module.finrank ℝ (B.ker →L[ℝ] B.kerᗮ) = n * (n - 1) := by
    rw [← toCL.finrank_eq, Module.finrank_linearMap, hk, hperp]
  refine ⟨hheld, hnormal, hk, hJ, ?_, ?_⟩
  · intro C hC
    have heq := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC, finrank_top, hnormal, hheld] at heq
    omega
  · intro p m e hm he
    rw [hJ]
    omega

end CriticalEmbedding.Stress

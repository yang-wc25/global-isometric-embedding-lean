import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual real Gram forms and their full continuous-bilinear smoothness.
This small module fixes both real-linear slots before importing the manifold
bundle instances used by the native-coordinate adapters. -/

noncomputable section
open Function Set
open scoped ContDiff

namespace CriticalEmbedding.Convergence.Smoothing

/-- The ordinary real continuous bilinear inner product. -/
def nativeRealInner (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (innerₗ V).mkContinuous₂ 1 (fun v w => by
    simpa only [innerₗ_apply_apply, one_mul] using norm_inner_le_norm v w)

@[simp] theorem nativeRealInner_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w : V) : nativeRealInner V v w = inner ℝ v w := rfl

private theorem flip_smooth_on {X F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃ₗᵢ[ℝ] G) {f : X → F} {U : Set X} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L ∘ f) U := L.contDiff.comp_contDiffOn hf

/-- Two varying genuine continuous differentials give a smooth full Gram
pairing, with no constraint equating source and target dimensions. -/
theorem nativeGramPair_contDiffOn {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : Set X} {J K : X → X →L[ℝ] V}
    (hJ : ContDiffOn ℝ ∞ J U) (hK : ContDiffOn ℝ ∞ K U) :
    ContDiffOn ℝ ∞ (fun z => (nativeRealInner V).bilinearComp (J z) (K z)) U := by
  let flip₁ : (X →L[ℝ] V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.flipₗᵢ ℝ X V ℝ
  let flip₂ : (X →L[ℝ] X →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) :=
    ContinuousLinearMap.flipₗᵢ ℝ X X ℝ
  have hp : ContDiffOn ℝ ∞ (fun z => (nativeRealInner V).comp (J z)) U :=
    contDiffOn_const.clm_comp hJ
  have hflip := flip_smooth_on
    (F := X →L[ℝ] V →L[ℝ] ℝ) (G := V →L[ℝ] X →L[ℝ] ℝ) flip₁ hp
  exact flip_smooth_on
    (F := X →L[ℝ] X →L[ℝ] ℝ) (G := X →L[ℝ] X →L[ℝ] ℝ) flip₂ (hflip.clm_comp hK)

theorem nativeGram_contDiffOn {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : Set X} {J : X → X →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun z => (nativeRealInner V).bilinearComp (J z) (J z)) U :=
  nativeGramPair_contDiffOn hJ hJ

#print axioms nativeRealInner_apply
#print axioms nativeGramPair_contDiffOn
#print axioms nativeGram_contDiffOn

end CriticalEmbedding.Convergence.Smoothing

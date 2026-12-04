import GlobalEmbedding.Paper.ImmersionNormalRank
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Four-column variations in the normal bundle of the reference immersion

The bundle at manuscript lines 293 and 1485 is the orthogonal complement of
the differential of the chosen horizontal reference immersion. Composing all
four columns with the orthogonal projection of this same immersion produces a
fixed finite-dimensional source of smooth directions everywhere. All angular
readings of an operator use the same ambient parameter. -/

noncomputable section
namespace CriticalEmbedding.Stress

open GlobalEmbedding.Paper Manifold
open scoped BigOperators ContDiff

private abbrev RefAmbient (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev RefFourCols (m : ℕ) := RefAmbient 4 →L[ℝ] RefAmbient m

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  (f : M → RefAmbient N)

/-- Act on all four columns by the actual projection onto the normal of `f` at `x`. -/
def referenceNormalFourColumns (x : M) : RefFourCols N →L[ℝ] RefFourCols N :=
  (GlobalEmbedding.Paper.normalSpace (I := I) f x).starProjection.postcomp (RefAmbient 4)

theorem referenceNormalFourColumns_apply (x : M) (H₀ : RefFourCols N) (v : RefAmbient 4) :
    referenceNormalFourColumns (I := I) f x H₀ v =
      (GlobalEmbedding.Paper.normalSpace (I := I) f x).starProjection (H₀ v) := rfl

theorem referenceNormalFourColumns_mem (x : M) (H₀ : RefFourCols N) (v : RefAmbient 4) :
    referenceNormalFourColumns (I := I) f x H₀ v ∈ GlobalEmbedding.Paper.normalSpace (I := I) f x :=
  (GlobalEmbedding.Paper.normalSpace (I := I) f x).starProjection_apply_mem _

/-- Every genuine normal-valued operator is fixed simultaneously on all inputs. -/
theorem referenceNormalFourColumns_fixes (x : M)
    (K : RefAmbient 4 →L[ℝ] GlobalEmbedding.Paper.normalSpace (I := I) f x) :
    referenceNormalFourColumns (I := I) f x ((GlobalEmbedding.Paper.normalSpace (I := I) f x).subtypeL.comp K) =
      (GlobalEmbedding.Paper.normalSpace (I := I) f x).subtypeL.comp K := by
  apply ContinuousLinearMap.ext
  intro v
  exact Submodule.starProjection_mem_subspace_eq_self (K v)

/-- Coefficients in a *fixed* finite basis of ambient four-column operators
realize any desired map into the actual fiber. The equality is of operators. -/
theorem referenceNormalFourColumns_finite_span (x : M)
    (K : RefAmbient 4 →L[ℝ] GlobalEmbedding.Paper.normalSpace (I := I) f x) :
    ∃ c : Fin (Module.finrank ℝ (RefFourCols N)) → ℝ,
      ∑ j, c j • referenceNormalFourColumns (I := I) f x (Module.finBasis ℝ (RefFourCols N) j) =
        (GlobalEmbedding.Paper.normalSpace (I := I) f x).subtypeL.comp K := by
  let b := Module.finBasis ℝ (RefFourCols N)
  let L := (GlobalEmbedding.Paper.normalSpace (I := I) f x).subtypeL.comp K
  refine ⟨fun j ↦ b.repr L j, ?_⟩
  have h := congrArg (referenceNormalFourColumns (I := I) f x) (b.sum_repr L)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (referenceNormalFourColumns_fixes (I := I) f x K)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (hf : ContMDiff I 𝓘(ℝ, RefAmbient N) ∞ f)
  (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, RefAmbient N) f x))

include hf hinj in
/-- Smoothness in the operator norm of the full field of maps on four columns. -/
theorem referenceNormalFourColumns_contMDiff :
    ContMDiff I 𝓘(ℝ, RefFourCols N →L[ℝ] RefFourCols N) ∞
      (referenceNormalFourColumns (I := I) f) := by
  exact (smooth_immersion_normal_projection f hf hinj).clm_postcomp

include hf hinj in
/-- The same family can be read over a smooth slow-variable map.
The ambient parameter itself may depend smoothly on all the slow variables. -/
theorem referenceNormalFourColumns_pullback
    {G J Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace J]
    {IY : ModelWithCorners ℝ G J} [TopologicalSpace Y] [ChartedSpace J Y]
    (π : Y → M) (hπ : ContMDiff IY I ∞ π)
    (a : Y → RefFourCols N) (ha : ContMDiff IY 𝓘(ℝ, RefFourCols N) ∞ a) :
    ContMDiff IY 𝓘(ℝ, RefFourCols N) ∞
      (fun y ↦ referenceNormalFourColumns (I := I) f (π y) (a y)) :=
  ((referenceNormalFourColumns_contMDiff f hf hinj).comp hπ).clm_apply ha

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- For the horizontal immersion into dimension `2*n-1` (TeX line 293), the
normal fiber supplying the four coefficient columns has dimension `n-1`. -/
theorem referenceHorizontalNormal_finrank {n : ℕ} (hF : M → RefAmbient (2*n-1))
    (hne : Module.finrank ℝ E = n) (x : M)
    (hx : Function.Injective (mfderiv I 𝓘(ℝ, RefAmbient (2*n-1)) hF x)) :
    Module.finrank ℝ (GlobalEmbedding.Paper.normalSpace (I := I) hF x) = n-1 := by
  rw [immersion_normal_rank hF x hx, hne]
  omega

#print axioms referenceNormalFourColumns_apply
#print axioms referenceNormalFourColumns_mem
#print axioms referenceNormalFourColumns_fixes
#print axioms referenceNormalFourColumns_finite_span
#print axioms referenceNormalFourColumns_contMDiff
#print axioms referenceNormalFourColumns_pullback
#print axioms referenceHorizontalNormal_finrank

end CriticalEmbedding.Stress

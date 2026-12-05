module

public import CriticalEmbedding.NewBatch04.SphereHardyUnitary
public import CriticalEmbedding.NewBatch04.SphereMultipliers
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Toeplitz compression on the closed polynomial subspace of the complex sphere. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- Orthogonal projection in the ambient sphere L² onto the Hardy subspace. -/
def sphereHardyProjection (hm : 0 < m) :
    Lp ℂ 2 (complexSphereProbability hm) →L[ℂ] Lp ℂ 2 (complexSphereProbability hm) := by
  letI : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  exact (sphereHardySubmodule hm).starProjection

/-- Compression of continuous-symbol multiplication to the actual Hardy subspace. -/
def sphereToeplitz (hm : 0 < m) :
    C(ComplexUnitSphere m, ℂ) →L[ℂ] (SphereHardySpace hm →L[ℂ] SphereHardySpace hm) := by
  letI : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  let A : Type := Lp ℂ 2 (complexSphereProbability hm)
  let H := SphereHardySpace hm
  let restrict : (A →L[ℂ] A) →L[ℂ] (H →L[ℂ] A) := (sphereHardySubmodule hm).subtypeL.precomp A
  let project := ContinuousLinearMap.compL ℂ H A H (sphereHardySubmodule hm).orthogonalProjectionOnto
  exact project.comp (restrict.comp (sphereSymbolMultiplier hm))

theorem sphereToeplitz_apply (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ))
    (v : SphereHardySpace hm) :
    (sphereToeplitz hm f v : Lp ℂ 2 (complexSphereProbability hm)) =
      sphereHardyProjection hm (sphereSymbolMultiplier hm f v.val) := rfl

theorem sphereToeplitz_norm_le (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    ‖sphereToeplitz hm f‖ ≤ ‖f‖ := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro v
  calc
    ‖sphereToeplitz hm f v‖ = ‖(sphereToeplitz hm f v : Lp ℂ 2 (complexSphereProbability hm))‖ := rfl
    _ = ‖sphereHardyProjection hm (sphereSymbolMultiplier hm f v.val)‖ := by rw [sphereToeplitz_apply]
    _ ≤ ‖sphereSymbolMultiplier hm f v.val‖ := (sphereHardySubmodule hm).norm_starProjection_apply_le _
    _ ≤ ‖sphereSymbolMultiplier hm f‖ * ‖v‖ := (sphereSymbolMultiplier hm f).le_opNorm v.val
    _ ≤ ‖f‖ * ‖v‖ := mul_le_mul_of_nonneg_right (sphereSymbolMultiplier_norm_le hm f) (norm_nonneg v)

end CriticalEmbedding.NewBatch04

module

public import CriticalEmbedding.NewBatch04.SphereCoordinateWords
public import CriticalEmbedding.CompactParametrix.LpMultiplierAdjoint
public import Mathlib.Topology.ContinuousMap.Star

/-! Adjoints of continuous sphere symbols and the exact normal order of their mixed words. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

theorem sphereSymbolMultiplier_adjoint (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    (sphereSymbolMultiplier hm f).adjoint = sphereSymbolMultiplier hm (star f) := by
  let μ := complexSphereProbability hm
  have hstar : star (ContinuousMap.toLp ∞ μ ℂ f) = ContinuousMap.toLp ∞ μ ℂ (star f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (ContinuousMap.toLp ∞ μ ℂ f),
      f.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ, (star f).coeFn_toLp (p := ∞) (𝕜 := ℂ) μ]
      with u hs hf hc
    exact hs.trans ((congrArg star hf).trans hc.symm)
  exact (CriticalEmbedding.CompactParametrix.adjoint_holderL_mul μ _).trans
    (congrArg ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2) hstar)

private theorem adjoint_compression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : Submodule ℂ E) [CompleteSpace K] (M : E →L[ℂ] E) :
    (K.orthogonalProjectionOnto.comp (M.comp K.subtypeL)).adjoint =
      K.orthogonalProjectionOnto.comp (M.adjoint.comp K.subtypeL) := by
  simp only [ContinuousLinearMap.adjoint_comp, K.adjoint_subtypeL, K.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc]

theorem sphereToeplitz_adjoint (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    letI : CompleteSpace (SphereHardySpace hm) := by
      change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
      infer_instance
    (sphereToeplitz hm f).adjoint = sphereToeplitz hm (star f) := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  let K := sphereHardySubmodule hm
  let A : Type := Lp ℂ 2 (complexSphereProbability hm)
  exact (adjoint_compression K (sphereSymbolMultiplier hm f)).trans
    (congrArg (fun M : A →L[ℂ] A => K.orthogonalProjectionOnto.comp (M.comp K.subtypeL))
      (sphereSymbolMultiplier_adjoint hm f))

theorem sphereToeplitz_normalMonomial_intertwines (hm : 0 < m) (β α : List (Fin m))
    (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm
        (sphereToeplitz hm (star (sphereCoordinateWord β) * sphereCoordinateWord α) v) =
      normalMonomial β α (sphereHardyCoefficientUnitary hm v) := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  let U := sphereHardyCoefficientUnitary hm
  have word (a : List (Fin m)) : U.conjStarAlgEquiv (sphereToeplitz hm (sphereCoordinateWord a)) =
      holomorphicWord a := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      U.conjStarAlgEquiv (sphereToeplitz hm (sphereCoordinateWord a)) x =
          U (sphereToeplitz hm (sphereCoordinateWord a) (U.symm x)) := rfl
      _ = holomorphicWord a (U (U.symm x)) := sphereToeplitz_coordinateWord_intertwines hm a _
      _ = holomorphicWord a x := by rw [U.apply_symm_apply]
  have mixed : U.conjStarAlgEquiv (sphereToeplitz hm (star (sphereCoordinateWord β) * sphereCoordinateWord α)) =
      normalMonomial β α := by
    rw [sphereToeplitz_mul_coordinateWord, ← sphereToeplitz_adjoint hm (sphereCoordinateWord β),
      ← ContinuousLinearMap.star_eq_adjoint, map_mul, map_star, word, word, normalMonomial,
      ContinuousLinearMap.star_eq_adjoint]
  have h := congrArg (fun A : HardySpace m →L[ℂ] HardySpace m => A (U v)) mixed
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply] using h

end CriticalEmbedding.NewBatch04

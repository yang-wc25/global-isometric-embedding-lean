module

public import CriticalEmbedding.NewBatch04.SphereToeplitz

/-! Coordinate multiplication on the sphere Hardy subspace gives the normalized weighted shift. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

theorem sphereSymbolMultiplier_coordinate_polynomial (hm : 0 < m) (j : Fin m)
    (p : KoszulPolynomial m) :
    sphereSymbolMultiplier hm (sphereCoordinate m j) (spherePolynomialLp hm p) =
      spherePolynomialLp hm (MvPolynomial.X j * p) := by
  have hX : spherePolynomialContinuous m (MvPolynomial.X j) = sphereCoordinate m j :=
    MvPolynomial.aeval_X (sphereCoordinate m) j
  apply Lp.ext
  filter_upwards [sphereSymbolMultiplier_coeFn hm (sphereCoordinate m j) (spherePolynomialLp hm p),
    spherePolynomialLp_coeFn hm p, spherePolynomialLp_coeFn hm (MvPolynomial.X j * p)] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_mul, ContinuousMap.mul_apply, hX]

private theorem ambientCoordinate_eq_shift (hm : 0 < m) (j : Fin m) (v : SphereHardySpace hm) :
    sphereSymbolMultiplier hm (sphereCoordinate m j) v.val =
      ((sphereHardyCoefficientUnitary hm).symm (hardyShift j (sphereHardyCoefficientUnitary hm v))).val := by
  let U := sphereHardyCoefficientUnitary hm
  let M := sphereSymbolMultiplier hm (sphereCoordinate m j)
  let g (w : SphereHardySpace hm) := M w.val
  let h (w : SphereHardySpace hm) := (U.symm (hardyShift j (U w))).val
  have hp : g ∘ sphereHardyPolynomialMap hm = h ∘ sphereHardyPolynomialMap hm := by
    funext p
    change sphereSymbolMultiplier hm (sphereCoordinate m j) (spherePolynomialLp hm p) =
      ((sphereHardyCoefficientUnitary hm).symm (hardyShift j
        (sphereHardyCoefficientUnitary hm (sphereHardyPolynomialMap hm p)))).val
    rw [sphereHardyCoefficientUnitary_polynomial, ← polynomialHardy_X_mul,
      sphereHardyCoefficientUnitary_symm_polynomial]
    exact sphereSymbolMultiplier_coordinate_polynomial hm j p
  have hg : Continuous g := M.continuous.comp continuous_subtype_val
  have hh : Continuous h :=
    continuous_subtype_val.comp (U.symm.continuous.comp ((hardyShift j).continuous.comp U.continuous))
  exact congrFun ((sphereHardyPolynomialMap_denseRange hm).equalizer hg hh hp) v

theorem sphereCoordinateMultiplier_mem (hm : 0 < m) (j : Fin m) (v : SphereHardySpace hm) :
    sphereSymbolMultiplier hm (sphereCoordinate m j) v.val ∈ sphereHardySubmodule hm := by
  rw [ambientCoordinate_eq_shift hm j v]
  exact ((sphereHardyCoefficientUnitary hm).symm (hardyShift j (sphereHardyCoefficientUnitary hm v))).property

theorem sphereToeplitz_coordinate_intertwines (hm : 0 < m) (j : Fin m) (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinate m j) v) =
      hardyShift j (sphereHardyCoefficientUnitary hm v) := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  apply (sphereHardyCoefficientUnitary hm).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [sphereToeplitz_apply, sphereHardyProjection,
    Submodule.starProjection_eq_self_iff.mpr (sphereCoordinateMultiplier_mem hm j v)]
  exact ambientCoordinate_eq_shift hm j v

end CriticalEmbedding.NewBatch04

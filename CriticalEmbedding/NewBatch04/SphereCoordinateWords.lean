module

public import CriticalEmbedding.NewBatch04.SphereCoordinateShift
public import CriticalEmbedding.NewBatch04.HardyWords

/-! Multiplication by holomorphic coordinate words on the actual sphere Hardy space. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- The continuous function given by an ordered product of sphere coordinates. -/
def sphereCoordinateWord (a : List (Fin m)) : C(ComplexUnitSphere m, ℂ) :=
  (a.map (sphereCoordinate m)).prod

private theorem multiplier_one_apply (hm : 0 < m) (x : Lp ℂ 2 (complexSphereProbability hm)) :
    sphereSymbolMultiplier hm 1 x = x := by
  apply Lp.ext
  filter_upwards [sphereSymbolMultiplier_coeFn hm 1 x] with u hu
  simpa only [ContinuousMap.one_apply, one_mul] using hu

private theorem multiplier_mul_apply (hm : 0 < m) (f g : C(ComplexUnitSphere m, ℂ))
    (x : Lp ℂ 2 (complexSphereProbability hm)) :
    sphereSymbolMultiplier hm (f * g) x = sphereSymbolMultiplier hm f (sphereSymbolMultiplier hm g x) := by
  apply Lp.ext
  filter_upwards [sphereSymbolMultiplier_coeFn hm (f * g) x,
    sphereSymbolMultiplier_coeFn hm f (sphereSymbolMultiplier hm g x),
    sphereSymbolMultiplier_coeFn hm g x] with u hfg hf hg
  rw [hfg, hf, hg, ContinuousMap.mul_apply, mul_assoc]

theorem sphereCoordinateWordMultiplier_mem (hm : 0 < m) (a : List (Fin m))
    (v : SphereHardySpace hm) :
    sphereSymbolMultiplier hm (sphereCoordinateWord a) v.val ∈ sphereHardySubmodule hm := by
  induction a with
  | nil =>
    change sphereSymbolMultiplier hm 1 v.val ∈ sphereHardySubmodule hm
    rw [multiplier_one_apply]
    exact v.property
  | cons j a ih =>
    change sphereSymbolMultiplier hm (sphereCoordinate m j * sphereCoordinateWord a) v.val ∈ _
    rw [multiplier_mul_apply]
    exact sphereCoordinateMultiplier_mem hm j ⟨_, ih⟩

private theorem coe_toeplitz_coordinateWord (hm : 0 < m) (a : List (Fin m)) (v : SphereHardySpace hm) :
    (sphereToeplitz hm (sphereCoordinateWord a) v : Lp ℂ 2 (complexSphereProbability hm)) =
      sphereSymbolMultiplier hm (sphereCoordinateWord a) v.val := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  rw [sphereToeplitz_apply, sphereHardyProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (sphereCoordinateWordMultiplier_mem hm a v)

/-- A holomorphic word on the right gives an exact Toeplitz product for every continuous left symbol. -/
theorem sphereToeplitz_mul_coordinateWord (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ))
    (a : List (Fin m)) :
    sphereToeplitz hm (f * sphereCoordinateWord a) =
      sphereToeplitz hm f * sphereToeplitz hm (sphereCoordinateWord a) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change (sphereToeplitz hm (f * sphereCoordinateWord a) v : Lp ℂ 2 (complexSphereProbability hm)) =
    (sphereToeplitz hm f (sphereToeplitz hm (sphereCoordinateWord a) v) : Lp ℂ 2 (complexSphereProbability hm))
  rw [sphereToeplitz_apply hm (f * sphereCoordinateWord a) v,
    sphereToeplitz_apply hm f (sphereToeplitz hm (sphereCoordinateWord a) v),
    multiplier_mul_apply, coe_toeplitz_coordinateWord]

theorem sphereToeplitz_coordinateWord_intertwines (hm : 0 < m) (a : List (Fin m))
    (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinateWord a) v) =
      holomorphicWord a (sphereHardyCoefficientUnitary hm v) := by
  induction a with
  | nil =>
    change sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinateWord []) v) =
      sphereHardyCoefficientUnitary hm v
    apply congrArg (sphereHardyCoefficientUnitary hm)
    apply Subtype.ext
    exact (coe_toeplitz_coordinateWord hm [] v).trans (multiplier_one_apply hm v.val)
  | cons j a ih =>
    change sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinate m j * sphereCoordinateWord a) v) =
      hardyShift j (holomorphicWord a (sphereHardyCoefficientUnitary hm v))
    rw [sphereToeplitz_mul_coordinateWord]
    change sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinate m j)
      (sphereToeplitz hm (sphereCoordinateWord a) v)) = _
    rw [sphereToeplitz_coordinate_intertwines, ih]

end CriticalEmbedding.NewBatch04

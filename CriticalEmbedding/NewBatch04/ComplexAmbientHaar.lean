module

public import CriticalEmbedding.NewBatch04.SphereGaussianMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The complex product Haar measure in Euclidean coordinates and its Gaussian moments. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

def complexAmbientEquiv (m : ℕ) : (Fin m → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm

@[simp] theorem complexAmbientEquiv_apply_coord {m : ℕ} (x : Fin m → ℂ) (i : Fin m) :
    complexAmbientEquiv m x i = x i := rfl

theorem complexAmbientEquiv_norm_sq {m : ℕ} (x : Fin m → ℂ) :
    ‖complexAmbientEquiv m x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

def complexAmbientHaar (m : ℕ) : Measure (EuclideanSpace ℂ (Fin m)) :=
  (volume : Measure (Fin m → ℂ)).map (complexAmbientEquiv m)

instance complexAmbientHaar_isAddHaarMeasure (m : ℕ) :
    (complexAmbientHaar m).IsAddHaarMeasure :=
  (complexAmbientEquiv m).isAddHaarMeasure_map volume

theorem integral_complexAmbientHaar (m : ℕ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : EuclideanSpace ℂ (Fin m) → G) :
    (∫ x, f x ∂complexAmbientHaar m) = ∫ x, f (complexAmbientEquiv m x) :=
  integral_map_equiv (μ := volume) (complexAmbientEquiv m).toHomeomorph.toMeasurableEquiv f

theorem complexAmbientGaussianMonomialMoment {m : ℕ} (a : Fin m → ℕ) :
    (∫ x : EuclideanSpace ℂ (Fin m),
      (∏ i, ‖x i‖ ^ (2 * a i)) * Real.exp (-‖x‖ ^ 2) ∂complexAmbientHaar m) =
      Real.pi ^ m * ((∏ i, (a i).factorial : ℕ) : ℝ) := by
  rw [integral_complexAmbientHaar]
  simpa only [complexAmbientEquiv_apply_coord, complexAmbientEquiv_norm_sq] using
    productGaussianMonomialMoment a

end CriticalEmbedding.NewBatch04

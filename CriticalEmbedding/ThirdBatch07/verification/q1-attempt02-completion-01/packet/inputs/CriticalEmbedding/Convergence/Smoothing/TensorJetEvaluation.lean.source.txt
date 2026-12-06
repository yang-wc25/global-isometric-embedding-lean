import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Actual bilinear tensor jets from all fixed-slot coefficients

The metric-transfer estimates first differentiate scalar evaluations at two
fixed native tangent directions. These lemmas recover the full continuous
bilinear tensor jet norm of the same coordinate field without selecting a
global frame or changing the sequence. They apply in each genuine chart.
-/

noncomputable section
open Function
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Evaluation at both native slots is a continuous linear map of the actual
bilinear coefficient space. -/
def bilinearEvaluation (v : V) (w : W) : (V →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) v)

@[simp] theorem bilinearEvaluation_apply (v : V) (w : W) (B : V →L[ℝ] W →L[ℝ] ℝ) :
    bilinearEvaluation v w B = B v w := rfl

/-- Evaluation commutes with every actual finite jet at a point. -/
theorem bilinear_jet_coefficient {f : X → V →L[ℝ] W →L[ℝ] ℝ} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (v : V) (w : W) :
    iteratedFDeriv ℝ n (fun y => f y v w) x =
      (bilinearEvaluation v w).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
  exact (bilinearEvaluation v w).iteratedFDeriv_comp_left hf le_rfl

/-- A bound on the full tensor jet gives each fixed-slot scalar bound with
exactly the two slot norms. -/
theorem bilinear_coefficient_jet_norm_le
    {f : X → V →L[ℝ] W →L[ℝ] ℝ} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (v : V) (w : W) :
    ‖iteratedFDeriv ℝ n (fun y => f y v w) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ * ‖v‖ * ‖w‖ := by
  have hv : ContDiffAt ℝ n (fun y => f y v) x :=
    hf.clm_apply contDiffAt_const
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := w) hv le_rfl
  have h2 := norm_iteratedFDeriv_clm_apply_const (c := v) hf le_rfl
  calc
    _ ≤ ‖w‖ * ‖iteratedFDeriv ℝ n (fun y => f y v) x‖ := h1
    _ ≤ ‖w‖ * (‖v‖ * ‖iteratedFDeriv ℝ n f x‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- Uniform scalar slot estimates recover the full tensor jet norm with no
loss in the constant or derivative order. -/
theorem bilinear_jet_norm_le_of_coefficients
    {f : X → V →L[ℝ] W →L[ℝ] ℝ} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ v w, ‖iteratedFDeriv ℝ n (fun y => f y v w) x‖ ≤ C * ‖v‖ * ‖w‖) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have heval := congrArg (fun A => A m) (bilinear_jet_coefficient hf v w)
  change (iteratedFDeriv ℝ n (fun y => f y v w) x) m =
    (iteratedFDeriv ℝ n f x m) v w at heval
  rw [← heval]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun y => f y v w) x‖ * ∏ j, ‖m j‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (C * ‖v‖ * ‖w‖) * ∏ j, ‖m j‖ :=
      mul_le_mul_of_nonneg_right (hcoeff v w) (by positivity)
    _ = _ := by ring

/-- The weighted paper seminorm at a fixed derivative order is equivalent to
its uniform coefficient bounds, for the same tensor field and width. -/
theorem weighted_bilinear_jet_norm_le
    {f : X → V →L[ℝ] W →L[ℝ] ℝ} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hcoeff : ∀ v w,
      a^n * ‖iteratedFDeriv ℝ n (fun y => f y v w) x‖ ≤ C * ‖v‖ * ‖w‖) :
    a^n * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hp : 0 < a^n := pow_pos ha n
  have ht : ‖iteratedFDeriv ℝ n f x‖ ≤ C / a^n := by
    apply bilinear_jet_norm_le_of_coefficients hf (div_nonneg hC hp.le)
    intro v w
    calc
      _ ≤ (C * ‖v‖ * ‖w‖) / a^n :=
        (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hcoeff v w)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans_eq (by field_simp)

#print axioms bilinear_jet_coefficient
#print axioms bilinear_coefficient_jet_norm_le
#print axioms bilinear_jet_norm_le_of_coefficients
#print axioms weighted_bilinear_jet_norm_le

end CriticalEmbedding.Convergence.Smoothing

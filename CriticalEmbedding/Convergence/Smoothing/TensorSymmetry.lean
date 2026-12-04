import GlobalEmbedding.Offline.SignedSmoothing
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Symmetry of the actual signed smoothing and chartwise two-slot pullback.

The carrier is the continuous bilinear-form carrier used by the existing
tangent Hom bundle. These identities do not require a global frame or an
orientation, and allow the signed kernels used at TeX 3424–3444.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline
open scoped BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bilinear_isSymm_iff_flip (B : E →L[ℝ] E →L[ℝ] ℝ) :
    B.toLinearMap₁₂.IsSymm ↔ B.flip = B := by
  constructor
  · intro h
    ext v w
    exact h.eq w v
  · intro h
    refine ⟨fun v w => ?_⟩
    exact (congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A w v) h)

/-- Pulling back both tensor slots along the same chart differential preserves
symmetry. There is no requirement that the chart differential be orthogonal. -/
theorem bilinearComp_isSymm (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : B.toLinearMap₁₂.IsSymm) (A : V →L[ℝ] E) :
    (B.bilinearComp A A).toLinearMap₁₂.IsSymm := by
  exact ⟨fun v w => hB.eq (A v) (A w)⟩

/-- The flip is a linear isometry, so it commutes with the actual Bochner
integral, including the integral's default value outside its integrable domain. -/
theorem integral_bilinear_flip {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B : X → E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ x, B x ∂μ).flip = ∫ x, (B x).flip ∂μ := by
  exact (LinearIsometry.integral_comp_comm (𝕜 := ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) (μ := μ)
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry B).symm

theorem integral_bilinear_isSymm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ᵐ x ∂μ, (B x).toLinearMap₁₂.IsSymm) :
    (∫ x, B x ∂μ).toLinearMap₁₂.IsSymm := by
  apply (bilinear_isSymm_iff_flip _).2
  rw [integral_bilinear_flip]
  apply integral_congr_ae
  filter_upwards [hB] with x hx
  exact (bilinear_isSymm_iff_flip _).1 hx

section SignedSmoothing
variable [MeasurableSpace E]

/-- Only tensors sampled where the kernel is nonzero need to be symmetric.
This form applies directly to buffered chart extensions and signed kernels. -/
theorem signedSmoothing_isSymm_on_support (μ : Measure E) (K : E → ℝ)
    (b : ℝ) (T : E → V →L[ℝ] V →L[ℝ] ℝ) (x : E)
    (hT : ∀ y, K y ≠ 0 → (T (x - b • y)).toLinearMap₁₂.IsSymm) :
    (signedSmoothing μ K b T x).toLinearMap₁₂.IsSymm := by
  apply integral_bilinear_isSymm
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : K y = 0
  · simp [hy]
  · refine ⟨fun v w => ?_⟩
    change K y * T (x - b • y) v w = K y * T (x - b • y) w v
    exact congrArg (fun z : ℝ => K y * z) ((hT y hy).eq v w)

theorem signedSmoothing_isSymm (μ : Measure E) (K : E → ℝ)
    (b : ℝ) (T : E → V →L[ℝ] V →L[ℝ] ℝ)
    (hT : ∀ y, (T y).toLinearMap₁₂.IsSymm) (x : E) :
    (signedSmoothing μ K b T x).toLinearMap₁₂.IsSymm :=
  signedSmoothing_isSymm_on_support μ K b T x (fun _ _ => hT _)

end SignedSmoothing

/-- The actual finite atlas formula: smooth locally, pull both slots back into
the same tangent fiber, and sum with the partition weights. Symmetry needs no
positivity assumption on either the convolution kernel or the weights. -/
theorem weighted_chart_pullback_isSymm {ι : Type*} (s : Finset ι)
    (weight : ι → ℝ) (A : ι → V →L[ℝ] E)
    (T : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hT : ∀ i ∈ s, (T i).toLinearMap₁₂.IsSymm) :
    (∑ i ∈ s, weight i • (T i).bilinearComp (A i) (A i)).toLinearMap₁₂.IsSymm := by
  refine ⟨fun v w => ?_⟩
  change (∑ i ∈ s, weight i • (T i).bilinearComp (A i) (A i)) v w =
    (∑ i ∈ s, weight i • (T i).bilinearComp (A i) (A i)) w v
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℝ => weight i * z) ((hT i hi).eq (A i v) (A i w))

#print axioms bilinear_isSymm_iff_flip
#print axioms bilinearComp_isSymm
#print axioms integral_bilinear_flip
#print axioms integral_bilinear_isSymm
#print axioms signedSmoothing_isSymm_on_support
#print axioms signedSmoothing_isSymm
#print axioms weighted_chart_pullback_isSymm

end CriticalEmbedding.Convergence.Smoothing

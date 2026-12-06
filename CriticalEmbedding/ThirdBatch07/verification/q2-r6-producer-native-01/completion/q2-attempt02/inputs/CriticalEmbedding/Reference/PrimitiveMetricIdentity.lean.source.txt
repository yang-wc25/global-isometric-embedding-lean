import CriticalEmbedding.Foundations.Target
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# The metric change under one primitive correction

TeX 257–275. Work on the patch of the current immersion with its chosen
normal pair. All derivative statements are at a specified point, so the
frame fields may be arbitrary outside that patch.
-/

noncomputable section
open Manifold ContinuousLinearMap Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.Reference

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- The rotating unit vector in the chosen normal plane. -/
def primitiveCircle (θ : ℝ) (e₁ e₂ : E m) : E m := Real.cos θ • e₁ + Real.sin θ • e₂

/-- The angular derivative of the rotating vector. -/
def primitiveTangent (θ : ℝ) (e₁ e₂ : E m) : E m := -Real.sin θ • e₁ + Real.cos θ • e₂

/-- The physical displacement used on the patch. -/
def primitiveCorrection (freq : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E m) (x : M) : E m :=
  (a x / freq) • primitiveCircle (freq * φ x) (e₁ x) (e₂ x)

/-- The slow derivative term includes derivatives of both frame vectors. -/
def primitiveRemainder (freq : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E m)
    (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) : E m :=
  mvfderiv 𝓘(ℝ, E n) a x v • primitiveCircle (freq * φ x) (e₁ x) (e₂ x) +
    a x • (Real.cos (freq * φ x) • mvfderiv 𝓘(ℝ, E n) e₁ x v +
      Real.sin (freq * φ x) • mvfderiv 𝓘(ℝ, E n) e₂ x v)

private theorem mvfderiv_scalar_postcomp {f : M → ℝ} {x : M} {q : ℝ → ℝ} {dq : ℝ}
    (hq : HasDerivAt q dq (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) f x)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (q ∘ f) x v = dq * mvfderiv 𝓘(ℝ, E n) f x v := by
  rw [mvfderiv_comp_apply x hq.differentiableAt.mdifferentiableAt hf,
    mvfderiv_eq_fderiv, hq.hasFDerivAt.fderiv]
  change mvfderiv 𝓘(ℝ, E n) f x v * dq = _
  exact mul_comm _ _

/-- Direct differentiation of the physical displacement at nonzero frequency. -/
theorem mvfderiv_primitiveCorrection {freq : ℝ} (hfreq : freq ≠ 0) (a φ : M → ℝ)
    (e₁ e₂ : M → E m) (x : M)
    (ha : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) a x)
    (hφ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ x)
    (h₁ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₁ x)
    (h₂ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₂ x)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (primitiveCorrection freq a φ e₁ e₂) x v =
      (a x * mvfderiv 𝓘(ℝ, E n) φ x v) • primitiveTangent (freq * φ x) (e₁ x) (e₂ x) +
        freq⁻¹ • primitiveRemainder freq a φ e₁ e₂ x v := by
  let c := (fun t : ℝ ↦ Real.cos (freq * t)) ∘ φ
  let s := (fun t : ℝ ↦ Real.sin (freq * t)) ∘ φ
  let α := (fun t : ℝ ↦ t / freq) ∘ a
  have hθ : HasDerivAt (fun t : ℝ ↦ freq * t) freq (φ x) := by
    simpa using (hasDerivAt_id (φ x)).const_mul freq
  have hc' := hθ.cos
  have hs' := hθ.sin
  have hα' : HasDerivAt (fun t : ℝ ↦ t / freq) freq⁻¹ (a x) := by
    simpa using (hasDerivAt_id (a x)).div_const freq
  have hc := hc'.differentiableAt.mdifferentiableAt.comp x hφ
  have hs := hs'.differentiableAt.mdifferentiableAt.comp x hφ
  have hα := hα'.differentiableAt.mdifferentiableAt.comp x ha
  have hdc := mvfderiv_scalar_postcomp hc' hφ v
  have hds := mvfderiv_scalar_postcomp hs' hφ v
  have hdα := mvfderiv_scalar_postcomp hα' ha v
  change mvfderiv 𝓘(ℝ, E n) c x v = _ at hdc
  change mvfderiv 𝓘(ℝ, E n) s x v = _ at hds
  change mvfderiv 𝓘(ℝ, E n) α x v = _ at hdα
  change mvfderiv 𝓘(ℝ, E n) (α • (c • e₁ + s • e₂)) x v = _
  rw [mvfderiv_smul hα ((hc.smul h₁).add (hs.smul h₂)), mvfderiv_add (hc.smul h₁) (hs.smul h₂),
    mvfderiv_smul hc h₁, mvfderiv_smul hs h₂]
  simp only [add_apply, smul_apply, smulRight_apply, Pi.add_apply, Pi.smul_apply',
    hdc, hds, hdα, α, c, s, Function.comp_apply, primitiveRemainder, primitiveTangent, primitiveCircle]
  match_scalars <;> field_simp [hfreq]

/-- An orthonormal pair supplies unit radial and tangential directions at every angle. -/
theorem primitive_circle_frame_unit (θ : ℝ) (e₁ e₂ : E m)
    (h₁ : inner ℝ e₁ e₁ = 1) (h₂ : inner ℝ e₂ e₂ = 1) (h₁₂ : inner ℝ e₁ e₂ = 0) :
    inner ℝ (primitiveCircle θ e₁ e₂) (primitiveCircle θ e₁ e₂) = 1 ∧
    inner ℝ (primitiveTangent θ e₁ e₂) (primitiveTangent θ e₁ e₂) = 1 := by
  have h₂₁ : inner ℝ e₂ e₁ = 0 := (real_inner_comm _ _).trans h₁₂
  constructor <;>
    simp only [primitiveCircle, primitiveTangent, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h₁, h₂, h₁₂, h₂₁] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- H1, with both mixed terms, evaluated at two arbitrary tangent vectors.
The displacement and the updated immersion appearing in the metric are
the actual functions. The normal fields are required to be orthonormal
and normal to the current immersion only at the evaluation point. -/
theorem inducedMetric_primitiveCorrection {freq : ℝ} (hfreq : freq ≠ 0) (P : M → E m)
    (a φ : M → ℝ) (e₁ e₂ : M → E m) (x : M)
    (hP : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) P x)
    (ha : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) a x)
    (hφ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ x)
    (he₁ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₁ x)
    (he₂ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₂ x)
    (h₁ : inner ℝ (e₁ x) (e₁ x) = 1) (h₂ : inner ℝ (e₂ x) (e₂ x) = 1)
    (h₁₂ : inner ℝ (e₁ x) (e₂ x) = 0)
    (hn₁ : ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₁ x) = 0)
    (hn₂ : ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₂ x) = 0)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    let T := primitiveTangent (freq * φ x) (e₁ x) (e₂ x)
    let ξ := mvfderiv 𝓘(ℝ, E n) φ x
    let J := fun z ↦ mvfderiv 𝓘(ℝ, E n) P x z + (a x * ξ z) • T
    let B := primitiveRemainder freq a φ e₁ e₂ x
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P + primitiveCorrection freq a φ e₁ e₂) x v w -
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x v w - (a x)^2 * ξ v * ξ w =
      freq⁻¹ * (inner ℝ (J v) (B w) + inner ℝ (B v) (J w)) +
      (freq⁻¹)^2 * inner ℝ (B v) (B w) := by
  intro T ξ J B
  let D := mvfderiv 𝓘(ℝ, E n) P x
  have hT : inner ℝ T T = 1 := (primitive_circle_frame_unit (freq * φ x) (e₁ x) (e₂ x) h₁ h₂ h₁₂).2
  have hnormal (z) : inner ℝ (D z) T = 0 := by
    simp only [D, T, primitiveTangent, inner_add_right, real_inner_smul_right, hn₁, hn₂, mul_zero, add_zero]
  have hnormal' (z) : inner ℝ T (D z) = 0 := (real_inner_comm _ _).trans (hnormal z)
  have hJJ : inner ℝ (J v) (J w) = inner ℝ (D v) (D w) + (a x)^2 * ξ v * ξ w := by
    change inner ℝ (D v + (a x * ξ v) • T) (D w + (a x * ξ w) • T) = _
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hnormal, hnormal', hT]
    ring
  have hZ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) (primitiveCorrection freq a φ e₁ e₂) x := by
    have hθ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (fun y => freq * φ y) x :=
      mdifferentiableAt_const.mul hφ
    exact (ha.mul mdifferentiableAt_const).smul
      (((Real.differentiable_cos.differentiableAt.mdifferentiableAt.comp x hθ).smul he₁).add
       ((Real.differentiable_sin.differentiableAt.mdifferentiableAt.comp x hθ).smul he₂))
  have hJ (z) : mvfderiv 𝓘(ℝ, E n) (P + primitiveCorrection freq a φ e₁ e₂) x z =
      J z + freq⁻¹ • B z := by
    rw [mvfderiv_add hP hZ, add_apply, mvfderiv_primitiveCorrection hfreq a φ e₁ e₂ x ha hφ he₁ he₂ z]
    exact (add_assoc _ _ _).symm
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (P + primitiveCorrection freq a φ e₁ e₂) x v)
    (mvfderiv 𝓘(ℝ, E n) (P + primitiveCorrection freq a φ e₁ e₂) x w) -
    inner ℝ (D v) (D w) - _ = _
  rw [hJ v, hJ w]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hJJ]
  ring

/-- A bound containing only the fixed amplitude and frame derivatives. -/
def primitiveRemainderBound (a : M → ℝ) (e₁ e₂ : M → E m) (x : M)
    (v : TangentSpace 𝓘(ℝ, E n) x) : ℝ :=
  |mvfderiv 𝓘(ℝ, E n) a x v| +
    |a x| * (‖mvfderiv 𝓘(ℝ, E n) e₁ x v‖ + ‖mvfderiv 𝓘(ℝ, E n) e₂ x v‖)

/-- The actual remainder is controlled at every frequency by the same
amplitude and frame derivatives, including where the amplitude vanishes. -/
theorem primitiveRemainder_norm_le (freq : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E m) (x : M)
    (h₁ : inner ℝ (e₁ x) (e₁ x) = 1) (h₂ : inner ℝ (e₂ x) (e₂ x) = 1)
    (h₁₂ : inner ℝ (e₁ x) (e₂ x) = 0) (v : TangentSpace 𝓘(ℝ, E n) x) :
    ‖primitiveRemainder freq a φ e₁ e₂ x v‖ ≤ primitiveRemainderBound a e₁ e₂ x v := by
  let θ := freq * φ x
  let U := primitiveCircle θ (e₁ x) (e₂ x)
  have hu : inner ℝ U U = 1 := (primitive_circle_frame_unit θ _ _ h₁ h₂ h₁₂).1
  rw [real_inner_self_eq_norm_sq] at hu
  have hU : ‖U‖ = 1 := by nlinarith [norm_nonneg U]
  let d₁ := mvfderiv 𝓘(ℝ, E n) e₁ x v
  let d₂ := mvfderiv 𝓘(ℝ, E n) e₂ x v
  have hframes : ‖Real.cos θ • d₁ + Real.sin θ • d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using add_le_add
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (norm_nonneg d₁))
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) (norm_nonneg d₂))
  change ‖mvfderiv 𝓘(ℝ, E n) a x v • U + a x • (Real.cos θ • d₁ + Real.sin θ • d₂)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, hU, Real.norm_eq_abs, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hframes (abs_nonneg _))

/-- The value price and differential price of this same actual correction.
The principal price has coefficient one in front of the phase gradient. -/
theorem primitiveCorrection_norm_bounds {freq : ℝ} (hfreq : 0 < freq) (a φ : M → ℝ)
    (e₁ e₂ : M → E m) (x : M)
    (ha : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) a x)
    (hφ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ x)
    (he₁ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₁ x)
    (he₂ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₂ x)
    (h₁ : inner ℝ (e₁ x) (e₁ x) = 1) (h₂ : inner ℝ (e₂ x) (e₂ x) = 1)
    (h₁₂ : inner ℝ (e₁ x) (e₂ x) = 0) (v : TangentSpace 𝓘(ℝ, E n) x) :
    ‖primitiveCorrection freq a φ e₁ e₂ x‖ = |a x| / freq ∧
    ‖mvfderiv 𝓘(ℝ, E n) (primitiveCorrection freq a φ e₁ e₂) x v‖ ≤
      |a x * mvfderiv 𝓘(ℝ, E n) φ x v| + freq⁻¹ * primitiveRemainderBound a e₁ e₂ x v := by
  let θ := freq * φ x
  let U := primitiveCircle θ (e₁ x) (e₂ x)
  let T := primitiveTangent θ (e₁ x) (e₂ x)
  obtain ⟨hU', hT'⟩ : inner ℝ U U = 1 ∧ inner ℝ T T = 1 := primitive_circle_frame_unit θ _ _ h₁ h₂ h₁₂
  rw [real_inner_self_eq_norm_sq] at hU' hT'
  have hU : ‖U‖ = 1 := by nlinarith [norm_nonneg U]
  have hT : ‖T‖ = 1 := by nlinarith [norm_nonneg T]
  constructor
  · change ‖(a x / freq) • U‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hfreq, hU, mul_one]
  · rw [mvfderiv_primitiveCorrection hfreq.ne' a φ e₁ e₂ x ha hφ he₁ he₂ v]
    refine (norm_add_le _ _).trans ?_
    change ‖(a x * mvfderiv 𝓘(ℝ, E n) φ x v) • T‖ + ‖freq⁻¹ • _‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hT, mul_one, abs_of_pos (inv_pos.mpr hfreq)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (primitiveRemainder_norm_le freq a φ e₁ e₂ x h₁ h₂ h₁₂ v) (inv_nonneg.mpr hfreq.le))

private theorem abs_primitive_metric_error_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (jv jw bv bw : X) {s J B : ℝ} (hs : 0 ≤ s)
    (hjv : ‖jv‖ ≤ J) (hjw : ‖jw‖ ≤ J) (hbv : ‖bv‖ ≤ B) (hbw : ‖bw‖ ≤ B) :
    |s * (inner ℝ jv bw + inner ℝ bv jw) + s^2 * inner ℝ bv bw| ≤
      2 * s * J * B + s^2 * B^2 := by
  have hJ := (norm_nonneg jv).trans hjv
  have hB := (norm_nonneg bv).trans hbv
  have hcross : |inner ℝ jv bw + inner ℝ bv jw| ≤ J * B + B * J :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hjv hbw (norm_nonneg _) hJ))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hbv hjw (norm_nonneg _) hB)))
  have hslow : |inner ℝ bv bw| ≤ B * B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hbv hbw (norm_nonneg _) hB)
  calc
    _ ≤ |s * (inner ℝ jv bw + inner ℝ bv jw)| + |s^2 * inner ℝ bv bw| := abs_add_le _ _
    _ ≤ s * (J * B + B * J) + s^2 * (B * B) := by
      simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg s)]
      exact add_le_add (mul_le_mul_of_nonneg_left hcross hs) (mul_le_mul_of_nonneg_left hslow (sq_nonneg _))
    _ = _ := by ring

/-- A single sufficiently large frequency meets the metric and position
tolerances and the excess derivative tolerance for every tested tangent
direction on the patch. The three size bounds refer only to the fixed
input fields, before the frequency is chosen. For the operator norm, take
all unit tangent vectors as the tested directions. -/
theorem eventually_primitiveCorrection_estimates
    (P : M → E m) (a φ : M → ℝ) (e₁ e₂ : M → E m) (K : Set M)
    (test : (x : M) → Set (TangentSpace 𝓘(ℝ, E n) x))
    (hP : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) P x)
    (ha : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) a x)
    (hφ : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) φ x)
    (he₁ : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₁ x)
    (he₂ : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) e₂ x)
    (h₁ : ∀ x ∈ K, inner ℝ (e₁ x) (e₁ x) = 1) (h₂ : ∀ x ∈ K, inner ℝ (e₂ x) (e₂ x) = 1)
    (h₁₂ : ∀ x ∈ K, inner ℝ (e₁ x) (e₂ x) = 0)
    (hn₁ : ∀ x ∈ K, ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₁ x) = 0)
    (hn₂ : ∀ x ∈ K, ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₂ x) = 0)
    {A J B : ℝ} (hA : ∀ x ∈ K, |a x| ≤ A)
    (hJ : ∀ x ∈ K, ∀ v ∈ test x, ‖mvfderiv 𝓘(ℝ, E n) P x v‖ + |a x * mvfderiv 𝓘(ℝ, E n) φ x v| ≤ J)
    (hB : ∀ x ∈ K, ∀ v ∈ test x, primitiveRemainderBound a e₁ e₂ x v ≤ B)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ freq : ℝ in Filter.atTop, ∀ x ∈ K,
      ‖primitiveCorrection freq a φ e₁ e₂ x‖ < τ ∧
      (∀ v ∈ test x, ‖mvfderiv 𝓘(ℝ, E n) (primitiveCorrection freq a φ e₁ e₂) x v‖ ≤
          |a x * mvfderiv 𝓘(ℝ, E n) φ x v| + τ) ∧
      ∀ v ∈ test x, ∀ w ∈ test x,
        |GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P + primitiveCorrection freq a φ e₁ e₂) x v w -
          GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
          (a x)^2 * mvfderiv 𝓘(ℝ, E n) φ x v * mvfderiv 𝓘(ℝ, E n) φ x w| < τ := by
  have hAc : ContinuousAt (fun s : ℝ => s * A) 0 := by fun_prop
  have hBc : ContinuousAt (fun s : ℝ => s * B) 0 := by fun_prop
  have hEc : ContinuousAt (fun s : ℝ => 2 * s * J * B + s^2 * B^2) 0 := by fun_prop
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, s * A < τ ∧ s * B < τ ∧ 2*s*J*B + s^2*B^2 < τ :=
    (hAc.eventually_lt_const (by simpa using hτ)).and
      ((hBc.eventually_lt_const (by simpa using hτ)).and (hEc.eventually_lt_const (by simpa using hτ)))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), tendsto_inv_atTop_zero hsmall] with freq hf hs
  intro x hx
  have hnorm := primitiveCorrection_norm_bounds hf a φ e₁ e₂ x (ha x hx) (hφ x hx) (he₁ x hx) (he₂ x hx)
    (h₁ x hx) (h₂ x hx) (h₁₂ x hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hnorm 0).1, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left (hA x hx) (inv_nonneg.mpr hf.le)).trans_lt hs.1
  · intro v hv
    exact (hnorm v).2.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hB x hx v hv) (inv_nonneg.mpr hf.le)).trans hs.2.1.le))
  · intro v hv w hw
    let T := primitiveTangent (freq * φ x) (e₁ x) (e₂ x)
    let principal (z : TangentSpace 𝓘(ℝ, E n) x) :=
      mvfderiv 𝓘(ℝ, E n) P x z + (a x * mvfderiv 𝓘(ℝ, E n) φ x z) • T
    have hT : inner ℝ T T = 1 := (primitive_circle_frame_unit _ _ _ (h₁ x hx) (h₂ x hx) (h₁₂ x hx)).2
    rw [real_inner_self_eq_norm_sq] at hT
    have hTnorm : ‖T‖ = 1 := by nlinarith [norm_nonneg T]
    have hj (z) (hz : z ∈ test x) : ‖principal z‖ ≤ J := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hTnorm, mul_one]
      exact hJ x hx z hz
    have hb (z) (hz : z ∈ test x) : ‖primitiveRemainder freq a φ e₁ e₂ x z‖ ≤ B :=
      (primitiveRemainder_norm_le freq a φ e₁ e₂ x (h₁ x hx) (h₂ x hx) (h₁₂ x hx) z).trans (hB x hx z hz)
    rw [inducedMetric_primitiveCorrection hf.ne' P a φ e₁ e₂ x (hP x hx) (ha x hx) (hφ x hx) (he₁ x hx)
      (he₂ x hx) (h₁ x hx) (h₂ x hx) (h₁₂ x hx) (hn₁ x hx) (hn₂ x hx) v w]
    exact (abs_primitive_metric_error_le (principal v) (principal w) _ _ (inv_nonneg.mpr hf.le)
      (hj v hv) (hj w hw) (hb v hv) (hb w hw)).trans_lt hs.2.2

section CompactPatch

open Bundle
open scoped Bundle

variable [IsManifold 𝓘(ℝ, E n) ∞ M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)]
  [IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)]

set_option backward.isDefEq.respectTransparency false in
/-- On a compact patch, the derivative of a C¹ vector-valued function
has a uniform operator norm bound in the chosen tangent metric. Smoothness
is needed only at the points of the patch. -/
theorem exists_bound_mvfderiv_on_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set M} (hK : IsCompact K) (f : M → V)
    (hf : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, V) 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v, ‖mvfderiv 𝓘(ℝ, E n) f x v‖ ≤ C * ‖v‖ := by
  classical
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, V)
  let T := TangentSpace I (M := M)
  have localBound (x : M) (hx : x ∈ K) :
      ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ v, ‖mvfderiv I f y v‖ ≤ C * ‖v‖ := by
    let e := trivializationAt (E n) T x
    let A := inTangentCoordinates I J id f (mfderiv I J f) x
    have hA : ContinuousAt A x := ((hf x hx).mfderiv_const (m := 0) (by norm_num)).continuousAt
    obtain ⟨L, hL, hbound⟩ := eventually_norm_trivializationAt_lt (E n) T x
    have hnear : ∀ᶠ y in 𝓝 x, ‖A y‖ < ‖A x‖ + 1 := hA.norm.eventually_lt_const (by linarith)
    have hbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    refine ⟨(‖A x‖ + 1) * L, ?_⟩
    filter_upwards [hnear, hbound, e.open_baseSet.mem_nhds hbase] with y hAy he hy
    intro v
    let w := e.continuousLinearMapAt ℝ y v
    have hback : e.symm y (e.linearMapAt ℝ y v) = v := by
      convert! (e.continuousLinearEquivAt ℝ y hy).symm_apply_apply v
      simp [Trivialization.coe_continuousLinearEquivAt_eq _ hy]
    have heval : A y w = mvfderiv I f y (e.symm y w) := by
      simp [A, I, J, inTangentCoordinates, inCoordinates, mvfderiv, e, T, Trivialization.symmL_apply _ hy]
      rfl
    have hcomp : A y w = mvfderiv I f y v := heval.trans (congrArg (mvfderiv I f y) hback)
    have hw : ‖w‖ ≤ L * ‖v‖ :=
      ((e.continuousLinearMapAt ℝ y).le_opNorm v).trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
    rw [← hcomp]
    calc
      _ ≤ ‖A y‖ * ‖w‖ := (A y).le_opNorm w
      _ ≤ (‖A x‖ + 1) * (L * ‖v‖) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have onPatch (x : K) : ∃ C : ℝ, ∀ᶠ y : K in 𝓝 x, ∀ v, ‖mvfderiv I f y.val v‖ ≤ C * ‖v‖ := by
    obtain ⟨C, hC⟩ := localBound x.val x.property
    exact ⟨C, (continuous_subtype_val.tendsto x).eventually hC⟩
  choose C' hC' using onPatch
  obtain ⟨t, ht⟩ := finite_cover_nhds
    (U := fun z : K => {y : K | ∀ v, ‖mvfderiv I f y.val v‖ ≤ C' z * ‖v‖}) hC'
  refine ⟨∑ i ∈ t, |C' i|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro x hx v
  have hcover : (⟨x,hx⟩ : K) ∈ ⋃ p ∈ t, {y : K | ∀ w, ‖mvfderiv I f y.val w‖ ≤ C' p * ‖w‖} :=
    ht.symm ▸ Set.mem_univ _
  obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp hcover
  exact (h v).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (C' i)) hp)) (norm_nonneg v))

end CompactPatch

/-- The correction vanishes on a neighborhood of every point outside the
amplitude's topological support, independently of how the frame is defined there. -/
theorem primitiveCorrection_eventually_zero_of_notMem_tsupport
    (freq : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E m) {x : M} (hx : x ∉ tsupport a) :
    primitiveCorrection freq a φ e₁ e₂ =ᶠ[𝓝 x] (fun _ : M => 0) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  change a y = 0 at hy
  simp [primitiveCorrection, hy]

/-- Extending the amplitude-supported correction by zero is smooth, even if
the normal fields and phase have no regularity away from that support. -/
theorem contMDiff_primitiveCorrection_of_tsupport (freq : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E m)
    (ha : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ a x)
    (hφ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ φ x)
    (h₁ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ e₁ x)
    (h₂ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ e₂ x) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (primitiveCorrection freq a φ e₁ e₂) := by
  intro x
  by_cases hx : x ∈ tsupport a
  · have hθ : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun y => freq * φ y) x :=
      (freq • ContinuousLinearMap.id ℝ ℝ).contDiff.comp_contMDiffAt (hφ x hx)
    have hα : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun y => a y / freq) x := by
      have hα := (freq⁻¹ • ContinuousLinearMap.id ℝ ℝ).contDiff.comp_contMDiffAt (ha x hx)
      change ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (fun y => freq⁻¹ * a y) x at hα
      simpa only [div_eq_inv_mul] using hα
    have smulSmooth {s : M → ℝ} {f : M → E m}
        (hs : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ s x)
        (hf : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ f x) :
        ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (fun y => s y • f y) x :=
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E m →L[ℝ] E m).contDiff.comp_contMDiffAt hs).clm_apply hf
    exact smulSmooth hα ((smulSmooth (Real.contDiff_cos.comp_contMDiffAt hθ) (h₁ x hx)).add
      (smulSmooth (Real.contDiff_sin.comp_contMDiffAt hθ) (h₂ x hx)))
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (primitiveCorrection_eventually_zero_of_notMem_tsupport freq a φ e₁ e₂ hx)

private theorem mvfderiv_congr_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv 𝓘(ℝ, E n) f x = mvfderiv 𝓘(ℝ, E n) g x := by
  ext v
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, V) (f x) =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) (L v))
    (h.mfderiv_eq (I := 𝓘(ℝ, E n)) (I' := 𝓘(ℝ, V)))

/-- On the complement of the topological support the original physical
metric is unchanged, without any normal frame assumption at these points. -/
theorem primitiveCorrection_outside_tsupport (freq : ℝ) (P : M → E m)
    (a φ : M → ℝ) (e₁ e₂ : M → E m) {x : M} (hx : x ∉ tsupport a) :
    primitiveCorrection freq a φ e₁ e₂ x = 0 ∧
    mvfderiv 𝓘(ℝ, E n) (primitiveCorrection freq a φ e₁ e₂) x = 0 ∧
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P + primitiveCorrection freq a φ e₁ e₂) x =
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x := by
  have hzero := primitiveCorrection_eventually_zero_of_notMem_tsupport freq a φ e₁ e₂ hx
  refine ⟨hzero.self_of_nhds, (mvfderiv_congr_germ hzero).trans (mvfderiv_const _), ?_⟩
  have htotal : P + primitiveCorrection freq a φ e₁ e₂ =ᶠ[𝓝 x] P := by
    filter_upwards [hzero] with y hy
    change P y + primitiveCorrection freq a φ e₁ e₂ y = P y
    rw [hy, add_zero]
  ext v w
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (P + primitiveCorrection freq a φ e₁ e₂) x v)
    (mvfderiv 𝓘(ℝ, E n) (P + primitiveCorrection freq a φ e₁ e₂) x w) = _
  rw [mvfderiv_congr_germ htotal]
  rfl

open Bundle in
open scoped Bundle in
/-- The compactly supported H1 correction on the entire physical manifold.
A single large frequency gives any prescribed positive tolerance for the metric,
position and excess differential cost, in the supplied smooth metric. Only
the patch containing the amplitude's support requires the normal frame. -/
theorem eventually_primitiveCorrection_of_compact_support [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (P : M → E m) (a φ : M → ℝ) (e₁ e₂ : M → E m) (hK : HasCompactSupport a)
    (hP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ P)
    (ha : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ a x)
    (hφ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ φ x)
    (he₁ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ e₁ x)
    (he₂ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ e₂ x)
    (h₁ : ∀ x ∈ tsupport a, inner ℝ (e₁ x) (e₁ x) = 1)
    (h₂ : ∀ x ∈ tsupport a, inner ℝ (e₂ x) (e₂ x) = 1)
    (h₁₂ : ∀ x ∈ tsupport a, inner ℝ (e₁ x) (e₂ x) = 0)
    (hn₁ : ∀ x ∈ tsupport a, ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₁ x) = 0)
    (hn₂ : ∀ x ∈ tsupport a, ∀ v, inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (e₂ x) = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ freq : ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (P + primitiveCorrection freq a φ e₁ e₂)) ∧
    ∀ᶠ freq : ℝ in atTop, ∀ x : M,
      ‖primitiveCorrection freq a φ e₁ e₂ x‖ < τ ∧
      (∀ v : TangentSpace 𝓘(ℝ, E n) x, ‖v‖ ≤ 1 →
        ‖mvfderiv 𝓘(ℝ, E n) (primitiveCorrection freq a φ e₁ e₂) x v‖ ≤ |a x * mvfderiv 𝓘(ℝ, E n) φ x v| + τ) ∧
      ∀ v w : TangentSpace 𝓘(ℝ, E n) x, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P + primitiveCorrection freq a φ e₁ e₂) x v w -
         GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
         (a x)^2 * mvfderiv 𝓘(ℝ, E n) φ x v * mvfderiv 𝓘(ℝ, E n) φ x w| < τ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  refine ⟨fun freq => hP.add (contMDiff_primitiveCorrection_of_tsupport freq a φ e₁ e₂ ha hφ he₁ he₂), ?_⟩
  have hc : IsCompact (tsupport a) := hK
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn (f := a)
    (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
  have hAu (x) (hx : x ∈ tsupport a) : |a x| ≤ |A| :=
    (hA x hx).trans (le_abs_self _)
  have bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V)
      (hf : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, V) ∞ f x) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport a, ∀ v : TangentSpace 𝓘(ℝ, E n) x,
        ‖v‖ ≤ 1 → ‖mvfderiv 𝓘(ℝ, E n) f x v‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := exists_bound_mvfderiv_on_compact hc f
      (fun x hx => (hf x hx).of_le (by simp))
    refine ⟨C, hC, fun x hx v hv => (hbound x hx v).trans ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hC
  obtain ⟨Cp, _, hp⟩ := bound P (fun x _ ↦ hP x)
  obtain ⟨Cs, hCs, hs⟩ := bound φ hφ
  obtain ⟨Ca, _, hda⟩ := bound a ha
  obtain ⟨C₁, hC₁, hd₁⟩ := bound e₁ he₁
  obtain ⟨C₂, hC₂, hd₂⟩ := bound e₂ he₂
  let test (x : M) := {v : TangentSpace 𝓘(ℝ, E n) x | ‖v‖ ≤ 1}
  have hprincipal (x) (hx : x ∈ tsupport a) (v) (hv : v ∈ test x) :
      ‖mvfderiv 𝓘(ℝ, E n) P x v‖ + |a x * mvfderiv 𝓘(ℝ, E n) φ x v| ≤ Cp + |A| * Cs := by
    rw [abs_mul]
    exact add_le_add (hp x hx v hv)
      (mul_le_mul (hAu x hx) (hs x hx v hv) (abs_nonneg _) (abs_nonneg A))
  have hslow (x) (hx : x ∈ tsupport a) (v) (hv : v ∈ test x) :
      primitiveRemainderBound a e₁ e₂ x v ≤ Ca + |A| * (C₁ + C₂) :=
    add_le_add (hda x hx v hv) (mul_le_mul (hAu x hx)
      (add_le_add (hd₁ x hx v hv) (hd₂ x hx v hv)) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg A))
  have hpatch := eventually_primitiveCorrection_estimates P a φ e₁ e₂ (tsupport a) test
    (fun x _ => (hP x).mdifferentiableAt (by simp)) (fun x hx => (ha x hx).mdifferentiableAt (by simp))
    (fun x hx => (hφ x hx).mdifferentiableAt (by simp)) (fun x hx => (he₁ x hx).mdifferentiableAt (by simp))
    (fun x hx => (he₂ x hx).mdifferentiableAt (by simp)) h₁ h₂ h₁₂ hn₁ hn₂ hAu hprincipal hslow hτ
  filter_upwards [hpatch] with freq hfreq
  intro x
  by_cases hx : x ∈ tsupport a
  · obtain ⟨hval, hder, herr⟩ := hfreq x hx
    exact ⟨hval, hder, fun v w hv hw => herr v hv w hw⟩
  · obtain ⟨hz, hd, hg⟩ := primitiveCorrection_outside_tsupport (n := n) freq P a φ e₁ e₂ hx
    have hax : a x = 0 := image_eq_zero_of_notMem_tsupport hx
    refine ⟨by simpa only [hz, norm_zero] using hτ, ?_, ?_⟩
    · intro v _
      simpa only [hd, zero_apply, norm_zero, hax, zero_mul, abs_zero, zero_add] using hτ.le
    · intro v w _ _
      simpa only [hg, sub_self, hax, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, abs_zero] using hτ

end CriticalEmbedding.Reference

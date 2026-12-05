import CriticalEmbedding.NewBatch08.SchwartzPacketJets

/-!
# Fixed sampled coefficients of centered positions

At TeX 2982–2985 each packet at a site has one scalar coefficient. Keeping
the site fixed while taking observation derivatives, as at TeX 3094–3099,
allows the coefficient to be absorbed into the actual reference profile.
-/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Profile

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The whole finite seminorm table is homogeneous, including at scalar zero. -/
theorem schwartzPacketPrice_smul (K k : ℕ) (c : ℝ) (f : 𝓢(E, V)) :
    schwartzPacketPrice K k (c • f) = |c| * schwartzPacketPrice K k f := by
  unfold schwartzPacketPrice
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  ring

/-- The scalar in a reference packet remains constant under affine placement. -/
theorem centeredPosition_smul (d : ℝ) (p : E) (c : ℝ) (f : 𝓢(E, V)) :
    centeredPosition d p (c • f) = c • centeredPosition d p f := by
  funext x
  change d • (c • f (d⁻¹ • (x-p))) = c • (d • f (d⁻¹ • (x-p)))
  exact smul_comm d c _

end Profile

/-- The mass is the spatial quadrature weight. The intensity and the angular
weight are numbers evaluated at this one site. -/
def sampledPacketCoefficient (mass t ω : ℝ) : ℝ :=
  Real.sqrt mass * Real.sqrt (t * ω)

/-- Squaring the actual sampled amplitude restores one spatial mass. -/
theorem sampledPacketCoefficient_sq {mass t ω : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ t)
    (hω : 0 ≤ ω) : sampledPacketCoefficient mass t ω ^ 2 = mass * t * ω := by
  rw [sampledPacketCoefficient, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt (mul_nonneg ht hω)]
  ring

/-- A nonnegative root recovered on a guarded patch can be inserted at its
sampled value. This also covers a zero of the guard. -/
theorem sampledPacketCoefficient_eq_of_root (mass ω : ℝ) {a t : ℝ} (ha : 0 ≤ a)
    (hroot : a^2 = t) :
    sampledPacketCoefficient mass t ω = Real.sqrt mass * a * Real.sqrt ω := by
  rw [← hroot, sampledPacketCoefficient, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

/-- The nonnegative sampled amplitude acts exactly on the physical packet price. -/
theorem schwartzPacketPrice_sampled [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K k : ℕ) (mass t ω : ℝ) (f : 𝓢(E, V)) :
    schwartzPacketPrice K k (sampledPacketCoefficient mass t ω • f) =
      sampledPacketCoefficient mass t ω * schwartzPacketPrice K k f := by
  have hc : 0 ≤ sampledPacketCoefficient mass t ω :=
    mul_nonneg (Real.sqrt_nonneg mass) (Real.sqrt_nonneg (t*ω))
  rw [schwartzPacketPrice_smul, abs_of_nonneg hc]

/-- Both slots of the native self-pair come from the same physical sampled
position. Their two fixed scalar factors give the sampled intensity exactly. -/
theorem sampled_metric_self_eq [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {mass t ω : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ t) (hω : 0 ≤ ω)
    (d : ℝ) (p : E) (f : 𝓢(E, V)) (u v : E) :
    nativeMetricPairOn Set.univ (sampledPacketCoefficient mass t ω • centeredPosition d p f)
        (sampledPacketCoefficient mass t ω • centeredPosition d p f) u v =
      fun x ↦ (mass*t*ω) * nativeMetricPairOn Set.univ
        (centeredPosition d p f) (centeredPosition d p f) u v x := by
  funext x
  simp only [nativeMetricPairOn, nativeVelocityOn, fderivWithin_univ, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← sampledPacketCoefficient_sq hm ht hω]
  ring

#print axioms schwartzPacketPrice_smul
#print axioms centeredPosition_smul
#print axioms sampledPacketCoefficient
#print axioms sampledPacketCoefficient_sq
#print axioms sampledPacketCoefficient_eq_of_root
#print axioms schwartzPacketPrice_sampled
#print axioms sampled_metric_self_eq

end CriticalEmbedding.NewBatch08

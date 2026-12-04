import GlobalEmbedding.Paper.PlanarOrbitPrimitive

/-!
# Actual periodic primitives for the one-spare pulse

Fixed paper 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX 2044–2063.
The first primitive is the literal weighted period integral. An arbitrary
nonzero angular period is retained, so passing from period one to period
`2 * Real.pi` includes the required derivative factors. No supplied
antiderivative or finite Fourier expansion is used.
-/

noncomputable section
open MeasureTheory Set Manifold
open scoped Topology ContDiff

namespace CriticalEmbedding.Installation.PulsePrimitive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Normalized integral over one period, expressed on the fixed unit interval. -/
def periodMean (T : ℝ) (f : ℝ → V) : V := ∫ t in (0 : ℝ)..1, f (T*t)

/-- The genuine period-one weighted integral from the pinned export. -/
def unitPrimitive (f : ℝ → V) (θ : ℝ) : V :=
  ∫ t in (0 : ℝ)..1, t • f (t+θ)

/-- Physical-angle primitive: both the input and output scaling are explicit. -/
def periodicPrimitive (T : ℝ) (f : ℝ → V) (θ : ℝ) : V :=
  T • unitPrimitive (fun t => f (T*t)) (θ/T)

/-- The same actual integral operator is applied twice. -/
def twicePrimitive (T : ℝ) (f : ℝ → V) : ℝ → V :=
  periodicPrimitive T (periodicPrimitive T f)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem normalized_periodic (T : ℝ) (f : ℝ → V)
    (hp : Function.Periodic f T) : Function.Periodic (fun t => f (T*t)) 1 := by
  intro t
  simpa only [mul_add, mul_one] using hp (T*t)

theorem unitPrimitive_hasDerivAt (f : ℝ → V) (hf : Continuous f)
    (hp : Function.Periodic f 1) (θ : ℝ) :
    HasDerivAt (unitPrimitive f) (f θ - ∫ t in (0 : ℝ)..1, f t) θ :=
  GlobalEmbedding.Paper.planarPeriodicPrimitive_hasDerivAt f hf hp θ

omit [CompleteSpace V] in
theorem unitPrimitive_periodic (f : ℝ → V) (hp : Function.Periodic f 1) :
    Function.Periodic (unitPrimitive f) 1 := by
  intro θ
  unfold unitPrimitive
  congr 1
  funext t
  rw [← add_assoc, hp]

theorem unitPrimitive_average_zero (f : ℝ → V) (hf : Continuous f)
    (hp : Function.Periodic f 1) (hm : (∫ t in (0 : ℝ)..1, f t) = 0) :
    (∫ t in (0 : ℝ)..1, unitPrimitive f t) = 0 :=
  GlobalEmbedding.Paper.planarPeriodicPrimitive_average_zero f hf hp hm

theorem unitPrimitive_contDiff (f : ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (unitPrimitive f) := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 • f (p.2+p.1)) :=
    contDiff_snd.smul (hf.comp (contDiff_snd.add contDiff_fst))
  have h := GlobalEmbedding.Paper.contDiffOn_compact_parameter_integral
    (⊤ : ℕ∞) Set.univ isOpen_univ _ hF.contDiffOn
  change ContDiff ℝ ∞ (fun θ => ∫ t in (0 : ℝ)..1, t • f (t+θ))
  simpa only [
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc] using (contDiffOn_univ.mp h)

/-- The displayed primitive differentiates in the physical angular variable. -/
theorem periodicPrimitive_hasDerivAt (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (θ : ℝ) :
    HasDerivAt (periodicPrimitive T f) (f θ-periodMean T f) θ := by
  have hd := (unitPrimitive_hasDerivAt (fun t => f (T*t))
    (hf.comp (continuous_const.mul continuous_id))
    (normalized_periodic T f hp) (θ/T)).scomp θ ((hasDerivAt_id θ).div_const T)
  have hs : HasDerivAt
      (fun y => T • unitPrimitive (fun t => f (T*t)) (y/T))
      (T • ((1/T) • (f (T*(θ/T))-periodMean T f))) θ := hd.const_smul T
  have hc : T*(θ/T) = θ := by field_simp
  change HasDerivAt (fun y => T • unitPrimitive (fun t => f (T*t)) (y/T))
    (f θ-periodMean T f) θ
  simpa only [smul_smul, one_div,
    mul_inv_cancel₀ hT, one_smul, hc, periodMean] using hs

omit [CompleteSpace V] in
theorem periodicPrimitive_periodic (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hp : Function.Periodic f T) : Function.Periodic (periodicPrimitive T f) T := by
  intro θ
  unfold periodicPrimitive
  rw [add_div, div_self hT, unitPrimitive_periodic _ (normalized_periodic T f hp)]

theorem periodicPrimitive_continuous (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) :
    Continuous (periodicPrimitive T f) :=
  (show Differentiable ℝ (periodicPrimitive T f) from fun θ =>
    (periodicPrimitive_hasDerivAt T hT f hf hp θ).differentiableAt).continuous

theorem periodicPrimitive_contDiff (T : ℝ) (f : ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (periodicPrimitive T f) := by
  have h := unitPrimitive_contDiff (fun t => f (T*t))
    (hf.comp (contDiff_const.mul contDiff_id))
  exact contDiff_const.smul (h.comp (contDiff_id.div_const T))

theorem periodicPrimitive_average_zero (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0) :
    periodMean T (periodicPrimitive T f) = 0 := by
  have hc (t : ℝ) : T*t/T = t := by field_simp
  have hm' : (∫ t in (0 : ℝ)..1, unitPrimitive (fun z => f (T*z)) t) = 0 :=
    unitPrimitive_average_zero (fun z => f (T*z))
      (hf.comp (continuous_const.mul continuous_id)) (normalized_periodic T f hp) hm
  unfold periodMean
  simp only [periodicPrimitive, hc]
  rw [intervalIntegral.integral_smul, hm', smul_zero]

omit [CompleteSpace V] in
/-- The physical formula also equals an integral of translations by `T*t`. -/
theorem periodicPrimitive_eq_integral (T : ℝ) (hT : T ≠ 0) (f : ℝ → V) (θ : ℝ) :
    periodicPrimitive T f θ = T • ∫ t in (0 : ℝ)..1, t • f (T*t+θ) := by
  unfold periodicPrimitive unitPrimitive
  congr 1
  congr 1
  funext t
  congr 2
  field_simp

theorem twicePrimitive_hasDerivAt (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0)
    (θ : ℝ) : HasDerivAt (twicePrimitive T f) (periodicPrimitive T f θ) θ := by
  have h := periodicPrimitive_hasDerivAt T hT (periodicPrimitive T f)
    (periodicPrimitive_continuous T hT f hf hp)
    (periodicPrimitive_periodic T hT f hp) θ
  simpa only [periodicPrimitive_average_zero T hT f hf hp hm, sub_zero,
    twicePrimitive] using h

theorem twicePrimitive_secondDeriv (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0)
    (θ : ℝ) : HasDerivAt (deriv (twicePrimitive T f)) (f θ) θ := by
  have hderiv : deriv (twicePrimitive T f) = periodicPrimitive T f := by
    funext t
    exact (twicePrimitive_hasDerivAt T hT f hf hp hm t).deriv
  rw [hderiv]
  simpa only [hm, sub_zero] using periodicPrimitive_hasDerivAt T hT f hf hp θ

omit [CompleteSpace V] in
theorem twicePrimitive_periodic (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hp : Function.Periodic f T) : Function.Periodic (twicePrimitive T f) T :=
  periodicPrimitive_periodic T hT _ (periodicPrimitive_periodic T hT f hp)

theorem twicePrimitive_average_zero (T : ℝ) (hT : T ≠ 0) (f : ℝ → V)
    (hf : Continuous f) (hp : Function.Periodic f T) (hm : periodMean T f = 0) :
    periodMean T (twicePrimitive T f) = 0 :=
  periodicPrimitive_average_zero T hT _ (periodicPrimitive_continuous T hT f hf hp)
    (periodicPrimitive_periodic T hT f hp) (periodicPrimitive_average_zero T hT f hf hp hm)

theorem twicePrimitive_contDiff (T : ℝ) (f : ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (twicePrimitive T f) :=
  periodicPrimitive_contDiff T _ (periodicPrimitive_contDiff T f hf)

#print axioms periodicPrimitive_hasDerivAt
#print axioms periodicPrimitive_average_zero
#print axioms periodicPrimitive_contDiff
#print axioms twicePrimitive_hasDerivAt
#print axioms twicePrimitive_secondDeriv
#print axioms twicePrimitive_periodic
#print axioms twicePrimitive_average_zero
#print axioms twicePrimitive_contDiff

end CriticalEmbedding.Installation.PulsePrimitive

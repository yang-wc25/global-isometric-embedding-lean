import CriticalEmbedding.NewBatch05.FourierAngleBridge
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Uniform approximation by real trigonometric polynomials on the radian torus -/

noncomputable section

open CriticalEmbedding.Installation.TerminalHaar
open CriticalEmbedding.Coefficients.Continuation
open scoped BigOperators

namespace CriticalEmbedding.NewBatch05

/-- The original finite cosine and sine tables approximate any continuous real
observable uniformly on the physical angle torus. -/
theorem exists_torusPolynomial_uniform_approximation
    {P : Type*} [Fintype P] (h : C(AngularTorus P, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ),
      ∀ θ : AngularTorus P, |torusPolynomial p θ - h θ| < ε := by
  classical
  let e : UnitAddCircle ≃ₜ Real.Angle :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
  let angle : UnitAddTorus P ≃ₜ AngularTorus P := Homeomorph.piCongrRight (fun _ : P => e)
  let hc : C(UnitAddTorus P, ℂ) :=
    ⟨fun u => (h (angle u) : ℂ), Complex.continuous_ofReal.comp (h.continuous.comp angle.continuous)⟩
  have hdense : hc ∈ closure
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := P))) : Set C(UnitAddTorus P, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨q, hq, hclose⟩ := Metric.mem_closure_iff.mp hdense ε hε
  obtain ⟨c, hsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let a := Finsupp.mapRange Complex.re (by simp) c
  let b := Finsupp.mapRange (fun z : ℂ => -z.im) (by simp) c
  have hvalue (u : UnitAddTorus P) :
      q u = ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k u := by
    let ev : C(UnitAddTorus P, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ u
    have heval := congrArg (fun f : C(UnitAddTorus P, ℂ) => ev f) hsum.symm
    simpa only [Finsupp.sum, map_sum, map_smul, ev, ContinuousMap.evalCLM_apply, smul_eq_mul]
      using heval
  have hpoly (u : UnitAddTorus P) : torusPolynomial (a, b) (angle u) = (q u).re := by
    let φ (k : P → ℤ) := integerRowCharacter k (angle u)
    have hphase (k : P → ℤ) : UnitAddTorus.mFourier k u = ((φ k).toCircle : ℂ) :=
      mFourier_eq_physical_integer_character P k u
    change a.sum (fun k x => x * (φ k).cos) + b.sum (fun k x => x * (φ k).sin) = _
    rw [show a.sum (fun k x => x * (φ k).cos) = c.sum (fun k z => z.re * (φ k).cos) from
      Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    rw [show b.sum (fun k x => x * (φ k).sin) = c.sum (fun k z => -z.im * (φ k).sin) from
      Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    rw [hvalue u]
    change (∑ k ∈ c.support, (c k).re * (φ k).cos) +
        (∑ k ∈ c.support, -(c k).im * (φ k).sin) =
      Complex.reCLM (∑ k ∈ c.support, c k * UnitAddTorus.mFourier k u)
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hphase, Real.Angle.coe_toCircle, Complex.reCLM_apply, Complex.mul_re]
    simp [sub_eq_add_neg]
  refine ⟨(a, b), ?_⟩
  intro θ
  let u := angle.symm θ
  have ha : angle u = θ := angle.apply_symm_apply θ
  have hr : torusPolynomial (a, b) θ = (q u).re := ha ▸ hpoly u
  calc
    |torusPolynomial (a, b) θ - h θ| = |(hc u - q u).re| := by
      rw [hr, Complex.sub_re]
      change |(q u).re - h θ| = |h (angle u) - (q u).re|
      rw [ha, abs_sub_comm]
    _ ≤ ‖hc u - q u‖ := Complex.abs_re_le_norm _
    _ ≤ ‖hc - q‖ := (hc - q).norm_coe_le_norm u
    _ < ε := by simpa only [dist_eq_norm] using hclose

#print axioms exists_torusPolynomial_uniform_approximation

end CriticalEmbedding.NewBatch05

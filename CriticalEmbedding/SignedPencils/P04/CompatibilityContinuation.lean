import CriticalEmbedding.SignedPencils.P04.BinaryCompatibility
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Smooth continuation of the simple compatibility root in real coefficient
space, in the right-plane chart of manuscript lines 1952–1954. -/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology
open scoped ComplexConjugate ContDiff

private noncomputable def rootEquation (u : (ℂ × ℝ) × ℂ) : ℂ :=
  u.1.1 + u.1.2 • u.2 + Complex.conjCLE u.1.1 * u.2 ^ 2

private theorem smooth_rootEquation : ContDiff ℝ ∞ rootEquation := by
  unfold rootEquation
  fun_prop

/-- In the two-coefficient real parameter space, a nonzero middle
coefficient produces a smooth, locally unique root near the normalized mark. -/
theorem exists_smooth_root_coefficients (d : ℝ) (hd : d ≠ 0) :
    ∃ g : ℂ × ℝ → ℂ, g (0,d) = 0 ∧ ContDiffAt ℝ ∞ g (0,d) ∧
      (∀ᶠ p in 𝓝 ((0,d) : ℂ × ℝ), p.1 + p.2 • g p + Complex.conjCLE p.1 * g p ^ 2 = 0) ∧
      (∀ᶠ w : (ℂ × ℝ) × ℂ in 𝓝 (((0,d),0) : (ℂ × ℝ) × ℂ),
        w.1.1 + w.1.2 • w.2 + Complex.conjCLE w.1.1 * w.2 ^ 2 = 0 ↔ g w.1 = w.2) := by
  let p₀ : ℂ × ℝ := (0,d)
  let u : (ℂ × ℝ) × ℂ := (p₀,0)
  have hu : rootEquation u = 0 := by simp [rootEquation, u, p₀]
  have hC : ContDiffAt ℝ ∞ rootEquation u := smooth_rootEquation.contDiffAt
  have hder := (hC.differentiableAt (by simp)).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ (0 : ℂ))
  have hpart : (fderiv ℝ rootEquation u) ∘L ContinuousLinearMap.inr ℝ (ℂ × ℝ) ℂ =
      d • ContinuousLinearMap.id ℝ ℂ := by
    apply hder.unique
    have heq : rootEquation ∘ (fun s : ℂ => (p₀,s)) = ⇑(d • ContinuousLinearMap.id ℝ ℂ) := by
      funext s
      simp [rootEquation, p₀]
    rw [heq]
    exact (d • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  have hInv : ((fderiv ℝ rootEquation u) ∘L ContinuousLinearMap.inr ℝ (ℂ × ℝ) ℂ).IsInvertible := by
    rw [hpart]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    all_goals ext x; simp [smul_smul, hd]
  let g := hC.implicitFunction (by simp) hInv
  refine ⟨g, hC.implicitFunction_apply_self (by simp) hInv, hC.contDiffAt_implicitFunction _ _, ?_, ?_⟩
  · exact (hC.eventually_apply_implicitFunction (by simp) hInv).mono fun p hp => hp.trans hu
  · filter_upwards [hC.eventually_apply_eq_iff_implicitFunction (by simp) hInv] with w hw
    change rootEquation w = 0 ↔ g w.1 = w.2
    rw [← hu]
    exact hw

@[local fun_prop] private theorem contDiffAt_ofReal_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun t => (f t : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

@[local fun_prop] private theorem contDiffAt_conj_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun t => conj (f t)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

@[local fun_prop] private theorem contDiffAt_im_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun t => (f t).im) x :=
  Complex.imCLM.contDiff.contDiffAt.comp x hf

/-- Pullback along the actual two real contraction tables. The two coefficients
are the constant term of the quadratic and the off-diagonal Hermitian entry. -/
theorem exists_smooth_compatibility_root {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P Q : E → Fin 2 → Fin 2 → ℝ) (x₀ : E)
    (hP : ContDiffAt ℝ ∞ P x₀) (hQ : ContDiffAt ℝ ∞ Q x₀)
    (hroot : compatibilityChart (P x₀) (Q x₀) 0 = 0)
    (him : (hermitianOffDiagonal (P x₀) (Q x₀)).im ≠ 0) :
    ∃ g : E → ℂ, g x₀ = 0 ∧ ContDiffAt ℝ ∞ g x₀ ∧
      (∀ᶠ x in 𝓝 x₀, compatibilityChart (P x) (Q x) (g x) = 0) ∧
      (∀ᶠ w : E × ℂ in 𝓝 (x₀,0), compatibilityChart (P w.1) (Q w.1) w.2 = 0 ↔ g w.1 = w.2) := by
  let p (x : E) : ℂ × ℝ := (compatibilityChart (P x) (Q x) 0, -4 * (hermitianOffDiagonal (P x) (Q x)).im)
  have hp : ContDiffAt ℝ ∞ p x₀ := by
    unfold p compatibilityChart hermitianOffDiagonal rightContraction
    simp only [div_eq_mul_inv]
    fun_prop
  let d := -4 * (hermitianOffDiagonal (P x₀) (Q x₀)).im
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) him
  have hbase : p x₀ = (0,d) := by simp [p,d,hroot]
  obtain ⟨g, hg, hs, hz, hu⟩ := exists_smooth_root_coefficients d hd
  have hs' : ContDiffAt ℝ ∞ g (p x₀) := by rw [hbase]; exact hs
  have hz' : ∀ᶠ x in 𝓝 x₀, (p x).1 + (p x).2 • g (p x) + Complex.conjCLE (p x).1 * g (p x) ^ 2 = 0 :=
    hp.continuousAt.tendsto.eventually (by rw [hbase]; exact hz)
  have hfirst : ContinuousAt (p ∘ Prod.fst : E × ℂ → ℂ × ℝ) (x₀,0) :=
    ContinuousAt.comp (f := Prod.fst) (g := p) (x := (x₀, (0 : ℂ))) hp.continuousAt continuousAt_fst
  have hpair : ContinuousAt (fun w : E × ℂ => (p w.1,w.2)) (x₀,0) :=
    hfirst.prodMk continuousAt_snd
  have heq (x : E) (z : ℂ) : compatibilityChart (P x) (Q x) z =
      (p x).1 + (p x).2 • z + Complex.conjCLE (p x).1 * z^2 := by
    rw [compatibilityChart_expansion]
    simp [p, Complex.real_smul, mul_comm]
  refine ⟨g ∘ p, by change g (p x₀) = 0; rw [hbase, hg],
    hs'.comp x₀ hp, ?_, ?_⟩
  · filter_upwards [hz'] with x hx
    rw [heq]
    exact hx
  · have hU := hpair.tendsto.eventually (by simpa only [hbase] using hu)
    filter_upwards [hU] with w hw
    rw [heq]
    exact hw

#print axioms exists_smooth_root_coefficients
#print axioms exists_smooth_compatibility_root

end CriticalEmbedding.SignedPencils.P04

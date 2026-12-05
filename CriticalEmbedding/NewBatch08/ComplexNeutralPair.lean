import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! # The real Euclidean metric of a complex packet

At a single site the scalar carrier has norm one. Pairing the real
velocities in two tangent slots gives the sum of the Hermitian component
and the component with doubled carrier in TeX 2972–2979. Both enter with
coefficient one half. The amplitudes may differ in the two slots.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

private theorem twice_real_pair (a b : ℂ) :
    2 * a.re * b.re = (conj a * b).re + (a * b).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Separate the two signed products in the actual scalar real pairing. -/
theorem realCarrier_pair_component (u a b : ℂ) (hu : ‖u‖ = 1) :
    2 * (u * a).re * (u * b).re = (conj a * b).re + (u^2 * (a * b)).re := by
  have hunit : conj u * u = 1 := by simp [Complex.conj_mul', hu]
  rw [twice_real_pair, map_mul]
  congr 1
  · congr 1
    calc
      conj u * conj a * (u * b) = (conj u * u) * (conj a * b) := by ring
      _ = _ := by rw [hunit, one_mul]
  · congr 1
    ring

variable {ι : Type*} [Fintype ι]

/-- The finite real target vector with entries $\operatorname{Re}(u a_i)$. -/
def realCarrierSlots (u : ℂ) (a : ι → ℂ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (u * a i).re)

/-- The first term is independent of the unit carrier, while its square
multiplies the complete bilinear contraction in the second term. -/
theorem realCarrier_inner_split (u : ℂ) (hu : ‖u‖ = 1) (a b : ι → ℂ) :
    ⟪realCarrierSlots u a, realCarrierSlots u b⟫ =
      (∑ i, conj (a i) * b i).re / 2 + (u^2 * ∑ i, a i * b i).re / 2 := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, realCarrierSlots, PiLp.toLp_apply]
  have h : 2 * ∑ i, (u * a i).re * (u * b i).re =
      (∑ i, conj (a i) * b i).re + (u^2 * ∑ i, a i * b i).re := by
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [← mul_assoc] using realCarrier_pair_component u (a i) (b i) hu
  rw [← add_div]
  exact (eq_div_iff (two_ne_zero' ℝ)).2 ((mul_comm _ _).trans h)

/-- An arbitrary material-coordinate derivative of the same finite
Euclidean pairing. The pointwise identity is needed throughout the buffer.
Carrier and slots can vary with the observation point. -/
theorem realCarrier_inner_jet_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) {x : E} (hx : x ∈ s) (k : ℕ) (u : E → ℂ)
    (hu : ∀ y ∈ s, ‖u y‖ = 1) (a b : E → ι → ℂ) :
    iteratedFDerivWithin ℝ k (fun y =>
      ⟪realCarrierSlots (u y) (a y), realCarrierSlots (u y) (b y)⟫) s x =
      iteratedFDerivWithin ℝ k (fun y =>
        (∑ i, conj (a y i) * b y i).re / 2 +
        ((u y)^2 * ∑ i, a y i * b y i).re / 2) s x :=
  iteratedFDerivWithin_congr (fun y hy => realCarrier_inner_split (u y) (hu y hy) (a y) (b y)) hx k

#print axioms realCarrier_pair_component
#print axioms realCarrier_inner_split
#print axioms realCarrier_inner_jet_split

end CriticalEmbedding.NewBatch08

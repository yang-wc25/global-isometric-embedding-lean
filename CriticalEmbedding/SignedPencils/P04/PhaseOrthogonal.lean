import CriticalEmbedding.SignedPencils.P04.PositivePhaseGraph
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Pointwise symplectic linear algebra for the positive Lagrangian extension
in manuscript line 1956. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

/-- The standard cotangent symplectic form as a bilinear form. -/
def phaseForm : LinearMap.BilinForm ℂ V :=
  LinearMap.mk₂ ℂ phaseSymplectic
    (by intro a b c; simp [phaseSymplectic, add_dotProduct]; ring)
    (by intro r a b; simp [phaseSymplectic, smul_dotProduct, mul_sub])
    (by intro a b c; simp [phaseSymplectic, dotProduct_add]; ring)
    (by intro r a b; simp [phaseSymplectic, dotProduct_smul, mul_sub])

@[simp] theorem phaseForm_apply (x y : V) : phaseForm x y = phaseSymplectic x y := rfl

theorem phaseForm_skew (x y : V) : phaseForm x y = -phaseForm y x := by
  unfold phaseForm
  simp only [LinearMap.mk₂_apply, phaseSymplectic]
  rw [dotProduct_comm x.1 y.2, dotProduct_comm x.2 y.1]
  ring

theorem phaseForm_isAlt : (phaseForm (ι := ι)).IsAlt := by
  intro z
  simp [phaseSymplectic, dotProduct_comm z.1 z.2]

theorem phaseForm_nondegenerate : (phaseForm (ι := ι)).Nondegenerate := by
  classical
  have hleft : (phaseForm (ι := ι)).SeparatingLeft := by
    intro z hz
    apply Prod.ext
    · funext i
      simpa [phaseSymplectic, dotProduct_single_one] using hz (0, Pi.single i 1)
    · funext i
      simpa [phaseSymplectic, dotProduct_single_one] using hz (Pi.single i 1,0)
  exact ⟨hleft, fun z hz => hleft z fun y => by rw [phaseForm_skew z y, hz, neg_zero]⟩

/-- The diagonal Hermitian scalar agrees with the symplectic pairing of a
vector with its conjugate, including the factor two and its sign. -/
theorem phaseForm_star_self (z : V) :
    phaseForm (star z) z = ((2 * phaseHermitianValue z : ℝ) : ℂ) * Complex.I := by
  change star z.1 ⬝ᵥ z.2 - star z.2 ⬝ᵥ z.1 = _
  rw [star_dotProduct z.2 z.1]
  exact Complex.sub_conj _

theorem phaseHermitianValue_star (z : V) :
    phaseHermitianValue (star z) = -phaseHermitianValue z := by
  change (star (star z.1) ⬝ᵥ star z.2).im = -(star z.1 ⬝ᵥ z.2).im
  rw [star_star, dotProduct_star, dotProduct_comm z.2 (star z.1)]
  exact Complex.conj_im _

/-- On a conjugation-stable complex subspace, vanishing of all diagonal
Hermitian scalars forces the whole symplectic restriction to vanish. -/
theorem phaseForm_zero_of_hermitian_diagonal_zero (W : Submodule ℂ V)
    (hstar : ∀ z ∈ W, star z ∈ W) (hz : ∀ z ∈ W, phaseHermitianValue z = 0)
    (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) : phaseForm x y = 0 := by
  have hd (v : V) (hv : v ∈ W) : phaseForm (star v) v = 0 := by
    rw [phaseForm_star_self, hz v hv]
    simp
  have hadd (u v : V) (hu : u ∈ W) (hv : v ∈ W) :
      phaseForm (star u) v + phaseForm (star v) u = 0 := by
    have hh := hd (u+v) (W.add_mem hu hv)
    rw [star_add, map_add] at hh
    simp only [LinearMap.add_apply, map_add, hd u hu, hd v hv, zero_add, add_zero] at hh
    simpa only [add_comm] using hh
  let u := star x
  have hu : u ∈ W := hstar x hx
  have h₁ := hadd u y hu hy
  have h₂ := hadd u (Complex.I • y) hu (W.smul_mem _ hy)
  simp only [star_smul, map_smul, LinearMap.smul_apply, Complex.star_def,
    Complex.conj_I, smul_eq_mul, neg_mul] at h₂
  have hdiff : Complex.I * (phaseForm (star u) y - phaseForm (star y) u) = 0 := by
    rw [mul_sub, sub_eq_add_neg]
    exact h₂
  have heq := (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
  have h : phaseForm (star u) y = 0 := by
    linear_combination h₁ / 2 + heq / 2
  simpa [u] using h

/-- Every nonzero conjugation-stable nondegenerate symplectic subspace of
the complexified real phase space contains a positive vector. -/
theorem exists_positive_in_phase_complement (W : Submodule ℂ V) (hW : W ≠ ⊥)
    (hstar : ∀ z ∈ W, star z ∈ W) (hn : (phaseForm.restrict W).Nondegenerate) :
    ∃ z ∈ W, 0 < phaseHermitianValue z := by
  by_contra! hf
  have hz (z : V) (h : z ∈ W) : phaseHermitianValue z = 0 := by
    have ha := hf z h
    have hb := hf (star z) (hstar z h)
    rw [phaseHermitianValue_star] at hb
    linarith
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hvan : (⟨v,hv⟩ : W) = 0 := hn.1 _ fun w =>
    phaseForm_zero_of_hermitian_diagonal_zero W hstar hz v hv w w.property
  exact hv0 (congrArg Subtype.val hvan)

#print axioms phaseForm_nondegenerate
#print axioms phaseForm_zero_of_hermitian_diagonal_zero
#print axioms exists_positive_in_phase_complement

end CriticalEmbedding.SignedPencils.P04

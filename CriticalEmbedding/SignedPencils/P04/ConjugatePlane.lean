import CriticalEmbedding.SignedPencils.P04.PhaseOrthogonal
import Mathlib.LinearAlgebra.Dimension.Free

/-! The doubled positive phase plane and its two conjugate summands. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

def conjugatePhaseSpace (P : Submodule ℂ V) : Submodule ℂ V :=
  P.comap (starLinearEquiv ℂ).toLinearMap

omit [Fintype ι] in
@[simp] theorem mem_conjugatePhaseSpace (P : Submodule ℂ V) (x : V) :
    x ∈ conjugatePhaseSpace P ↔ star x ∈ P := Iff.rfl

theorem finrank_conjugatePhaseSpace (P : Submodule ℂ V) :
    Module.finrank ℂ (conjugatePhaseSpace P) = Module.finrank ℂ P := by
  let e : conjugatePhaseSpace P ≃ₗ[ℝ] P :=
    { toFun := fun x => ⟨star x.val, x.property⟩
      invFun := fun x => ⟨star x.val, by simp⟩
      left_inv := fun x => Subtype.ext (star_star _)
      right_inv := fun x => Subtype.ext (star_star _)
      map_add' := fun x y => Subtype.ext (star_add _ _)
      map_smul' := fun r x => Subtype.ext (by simp [star_smul]) }
  have h := e.finrank_eq
  have hdim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod]
    simp
  rw [← Module.finrank_mul_finrank ℝ ℂ (conjugatePhaseSpace P),
    ← Module.finrank_mul_finrank ℝ ℂ P, hdim] at h
  omega

theorem phaseForm_conjugate (x y : V) : phaseForm (star x) (star y) = star (phaseForm x y) := by
  change star x.1 ⬝ᵥ star y.2 - star x.2 ⬝ᵥ star y.1 = star (x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
  rw [star_dotProduct_star, star_dotProduct_star, star_sub, dotProduct_comm x.1 y.2,
    dotProduct_comm x.2 y.1]

theorem phaseValue_zero_of_star_pair_zero {z : V} (h : phaseForm (star z) z = 0) :
    phaseHermitianValue z = 0 := by
  rw [phaseForm_star_self] at h
  have hh := (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero
  have hr := Complex.ofReal_eq_zero.mp hh
  linarith

theorem conjugate_closed_double (P : Submodule ℂ V) {x : V}
    (hx : x ∈ P ⊔ conjugatePhaseSpace P) : star x ∈ P ⊔ conjugatePhaseSpace P := by
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
  rw [star_add, add_comm]
  exact Submodule.add_mem_sup (show star q ∈ P from hq) (by simpa using hp)

theorem doubled_phase_separating (P : Submodule ℂ V)
    (hpos : ∀ z ∈ P, z ≠ 0 → 0 < phaseHermitianValue z)
    (hi : ∀ x ∈ P, ∀ y ∈ P, phaseForm x y = 0)
    {z : V} (hz : z ∈ P ⊔ conjugatePhaseSpace P)
    (ho : ∀ w ∈ P ⊔ conjugatePhaseSpace P, phaseForm w z = 0) : z = 0 := by
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
  have hq' : star q ∈ P := hq
  have hp' : star p ∈ conjugatePhaseSpace P := by simpa using hp
  have hcross : phaseForm (star p) q = 0 := by
    have h := phaseForm_conjugate p (star q)
    simpa only [star_star, hi p hp (star q) hq', star_zero] using h
  have hz₁ := ho (star p) ((le_sup_right : conjugatePhaseSpace P ≤ P ⊔ conjugatePhaseSpace P) hp')
  rw [map_add, hcross, add_zero] at hz₁
  have hp0 : p = 0 := by
    by_contra h
    exact (hpos p hp h).ne' (phaseValue_zero_of_star_pair_zero hz₁)
  subst p
  simp only [zero_add] at ho ⊢
  have hz₂ := phaseValue_zero_of_star_pair_zero (ho (star q)
    ((le_sup_left : P ≤ P ⊔ conjugatePhaseSpace P) hq'))
  have hq0 : star q = 0 := by
    by_contra h
    have hpos' := hpos (star q) hq' h
    rw [phaseHermitianValue_star, hz₂, neg_zero] at hpos'
    exact lt_irrefl _ hpos'
  exact star_eq_zero.mp hq0

/-- Diagonal positivity is additive across two mutually conjugate-symplectic
orthogonal vectors. -/
theorem phaseValue_add_of_orthogonal (x y : V)
    (hx : phaseForm (star x) y = 0) (hy : phaseForm (star y) x = 0) :
    phaseHermitianValue (x+y) = phaseHermitianValue x + phaseHermitianValue y := by
  have heq : phaseForm (star (x+y)) (x+y) = phaseForm (star x) x + phaseForm (star y) y := by
    rw [star_add, map_add]
    simp only [LinearMap.add_apply, map_add, hx, hy, add_zero, zero_add]
  simp only [phaseForm_star_self] at heq
  have h := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] at h
  linarith

theorem phaseValue_smul (c : ℂ) (x : V) :
    phaseHermitianValue (c • x) = Complex.normSq c * phaseHermitianValue x := by
  change (star (c • x.1) ⬝ᵥ (c • x.2)).im = _
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  rfl

#print axioms finrank_conjugatePhaseSpace
#print axioms doubled_phase_separating
#print axioms phaseValue_add_of_orthogonal
#print axioms phaseValue_smul

end CriticalEmbedding.SignedPencils.P04

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The graph coordinate of a positive complex Lagrangian in the real
cotangent coordinates used in manuscript line 1956. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix
open scoped ComplexOrder

/-- Imaginary part of the covector applied to the conjugate position. -/
def phaseHermitianValue {ι : Type*} [Fintype ι] (z : (ι → ℂ) × (ι → ℂ)) : ℝ :=
  (star z.1 ⬝ᵥ z.2).im

/-- The symplectic pairing on position and covector coordinates. -/
def phaseSymplectic {ι : Type*} [Fintype ι] (z w : (ι → ℂ) × (ι → ℂ)) : ℂ :=
  z.1 ⬝ᵥ w.2 - z.2 ⬝ᵥ w.1

/-- Strict positivity alone makes the position projection injective. -/
theorem positive_position_injective {ι : Type*} [Fintype ι]
    (P : Submodule ℂ ((ι → ℂ) × (ι → ℂ)))
    (hpos : ∀ z ∈ P, z ≠ 0 → 0 < phaseHermitianValue z) :
    Function.Injective ((LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)).comp P.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  have hfst : z.val.1 = 0 := hz
  have hzero : z.val = 0 := by
    by_contra h
    have hp := hpos z z.property h
    simp only [phaseHermitianValue, hfst, star_zero, zero_dotProduct, Complex.zero_im, lt_self_iff_false] at hp
  exact Subtype.ext hzero

/-- On a half-dimensional positive isotropic phase space the graph matrix
is uniquely determined, symmetric, and has strictly positive imaginary part.
Every marked row in the subspace obeys the same matrix equation. -/
theorem exists_unique_positive_graph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Submodule ℂ ((ι → ℂ) × (ι → ℂ))) (hd : Module.finrank ℂ P = Fintype.card ι)
    (hpos : ∀ z ∈ P, z ≠ 0 → 0 < phaseHermitianValue z)
    (hiso : ∀ z ∈ P, ∀ w ∈ P, phaseSymplectic z w = 0) :
    ∃! H : Matrix ι ι ℂ,
      (∀ x f : ι → ℂ, (x,f) ∈ P ↔ H *ᵥ x = f) ∧ H.transpose = H ∧
      (∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((fun i j => (H i j).im : Matrix ι ι ℝ) *ᵥ x)) := by
  let pr := (LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)).comp P.subtype
  have hd' : Module.finrank ℂ P = Module.finrank ℂ (ι → ℂ) := by simpa using hd
  let e := LinearEquiv.ofInjectiveOfFinrankEq pr (positive_position_injective P hpos) hd'
  let f := ((LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).comp P.subtype).comp e.symm.toLinearMap
  let H := LinearMap.toMatrix' f
  have hgraph (x y : ι → ℂ) : (x,y) ∈ P ↔ H *ᵥ x = y := by
    rw [show H *ᵥ x = f x from LinearMap.toMatrix'_mulVec f x]
    constructor
    · intro h
      let z : P := ⟨(x,y), h⟩
      have he : e z = x := rfl
      rw [← he]
      change (e.symm (e z)).val.2 = y
      rw [e.symm_apply_apply]
    · intro he
      have hfst : (e.symm x).val.1 = x := e.apply_symm_apply x
      have hsnd : (e.symm x).val.2 = y := he
      have heq : (e.symm x).val = (x,y) := Prod.ext hfst hsnd
      exact heq ▸ (e.symm x).property
  have hz (x : ι → ℂ) : (x,H *ᵥ x) ∈ P := (hgraph x _).2 rfl
  refine ⟨H, ⟨hgraph, ?_, ?_⟩, ?_⟩
  · ext i j
    have h := hiso _ (hz (Pi.single i 1)) _ (hz (Pi.single j 1))
    change H j i = H i j
    symm
    simpa only [phaseSymplectic, sub_eq_zero, single_one_dotProduct, dotProduct_single_one,
      Matrix.mulVec_single_one, Matrix.col_apply] using h
  · intro x hx
    let z : ι → ℂ := fun i => (x i : ℂ)
    have hne : (z, H *ᵥ z) ≠ 0 := by
      intro h
      apply hx
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun (congrArg Prod.fst h) i)
    have h := hpos _ (hz z) hne
    simpa only [phaseHermitianValue, Matrix.mulVec, dotProduct, Pi.star_apply, z,
      Complex.star_def, Complex.conj_ofReal, Complex.im_sum, Complex.im_ofReal_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero] using h
  · intro H' hh
    ext i j
    have h := (hh.1 _ _).mp (hz (Pi.single j 1))
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h i

#print axioms positive_position_injective
#print axioms exists_unique_positive_graph

end CriticalEmbedding.SignedPencils.P04

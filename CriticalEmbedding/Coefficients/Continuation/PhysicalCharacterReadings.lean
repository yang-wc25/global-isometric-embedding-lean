module

public import CriticalEmbedding.Coefficients.Continuation.TangentCharacterDetection
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The real slow map, its integer torus readings and their material
differentials at lines 35, 354, 857, 1193–1196 and 1996–1999. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold
open scoped Classical

variable {ι M J : Type*} [Fintype ι]

/-- The point in the actual period-`2π` torus at radius `s`. -/
noncomputable def physicalTorusPhase (Ψ : M → ι → ℝ) (s : ℝ) (x : M) :
    ι → AddCircle (2 * Real.pi) := fun j => ((Ψ x j / s : ℝ) : AddCircle (2 * Real.pi))

/-- The old integer character of the physical phase is the quotient of its
single real scalar lift. The same material map `Ψ` is used for every row. -/
theorem physicalIntegerCharacter (a : ι → ℤ) (Ψ : M → ι → ℝ) (s : ℝ) (x : M) :
    integerRowCharacter a (physicalTorusPhase Ψ s x) =
      ((dotProduct (fun j => (a j : ℝ)) (Ψ x) / s : ℝ) : AddCircle (2 * Real.pi)) := by
  let Q : ℝ →+ AddCircle (2 * Real.pi) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change (∑ j, a j • Q (Ψ x j / s)) = Q ((∑ j, (a j : ℝ) * Ψ x j) / s)
  rw [Finset.sum_div, map_sum]
  simp only [← map_zsmul, zsmul_eq_mul, mul_div_assoc]

private noncomputable def integerRowCLM (a : ι → ℤ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j, (a j : ℝ) • ContinuousLinearMap.proj j

private theorem integerRowCLM_apply (a : ι → ℤ) (v : ι → ℝ) :
    integerRowCLM a v = dotProduct (fun j => (a j : ℝ)) v := by
  simp [integerRowCLM, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The material derivative of the lifted scalar phase at radius `s` is the
same integer row applied to the derivative of `Ψ`, divided by `s`. -/
theorem mfderiv_physicalCharacterLift (a : ι → ℤ) (Ψ : M → ι → ℝ) (s : ℝ) (x : M)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) Ψ x) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => dotProduct (fun j => (a j : ℝ)) (Ψ y) / s) x w =
      dotProduct (fun j => (a j : ℝ)) (mfderiv I 𝓘(ℝ, ι → ℝ) Ψ x w) / s := by
  let Q : (ι → ℝ) →L[ℝ] ℝ := s⁻¹ • integerRowCLM a
  have heq : (fun y => dotProduct (fun j => (a j : ℝ)) (Ψ y) / s) = fun y => Q (Ψ y) := by
    funext y
    simp [Q, integerRowCLM_apply, div_eq_inv_mul]
  have h := Q.hasFDerivAt.hasMFDerivAt.comp x hΨ.hasMFDerivAt
  let read (f : M → ℝ) : ℝ := mfderiv I 𝓘(ℝ, ℝ) f x w
  calc
    _ = read (fun y => Q (Ψ y)) := congrArg read heq
    _ = Q (mfderiv I 𝓘(ℝ, ι → ℝ) Ψ x w) := DFunLike.congr_fun h.mfderiv w
    _ = _ := by
      let v : ι → ℝ := mfderiv I 𝓘(ℝ, ι → ℝ) Ψ x w
      change s⁻¹ * integerRowCLM a v = dotProduct (fun j => (a j : ℝ)) v / s
      exact (congrArg (fun z : ℝ => s⁻¹ * z) (integerRowCLM_apply a v)).trans
        (div_eq_inv_mul _ _).symm

/-- At unit scale this is the covector `d(b · Ψ)` used for the slow readings. -/
theorem mfderiv_integerSlowReading (a : ι → ℤ) (Ψ : M → ι → ℝ) (x : M)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) Ψ x) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => dotProduct (fun j => (a j : ℝ)) (Ψ y)) x w =
      dotProduct (fun j => (a j : ℝ)) (mfderiv I 𝓘(ℝ, ι → ℝ) Ψ x w) := by
  let b (y : M) := dotProduct (fun j => (a j : ℝ)) (Ψ y)
  let read (f : M → ℝ) : ℝ := mfderiv I 𝓘(ℝ, ℝ) f x w
  have hb : (fun y => b y / 1) = b := funext fun y => div_one (b y)
  exact ((congrArg read hb.symm).trans (mfderiv_physicalCharacterLift a Ψ 1 x hΨ w)).trans (div_one _)

variable {p : ℕ} [Fintype J]

omit [TopologicalSpace M] in
/-- Where the physical phase map has distinct values, at least `L` of its
actual scalar lifts give distinct values in the period-`2π` quotient. -/
theorem physicalReadingsSeparatePhases (A : Matrix J (Fin p) ℤ) (L : ℕ)
    (hreal : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hdet : ∀ m : ℕ, m.Prime → ∀ v : Fin p → ZMod m, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (Ψ : M → Fin p → ℝ) (s : ℝ) (x y : M)
    (hxy : physicalTorusPhase Ψ s x ≠ physicalTorusPhase Ψ s y) :
    L ≤ (Finset.univ.filter fun i =>
      ((dotProduct (fun j => (A i j : ℝ)) (Ψ x) / s : ℝ) : AddCircle (2 * Real.pi)) ≠
      ((dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s : ℝ) : AddCircle (2 * Real.pi))).card := by
  simpa only [physicalIntegerCharacter] using
    torusCharacterSeparation A L hreal hdet _ _ hxy

/-- A material vector with nonzero image under the common slow-map derivative
has at least `L` nonzero actual scalar-phase derivatives at any positive radius. -/
theorem physicalReadingsDetectMaterialDirection (A : Matrix J (Fin p) ℤ) (L : ℕ)
    (hreal : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hbinary : ∀ v : Fin p → ZMod 2, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod 2)) v ≠ 0).card)
    (Ψ : M → Fin p → ℝ) (s : ℝ) (hs : 0 < s) (x : M) (w : TangentSpace I x)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin p → ℝ) Ψ x)
    (hw : mfderiv I 𝓘(ℝ, Fin p → ℝ) Ψ x w ≠ 0) :
    L ≤ (Finset.univ.filter fun i => mfderiv I 𝓘(ℝ, ℝ)
      (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w ≠ 0).card := by
  apply (realTangentRowDetection A L hreal hbinary _ hw).2.trans
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [mfderiv_physicalCharacterLift (A i) Ψ s x hΨ w]
  exact div_ne_zero (Finset.mem_filter.mp hi).2 hs.ne'

#print axioms physicalIntegerCharacter
#print axioms mfderiv_physicalCharacterLift
#print axioms mfderiv_integerSlowReading
#print axioms physicalReadingsSeparatePhases
#print axioms physicalReadingsDetectMaterialDirection

end CriticalEmbedding.Coefficients.Continuation

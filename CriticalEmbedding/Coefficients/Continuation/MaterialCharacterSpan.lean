module

public import CriticalEmbedding.Coefficients.Continuation.PhysicalCharacterReadings
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The common span of any maximal set of selected old character differentials
at a material point, manuscript lines 857, 1322–1325 and 1573. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set

/-- An invertible matrix of scalar readings preserves the span of a possibly
dependent family of vectors, in an arbitrary module over a field. -/
theorem spanRowsOfDetNeZero {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {p : ℕ}
    (C : Matrix (Fin p) (Fin p) K) (hC : C.det ≠ 0) (d : Fin p → W) :
    Submodule.span K (Set.range fun i => ∑ j, C i j • d j) =
      Submodule.span K (Set.range d) := by
  let b (i : Fin p) := ∑ j, C i j • d j
  have recover (i : Fin p) : ∑ j, C⁻¹ i j • b j = d i := by
    calc
      _ = ∑ j, (C⁻¹ * C) i j • d j := by
        simp only [b, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
        exact Finset.sum_comm
      _ = _ := by
        rw [Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC), Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji.symm]
        · simp
  change Submodule.span K (Set.range b) = Submodule.span K (Set.range d)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← recover i]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {p : ℕ}

/-- At each point, any `p` old rows with a nonzero minor span exactly the
coordinate differentials of the same material map. No rank assumption or
frame over the material manifold enters the equality. -/
theorem materialCharacterSpan (A : Matrix J (Fin p) ℤ) (e : Fin p ↪ J)
    (he : (A.submatrix e id).det ≠ 0) (Ψ : M → Fin p → ℝ) (x : M)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin p → ℝ) Ψ x) :
    Submodule.span ℝ (Set.range fun k : Fin p => (mvfderiv I
      (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x : TangentSpace I x →L[ℝ] ℝ)) =
    Submodule.span ℝ (Set.range fun j : Fin p => (mvfderiv I (fun y => Ψ y j) x :
      TangentSpace I x →L[ℝ] ℝ)) := by
  let C := (A.submatrix e id).map (Int.cast : ℤ → ℝ)
  let b (k : Fin p) : TangentSpace I x →L[ℝ] ℝ := mvfderiv I
    (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x
  let coord (j : Fin p) : TangentSpace I x →L[ℝ] ℝ := mvfderiv I (fun y => Ψ y j) x
  let D : TangentSpace I x →L[ℝ] (Fin p → ℝ) := mvfderiv I Ψ x
  let d (j : Fin p) : TangentSpace I x →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp D
  have hcoord (j : Fin p) : coord j = d j := by
    let P : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact (P.hasFDerivAt.hasMFDerivAt.comp x hΨ.hasMFDerivAt).mfderiv
  have hrow (k : Fin p) : b k = ∑ j, C k j • d j := by
    ext w
    calc
      _ = dotProduct (fun j => (A (e k) j : ℝ)) (D w) :=
        mfderiv_integerSlowReading (A (e k)) Ψ x hΨ w
      _ = _ := by simp [C, d, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul]
  have hc : C.det ≠ 0 := by
    change ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast he
  change Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range coord)
  rw [funext hrow, funext hcoord]
  exact spanRowsOfDetNeZero C hc d

#print axioms spanRowsOfDetNeZero
#print axioms materialCharacterSpan

end CriticalEmbedding.Coefficients.Continuation

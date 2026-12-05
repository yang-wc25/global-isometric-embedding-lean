import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Normalization by the actual full normal vectors

Fixed manuscript 1924.  A single invertible real change of the right
vectors orthonormalizes their actual normal images.  Their span, and the
span after every linear reading, are retained.  The statement also allows
an empty family.
-/

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}

/-- Apply a genuine invertible change of coefficient coordinates to a
finite ordered family. -/
noncomputable def reframe (b : Fin n → X)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : Fin n → X :=
  fun i => Fintype.linearCombination ℝ b (A (Pi.single i 1))

theorem span_reframe (b : Fin n → X)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    span ℝ (Set.range (reframe b A)) = span ℝ (Set.range b) := by
  change span ℝ (Set.range fun i =>
    Fintype.linearCombination ℝ b (A (Pi.single i 1))) = span ℝ (Set.range b)
  have h := congrArg (Submodule.map (Fintype.linearCombination ℝ b))
    (((Pi.basisFun ℝ (Fin n)).map A).span_eq)
  simpa only [Submodule.map_span, ← Set.range_comp, Basis.coe_map, Pi.basisFun_apply,
    Function.comp_def, Submodule.map_top, Fintype.range_linearCombination, reframe] using h

theorem span_reading_reframe {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (b : Fin n → X) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (T : X →ₗ[ℝ] Y) :
    span ℝ (Set.range (T ∘ reframe b A)) = span ℝ (Set.range (T ∘ b)) := by
  have h := congrArg (Submodule.map T) (span_reframe b A)
  simpa only [Submodule.map_span, ← Set.range_comp] using h

/-- The normalization acts on the original right vectors by one real
linear equivalence and uses the given full physical normal map. -/
theorem exists_normalizing_reframe {N : Type*} [NormedAddCommGroup N]
    [InnerProductSpace ℝ N] (P : X →ₗ[ℝ] N) (b : Fin n → X)
    (hb : LinearIndependent ℝ (P ∘ b)) :
    ∃ A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      Orthonormal ℝ (P ∘ reframe b A) ∧
      span ℝ (Set.range (reframe b A)) = span ℝ (Set.range b) := by
  let F : (Fin n → ℝ) →ₗ[ℝ] N := Fintype.linearCombination ℝ (P ∘ b)
  have hF : Function.Injective F :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hb
  let e : (Fin n → ℝ) ≃ₗ[ℝ] F.range := LinearEquiv.ofInjective F hF
  have hd : Module.finrank ℝ F.range = n := by
    rw [← e.finrank_eq]
    simp
  let o : OrthonormalBasis (Fin n) ℝ F.range :=
    (stdOrthonormalBasis ℝ F.range).reindex (finCongr hd)
  let A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := o.toBasis.equivFun.symm.trans e.symm
  have hA (i : Fin n) : F (A (Pi.single i 1)) = (o i : N) := by
    have ho : o.toBasis.equivFun.symm (Pi.single i 1) = o i := by
      apply o.toBasis.equivFun.injective
      ext j
      simp
    change (e (e.symm (o.toBasis.equivFun.symm (Pi.single i 1))) : N) = (o i : N)
    rw [e.apply_symm_apply, ho]
  have hread (i : Fin n) : P (reframe b A i) = F (A (Pi.single i 1)) := by
    simp [reframe, F, Fintype.linearCombination_apply, map_sum]
  refine ⟨A, ?_, span_reframe b A⟩
  have hon := o.orthonormal.comp_linearIsometry F.range.subtypeₗᵢ
  convert hon using 1
  funext i
  exact (hread i).trans (hA i)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.span_reframe
#print axioms CriticalEmbedding.SignedPencils.P03.span_reading_reframe
#print axioms CriticalEmbedding.SignedPencils.P03.exists_normalizing_reframe

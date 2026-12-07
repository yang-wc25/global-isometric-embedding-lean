import CriticalEmbedding.SignedPencils.P02.HardyMatrixSymbol
import CriticalEmbedding.SignedPencils.P02.IndexTraceTransport
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite Hilbert amplification with its actual equivariant index

The bounded operator acts coordinatewise on a finite Hilbert sum. Its
algebraic tensor coordinates are explicit on pure tensors. A fixed finite
representation acts through its matrix on those same coordinates. The
kernel and cokernel transport then proves the character product formula.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open scoped TensorProduct

universe u v w

section Coordinates

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : Type v) [Fintype ι] [DecidableEq ι]

def finiteTensorCoordinates : ((ι → ℂ) ⊗[ℂ] E) ≃ₗ[ℂ] HilbertCopies E ι :=
  (TensorProduct.comm ℂ (ι → ℂ) E).trans
    ((TensorProduct.piScalarRight ℂ ℂ E ι).trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).symm.toLinearEquiv)

@[simp] theorem finiteTensorCoordinates_tmul (q : ι → ℂ) (x : E) (i : ι) :
    finiteTensorCoordinates E ι (q ⊗ₜ[ℂ] x) i = q i • x := by
  simp [finiteTensorCoordinates]

end Coordinates

section BoundedCopies

variable {E : Type u} {F : Type w} {G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type v} [Fintype ι] [DecidableEq ι]

def copiesOperator (T : E →L[ℂ] F) : HilbertCopies E ι →L[ℂ] HilbertCopies F ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap (fun _ : ι => T)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).toContinuousLinearMap)

@[simp] theorem copiesOperator_apply (T : E →L[ℂ] F) (x : HilbertCopies E ι) (i : ι) :
    copiesOperator T x i = T (x i) := rfl

theorem copiesOperator_comp (T : E →L[ℂ] F) (S : F →L[ℂ] G) :
    copiesOperator (ι := ι) (S.comp T) = (copiesOperator S).comp (copiesOperator T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => G)).injective
  funext i
  rfl

@[simp] theorem copiesOperator_id :
    copiesOperator (ι := ι) (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).injective
  funext i
  rfl

theorem copiesOperator_sub (T S : E →L[ℂ] F) :
    copiesOperator (ι := ι) (T-S) = copiesOperator T - copiesOperator S := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).injective
  funext i
  rfl

theorem copiesOperator_eq_diagonal (T : E →L[ℂ] E) :
    copiesOperator (ι := ι) T = matrixAmplification (Matrix.diagonal (fun _ : ι => T)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).injective
  funext i
  change T (x i) = matrixAmplification (Matrix.diagonal (fun _ : ι => T)) x i
  simp [matrixAmplification_apply, Matrix.diagonal_apply]

theorem copiesOperator_compact (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    IsCompactOperator (copiesOperator (ι := ι) T) := by
  rw [copiesOperator_eq_diagonal]
  apply matrixAmplification_compact
  intro i j
  by_cases h : i = j
  · simpa [Matrix.diagonal_apply, h] using hT
  · simpa [Matrix.diagonal_apply, h] using
      (isCompactOperator_zero : IsCompactOperator (0 : E → E))

theorem copiesOperator_tmul (T : E →L[ℂ] F) (q : ι → ℂ) (x : E) :
    copiesOperator T (finiteTensorCoordinates E ι (q ⊗ₜ[ℂ] x)) =
      finiteTensorCoordinates F ι (q ⊗ₜ[ℂ] T x) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).injective
  funext i
  change copiesOperator T (finiteTensorCoordinates E ι (q ⊗ₜ[ℂ] x)) i =
    finiteTensorCoordinates F ι (q ⊗ₜ[ℂ] T x) i
  simp only [copiesOperator_apply, finiteTensorCoordinates_tmul, map_smul]

def finiteAmplificationAction (c : Module.End ℂ (ι → ℂ)) (a : E →L[ℂ] E) :
    HilbertCopies E ι →L[ℂ] HilbertCopies E ι :=
  matrixAmplification (fun i j => c (Pi.single j 1) i • a)

theorem finiteAmplificationAction_tmul (c : Module.End ℂ (ι → ℂ)) (a : E →L[ℂ] E)
    (q : ι → ℂ) (x : E) :
    finiteAmplificationAction c a (finiteTensorCoordinates E ι (q ⊗ₜ[ℂ] x)) =
      finiteTensorCoordinates E ι (c q ⊗ₜ[ℂ] a x) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).injective
  funext i
  change matrixAmplification (fun i j => c (Pi.single j 1) i • a)
    (finiteTensorCoordinates E ι (q ⊗ₜ[ℂ] x)) i =
      finiteTensorCoordinates E ι (c q ⊗ₜ[ℂ] a x) i
  simp only [matrixAmplification_apply, ContinuousLinearMap.smul_apply,
    finiteTensorCoordinates_tmul, map_smul, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have hq : (∑ j, q j • Pi.single j (1 : ℂ)) = q := by
    funext k
    simp [Pi.single_apply, eq_comm]
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    using congrArg (fun z : ι → ℂ => c z i) hq

theorem finiteAmplificationAction_intertwines (T : E →L[ℂ] F)
    (a : E →L[ℂ] E) (b : F →L[ℂ] F) (h : ∀ x, T (a x) = b (T x))
    (c : Module.End ℂ (ι → ℂ)) (x : HilbertCopies E ι) :
    copiesOperator T (finiteAmplificationAction c a x) =
      finiteAmplificationAction c b (copiesOperator T x) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).injective
  funext i
  change T (matrixAmplification (fun i j => c (Pi.single j 1) i • a) x i) =
    matrixAmplification (fun i j => c (Pi.single j 1) i • b) (copiesOperator T x) i
  simp only [matrixAmplification_apply, ContinuousLinearMap.smul_apply, copiesOperator_apply,
    map_sum, map_smul, h]

theorem finiteAmplificationAction_involution (c : Module.End ℂ (ι → ℂ))
    (a : E →L[ℂ] E) (hc : ∀ q, c (c q) = q) (ha : ∀ x, a (a x) = x)
    (x : HilbertCopies E ι) :
    finiteAmplificationAction c a (finiteAmplificationAction c a x) = x := by
  obtain ⟨z,rfl⟩ := (finiteTensorCoordinates E ι).surjective x
  induction z with
  | tmul q x => rw [finiteAmplificationAction_tmul, finiteAmplificationAction_tmul, hc, ha]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem copiesOperator_tensor_square (T : E →L[ℂ] F) (z : (ι → ℂ) ⊗[ℂ] E) :
    copiesOperator T (finiteTensorCoordinates E ι z) =
      finiteTensorCoordinates F ι (T.toLinearMap.lTensor (ι → ℂ) z) := by
  induction z with
  | tmul q x => simpa using copiesOperator_tmul T q x
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem finiteAmplificationAction_tensor_square (c : Module.End ℂ (ι → ℂ))
    (a : E →L[ℂ] E) (z : (ι → ℂ) ⊗[ℂ] E) :
    finiteAmplificationAction c a (finiteTensorCoordinates E ι z) =
      finiteTensorCoordinates E ι (TensorProduct.map c a.toLinearMap z) := by
  induction z with
  | tmul q x => simpa using finiteAmplificationAction_tmul c a q x
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end BoundedCopies

section FredholmCopies

variable {E : Type u} {F : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem copiesOperator_fredholm (T : E →L[ℂ] F) (hT : T.IsFredholm) :
    (copiesOperator (ι := ι) T).IsFredholm := by
  obtain ⟨S,hleft,hright⟩ := (fredholm_iff_exists_compact_parametrix T).mp hT
  apply fredholm_of_compact_parametrix (copiesOperator T) (copiesOperator S)
  · simpa only [copiesOperator_sub, copiesOperator_comp, copiesOperator_id] using
      copiesOperator_compact (ι := ι) _ hleft
  · simpa only [copiesOperator_sub, copiesOperator_comp, copiesOperator_id] using
      copiesOperator_compact (ι := ι) _ hright

/-- The character is multiplied by the trace of the specified finite
representation, on the same Hilbert copies used for the bounded operator. -/
theorem copiesOperator_indexTrace (T : E →L[ℂ] F) (hT : T.IsFredholm)
    (a : E →L[ℂ] E) (b : F →L[ℂ] F) (ht : ∀ x, T (a x) = b (T x))
    (c : Module.End ℂ (ι → ℂ)) :
    fredholmIndexTrace (copiesOperator T) (finiteAmplificationAction c a).toLinearMap
      (finiteAmplificationAction c b).toLinearMap (finiteAmplificationAction_intertwines T a b ht c) =
      LinearMap.trace ℂ (ι → ℂ) c * fredholmIndexTrace T a.toLinearMap b.toLinearMap ht := by
  letI : FiniteDimensional ℂ T.ker := hT.finite_ker
  letI : FiniteDimensional ℂ (F ⧸ T.range) := hT.finite_coker
  rw [fredholmIndexTrace_eq_linearIndexTrace]
  have he := linearIndexTrace_transport
    (T.toLinearMap.lTensor (ι → ℂ)) (copiesOperator (ι := ι) T).toLinearMap
    (finiteTensorCoordinates E ι) (finiteTensorCoordinates F ι)
    (copiesOperator_tensor_square T)
    (TensorProduct.map c a.toLinearMap) (TensorProduct.map c b.toLinearMap)
    (finiteAmplificationAction c a).toLinearMap (finiteAmplificationAction c b).toLinearMap
    (tensor_intertwines T.toLinearMap ht c)
    (finiteAmplificationAction_intertwines T a b ht c)
    (finiteAmplificationAction_tensor_square c a) (finiteAmplificationAction_tensor_square c b)
  rw [he, linearIndexTrace_lTensor]
  rfl

end FredholmCopies

end CriticalEmbedding.SignedPencils.P02

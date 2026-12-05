module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Rectangular operator matrices act on finite products. Left and right coefficients keep their
order in composition. Compactness of the remainder is tested entry by entry (TeX 1700–1702). -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The row-by-column action of a finite matrix of bounded linear operators. -/
def blockOperator (A : Matrix I J (H →L[𝕜] H)) : (J → H) →L[𝕜] (I → H) :=
  ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (ContinuousLinearMap.proj j)

omit [Fintype I] in
theorem blockOperator_apply (A : Matrix I J (H →L[𝕜] H)) (v : J → H) (i : I) :
    blockOperator A v i = ∑ j, A i j (v j) := by
  simp [blockOperator]

omit [Fintype I] in
theorem blockOperator_mul (A : Matrix I J (H →L[𝕜] H)) (B : Matrix J K (H →L[𝕜] H)) :
    blockOperator (A * B) = (blockOperator A).comp (blockOperator B) := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  simp only [ContinuousLinearMap.comp_apply, blockOperator_apply, Matrix.mul_apply, sum_apply, map_sum]
  exact Finset.sum_comm

omit [Fintype I] in
theorem blockOperator_sub (A B : Matrix I J (H →L[𝕜] H)) :
    blockOperator (A - B) = blockOperator A - blockOperator B := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  simp [blockOperator_apply, Finset.sum_sub_distrib]

/-- A finite matrix of compact operators is compact between the finite products. -/
theorem isCompactOperator_blockOperator {A : Matrix I J (H →L[𝕜] H)}
    (hA : ∀ i j, IsCompactOperator (A i j)) : IsCompactOperator (blockOperator A) := by
  classical
  let row (i : I) : (J → H) →L[𝕜] H := ∑ j, (A i j).comp (ContinuousLinearMap.proj j)
  have hr (i : I) : IsCompactOperator (row i) := by
    change row i ∈ compactOperator (RingHom.id 𝕜) (J → H) H
    exact Submodule.sum_mem _ fun j _ => (hA i j).comp_clm (ContinuousLinearMap.proj j : (J → H) →L[𝕜] H)
  let insert (i : I) := ContinuousLinearMap.single 𝕜 (fun _ : I => H) i
  have he : blockOperator A = ∑ i, (insert i).comp (row i) := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    change row i v = _
    simp [sum_apply, insert, Pi.single_apply]
  rw [he]
  change _ ∈ compactOperator (RingHom.id 𝕜) (J → H) (I → H)
  exact Submodule.sum_mem _ fun i _ => (hr i).clm_comp (insert i)

/-- The error of the actual ordered block product is compact if each entry of the matrix
product has compact error. -/
theorem blockOperator_comp_sub_compact (A : Matrix I J (H →L[𝕜] H))
    (B : Matrix J K (H →L[𝕜] H)) (C : Matrix I K (H →L[𝕜] H))
    (h : ∀ i k, IsCompactOperator ((A * B) i k - C i k)) :
    IsCompactOperator ((blockOperator A).comp (blockOperator B) - blockOperator C) := by
  rw [← blockOperator_mul, ← blockOperator_sub]
  exact isCompactOperator_blockOperator h

end CriticalEmbedding.NewBatch04

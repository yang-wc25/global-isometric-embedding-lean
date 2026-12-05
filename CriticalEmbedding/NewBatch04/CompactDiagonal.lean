module

public import CriticalEmbedding.NewBatch04.L2Operators
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Compact diagonal operators in the Hardy coefficient space

For an arbitrary index set, the diagonal multiplier on complex square-summable
sequences is within the supremum of its tail weights of its finite-rank
truncation. This is the truncation argument at lines 1694–1696 of the pinned
manuscript, including the operator norm estimate before passing to compactness.
-/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {ι : Type*}

private theorem l2_norm_le {x y : L2 ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖y i‖ ≤ C * ‖x i‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hc : ‖(C : ℂ)‖ = C := by simp [abs_of_nonneg hC]
  calc
    ‖y‖ ≤ ‖(C : ℂ) • x‖ := lp.norm_mono (by norm_num) (fun i ↦ by
      change ‖y i‖ ≤ ‖(C : ℂ) * x i‖
      rw [norm_mul, hc]
      exact h i)
    _ = C * ‖x‖ := by rw [norm_smul, hc]

/-- Finite sum of coordinate rank-one maps retained by a cutoff. -/
def finiteDiagonal (w : ι → ℂ) (s : Finset ι) : L2 ι →L[ℂ] L2 ι := by
  classical
  exact ∑ i ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
    (w i • lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)

@[simp] theorem finiteDiagonal_apply (w : ι → ℂ) (s : Finset ι) (x : L2 ι)
    (j : ι) [DecidablePred (· ∈ s)] :
    finiteDiagonal w s x j = if j ∈ s then w j * x j else 0 := by
  classical
  simp only [finiteDiagonal, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    smul_apply]
  have he (i : ι) : lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i x = x i := rfl
  simp [lp.single_apply, Pi.single_apply, he, smul_eq_mul]

/-- Evaluation on the retained coordinates embeds the range in a finite product. -/
theorem finiteDimensional_range_finiteDiagonal (w : ι → ℂ) (s : Finset ι) :
    FiniteDimensional ℂ (finiteDiagonal w s).toLinearMap.range := by
  classical
  let F : (finiteDiagonal w s).toLinearMap.range →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun x i ↦ (x : L2 ι) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply FiniteDimensional.of_injective F
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i, hi⟩
  · obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    change (x : L2 ι) i = (y : L2 ι) i
    rw [← ha, ← hb]
    simp [hi]

theorem isCompactOperator_finiteDiagonal (w : ι → ℂ) (s : Finset ι) :
    IsCompactOperator (finiteDiagonal w s) := by
  classical
  change finiteDiagonal w s ∈ compactOperator (RingHom.id ℂ) (L2 ι) (L2 ι)
  apply Submodule.sum_mem
  intro i hi
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (w i • lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)).clm_comp
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i)

/-- A finite cutoff has error in operator norm bounded by its largest omitted weight. -/
theorem diagonal_tail_norm_le (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (s : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ i ∉ s, ‖w i‖ ≤ δ) :
    ‖weightedDiagonal w C hC hw - finiteDiagonal w s‖ ≤ δ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro x
  apply l2_norm_le hδ
  intro i
  change ‖weightedDiagonal w C hC hw x i - finiteDiagonal w s x i‖ ≤ _
  by_cases hi : i ∈ s
  · simp [weightedDiagonal_apply, hi, mul_nonneg hδ (norm_nonneg _)]
  · simpa [weightedDiagonal_apply, hi, norm_mul] using mul_le_mul_of_nonneg_right (hs i hi) (norm_nonneg (x i))

/-- A diagonal multiplier with weights vanishing off finite sets is a compact operator. -/
theorem isCompactOperator_diagonal (w : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ∀ i ∉ s, ‖w i‖ ≤ ε) :
    IsCompactOperator (weightedDiagonal w C hC hw) := by
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨finiteDiagonal w s, isCompactOperator_finiteDiagonal w s, ?_⟩
  rw [dist_eq_norm]
  exact (diagonal_tail_norm_le w hC hw s (half_pos hε).le hs).trans_lt (half_lt_self hε)

end CriticalEmbedding.NewBatch04

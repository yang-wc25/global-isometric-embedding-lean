module

public import CriticalEmbedding.NewBatch04.DegreeProjections
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! Strong finite-degree exhaustion on the complete Hardy coefficient space.
This proves convergence on each vector, not convergence in operator norm. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

def hardyDegreeCutoff (m K : ℕ) : HardySpace m →L[ℂ] HardySpace m :=
  finiteDiagonal (fun _ => 1) (finite_degree_le K).toFinset

@[simp] theorem hardyDegreeCutoff_apply (K : ℕ) (x : HardySpace m)
    (α : HardyIndex m) :
    hardyDegreeCutoff m K x α = if degree α ≤ K then x α else 0 := by
  classical
  simp [hardyDegreeCutoff]

theorem hardyDegreeCutoff_eq_sum_single (K : ℕ) (x : HardySpace m) :
    hardyDegreeCutoff m K x =
      ∑ α ∈ (finite_degree_le K).toFinset, lp.single 2 α (x α) := by
  classical
  apply lp.ext
  funext α
  simp only [lp.coeFn_sum, Finset.sum_apply]
  simp [hardyDegreeCutoff, lp.single_apply, Pi.single_apply]

theorem hardyDegreeCutoff_eq_sum_projection (K : ℕ) (x : HardySpace m) :
    hardyDegreeCutoff m K x =
      ∑ k ∈ Finset.range (K + 1), hardyDegreeProjection m k x := by
  classical
  apply lp.ext
  funext α
  simp only [hardyDegreeCutoff_apply, lp.coeFn_sum, Finset.sum_apply,
    hardyDegreeProjection_apply, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

/-- The actual finite-degree cutoffs converge in norm on each vector. -/
theorem tendsto_hardyDegreeCutoff (x : HardySpace m) :
    Filter.Tendsto (fun K => hardyDegreeCutoff m K x) Filter.atTop (nhds x) := by
  classical
  have hm : Monotone (fun K : ℕ => (finite_degree_le (m := m) K).toFinset) := by
    intro K L hKL α hα
    have hdeg : degree α ≤ K := by simpa using hα
    simpa using hdeg.trans hKL
  have hcover : ∀ α : HardyIndex m, ∃ K : ℕ,
      α ∈ (finite_degree_le K).toFinset := by
    intro α
    exact ⟨degree α, by simp⟩
  have h := (lp.hasSum_single ENNReal.ofNat_ne_top x).comp
    (hm.tendsto_atTop_finset hcover)
  apply h.congr'
  exact Filter.Eventually.of_forall fun K => by
    dsimp only [Function.comp_apply]
    apply lp.ext
    funext α
    simp only [lp.coeFn_sum, Finset.sum_apply]
    simp [hardyDegreeCutoff, lp.single_apply, Pi.single_apply]

theorem tendsto_sum_hardyDegreeProjection (x : HardySpace m) :
    Filter.Tendsto (fun K => ∑ k ∈ Finset.range (K + 1), hardyDegreeProjection m k x)
      Filter.atTop (nhds x) := by
  simpa only [hardyDegreeCutoff_eq_sum_projection] using tendsto_hardyDegreeCutoff x

end CriticalEmbedding.NewBatch04

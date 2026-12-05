module

public import CriticalEmbedding.NewBatch01.LowRankCone
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Closure of the ordinary Schur rank stratum

The free Schur coordinates are held fixed. A path through each lower-rank
matrix has rank exactly the required value for every nonzero parameter.
Consequently restricting the construction to an arbitrary open product-chart
neighborhood preserves the closure assertion at each point of that neighborhood.
-/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

open Filter Matrix
open scoped Topology

/-- Raise the rank along a continuous path by activating sufficiently many
unused diagonal positions in a fixed rank decomposition. -/
theorem exists_continuous_rank_path {r k : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.rank ≤ k) (hk : k ≤ r) :
    ∃ p : ℝ → Matrix (Fin r) (Fin r) ℝ,
      Continuous p ∧ p 0 = A ∧ ∀ t, t ≠ 0 → (p t).rank = k := by
  classical
  obtain ⟨L, R, D, hAeq⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  let U := (L.map Matrix.TransvectionStruct.toMatrix).prod
  let V := (R.map Matrix.TransvectionStruct.toMatrix).prod
  have hU : IsUnit U.det := by simp [U]
  have hV : IsUnit V.det := by simp [V]
  have preserve (B : Matrix (Fin r) (Fin r) ℝ) : (U * B * V).rank = B.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det V _ hV,
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hU]
  let s := Finset.univ.filter (fun i : Fin r => D i ≠ 0)
  have hs (i : Fin r) : i ∈ s ↔ D i ≠ 0 := by simp [s]
  have hcard : s.card = A.rank := by
    change A = U * diagonal D * V at hAeq
    rw [hAeq, preserve, Matrix.rank_diagonal, Fintype.card_of_subtype s hs]
  obtain ⟨u, hsu, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    (hcard.trans_le hA) (show k ≤ (Finset.univ : Finset (Fin r)).card by simpa using hk)
  let w (t : ℝ) (i : Fin r) : ℝ := if i ∈ s then D i else if i ∈ u then t else 0
  have hw : Continuous w := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa [w, hi] using (continuous_const : Continuous (fun _ : ℝ => D i))
    · by_cases hu' : i ∈ u
      · simp only [w, hi, hu', ite_false, ite_true]
        fun_prop
      · simpa [w, hi, hu'] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hw0 : w 0 = D := by
    funext i
    by_cases hi : i ∈ s
    · simp [w, hi]
    · have hDi : D i = 0 := not_ne_iff.mp (fun h => hi ((hs i).mpr h))
      simp [w, hi, hDi]
  refine ⟨fun t => U * diagonal (w t) * V,
    (continuous_const.matrix_mul hw.matrix_diagonal).matrix_mul continuous_const, ?_, ?_⟩
  · simpa only [hw0] using hAeq.symm
  · intro t ht
    rw [preserve, Matrix.rank_diagonal, ← hu]
    apply Fintype.card_of_subtype u
    intro i
    by_cases hi : i ∈ s
    · simp [w, hi, hsu hi, (hs i).mp hi]
    · by_cases hui : i ∈ u <;> simp [w, hi, hui, ht]

/-- Every lower-rank point of an open Schur chart belongs to the closure of
ordinary points in that very chart. The approximating points retain its full
free coordinate. -/
theorem mem_closure_rankStratum_fixed_free {r d k : ℕ} (hk : k ≤ r)
    {U : Set (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    {x : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)} (hx : x ∈ U) (hrank : x.1.rank ≤ k) :
    x ∈ closure {z ∈ U | z.1.rank = k ∧ z.2 = x.2} := by
  obtain ⟨p, hp, hp0, hpr⟩ := exists_continuous_rank_path x.1 hrank hk
  let f (t : ℝ) := (p t, x.2)
  have hf : Continuous f := hp.prodMk continuous_const
  have hf0 : f 0 = x := by simp [f, hp0]
  have hlim : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← hf0]
    exact hf.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto hlim
  filter_upwards [hlim (hU.mem_nhds hx), self_mem_nhdsWithin] with t hU' ht
  exact ⟨hU', hpr t ht, rfl⟩

/-- The open-chart lower-rank closure used after real-analytic continuation
on the ordinary sheet of rank exactly `r - 2`. -/
theorem schurCone_mem_closure_ordinary {r d : ℕ}
    {U : Set (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    {x : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)} (hx : x ∈ U) (hc : x ∈ schurCone r d) :
    x ∈ closure {z ∈ U | z.1.rank = r - 2} := by
  apply closure_mono (s := {z ∈ U | z.1.rank = r - 2 ∧ z.2 = x.2}) _
    (mem_closure_rankStratum_fixed_free (Nat.sub_le r 2) hU hx hc)
  intro z hz
  exact ⟨hz.1, hz.2.1⟩

end CriticalEmbedding.NewBatch01

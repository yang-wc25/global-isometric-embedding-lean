import CriticalEmbedding.Reference.GraphSeed
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Finite-order reserves for the actual reference graph

These are quantitative statements about the same fixed orthogonal graph.
They apply in each material coordinate chart, at any requested finite order;
neither the height nor the horizontal map is reselected at that order.
-/

noncomputable section
open scoped ContDiff

namespace CriticalEmbedding.Reference

/-- Every finite derivative of the actual graph obeys the sum bound in the
Euclidean target norm. -/
theorem norm_iteratedFDeriv_referenceGraph_le {n m q i : ℕ}
    {u : E n → E m} {b : E n → E q} {x : E n}
    (hu : ContDiffAt ℝ i u x) (hb : ContDiffAt ℝ i b x) (δ : ℝ) :
    ‖iteratedFDeriv ℝ i (referenceGraph u b δ) x‖ ≤
      ‖iteratedFDeriv ℝ i u x‖ + |δ| * ‖iteratedFDeriv ℝ i b x‖ := by
  have hleft : ContDiffAt ℝ i (graphLeft m q ∘ u) x :=
    (graphLeft m q).toContinuousLinearMap.contDiff.contDiffAt.comp x hu
  have hright : ContDiffAt ℝ i (graphRight m q ∘ b) x :=
    (graphRight m q).toContinuousLinearMap.contDiff.contDiffAt.comp x hb
  have hscale : ContDiffAt ℝ i (δ • (graphRight m q ∘ b)) x := hright.const_smul δ
  rw [referenceGraph_eq_sum, iteratedFDeriv_add_apply hleft hscale,
    iteratedFDeriv_const_smul_apply hright]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i (graphLeft m q ∘ u) x‖ +
        ‖δ • iteratedFDeriv ℝ i (graphRight m q ∘ b) x‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, (graphLeft m q).norm_iteratedFDeriv_comp_left hu le_rfl,
        (graphRight m q).norm_iteratedFDeriv_comp_left hb le_rfl, Real.norm_eq_abs]

/-- Changing the horizontal map keeps exactly the same height. -/
theorem referenceGraph_sub_same_height {M : Type*} {m q : ℕ}
    (u v : M → E m) (b : M → E q) (δ : ℝ) :
    referenceGraph u b δ - referenceGraph v b δ = graphLeft m q ∘ (u - v) := by
  funext x
  change graphConcat m q (u x, δ • b x) - graphConcat m q (v x, δ • b x) =
    graphConcat m q (u x - v x, 0)
  rw [← map_sub]
  simp

/-- There is no loss in any finite-order horizontal error after adjoining the
same reserved height. -/
theorem norm_iteratedFDeriv_referenceGraph_sub_same_height {n m q i : ℕ}
    {u v : E n → E m} (b : E n → E q) {x : E n}
    (hu : ContDiffAt ℝ i u x) (hv : ContDiffAt ℝ i v x) (δ : ℝ) :
    ‖iteratedFDeriv ℝ i (referenceGraph u b δ - referenceGraph v b δ) x‖ =
      ‖iteratedFDeriv ℝ i (u - v) x‖ := by
  rw [referenceGraph_sub_same_height]
  exact (graphLeft m q).norm_iteratedFDeriv_comp_left (hu.sub hv) le_rfl

/-- Changing only the height scale has its exact finite-order cost. -/
theorem norm_iteratedFDeriv_referenceGraph_sub_zero_height {n m q i : ℕ}
    (u : E n → E m) {b : E n → E q} {x : E n}
    (hb : ContDiffAt ℝ i b x) (δ : ℝ) :
    ‖iteratedFDeriv ℝ i (referenceGraph u b δ - referenceGraph u b 0) x‖ =
      |δ| * ‖iteratedFDeriv ℝ i b x‖ := by
  have heq : referenceGraph u b δ - referenceGraph u b 0 =
      δ • (graphRight m q ∘ b) := by
    rw [referenceGraph_eq_sum, referenceGraph_eq_sum]
    simp
  have hright : ContDiffAt ℝ i (graphRight m q ∘ b) x :=
    (graphRight m q).toContinuousLinearMap.contDiff.contDiffAt.comp x hb
  rw [heq, iteratedFDeriv_const_smul_apply hright, norm_smul,
    (graphRight m q).norm_iteratedFDeriv_comp_left hb le_rfl, Real.norm_eq_abs]

/-- The bound needed for a chosen finite grade is attained on any compact
material-coordinate set. It is derived from smoothness, not supplied as a
new geometric hypothesis. -/
theorem exists_uniform_finite_jet_bound {n q i : ℕ} {b : E n → E q}
    (hb : ContDiff ℝ i b) {K : Set (E n)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ i b x‖ ≤ B := by
  obtain ⟨B, hB, hbnd⟩ := (hK.image hb.continuous_iteratedFDeriv').isBounded.exists_pos_norm_le
  exact ⟨B, hB, fun x hx => hbnd _ ⟨x, hx, rfl⟩⟩

/-- A single positive bound controls all requested finite grades on the same
compact material set. -/
theorem exists_uniform_jet_bounds_through {n q r : ℕ} {b : E n → E q}
    (hb : ContDiff ℝ r b) {K : Set (E n)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ℕ, i ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i b x‖ ≤ B := by
  classical
  have hex (i : Fin (r + 1)) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i.val b x‖ ≤ B :=
    exists_uniform_finite_jet_bound
      (hb.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)) hK
  choose B hB hbound using hex
  have hsum (i : Fin (r + 1)) : B i ≤ ∑ j : Fin (r + 1), B j :=
    Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_univ i)
  refine ⟨∑ j : Fin (r + 1), B j, (hB ⟨0, Nat.zero_lt_succ r⟩).trans_le (hsum _), ?_⟩
  intro i hi x hx
  exact (hbound ⟨i, Nat.lt_succ_of_le hi⟩ x hx).trans (hsum _)

/-- Choose one positive height scale below an already available metric scale
and simultaneously meet every requested finite-order tolerance. This is an
actual change to the same graph, uniformly on the compact chart set. -/
theorem exists_height_scale_with_finite_jet_reserve {n m q r : ℕ}
    (u : E n → E m) {b : E n → E q} (hb : ContDiff ℝ r b)
    {K : Set (E n)} (hK : IsCompact K) {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ i : ℕ, i ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (referenceGraph u b δ - referenceGraph u b 0) x‖ < ε := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_jet_bounds_through hb hK
  let δ := min δ₀ (ε / (2 * B))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hε (mul_pos (by norm_num) hB))
  have hsmall : δ * B ≤ ε / 2 := by
    calc
      δ * B ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = ε / 2 := by field_simp
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro i hi x hx
  rw [norm_iteratedFDeriv_referenceGraph_sub_zero_height u
    (hb.of_le (by exact_mod_cast hi)).contDiffAt, abs_of_pos hδ]
  have hbound' := mul_le_mul_of_nonneg_left (hbound i hi x hx) hδ.le
  linarith

end CriticalEmbedding.Reference

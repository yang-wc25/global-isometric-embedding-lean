import CriticalEmbedding.NewBatch07.Sublevel.Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Length and separated interpolation nodes on a real section

For arbitrary sets of real numbers, Lebesgue outer measure bounds the
spacing available to a finite family of nodes. The denominator `2 * a + 2`
is the one used in the sublevel argument of the manuscript at TeX 1963.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set Metric
open scoped BigOperators ENNReal

/-- A section without `a + 1` distinct separated nodes has outer length
at most `2 * a * δ`. The union estimate needs no measurability of `S`. -/
theorem volume_le_of_no_separated_nodes {S : Set ℝ} {a : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hno : ¬ ∃ x : Fin (a + 1) → ℝ, (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      Pairwise (fun i j => δ ≤ |x i - x j|)) :
    volume S ≤ ENNReal.ofReal (2 * (a : ℝ) * δ) := by
  classical
  obtain ⟨C, _, hcard, hcover⟩ :=
    exists_finset_closedBall_cover_of_no_separated_nodes
      (S := S) (a := a) (δ := ⟨δ, hδ⟩) (by
        rintro ⟨x, hx, hxi, hsep⟩
        apply hno
        refine ⟨x, hx, hxi, fun i j hij => ?_⟩
        change δ ≤ |x i - x j|
        rw [← Real.dist_eq]
        exact hsep hij)
  calc
    volume S ≤ volume (⋃ c ∈ C, closedBall c δ) := measure_mono hcover
    _ ≤ ∑ c ∈ C, volume (closedBall c δ) := measure_biUnion_finset_le _ _
    _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
      simp only [Real.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (a : ℝ≥0∞) * ENNReal.ofReal (2 * δ) :=
      mul_le_mul_left (Nat.cast_le.mpr hcard) _
    _ = ENNReal.ofReal (2 * (a : ℝ) * δ) := by
      rw [show 2 * (a : ℝ) * δ = (a : ℝ) * (2 * δ) by ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_natCast]

/-- Any positive lower bound `L` for outer length yields `a + 1` distinct
nodes in the original section with spacing at least `L / (2 * a + 2)`.
This formulation also covers sets of infinite outer length. -/
theorem exists_separated_nodes_of_length_le {S : Set ℝ} (a : ℕ) {L : ℝ}
    (hL : 0 < L) (hlength : ENNReal.ofReal L ≤ volume S) :
    ∃ x : Fin (a + 1) → ℝ, (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      Pairwise (fun i j => L / (2 * (a : ℝ) + 2) ≤ |x i - x j|) := by
  have hden : 0 < 2 * (a : ℝ) + 2 := by positivity
  have hδ := div_pos hL hden
  by_contra hno
  have h := hlength.trans (volume_le_of_no_separated_nodes hδ.le hno)
  have hupper : 2 * (a : ℝ) * (L / (2 * (a : ℝ) + 2)) < L := by
    calc
      _ < (2 * (a : ℝ) + 2) * (L / (2 * (a : ℝ) + 2)) :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_two) hδ
      _ = L := by rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  exact (not_lt_of_ge h) ((ENNReal.ofReal_lt_ofReal_iff hL).mpr hupper)

/-- With positive finite outer length, take the section's own length for `L`. -/
theorem exists_separated_nodes_of_volume {S : Set ℝ} (a : ℕ)
    (hpos : 0 < volume S) (hfin : volume S ≠ ⊤) :
    ∃ x : Fin (a + 1) → ℝ, (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      Pairwise (fun i j => volume.real S / (2 * (a : ℝ) + 2) ≤ |x i - x j|) :=
  exists_separated_nodes_of_length_le a
    (ENNReal.toReal_pos hpos.ne' hfin) (ENNReal.ofReal_toReal hfin).le

end CriticalEmbedding.NewBatch07.Sublevel

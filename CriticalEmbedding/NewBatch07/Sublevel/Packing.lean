import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Finite nodes and metric covers

An obstruction to choosing `a + 1` distinct separated nodes gives an internal
cover by at most `a` closed balls. This converts the indexed nodes used in
interpolation into Mathlib's set-based packing and covering numbers.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Set Metric
open scoped NNReal

/-- Failing to find the prescribed number of nodes bounds the packing number.
The explicit injection allows radius zero, where the condition simply bounds
the number of points. -/
theorem packingNumber_le_of_no_separated_nodes {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {a : ℕ} {δ : ℝ≥0}
    (hno : ¬ ∃ x : Fin (a + 1) → X, (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      Pairwise (fun i j => (δ : ℝ) ≤ dist (x i) (x j))) :
    packingNumber δ S ≤ a := by
  simp only [packingNumber, iSup_le_iff]
  intro C hCS hC
  by_contra! hcard
  have hlarge : ((a + 1 : ℕ) : ℕ∞) ≤ C.encard := by
    simpa only [Nat.cast_succ, ENat.natCast_add_one_le_iff] using hcard
  obtain ⟨x, hx, hxi⟩ := (C.le_encard_iff_exists_fin_injective (a + 1)).mp hlarge
  apply hno
  refine ⟨x, fun i => hCS (hx i), hxi, ?_⟩
  intro i j hij
  have hdist : (δ : ENNReal) < edist (x i) (x j) := hC (hx i) (hx j) (hxi.ne hij)
  rw [edist_nndist, ENNReal.coe_lt_coe] at hdist
  exact hdist.le

/-- A set admitting no `a + 1` distinct `δ`-separated nodes can be covered
by at most `a` closed balls of radius `δ`, centered in the original set. -/
theorem exists_finset_closedBall_cover_of_no_separated_nodes
    {X : Type*} [PseudoMetricSpace X] {S : Set X} {a : ℕ} {δ : ℝ≥0}
    (hno : ¬ ∃ x : Fin (a + 1) → X, (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      Pairwise (fun i j => (δ : ℝ) ≤ dist (x i) (x j))) :
    ∃ C : Finset X, (↑C : Set X) ⊆ S ∧ C.card ≤ a ∧
      S ⊆ ⋃ c ∈ C, closedBall c (δ : ℝ) := by
  classical
  have hcover := (coveringNumber_le_packingNumber δ S).trans
    (packingNumber_le_of_no_separated_nodes hno)
  obtain ⟨C, hCS, hfinite, hnet, hcard⟩ :=
    exists_set_encard_eq_coveringNumber (hcover.trans_lt (ENat.natCast_lt_top a)).ne
  refine ⟨hfinite.toFinset, by simpa using hCS, ?_, ?_⟩
  · have hbound := hcard.le.trans hcover
    rw [hfinite.encard_eq_coe_toFinset_card] at hbound
    exact_mod_cast hbound
  · simpa using hnet.subset_iUnion_closedBall

end CriticalEmbedding.NewBatch07.Sublevel

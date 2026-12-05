import CriticalEmbedding.NewBatch08.PacketShellSum
import Mathlib.Tactic.Ring

/-! # Normalization of the complete ordered pair sum

For each first center, the second family is counted in shells about that
center. The first family is counted in shells about the observation point.
The two populations can use different finite label types, assignments and masses.
-/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.NewBatch08

variable {E ι κ : Type*} [NormedAddCommGroup E]

/-- Uniform bound for exactly the two denominators occurring in the complete
packet pairing, from normalized cardinal bounds on the two site families. -/
theorem packetWeight_shell_pair_sum_le {d : ℝ} (hd : 0 < d) (x : E) (p : ι → E) (q : κ → E)
    (S : Finset ι) (T : Finset κ) (shellA : ι → ℕ) (shellB : ι → κ → ℕ)
    (n K L : ℕ) (hnK : n < K) (hnL : n < L)
    {α β M_A M_B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ M_A) (hB : 0 ≤ M_B)
    (hwA : ∀ i ∈ S, (2 : ℝ) ^ shellA i ≤ packetWeight d x (p i))
    (hcA : ∀ j : ℕ, α * ((S.filter (fun i ↦ shellA i = j)).card : ℝ) ≤ M_A * ((2 : ℝ)^n)^j)
    (hwB : ∀ i ∈ S, ∀ k ∈ T, (2 : ℝ) ^ shellB i k ≤ packetWeight d (p i) (q k))
    (hcB : ∀ i ∈ S, ∀ j : ℕ,
      β * ((T.filter (fun k ↦ shellB i k = j)).card : ℝ) ≤ M_B * ((2 : ℝ)^n)^j) :
    (α * β) * (∑ i ∈ S, ∑ k ∈ T,
      1 / (packetWeight d (p i) (q k)^L * packetWeight d x (p i)^K)) ≤ 4 * M_A * M_B := by
  let anchor (i : ι) := 1 / packetWeight d x (p i)^K
  let pair (i : ι) (k : κ) := 1 / packetWeight d (p i) (q k)^L
  have hfactor (i : ι) (k : κ) :
      1 / (packetWeight d (p i) (q k)^L * packetWeight d x (p i)^K) = pair i k * anchor i := by
    exact (one_div_mul_one_div _ _).symm
  have hrow (i : ι) (hi : i ∈ S) :
      β * (∑ k ∈ T, pair i k * anchor i) ≤ (2 * M_B) * anchor i := by
    rw [← Finset.sum_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · exact packetWeight_shell_sum_le_twice hd (p i) q T (shellB i) n L hnL hβ hB (hwB i hi) (hcB i hi)
    · exact one_div_nonneg.mpr (pow_nonneg (packetWeight_pos hd x (p i)).le K)
  have houter : α * (∑ i ∈ S, anchor i) ≤ 2 * M_A :=
    packetWeight_shell_sum_le_twice hd x p S shellA n K hnK hα hA hwA hcA
  simp_rw [hfactor]
  calc
    _ = α * (∑ i ∈ S, β * (∑ k ∈ T, pair i k * anchor i)) := by
      rw [← Finset.mul_sum, mul_assoc]
    _ ≤ α * (∑ i ∈ S, (2 * M_B) * anchor i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) hα
    _ = (2 * M_B) * (α * (∑ i ∈ S, anchor i)) := by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ (2 * M_B) * (2 * M_A) := mul_le_mul_of_nonneg_left houter (by positivity)
    _ = _ := by ring

end CriticalEmbedding.NewBatch08

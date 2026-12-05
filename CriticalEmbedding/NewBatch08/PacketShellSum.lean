import CriticalEmbedding.NewBatch08.PacketWeights
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Finite sums of separation weights

A site population bound in each dyadic shell pays for the count in a weighted
sum. The bound is uniform in the finite set of occupied shells. The site mass
is explicit so that a normalized grid can use its cell volume.
-/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.NewBatch08

variable {E ι : Type*} [NormedAddCommGroup E]

/-- The same observer and width are used in the shell lower bound and the final
weight. The population input counts sites with their multiplicities. -/
theorem packetWeight_shell_sum_le {d : ℝ} (hd : 0 < d) (x : E) (z : ι → E)
    (s : Finset ι) (shell : ι → ℕ) (n L : ℕ) (hnL : n < L)
    {mass M : ℝ} (hmass : 0 ≤ mass) (hM : 0 ≤ M)
    (hweight : ∀ e ∈ s, (2 : ℝ) ^ shell e ≤ packetWeight d x (z e))
    (hcount : ∀ j : ℕ, mass * ((s.filter (fun e ↦ shell e = j)).card : ℝ) ≤ M * ((2 : ℝ)^n)^j) :
    mass * (∑ e ∈ s, 1 / packetWeight d x (z e) ^ L) ≤ M / (1 - (2 : ℝ)^n / (2 : ℝ)^L) := by
  let q := (2 : ℝ)^n / (2 : ℝ)^L
  have hq : 0 ≤ q := div_nonneg (by positivity) (by positivity)
  have hq1 : q < 1 :=
    (div_lt_one (by positivity : 0 < (2 : ℝ)^L)).mpr (pow_lt_pow_right₀ (by norm_num) hnL)
  have hlocal (j : ℕ) :
      mass * (∑ e ∈ s with shell e = j, 1 / packetWeight d x (z e) ^ L) ≤ M * q ^ j := by
    have hsite (e : ι) (he : e ∈ s.filter (fun e ↦ shell e = j)) :
        1 / packetWeight d x (z e) ^ L ≤ 1 / ((2 : ℝ)^L)^j := by
      obtain ⟨he', hj⟩ := Finset.mem_filter.mp he
      have h := pow_le_pow_left₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (shell e))
        (hweight e he') L
      rw [hj] at h
      apply (one_div_le_one_div (pow_pos (packetWeight_pos hd x (z e)) L) (by positivity)).mpr
      simpa only [← pow_mul, Nat.mul_comm j L] using h
    have hslice := Finset.sum_le_sum hsite
    rw [Finset.sum_const, nsmul_eq_mul] at hslice
    calc
      _ ≤ mass * (((s.filter (fun e ↦ shell e = j)).card : ℝ) * (1 / ((2 : ℝ)^L)^j)) :=
        mul_le_mul_of_nonneg_left hslice hmass
      _ = (mass * ((s.filter (fun e ↦ shell e = j)).card : ℝ)) / ((2 : ℝ)^L)^j := by
        simp only [div_eq_mul_inv, one_mul, mul_assoc]
      _ ≤ (M * ((2 : ℝ)^n)^j) / ((2 : ℝ)^L)^j :=
        div_le_div_of_nonneg_right (hcount j) (by positivity)
      _ = M * q ^ j := by rw [show q = (2 : ℝ)^n / 2^L from rfl, div_pow, mul_div_assoc]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image shell) (g := shell) (fun _ he ↦ Finset.mem_image_of_mem _ he)
    (fun e ↦ 1 / packetWeight d x (z e) ^ L)
  have hseries := (summable_geometric_of_lt_one hq hq1).sum_le_tsum (s.image shell)
    (fun j _ ↦ pow_nonneg hq j)
  rw [tsum_geometric_of_lt_one hq hq1] at hseries
  calc
    _ = ∑ j ∈ s.image shell, mass * (∑ e ∈ s with shell e = j, 1 / packetWeight d x (z e) ^ L) := by
      rw [← Finset.mul_sum, hfiber]
    _ ≤ ∑ j ∈ s.image shell, M * q^j := Finset.sum_le_sum (fun j _ ↦ hlocal j)
    _ = M * (∑ j ∈ s.image shell, q^j) := (Finset.mul_sum ..).symm
    _ ≤ M / (1 - q) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hseries hM

/-- Each full integer grade above the counting dimension gives a ratio at most
one half, so the finite weighted total is at most twice the shell constant. -/
theorem packetWeight_shell_sum_le_twice {d : ℝ} (hd : 0 < d) (x : E) (z : ι → E)
    (s : Finset ι) (shell : ι → ℕ) (n L : ℕ) (hnL : n < L)
    {mass M : ℝ} (hmass : 0 ≤ mass) (hM : 0 ≤ M)
    (hweight : ∀ e ∈ s, (2 : ℝ) ^ shell e ≤ packetWeight d x (z e))
    (hcount : ∀ j : ℕ, mass * ((s.filter (fun e ↦ shell e = j)).card : ℝ) ≤ M * ((2 : ℝ)^n)^j) :
    mass * (∑ e ∈ s, 1 / packetWeight d x (z e) ^ L) ≤ 2 * M := by
  have h := packetWeight_shell_sum_le hd x z s shell n L hnL hmass hM hweight hcount
  have hdoub : (2 : ℝ)^n * 2 ≤ 2^L := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hnL
  have hratio : (2 : ℝ)^n / 2^L ≤ 1 / 2 := by
    apply (div_le_iff₀ (pow_pos (by norm_num) L)).mpr
    linarith
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - (2 : ℝ)^n / 2^L)).mpr
  have hprod := mul_le_mul_of_nonneg_left hratio hM
  linarith

end CriticalEmbedding.NewBatch08

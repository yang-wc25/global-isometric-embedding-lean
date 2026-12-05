import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Redistribution of packet weights on a finite set of centers

The centers and the observation point use one width in one material coordinate
space. The triangle inequality in TeX 3137–3148 gives the finite product
estimate with the exact exponent paid at each endpoint.
-/

noncomputable section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch08

variable {E : Type*} [NormedAddCommGroup E]

/-- Polynomial weight of an observation point relative to a center of width `d`. -/
def packetWeight (d : ℝ) (x z : E) : ℝ := 1 + ‖x - z‖ / d

theorem one_le_packetWeight {d : ℝ} (hd : 0 < d) (x z : E) :
    1 ≤ packetWeight d x z :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hd.le)

theorem packetWeight_pos {d : ℝ} (hd : 0 < d) (x z : E) :
    0 < packetWeight d x z :=
  zero_lt_one.trans_le (one_le_packetWeight hd x z)

theorem packetWeight_comm (d : ℝ) (x z : E) :
    packetWeight d x z = packetWeight d z x := by
  simp only [packetWeight, norm_sub_rev x z]

@[simp] theorem packetWeight_self (d : ℝ) (x : E) : packetWeight d x x = 1 := by
  simp [packetWeight]

/-- Both endpoint weights are measured at the same observation point. -/
theorem packetWeight_triangle {d : ℝ} (hd : 0 < d) (z x z' : E) :
    packetWeight d z z' ≤ packetWeight d x z * packetWeight d x z' := by
  have ht : ‖z - z'‖ ≤ ‖x - z‖ + ‖x - z'‖ := by
    simpa only [dist_eq_norm] using dist_triangle_left z z' x
  have h := div_le_div_of_nonneg_right ht hd.le
  rw [add_div] at h
  have ha := div_nonneg (norm_nonneg (x - z)) hd.le
  have hb := div_nonneg (norm_nonneg (x - z')) hd.le
  calc
    packetWeight d z z' ≤ 1 + (‖x - z‖ / d + ‖x - z'‖ / d) := add_le_add_right h 1
    _ ≤ packetWeight d x z * packetWeight d x z' := by
      simpa only [packetWeight, add_mul, mul_add, one_mul, mul_one, add_assoc, add_left_comm,
        add_comm] using
        le_add_of_nonneg_right (a := 1 + (‖x - z‖ / d + ‖x - z'‖ / d)) (mul_nonneg ha hb)

/-- An arbitrary separation reserve and the surviving anchor's original weight. -/
theorem packetWeight_reserve {d : ℝ} (hd : 0 < d) (x z z' : E) (K L : ℕ) :
    packetWeight d z z' ^ L * packetWeight d x z ^ K ≤
      packetWeight d x z ^ (K + L) * packetWeight d x z' ^ L := by
  have h := pow_le_pow_left₀ (packetWeight_pos hd z z').le (packetWeight_triangle hd z x z') L
  simpa only [mul_pow, pow_add, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right h (pow_nonneg (packetWeight_pos hd x z).le K)

variable {ι ν : Type*}

/-- Total reserve charged by a chosen endpoint to one vertex. -/
def packetEndpointLoad [DecidableEq ν] (edges : Finset ι) (endpt : ι → ν) (L : ι → ℕ)
    (v : ν) : ℕ :=
  ∑ e ∈ edges with endpt e = v, L e

private theorem prod_endpoint_powers [Fintype ν] [DecidableEq ν] (p : ν → ℝ)
    (edges : Finset ι) (endpt : ι → ν) (L : ι → ℕ) :
    (∏ e ∈ edges, p (endpt e) ^ L e) = ∏ v, p v ^ packetEndpointLoad edges endpt L v := by
  rw [← Finset.prod_fiberwise edges endpt (fun e ↦ p (endpt e) ^ L e)]
  apply Finset.prod_congr rfl
  intro v _
  unfold packetEndpointLoad
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro e he
  rw [(Finset.mem_filter.mp he).2]

/-- Each edge contributes its entire reserve at both endpoint occurrences.
This applies to every finite tree, and repeated endpoints accumulate their
charges. No nonemptiness of the vertex set or the edge set is required. -/
theorem packetWeight_graph_reserve [Fintype ν] [DecidableEq ν] {d : ℝ} (hd : 0 < d)
    (x : E) (z : ν → E) (edges : Finset ι) (a b : ι → ν) (K : ν → ℕ) (L : ι → ℕ) :
    (∏ e ∈ edges, packetWeight d (z (a e)) (z (b e)) ^ L e) *
        (∏ v, packetWeight d x (z v) ^ K v) ≤
      ∏ v, packetWeight d x (z v) ^
        (K v + packetEndpointLoad edges a L v + packetEndpointLoad edges b L v) := by
  let p := fun v ↦ packetWeight d x (z v)
  have hedge (e : ι) :
      packetWeight d (z (a e)) (z (b e)) ^ L e ≤ p (a e) ^ L e * p (b e) ^ L e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (packetWeight_pos hd _ _).le (packetWeight_triangle hd _ x _) _
  have hprod := Finset.prod_le_prod₀ (s := edges)
    (fun e _ ↦ pow_nonneg (packetWeight_pos hd (z (a e)) (z (b e))).le (L e))
    (fun e _ ↦ hedge e)
  have hbase : 0 ≤ ∏ v, p v ^ K v :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (packetWeight_pos hd x (z v)).le _
  calc
    _ ≤ (∏ e ∈ edges, p (a e) ^ L e * p (b e) ^ L e) * (∏ v, p v ^ K v) :=
      mul_le_mul_of_nonneg_right hprod hbase
    _ = _ := by
      change _ = ∏ v, p v ^ (K v + packetEndpointLoad edges a L v + packetEndpointLoad edges b L v)
      rw [Finset.prod_mul_distrib, prod_endpoint_powers p edges a L, prod_endpoint_powers p edges b L]
      simp only [pow_add, Finset.prod_mul_distrib, mul_assoc, mul_comm]

end CriticalEmbedding.NewBatch08

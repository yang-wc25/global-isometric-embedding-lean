import CriticalEmbedding.NewBatch07.Sublevel.Interpolation
import CriticalEmbedding.NewBatch07.Sublevel.Measure
import CriticalEmbedding.NewBatch07.Sublevel.Persistence

/-! Independent consumer checks for the separated-node, interpolation and
radial-normalization interfaces. -/

open Set MeasureTheory

namespace CriticalEmbedding.NewBatch07.Sublevel.Audit

/-- The two components supply a set of positive outer length. Its separated
nodes can be sorted, and a quadratic with nonzero curvature has the expected
divided difference at the three selected nodes. -/
theorem quadratic_on_disjoint_intervals :
    ∃ x : Fin 3 → ℝ, StrictMono x ∧
      (∀ i, x i ∈ Icc (-2) (-1) ∪ Icc 1 2) ∧
      Pairwise (fun i j => (1 : ℝ) / 6 ≤ |x i - x j|) ∧
      (2 : ℝ) = 2 * ∑ i, x i ^ 2 / ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  have hmeasure : ENNReal.ofReal (1 : ℝ) ≤ volume (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) := by
    calc
      _ = volume (Icc (1 : ℝ) 2) := by rw [Real.volume_Icc]; norm_num
      _ ≤ _ := measure_mono subset_union_right
  obtain ⟨y, hy, hinj, hsep⟩ := exists_separated_nodes_of_length_le 2 zero_lt_one hmeasure
  obtain ⟨e, he⟩ := exists_perm_strictMono_nodes y hinj
  let x := y ∘ e
  have hx (i) : x i ∈ Icc (-2) (-1) ∪ Icc 1 2 := hy (e i)
  have hI (i) : x i ∈ Icc (-2) 2 := by
    rcases hx i with h | h
    · exact ⟨h.1, h.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num : (-2 : ℝ) ≤ 1) h.1, h.2⟩
  obtain ⟨z, _, hz⟩ := exists_iteratedDeriv_eq_factorial_sum (a := 2)
    (f := fun t : ℝ => t ^ 2) x he hI (fun _ _ => (contDiff_id.pow 2).contDiffAt)
  refine ⟨x, he, hx, ?_, ?_⟩
  · intro i j hij
    have hs := hsep (e.injective.ne hij)
    norm_num [x, Function.comp_apply] at hs ⊢
    exact hs
  · simpa [iteratedDeriv_pow, Nat.factorial, Nat.descFactorial] using hz

/-- A varying radial multiplier leaves the first nonzero order of the quadratic
at 0 untouched and multiplies its second derivative by exactly two. -/
theorem radial_times_quadratic :
    iteratedDeriv 2 ((fun t : ℝ => 2 + t) * (fun t : ℝ => t ^ 2)) 0 = 4 := by
  rw [iteratedDeriv_mul_at_first_order (n := 2) (x := 0) (f := fun t : ℝ => t ^ 2)
    (ρ := fun t : ℝ => 2 + t) (contDiff_id.pow 2).contDiffAt
    (contDiff_const.add contDiff_id).contDiffAt]
  · norm_num [iteratedDeriv_fun_pow_zero, Nat.factorial]
  · intro j hj
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (Nat.ne_of_lt hj), Nat.cast_zero]

/-- The moving parameter changes the angular slope, and infinitely many
angular marks in a closed interval share the same positive buffer. -/
theorem moving_linear_ray :
    ∃ c > 0, ∃ r > 0, ∀ p : ℝ, dist p 1 ≤ r →
      ∀ k : Icc (0 : ℝ) 1, c < |p + (k : ℝ)| := by
  obtain ⟨c, hc, r, hr, h⟩ := finite_angular_ray_floor
    (ι := Unit) (P := fun _ => ℝ) (K := fun _ => Icc (0 : ℝ) 1)
    (fun _ => ({1} : Set ℝ)) (fun _ => univ) (fun _ => 1)
    (fun _ p k t => (p + (k : ℝ)) * t) (fun _ => isCompact_singleton)
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
    (by
      intro i
      simp only [iteratedDeriv_one, deriv_const_mul_id]
      fun_prop)
    (by
      intro i p hp k
      obtain rfl : p = 1 := hp
      simpa only [iteratedDeriv_one, deriv_const_mul_id] using
        (add_pos_of_pos_of_nonneg zero_lt_one k.property.1).ne')
  refine ⟨c, hc, r, hr, fun p hp k => ?_⟩
  simpa only [iteratedDeriv_one, deriv_const_mul_id] using
    (h () 1 (by simp) p hp).2 k

/-- At threshold equal to the zeroth-order floor the closed sublevel can fill
a nonempty box. -/
theorem zeroth_floor_endpoint :
    {x ∈ Icc (0 : ℝ) 1 | |(1 : ℝ)| ≤ 1} = Icc 0 1 := by
  ext x
  simp [Set.mem_Icc]

#print axioms quadratic_on_disjoint_intervals
#print axioms radial_times_quadratic
#print axioms moving_linear_ray
#print axioms zeroth_floor_endpoint
#print axioms finite_angular_ray_floor
#print axioms positive_mul_preserves_first_order
#print axioms compact_radial_sublevel_subset

end CriticalEmbedding.NewBatch07.Sublevel.Audit

import CriticalEmbedding.Incidence.Interfaces
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Entrywise old-graph sparsity

The characterization of permitted partners is manuscript line 368. It
precedes the line readings and uses only the actual graph adjacency.
-/

namespace CriticalEmbedding.Incidence

variable {ι : Type*}

private theorem symProduct_apply {u v : ι → ℝ} {i j : ι} :
    symProduct u v i j = (u i * v j + v i * u j) / 2 := rfl

/-- On the support of the null factor, vanishing of a mixed matrix entry
is exactly the opposite-ratio equation. -/
theorem symProduct_entry_zero_iff_ratio (u v : ι → ℝ) (i j : ι)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    symProduct u v i j = 0 ↔ v i / u i + v j / u j = 0 := by
  rw [symProduct_apply]
  constructor
  · intro h
    field_simp [hi, hj]
    linear_combination 2 * h
  · intro h
    field_simp [hi, hj] at h
    linear_combination h / 2

/-- Away from the support, any nonzero partner coordinate must be joined
to every vertex of the support. On the support, impose one opposite-ratio
equation per nonedge. These two conditions suffice for all forbidden entries. -/
theorem supportedOn_symProduct_iff (G : SimpleGraph ι) (u v : ι → ℝ) :
    SupportedOn G (symProduct u v) ↔
      (∀ j, u j = 0 → v j ≠ 0 → ∀ i, u i ≠ 0 → G.Adj i j) ∧
      (∀ i j, i ≠ j → ¬G.Adj i j → u i ≠ 0 → u j ≠ 0 →
        v i / u i + v j / u j = 0) := by
  constructor
  · intro hs
    constructor
    · intro j huj hvj i hui
      have hij : i ≠ j := fun he => hui (he ▸ huj)
      by_contra hnon
      have hentry := hs i j hij hnon
      rw [symProduct_apply, huj, mul_zero, add_zero] at hentry
      exact (mul_ne_zero hui hvj) (by linear_combination 2 * hentry)
    · intro i j hij hnon hi hj
      exact (symProduct_entry_zero_iff_ratio u v i j hi hj).mp (hs i j hij hnon)
  · rintro ⟨hext, hint⟩ i j hij hnon
    by_cases hi : u i = 0
    · by_cases hj : u j = 0
      · simp [symProduct_apply, hi, hj]
      · have hvi : v i = 0 := by
          by_contra h
          exact hnon (hext i hi h j hj).symm
        simp [symProduct_apply, hi, hvi]
    · by_cases hj : u j = 0
      · have hvj : v j = 0 := by
          by_contra h
          exact hnon (hext j hj h i hi)
        simp [symProduct_apply, hj, hvj]
      · exact (symProduct_entry_zero_iff_ratio u v i j hi hj).mpr (hint i j hij hnon hi hj)

/-- A partner giving a sparse product is determined by its values at a
nonzero pivot of u and the neighbors of that pivot. -/
theorem eq_of_agree_on_closed_star (G : SimpleGraph ι) (u v w : ι → ℝ)
    (p : ι) (hu : u p ≠ 0) (hv : SupportedOn G (symProduct u v))
    (hw : SupportedOn G (symProduct u w)) (hp : v p = w p)
    (hn : ∀ i, G.Adj p i → v i = w i) : v = w := by
  funext i
  by_cases he : p = i
  · exact he ▸ hp
  by_cases ha : G.Adj p i
  · exact hn i ha
  have hvi := hv p i he ha
  have hwi := hw p i he ha
  rw [symProduct_apply, hp] at hvi
  rw [symProduct_apply] at hwi
  have hz : u p * (v i - w i) = 0 := by linear_combination 2 * hvi - 2 * hwi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

/-- The real submodule of partners obeying sparsity, before imposing the
held line readings. -/
def sparsePartners (G : SimpleGraph ι) (u : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {v | SupportedOn G (symProduct u v)}
  zero_mem' := by
    intro i j _ _
    simp [symProduct_apply]
  add_mem' := by
    intro v w hv hw i j hij hnon
    have hvi := hv i j hij hnon
    have hwi := hw i j hij hnon
    rw [symProduct_apply] at hvi hwi ⊢
    simp only [Pi.add_apply]
    linear_combination hvi + hwi
  smul_mem' := by
    intro c v hv i j hij hnon
    have hvi := hv i j hij hnon
    rw [symProduct_apply] at hvi ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hvi

/-- The dimension bound for the full sparse space at the end of line 385.
The coordinates are exactly one pivot value and one value per neighbor. -/
theorem finrank_sparsePartners_le_degree_add_one (G : SimpleGraph ι)
    (u : ι → ℝ) (p : ι) [Fintype (G.neighborSet p)] (hu : u p ≠ 0) :
    Module.finrank ℝ (sparsePartners G u) ≤ G.degree p + 1 := by
  let restrict : sparsePartners G u →ₗ[ℝ] (Option (G.neighborSet p) → ℝ) :=
    { toFun := fun v a => (v : ι → ℝ) (a.elim p Subtype.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restrict := by
    intro v w h
    apply Subtype.ext
    exact eq_of_agree_on_closed_star G u v w p hu v.property w.property
      (congrFun h none) (fun i hi => congrFun h (some ⟨i, hi⟩))
  calc
    _ ≤ Module.finrank ℝ (Option (G.neighborSet p) → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = _ := by simp [G.card_neighborSet_eq_degree]

end CriticalEmbedding.Incidence

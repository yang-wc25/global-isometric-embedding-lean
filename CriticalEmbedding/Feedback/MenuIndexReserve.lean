import CriticalEmbedding.Feedback.SpatialBookPrefix

/-!
# A common transfer threshold for all indices paid by one book

An executed price book need not determine a unique menu index. The
first mean movement bounds every index that its reserve can pay. Take
the minimum over that finite interval at each stage, before choosing
the state or extracting an actual witness to the menu receipt.
-/

noncomputable section
open scoped NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

/-- The bound depends only on the recorded first movement. It applies to
every witness of a receipt, including index zero. -/
theorem paid_menu_indices_bounded (plan : SpatialGridPriceBook) (r : ℕ) :
    ∃ N : ℕ, ∀ k : ℕ, (k:ℝ≥0) ≤ (plan.seed r).meanMovement 0 → k < N := by
  obtain ⟨N,large⟩ := exists_nat_gt ((plan.seed r).meanMovement 0 : ℝ)
  refine ⟨N,?_⟩
  intro k paid
  have bound : (k:ℝ) ≤ ((plan.seed r).meanMovement 0:ℝ) := by exact_mod_cast paid
  exact_mod_cast bound.trans_lt large

/-- Reserve the stagewise minimum for every paid index, with a unit
fallback. Neither uniqueness of the index nor a uniform limit over the
infinitely many stages is required. -/
theorem exists_menu_index_reserve (plan : SpatialGridPriceBook)
    (entry : ℕ → ℕ → {t : ℝ // 0 < t}) :
    ∃ gate : ℕ → {t : ℝ // 0 < t}, ∀ r, (gate r : ℝ) ≤ 1 ∧
      ∀ k : ℕ, (k:ℝ≥0) ≤ (plan.seed r).meanMovement 0 →
        (gate r : ℝ) ≤ (entry r k : ℝ) := by
  classical
  have stage (r : ℕ) :
      ∃ g : {t : ℝ // 0 < t}, (g:ℝ) ≤ 1 ∧
        ∀ k : ℕ, (k:ℝ≥0) ≤ (plan.seed r).meanMovement 0 → (g:ℝ) ≤ (entry r k:ℝ) := by
    obtain ⟨N,below⟩ := paid_menu_indices_bounded plan r
    let fee : Option (Fin N) → {t : ℝ // 0 < t} := fun
      | none => ⟨1,zero_lt_one⟩
      | some i => entry r i.val
    obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ
      (fun i => (fee i:ℝ)) Finset.univ_nonempty
    refine ⟨fee a,least none (Finset.mem_univ _),?_⟩
    intro k paid
    exact least (some ⟨k,below k paid⟩) (Finset.mem_univ _)
  choose gate valid using stage
  exact ⟨gate,valid⟩

/-- Buy the weight and amplitude cap together, for all signed labels
at all paid indices. Empty label sets still have a positive gate.
This price is chosen before any tolerance or state is observed. -/
theorem exists_menu_index_prices (plan : SpatialGridPriceBook)
    {Tag : Type*} [Fintype Tag] (weight : ℕ → ℕ → Tag → ℝ)
    (entry : ℕ → ℕ → Tag → {t : ℝ // 0 < t}) :
    ∃ bill : ℕ → ℝ, ∃ gate : ℕ → {t : ℝ // 0 < t}, ∀ r, (gate r : ℝ) ≤ 1 ∧
      ∀ k : ℕ, (k:ℝ≥0) ≤ (plan.seed r).meanMovement 0 → ∀ i : Tag,
        |weight r k i| ≤ |bill r| ∧ (gate r : ℝ) ≤ (entry r k i : ℝ) := by
  classical
  have label (r k : ℕ) :
      ∃ g : {t : ℝ // 0 < t}, ∀ i : Tag, (g:ℝ) ≤ (entry r k i : ℝ) := by
    let fee : Option Tag → {t : ℝ // 0 < t} := fun
      | none => ⟨1,zero_lt_one⟩
      | some i => entry r k i
    obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ
      (fun i => (fee i:ℝ)) Finset.univ_nonempty
    exact ⟨fee a,fun i => least (some i) (Finset.mem_univ _)⟩
  choose limit limitLe using label
  obtain ⟨gate,paid⟩ := exists_menu_index_reserve plan limit
  have charge (r : ℕ) :
      ∃ B : ℝ, ∀ k : ℕ, (k:ℝ≥0) ≤ (plan.seed r).meanMovement 0 → ∀ i : Tag,
        |weight r k i| ≤ |B| := by
    obtain ⟨N,below⟩ := paid_menu_indices_bounded plan r
    let fee : Option (Fin N × Tag) → ℝ := fun
      | none => 0
      | some z => weight r z.1.val z.2
    obtain ⟨a,_,greatest⟩ := Finset.exists_max_image Finset.univ
      (fun i => |fee i|) Finset.univ_nonempty
    refine ⟨fee a,?_⟩
    intro k valid i
    exact greatest (some (⟨k,below k valid⟩,i)) (Finset.mem_univ _)
  choose bill charged using charge
  refine ⟨bill,gate,?_⟩
  intro r
  exact ⟨(paid r).1,fun k valid i =>
    ⟨charged r k valid i,((paid r).2 k valid).trans (limitLe r k i)⟩⟩

#print axioms paid_menu_indices_bounded
#print axioms exists_menu_index_reserve
#print axioms exists_menu_index_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end

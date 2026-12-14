import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# The two preinstalled material tolerances

The first two entries use their actual row, inverse, slow, joint and
integral prices. The rest of the sequence can be chosen later. A single
formula is used at every stage so the two frozen entries agree exactly
with the ones read on the final reference.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- Both the raw price and its absolute cost are charged at this entry. -/
def registeredMaterialCeiling (cap : {v : ℝ // 0 < v}) (cost : ℝ) : ℝ :=
  min 1 (min (cap:ℝ) (1+|cost|)⁻¹)

theorem registeredMaterialCeiling_spec (cap : {v : ℝ // 0 < v}) (cost : ℝ) :
    let amount := registeredMaterialCeiling cap cost
    0 < amount ∧ amount ≤ 1 ∧ amount ≤ (cap:ℝ) ∧
    |cost| * amount ≤ 1 ∧ max 1 |cost| * amount ≤ 1 := by
  intro amount
  have positive : 0 < 1 + |cost| :=
    add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have live : 0 < amount :=
    lt_min zero_lt_one (lt_min cap.2 (inv_pos.mpr positive))
  have small : amount ≤ (1+|cost|)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have paid : max 1 |cost| * amount ≤ 1 := by
    have bound : max 1 |cost| ≤ 1+|cost| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right bound live.le).trans
      ((mul_le_mul_of_nonneg_left small positive.le).trans_eq (mul_inv_cancel₀ positive.ne'))
  exact ⟨live,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (mul_le_mul_of_nonneg_right (le_max_right _ _) live.le).trans paid,paid⟩

/-- Price the first two entries before the final material sequences.
The two equalities do not require any assumption on the later entries. -/
theorem registered_material_ceilings_with_first_exit
    (cap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v})
    (weight : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (A₀ B₀ u₀ v₀ w₀ A₁ B₁ u₁ v₁ w₁ : ℝ) :
    ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ 0 < t₁ ∧ t₀ ≤ (cap 0 A₀ B₀ u₀ v₀ w₀ : ℝ) ∧
      t₁ ≤ (cap 1 A₁ B₁ u₁ v₁ w₁ : ℝ) ∧
      ∀ A B u v w : ℕ → ℝ,
        A 0 = A₀ → B 0 = B₀ → u 0 = u₀ → v 0 = v₀ → w 0 = w₀ →
        A 1 = A₁ → B 1 = B₁ → u 1 = u₁ → v 1 = v₁ → w 1 = w₁ →
        ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) ∧ ceiling 0 = t₀ ∧ ceiling 1 = t₁ ∧
          ∀ k, ceiling k ≤ 1 ∧ ceiling k ≤ (cap k (A k) (B k) (u k) (v k) (w k) : ℝ) ∧
            |weight k (A k) (B k) (u k) (v k) (w k)| * ceiling k ≤ 1 ∧
            max 1 |weight k (A k) (B k) (u k) (v k) (w k)| * ceiling k ≤ 1 := by
  let entry := fun k a b p q d =>
    registeredMaterialCeiling (cap k a b p q d) (weight k a b p q d)
  have zero := registeredMaterialCeiling_spec (cap 0 A₀ B₀ u₀ v₀ w₀) (weight 0 A₀ B₀ u₀ v₀ w₀)
  have one := registeredMaterialCeiling_spec (cap 1 A₁ B₁ u₁ v₁ w₁) (weight 1 A₁ B₁ u₁ v₁ w₁)
  refine ⟨entry 0 A₀ B₀ u₀ v₀ w₀,entry 1 A₁ B₁ u₁ v₁ w₁,zero.1,one.1,
    zero.2.2.1,one.2.2.1,?_⟩
  intro A B u v w hA hB hu hv hw hA₁ hB₁ hu₁ hv₁ hw₁
  have all (k : ℕ) := registeredMaterialCeiling_spec (cap k (A k) (B k) (u k) (v k) (w k))
    (weight k (A k) (B k) (u k) (v k) (w k))
  refine ⟨fun k => entry k (A k) (B k) (u k) (v k) (w k),fun k => (all k).1,
    ?_,?_,fun k => (all k).2⟩
  · change entry 0 (A 0) (B 0) (u 0) (v 0) (w 0) = entry 0 A₀ B₀ u₀ v₀ w₀
    rw [hA,hB,hu,hv,hw]
  · change entry 1 (A 1) (B 1) (u 1) (v 1) (w 1) = entry 1 A₁ B₁ u₁ v₁ w₁
    rw [hA₁,hB₁,hu₁,hv₁,hw₁]

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

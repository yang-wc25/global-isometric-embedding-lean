import CriticalEmbedding.Stress.NamedRowDetection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Completing a nominated set of distinguishing labels at the second
mark bounds the number of missing row directions. Labels carry their
actual covectors and may repeat values or vanish. -/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.Stress

variable {I D : Type*} [Fintype I] [AddCommGroup D] [Module ℝ D]

/-- Span of the actual marked rows at the specified labels. -/
def markedRowSpan (row : I → D) (s : Finset I) : Submodule ℝ D :=
  Submodule.span ℝ (row '' (s : Set I))

omit [Fintype I] in
theorem markedRowSpan_finrank_le_card (row : I → D) (s : Finset I) :
    Module.finrank ℝ (markedRowSpan row s) ≤ s.card := by
  classical
  have he : Set.range (fun i : s => row i.val) = row '' (s : Set I) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [markedRowSpan, ← he]
  simpa only [Set.finrank, Fintype.card_coe] using finrank_range_le_card (R := ℝ) (fun i : s => row i.val)

/-- A genuine completion of s to k labels adds at most k - |s| dimensions. -/
theorem finrank_le_markedRowSpan_add_missing [FiniteDimensional ℝ D]
    (row : I → D) (s : Finset I) (k : ℕ) (hs : s.card ≤ k) (hk : k ≤ Fintype.card I)
    (hfull : ∀ t : Finset I, t.card = k → markedRowSpan row t = ⊤) :
    Module.finrank ℝ D ≤ Module.finrank ℝ (markedRowSpan row s) + (k - s.card) := by
  classical
  obtain ⟨t, hst, _, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
    (show k ≤ (Finset.univ : Finset I).card by simpa using hk)
  let c := t \ s
  have hc : c.card = k - s.card := by rw [Finset.card_sdiff_of_subset hst, hcard]
  have ht : markedRowSpan row s ⊔ markedRowSpan row c = ⊤ := by
    apply top_unique
    rw [← hfull t hcard]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases hsi : i ∈ s
    · exact (show markedRowSpan row s ≤ _ from le_sup_left)
        (Submodule.subset_span ⟨i, hsi, rfl⟩)
    · exact (show markedRowSpan row c ≤ _ from le_sup_right)
        (Submodule.subset_span ⟨i, Finset.mem_sdiff.mpr ⟨hi, hsi⟩, rfl⟩)
  have hdim := Submodule.finrank_add_le_finrank_add_finrank (markedRowSpan row s) (markedRowSpan row c)
  rw [ht, finrank_top] at hdim
  exact hdim.trans (Nat.add_le_add_left ((markedRowSpan_finrank_le_card row c).trans hc.le) _)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fintype I] in
/-- A positive Gram floor on this very list forces its covectors to span
the algebraic dual, by factoring each functional through the named readings. -/
theorem markedRowSpan_eq_top_of_gram_floor (row : I → W →ₗ[ℝ] ℝ) (s : Finset I)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (row i w) ^ 2) :
    markedRowSpan row s = ⊤ := by
  classical
  have detect (w : W) (hw : ∀ i : s, row i.val w = 0) : w = 0 := by
    have hz : ∑ i ∈ s, (row i w)^2 = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hw ⟨i, hi⟩]
    by_contra hn
    exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr hn) 2))) (hz ▸ h w)
  apply top_unique
  intro T _
  obtain ⟨d, hd⟩ := exists_tensor_sum_of_detects (fun i : s => row i.val) detect T
  have hT : ∑ i : s, d i • row i.val = T := by
    ext w
    simpa [LinearMap.sum_apply, smul_eq_mul, mul_comm] using hd w
  rw [← hT]
  exact (markedRowSpan row s).sum_mem fun i _ =>
    (markedRowSpan row s).smul_mem _ (Submodule.subset_span ⟨i.val, i.property, rfl⟩)

/-- On the second marked fiber the distinguished rows span at least
w - (k - |s|) dimensions, with natural subtraction only after the missing
label count has been computed. -/
theorem second_mark_rank_of_named_gram [FiniteDimensional ℝ W]
    (row : I → W →ₗ[ℝ] ℝ) (s : Finset I) (k : ℕ) (hs : s.card ≤ k) (hk : k ≤ Fintype.card I)
    (κ : ℝ) (hκ : 0 < κ) (hfloor : ∀ t : Finset I, t.card = k → ∀ w,
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ t, (row i w)^2) :
    Module.finrank ℝ W - (k - s.card) ≤ Module.finrank ℝ (markedRowSpan row s) := by
  have h := finrank_le_markedRowSpan_add_missing row s k hs hk
    (fun t ht => markedRowSpan_eq_top_of_gram_floor row t κ hκ (hfloor t ht))
  change Module.finrank ℝ (Module.Dual ℝ W) ≤ _ at h
  rw [Subspace.dual_finrank_eq] at h
  omega

#print axioms markedRowSpan_finrank_le_card
#print axioms finrank_le_markedRowSpan_add_missing
#print axioms markedRowSpan_eq_top_of_gram_floor
#print axioms second_mark_rank_of_named_gram

end CriticalEmbedding.Stress

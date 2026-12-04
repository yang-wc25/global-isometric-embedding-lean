import CriticalEmbedding.Stress.NamedRowEstimates
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Quantitative overlap estimates without orthonormal coordinates

An arbitrary invertible chart change need not commute with orthogonal
projection. These results instead transport the actual held equation and
the exact named readings. The norm loss is explicit, and one loss constant
works on a compact overlap. No global frame is chosen.
-/

noncomputable section
open Set

namespace CriticalEmbedding.Stress

variable {S S' T T' I : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup S'] [NormedSpace ℝ S']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']

/-- A non-isometric overlap transports a Gram floor with the explicit square
of the forward norm bound. All rows and both kernels remain the actual ones. -/
theorem kernel_gram_floor_on_overlap
    (e : S ≃L[ℝ] S') (c : T →ₗ[ℝ] T') (hc : Function.Injective c)
    (B : S →ₗ[ℝ] T) (B' : S' →ₗ[ℝ] T')
    (hB : ∀ v, B' (e v) = c (B v))
    (s : Finset I) (row : I → S →ₗ[ℝ] ℝ) (row' : I → S' →ₗ[ℝ] ℝ)
    (hrow : ∀ i ∈ s, ∀ v, B v = 0 → row' i (e v) = row i v)
    (κ L : ℝ) (hκ : 0 ≤ κ) (hL : 0 < L)
    (hbound : ∀ v, ‖e v‖ ≤ L * ‖v‖)
    (hfloor : ∀ v, B v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row i v) ^ 2) :
    ∀ v', B' v' = 0 → (κ / L ^ 2) * ‖v'‖ ^ 2 ≤ ∑ i ∈ s, (row' i v') ^ 2 := by
  intro v' hv'
  let v := e.symm v'
  have hev : e v = v' := e.apply_symm_apply v'
  have hv : B v = 0 := by
    apply hc
    rw [← hB, hev, hv', map_zero]
  have hgram : (∑ i ∈ s, (row' i v') ^ 2) = ∑ i ∈ s, (row i v) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hev, hrow i hi v hv]
  have hnorm : ‖v'‖ ^ 2 ≤ L ^ 2 * ‖v‖ ^ 2 := by
    rw [← hev, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound v) 2
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  calc
    (κ / L ^ 2) * ‖v'‖ ^ 2 ≤ (κ / L ^ 2) * (L ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (div_nonneg hκ hL2.le)
    _ = κ * ‖v‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hL2.ne']
    _ ≤ ∑ i ∈ s, (row i v) ^ 2 := hfloor v hv
    _ = ∑ i ∈ s, (row' i v') ^ 2 := hgram.symm

/-- A common forward coordinate bound exists on a compact overlap,
including an empty overlap or zero-dimensional source. -/
theorem exists_uniform_overlap_norm_bound {K : Type*}
    [TopologicalSpace K] [CompactSpace K]
    (e : K → S ≃L[ℝ] S')
    (he : Continuous (fun k => (e k : S →L[ℝ] S'))) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k v, ‖e k v‖ ≤ L * ‖v‖ := by
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
  refine ⟨max 1 a, le_max_left _ _, ?_⟩
  intro k v
  exact ((e k : S →L[ℝ] S').le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((ha k (mem_univ k)).trans (le_max_right _ _))
      (norm_nonneg v))

/-- A single positive lower bound works on the compact overlap for every
named list of the specified size. The bound accounts for a general chart
change, rather than incorrectly treating it as an isometry. -/
theorem exists_named_gram_floor_on_compact_overlap {K : Type*}
    [TopologicalSpace K] [CompactSpace K]
    (e : K → S ≃L[ℝ] S') (he : Continuous (fun k => (e k : S →L[ℝ] S')))
    (c : K → T →ₗ[ℝ] T') (hc : ∀ k, Function.Injective (c k))
    (B : K → S →ₗ[ℝ] T) (B' : K → S' →ₗ[ℝ] T')
    (hB : ∀ k v, B' k (e k v) = c k (B k v))
    (row : K → I → S →ₗ[ℝ] ℝ) (row' : K → I → S' →ₗ[ℝ] ℝ)
    (hrow : ∀ k i v, B k v = 0 → row' k i (e k v) = row k i v)
    (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ k (s : Finset I), s.card = m → ∀ v, B k v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (row k i v) ^ 2) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ k (s : Finset I), s.card = m → ∀ v', B' k v' = 0 →
      κ' * ‖v'‖ ^ 2 ≤ ∑ i ∈ s, (row' k i v') ^ 2 := by
  obtain ⟨L, hL, hbound⟩ := exists_uniform_overlap_norm_bound e he
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨κ / L ^ 2, div_pos hκ (pow_pos hLpos 2), ?_⟩
  intro k s hs
  exact kernel_gram_floor_on_overlap (e k) (c k) (hc k) (B k) (B' k) (hB k)
    s (row k) (row' k) (fun i _ v hv => hrow k i v hv)
    κ L hκ.le hLpos (hbound k) (hfloor k s hs)

#print axioms kernel_gram_floor_on_overlap
#print axioms exists_uniform_overlap_norm_bound
#print axioms exists_named_gram_floor_on_compact_overlap

end CriticalEmbedding.Stress

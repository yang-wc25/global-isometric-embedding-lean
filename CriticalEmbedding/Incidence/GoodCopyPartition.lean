import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One smooth partition for the eligible donor copies

The open sets are fixed eligible-copy buffers. The same partition is chosen
before a coefficient function and decomposes every coefficient supported on
the covered closed set. Each piece has its closed support in its own buffer,
so the strength plateau is valid throughout that support (TeX 711–719,
2122–2132). These statements do not choose the preceding incidence layout.
-/

set_option autoImplicit false

open Set Function
open scoped Topology Manifold ContDiff

namespace CriticalEmbedding.Incidence

variable {ι E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set M} {U : ι → Set M}

/-- A fixed partition decomposes every coefficient supported on its set,
including outside the set, where the coefficient vanishes. -/
theorem partition_decomposes_supported_coefficient
    [Fintype ι]
    (χ : SmoothPartitionOfUnity ι I M s) (g : M → F)
    (hg : support g ⊆ s) (x : M) :
    ∑ i, χ i x • g x = g x := by
  classical
  by_cases hzero : g x = 0
  · simp [hzero]
  · have hx : x ∈ s := hg (mem_support.mpr hzero)
    have hsum : ∑ i, χ i x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
    rw [← Finset.sum_smul, hsum, one_smul]

/-- Multiplication by the fixed smooth partition preserves smoothness and
puts the entire closed support, including its boundary, in the copy buffer. -/
theorem partition_piece_smooth_supported
    (χ : SmoothPartitionOfUnity ι I M s) (hχ : χ.IsSubordinate U)
    (g : M → F) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) (i : ι) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun x => χ i x • g x) ∧
      tsupport (fun x => χ i x • g x) ⊆ U i := by
  exact ⟨(χ i).contMDiff.smul hg, (tsupport_smul_subset_left (χ i) g).trans (hχ i)⟩

/-- One choice of weights works for every later smooth coefficient. There
is no nonemptiness requirement on the source, the index type or the set. -/
theorem exists_common_smooth_copy_partition
    [Fintype ι] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hs : IsClosed s) (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : s ⊆ ⋃ i, U i) :
    ∃ χ : SmoothPartitionOfUnity ι I M s, χ.IsSubordinate U ∧
      ∀ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g → support g ⊆ s →
        (∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (fun x => χ i x • g x) ∧
          tsupport (fun x => χ i x • g x) ⊆ U i) ∧
        ∀ x, ∑ i, χ i x • g x = g x := by
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hs U hU hcover
  refine ⟨χ, hχ, ?_⟩
  intro g hg hgs
  exact ⟨partition_piece_smooth_supported χ hχ g hg,
    partition_decomposes_supported_coefficient χ g hgs⟩

/-- The donor is at the required strength on the whole closed support of
every distributed coefficient, not just at its nonzero values. -/
theorem copy_strength_on_piece_tsupport
    (χ : SmoothPartitionOfUnity ι I M s) (hχ : χ.IsSubordinate U)
    (g : M → F) (strength : ι → M → ℝ) (C : ℝ)
    (hplateau : ∀ i x, x ∈ U i → strength i x = C) (i : ι) :
    ∀ x ∈ tsupport (fun x => χ i x • g x), strength i x = C := by
  intro x hx
  exact hplateau i x (hχ i (tsupport_smul_subset_left (χ i) g hx))

/-- The same strength-C donor plateaus reconstruct the same original
coefficient exactly after distribution by the one selected partition. -/
theorem sum_copy_strength_eq
    [Fintype ι]
    (χ : SmoothPartitionOfUnity ι I M s) (hχ : χ.IsSubordinate U)
    (g : M → F) (hg : support g ⊆ s) (strength : ι → M → ℝ) (C : ℝ)
    (hplateau : ∀ i x, x ∈ U i → strength i x = C) (x : M) :
    ∑ i, strength i x • (χ i x • g x) = C • g x := by
  classical
  have heach (i : ι) : strength i x • (χ i x • g x) = C • (χ i x • g x) := by
    by_cases hzero : χ i x = 0
    · simp [hzero]
    · rw [hplateau i x (hχ i (subset_tsupport (χ i) hzero))]
  calc
    ∑ i, strength i x • (χ i x • g x) = ∑ i, C • (χ i x • g x) :=
      Finset.sum_congr rfl (fun i _ => heach i)
    _ = C • (∑ i, χ i x • g x) := by rw [Finset.smul_sum]
    _ = C • g x := congrArg (fun v => C • v) (partition_decomposes_supported_coefficient χ g hg x)

end CriticalEmbedding.Incidence

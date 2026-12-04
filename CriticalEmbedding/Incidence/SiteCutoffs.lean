import CriticalEmbedding.Incidence.ManifoldSiteCover
import CriticalEmbedding.Incidence.GoodCopyPartition

/-!
# Smooth site amplitudes on the same selected compact cores

The compact cores, their labels and their incidence pattern are kept fixed.
The construction chooses one family of buffers and one family of actual
smooth functions. The functions are one on their cores and have closed
supports inside the prescribed eligibility and strength plateaus. Every
finite empty core intersection remains empty for these closed supports.
This is the smooth cutoff step of TeX 688–719, after the cores are supplied;
it does not assert the preceding dimension-to-colored-refinement theorem.
-/

set_option autoImplicit false

open Set Function
open scoped Manifold ContDiff

namespace CriticalEmbedding.Incidence

section SmoothSites

variable {σ E H M : Type*} [Fintype σ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A single family of actual smooth site functions preserves precisely the
finite incidence pattern of the original compact cores, including their
empty members. No new pattern can appear on a support boundary. -/
theorem exists_smooth_site_cutoffs
    (K U : σ → Set M) (hK : ∀ s, IsCompact (K s))
    (hU : ∀ s, IsOpen (U s)) (hKU : ∀ s, K s ⊆ U s) :
    ∃ χ : σ → M → ℝ,
      (∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ s) ∧
        (∀ x, χ s x ∈ Icc 0 1) ∧
        (∀ x ∈ K s, χ s x = 1) ∧ tsupport (χ s) ⊆ U s ∧
        (K s = ∅ → χ s = 0)) ∧
      ∀ f : Finset σ, (⋂ s ∈ f, tsupport (χ s)) = ∅ ↔ (⋂ s ∈ f, K s) = ∅ := by
  classical
  letI : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨V, hV, hinc⟩ := exists_material_buffers_preserving_all_incidence (H := H)
    K U hK hU hKU
  have each (s : σ) : ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ range f ⊆ Icc 0 1 ∧ support f = V s ∧
        ∀ x, x ∈ K s ↔ f x = 1 :=
    exists_contMDiff_support_eq_eq_one_iff I (hV s).1 (hK s).isClosed (hV s).2.1
  choose χ hχ hχrange hχsupport hχone using each
  have hsupp (s : σ) : tsupport (χ s) = closure (V s) := by
    change closure (support (χ s)) = closure (V s)
    rw [hχsupport]
  refine ⟨χ, ?_, ?_⟩
  · intro s
    refine ⟨hχ s, fun x => hχrange s (mem_range_self x),
      fun x hx => (hχone s x).mp hx, ?_, ?_⟩
    · rw [hsupp]
      exact (hV s).2.2.1
    · intro h
      apply support_eq_empty_iff.mp
      rw [hχsupport, (hV s).2.2.2 h]
  · intro f
    simpa only [hsupp] using hinc f

end SmoothSites

section Amplitudes

variable {σ ι M : Type*} [Fintype σ]

/-- All sites targeting the same measured name contribute to the same scalar
amplitude, before that name's metric square is taken. -/
noncomputable def siteAmplitude (target : σ → ι) (χ : σ → M → ℝ)
    (i : ι) (x : M) : ℝ := by
  classical
  exact ∑ s, if target s = i then χ s x else 0

/-- Nonnegative site functions cannot cancel in a shared-name amplitude. -/
theorem siteAmplitude_nonneg (target : σ → ι) (χ : σ → M → ℝ)
    (hnonneg : ∀ s x, 0 ≤ χ s x) (i : ι) (x : M) :
    0 ≤ siteAmplitude target χ i x := by
  classical
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact hnonneg s x
  · exact le_rfl

/-- The amplitude of a site's own target dominates that site's value. -/
theorem site_le_siteAmplitude (target : σ → ι) (χ : σ → M → ℝ)
    (hnonneg : ∀ s x, 0 ≤ χ s x) (s : σ) (x : M) :
    χ s x ≤ siteAmplitude target χ (target s) x := by
  classical
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun t => if target t = target s then χ t x else 0)
    (fun t _ => by split_ifs; exact hnonneg t x; exact le_rfl) (Finset.mem_univ s)
  simpa [siteAmplitude] using h

/-- On every covered point there is a nonzero true relation coefficient
times the aggregate amplitude of its own name (TeX 725). The same functions
and labels are used in the sum. A representative may be chosen separately
at each point; no orientation of the relation line is required here. -/
theorem exists_detectable_siteAmplitude
    (Z : Set M) (K : σ → Set M) (target : σ → ι) (χ : σ → M → ℝ)
    (w : M → ι → ℝ) (hcover : Z ⊆ ⋃ s, K s)
    (hnonneg : ∀ s x, 0 ≤ χ s x) (hone : ∀ s x, x ∈ K s → χ s x = 1)
    (heligible : ∀ s x, x ∈ K s → w x (target s) ≠ 0) :
    ∀ x ∈ Z, ∃ i, w x i * siteAmplitude target χ i x ≠ 0 := by
  intro x hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover hx)
  have hpos : 0 < siteAmplitude target χ (target s) x := by
    have h := site_le_siteAmplitude target χ hnonneg s x
    rw [hone s x hs] at h
    exact zero_lt_one.trans_le h
  exact ⟨target s, mul_ne_zero (heligible s x hs) hpos.ne'⟩

end Amplitudes

section SmoothAmplitudes

variable {σ ι E H M : Type*} [Fintype σ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Combining repeated target names is an actual finite smooth sum. -/
theorem siteAmplitude_contMDiff (target : σ → ι) (χ : σ → M → ℝ)
    (hχ : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ s)) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (siteAmplitude target χ i) := by
  classical
  apply ContMDiff.sum
  intro s _
  by_cases h : target s = i
  · simpa only [h, ite_true] using hχ s
  · simpa only [h, ite_false] using
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)))

end SmoothAmplitudes

section Colors

variable {σ κ M : Type*} [Fintype σ] [Fintype κ] [TopologicalSpace M]

/-- Actual closed supports present at one material point. -/
noncomputable def activeSiteNames (χ : σ → M → ℝ) (x : M) : Finset σ := by
  classical
  exact Finset.univ.filter fun s => x ∈ tsupport (χ s)

/-- The color bound survives all boundaries of the chosen smooth supports.
It counts actual sites at the point, with repeated targets left intact. -/
theorem colored_site_tsupport_card_le (K : σ → Set M) (χ : σ → M → ℝ)
    (color : σ → κ)
    (hcolor : ∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t))
    (hinc : ∀ f : Finset σ, (⋂ s ∈ f, K s) = ∅ →
      (⋂ s ∈ f, tsupport (χ s)) = ∅) (x : M) :
    (activeSiteNames χ x).card ≤ Fintype.card κ := by
  classical
  let active := Finset.univ.filter (fun s => x ∈ tsupport (χ s))
  have hinj : Set.InjOn color (active : Set σ) := by
    intro s hs t ht heq
    by_contra hne
    have hpair : (⋂ i ∈ ({s, t} : Finset σ), K i) = ∅ := by
      simpa using Set.disjoint_iff_inter_eq_empty.mp (hcolor s t hne heq)
    have hx : x ∈ ⋂ i ∈ ({s, t} : Finset σ), tsupport (χ i) := by
      have hxs := (Finset.mem_filter.mp hs).2
      have hxt := (Finset.mem_filter.mp ht).2
      simpa using And.intro hxs hxt
    exact eq_empty_iff_forall_notMem.mp (hinc {s, t} hpair) x hx
  calc
    active.card = (active.image color).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ Fintype.card κ := Finset.card_le_univ _

end Colors

end CriticalEmbedding.Incidence

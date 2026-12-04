import CriticalEmbedding.Coefficients.Continuation.CountableCutoffLibrary
import CriticalEmbedding.Incidence.GoodCopyPartition
import Mathlib.Topology.ShrinkingLemma

/-! A preselected countable family of smooth copy partitions at manuscript
lines 705–717. A second mask supplies a positive denominator even away from
the compact support on which normalization must reconstruct the coefficient. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Function Manifold
open scoped ContDiff BigOperators

variable {D E H M : Type*} [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def maskDenominator (φ : D → M → ℝ) (θ : M → ℝ) (x : M) : ℝ :=
  (∑ i, φ i x) + (1 - θ x)

noncomputable def normalizedCopyMask (φ : D → M → ℝ) (θ : M → ℝ) (i : D) (x : M) : ℝ :=
  φ i x / maskDenominator φ θ x

/-- The denominator is positive everywhere, the smooth weights keep exactly the
closed supports of the original masks, and their sum is one wherever the guard
is one. The sum is at most one everywhere else as well. -/
theorem normalizedCopyMask_spec
    (φ : D → M → ℝ) (θ : M → ℝ) (hsφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hsθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ) (hφ : ∀ i x, 0 ≤ φ i x)
    (hθ : ∀ x, θ x ≤ 1) (hguard : tsupport θ ⊆ {x | 0 < ∑ i, φ i x}) :
    (∀ x, 0 < maskDenominator φ θ x) ∧
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (normalizedCopyMask φ θ i) ∧
        (∀ x, 0 ≤ normalizedCopyMask φ θ i x) ∧ tsupport (normalizedCopyMask φ θ i) = tsupport (φ i)) ∧
      (∀ x, (∑ i, normalizedCopyMask φ θ i x) ≤ 1) ∧
      ∀ x, θ x = 1 → (∑ i, normalizedCopyMask φ θ i x) = 1 := by
  classical
  have hsum (x : M) : 0 ≤ ∑ i, φ i x := Finset.sum_nonneg fun i _ => hφ i x
  have hpos (x : M) : 0 < maskDenominator φ θ x := by
    change 0 < (∑ i, φ i x) + (1 - θ x)
    by_cases hx : θ x = 0
    · rw [hx]
      linarith [hsum x]
    · exact add_pos_of_pos_of_nonneg (hguard (subset_tsupport θ hx)) (sub_nonneg.mpr (hθ x))
  have hsS : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i, φ i x) :=
    ContMDiff.sum fun i _ => hsφ i
  have hsDen : ContMDiff I 𝓘(ℝ, ℝ) ∞ (maskDenominator φ θ) := hsS.add (contMDiff_const.sub hsθ)
  have hsupp : support (maskDenominator φ θ) = univ := eq_univ_of_forall fun x => (hpos x).ne'
  have htotal (x : M) : (∑ i, normalizedCopyMask φ θ i x) =
      (∑ i, φ i x) / maskDenominator φ θ x := by rw [Finset.sum_div]; rfl
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hsφ i).div₀ hsDen (fun x => (hpos x).ne'), fun x => div_nonneg (hφ i x) (hpos x).le, ?_⟩
    change closure (support (fun x => φ i x / maskDenominator φ θ x)) = closure (support (φ i))
    rw [support_div, hsupp, inter_univ]
  · intro x
    rw [htotal, div_le_one (hpos x)]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hθ x))
  · intro x hx
    have hne : (∑ i, φ i x) ≠ 0 := (hguard (subset_tsupport θ (hx.trans_ne one_ne_zero))).ne'
    rw [htotal, maskDenominator, hx, sub_self, add_zero, div_self hne]

/-- Select one countable menu before the later compact support and eligible
open copy buffers. Its selected entry is a globally smooth partition on a
neighborhood of the support and splits every subsequent supported smooth field. -/
theorem existsPreselectedNormalizedCopyPartitions {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    ∃ menu : Set (D → M → ℝ), menu.Countable ∧
      (∀ χ ∈ menu, ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ i) ∧ (∀ x, 0 ≤ χ i x)) ∧
      ∀ (K : Set M) (U : D → Set M), IsCompact K → (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i →
        ∃ χ ∈ menu, K ⊆ interior {x | (∑ i, χ i x) = 1} ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
          ∀ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g → support g ⊆ K →
            (∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (fun x => χ i x • g x) ∧
              tsupport (fun x => χ i x • g x) ⊆ U i) ∧ ∀ x, ∑ i, χ i x • g x = g x := by
  classical
  letI : SecondCountableTopology H := I.secondCountableTopology
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨C, hC, hs, hchoose⟩ := existsCountableSmoothCutoffLibrary (M := M) I
  letI : Countable C := hC.to_subtype
  let P := {z : (D → C) × C // tsupport (z.2 : M → ℝ) ⊆ {x | 0 < ∑ i, (z.1 i : M → ℝ) x}}
  let χ (z : P) := normalizedCopyMask (fun i => (z.val.1 i : M → ℝ)) z.val.2
  have hspec (z : P) := normalizedCopyMask_spec (I := I) (fun i => (z.val.1 i : M → ℝ))
    (z.val.2 : M → ℝ) (fun i => (hs _ (z.val.1 i).property).1) (hs _ z.val.2.property).1
    (fun i x => ((hs _ (z.val.1 i).property).2.1 (mem_range_self x)).1)
    (fun x => ((hs _ z.val.2.property).2.1 (mem_range_self x)).2) z.property
  refine ⟨range χ, countable_range χ, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ i
    exact ⟨((hspec z).2.1 i).1, ((hspec z).2.1 i).2.1⟩
  · intro K U hK hU hcover
    obtain ⟨W, hKW, _, hWU, hcompact⟩ := exists_subset_iUnion_closure_subset_t2space
      hK hU (fun _ _ => Set.toFinite _) hcover
    choose φ hφ oneφ suppφ using fun i => hchoose (closure (W i)) (U i) (hcompact i) (hU i) (hWU i)
    have hφreg (i : D) := hs (φ i) (hφ i)
    have hφnonneg (i : D) (x : M) : 0 ≤ φ i x := ((hφreg i).2.1 (mem_range_self x)).1
    have hS : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i, φ i x) :=
      ContMDiff.sum fun i _ => (hφreg i).1
    have hKpos : K ⊆ {x | 0 < ∑ i, φ i x} := by
      intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hKW hx)
      have h1 : φ i x = 1 :=
        interior_subset (s := {y : M | φ i y = 1}) (oneφ i (subset_closure hxi))
      have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => φ j x)
        (fun j _ => hφnonneg j x) (Finset.mem_univ i)
      exact lt_of_lt_of_le (by rw [h1]; exact zero_lt_one) hle
    obtain ⟨θ, hθC, hone, hguard⟩ := hchoose K _ hK (isOpen_lt continuous_const hS.continuous) hKpos
    let z : P := ⟨(fun i => ⟨φ i, hφ i⟩, ⟨θ, hθC⟩), hguard⟩
    have h := hspec z
    have hnear : K ⊆ interior {x | (∑ i, χ z i x) = 1} :=
      hone.trans (interior_mono (fun x hx => h.2.2.2 x hx))
    have hsub (i : D) : tsupport (χ z i) ⊆ U i := ((h.2.1 i).2.2).le.trans (suppφ i)
    let π : SmoothPartitionOfUnity D I M K :=
      { toFun := fun i => ⟨χ z i, (h.2.1 i).1⟩
        locallyFinite' := locallyFinite_of_finite _
        nonneg' := fun i => (h.2.1 i).2.1
        sum_eq_one' := fun x hx => by
          rw [finsum_eq_sum_of_fintype]
          calc
            _ = ∑ i, χ z i x := Finset.sum_congr rfl (fun _ _ => rfl)
            _ = 1 := interior_subset (s := {y : M | (∑ i, χ z i y) = 1}) (hnear hx)
        sum_le_one' := fun x => by
          rw [finsum_eq_sum_of_fintype]
          calc
            _ = ∑ i, χ z i x := Finset.sum_congr rfl (fun _ _ => rfl)
            _ ≤ 1 := h.2.2.1 x }
    refine ⟨χ z, mem_range_self z, hnear, hsub, ?_⟩
    intro g hg hgK
    exact ⟨CriticalEmbedding.Incidence.partition_piece_smooth_supported π hsub g hg,
      CriticalEmbedding.Incidence.partition_decomposes_supported_coefficient π g hgK⟩

#print axioms normalizedCopyMask_spec
#print axioms existsPreselectedNormalizedCopyPartitions

end CriticalEmbedding.Coefficients.Continuation

import CriticalEmbedding.NewBatch05.HemisphereApproximation
import CriticalEmbedding.NewBatch05.TwoLineElection
import CriticalEmbedding.NewBatch05.PullbackTransport
import CriticalEmbedding.NewBatch05.RelativePullbackTransport
import CriticalEmbedding.NewBatch05.ContinuousUnitTransport
import CriticalEmbedding.NewBatch05.DimensionPulseTransport
import CriticalEmbedding.NewBatch05.PositivePairingSelection
import CriticalEmbedding.NewBatch05.SmoothBundleIsomorphism

/-! Independent consumers of section selection and smoothing on the actual fibers. -/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05.ChecksNext

variable {G H M S : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {D : M → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S D)] [FiberBundle S D] [VectorBundle ℝ S D]
  [ContMDiffVectorBundle ∞ S D I] [IsContMDiffRiemannianBundle I ∞ S D]

/-- In a line bundle the positive smooth unit supplied by hemisphere selection
is forced to equal the original continuous section. -/
theorem continuous_unit_in_line_bundle_is_smooth (hline : Module.finrank ℝ S = 1)
    (p : (x : M) → D x)
    (hp : Continuous (fun x => TotalSpace.mk' S x (p x))) (hu : ∀ x, ‖p x‖ = 1) :
    ContMDiff I (I.prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (p x)) := by
  obtain ⟨q, hq, hqu, hpos⟩ := exists_smooth_unit_section_in_same_hemisphere (I := I) p hp hu
  have heq (x : M) : q x = p x := by
    let : FiniteDimensional ℝ (D x) := VectorBundle.finiteDimensional ℝ S D x
    have hpx : p x ≠ 0 := by
      intro hz
      have h := hu x
      simp [hz] at h
    have ht : ℝ ∙ p x = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hpx, VectorBundle.finrank_eq ℝ S D x, hline]
    have hx : q x ∈ ℝ ∙ p x := by rw [ht]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have hcpos := hpos x
    rw [← hc, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one (hu x), mul_one] at hcpos
    have hn := hqu x
    rw [← hc, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hu x, mul_one] at hn
    rw [← hc, hn, one_smul]
  simpa only [heq] using hq

/-- On a compact base the selected unit has a single strictly positive
hemisphere margin. The empty base permits any positive margin. -/
theorem exists_smooth_unit_uniform_pairing (p : (x : M) → D x)
    (hp : Continuous (fun x => TotalSpace.mk' S x (p x))) (hu : ∀ x, ‖p x‖ = 1) :
    ∃ (q : (x : M) → D x) (c : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ,S)) ∞ (fun x => TotalSpace.mk' S x (q x)) ∧
      (∀ x, ‖q x‖ = 1) ∧ 0 < c ∧ ∀ x, c ≤ inner ℝ (p x) (q x) := by
  obtain ⟨q, hq, hqu, hpos⟩ := exists_smooth_unit_section_in_same_hemisphere (I := I) p hp hu
  let : IsContinuousRiemannianBundle S D := by
    obtain ⟨g, hg, heq⟩ := (inferInstance : IsContMDiffRiemannianBundle I ∞ S D).exists_contMDiff
    exact ⟨g, hg.continuous, heq⟩
  by_cases hM : Nonempty M
  · let := hM
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set M).Nonempty)
      (hp.inner_bundle hq.continuous).continuousOn
    exact ⟨q, _, hq, hqu, hpos x, isMinOn_univ_iff.mp hx⟩
  · exact ⟨q, 1, hq, hqu, zero_lt_one, fun x => (hM ⟨x⟩).elim⟩

/-- The qualitative selector permits an arbitrarily large positive rescaling.
Its directional positivity gives injectivity, with no prescribed norm error. -/
theorem rescaling_mem_positivePairingSet
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : F →L[ℝ] V)
    (hA : Function.Injective A) {c : ℝ} (hc : 0 < c) :
    c • A ∈ positivePairingSet A := by
  intro v hv
  change 0 < inner ℝ (A v) (c • A v)
  rw [real_inner_smul_right]
  exact mul_pos hc (self_mem_positivePairingSet A hA v hv)

omit [IsContMDiffRiemannianBundle I ∞ S D] in
/-- On the full fiberwise segment from the given continuous equivalence to the single
smooth choice, every operator is bijective. Both directions use that same smooth choice. -/
theorem exists_smooth_bundle_equiv_with_bijective_segment
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : M → Type*} [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
    [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
    [ContMDiffVectorBundle ∞ F U I] [IsContinuousRiemannianBundle S D]
    (A : (x : M) → U x ≃L[ℝ] D x)
    (hA : Continuous (fun z : TotalSpace F U => TotalSpace.mk' S z.proj (A z.proj z.snd))) :
    ∃ T : (x : M) → U x ≃L[ℝ] D x,
      ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] S)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] S) x (T x).toContinuousLinearMap) ∧
      ContMDiff I (I.prod 𝓘(ℝ,S →L[ℝ] F)) ∞
        (fun x => TotalSpace.mk' (S →L[ℝ] F) x (T x).symm.toContinuousLinearMap) ∧
      ∀ x (L : U x →L[ℝ] D x), L ∈ segment ℝ (A x).toContinuousLinearMap
        (T x).toContinuousLinearMap → Function.Bijective L := by
  obtain ⟨T, hT, hTi, hp⟩ := exists_smooth_bundle_isomorphism_of_continuous (I := I) A hA
  refine ⟨T, hT, hTi, ?_⟩
  intro x L hL
  have hc := (convex_positivePairingSet (A x).toContinuousLinearMap).segment_subset
    (self_mem_positivePairingSet _ (A x).injective) (hp x) hL
  have hi := injective_of_mem_positivePairingSet _ L hc
  let : FiniteDimensional ℝ (U x) := VectorBundle.finiteDimensional ℝ F U x
  let : FiniteDimensional ℝ (D x) := VectorBundle.finiteDimensional ℝ S D x
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (A x).toLinearEquiv.finrank_eq (f := L.toLinearMap)).mp hi⟩

#print axioms perpendicularSectionTest
#print axioms perpendicularSectionTest_rank
#print axioms exists_parameter_avoiding_two_tests
#print axioms exists_smooth_section_avoiding_two_lines
#print axioms exists_smooth_unit_section_avoiding_two_antipodes
#print axioms exists_smooth_section_positive_pairing
#print axioms exists_smooth_unit_section_in_same_hemisphere
#print axioms exists_pullback_unit_homotopy_transport
#print axioms exists_interval_slice_complement_transport
#print axioms exists_interval_transport_extending_slice
#print axioms exists_continuous_unit_complement_transport
#print axioms exists_dimension_pulse_complement_transport
#print axioms positivePairingSet
#print axioms convex_positivePairingSet
#print axioms self_mem_positivePairingSet
#print axioms injective_of_mem_positivePairingSet
#print axioms eventually_mem_positivePairingSet_of_eq
#print axioms exists_smooth_positive_bundle_monomorphism
#print axioms exists_smooth_bundle_isomorphism_of_continuous
#print axioms continuous_unit_in_line_bundle_is_smooth
#print axioms exists_smooth_unit_uniform_pairing
#print axioms rescaling_mem_positivePairingSet
#print axioms exists_smooth_bundle_equiv_with_bijective_segment

end CriticalEmbedding.NewBatch05.ChecksNext

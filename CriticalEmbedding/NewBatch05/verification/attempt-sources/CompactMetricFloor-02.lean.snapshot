import CriticalEmbedding.NewBatch05.PrescribedMetricFloor

/-! # A uniform prescribed-metric floor over a compact parameter product -/

noncomputable section

open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

variable {P K S T R : Type*}
  [TopologicalSpace P] [CompactSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {V W E : P × K → Type*}
  [∀ z, TopologicalSpace (V z)] [∀ z, AddCommGroup (V z)]
  [∀ z, Module ℝ (V z)] [∀ z, IsTopologicalAddGroup (V z)]
  [∀ z, ContinuousSMul ℝ (V z)]
  [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
  [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
  [∀ z, Module ℝ (E z)] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T W)] [FiberBundle T W] [VectorBundle ℝ T W]
  [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]

/-- The pairing in the prescribed metrics fixes one restricted adjoint on every fiber.
When both Hom sections are continuous and the two rows are onto as indicated, a
single positive floor for this adjoint works on the entire compact product. -/
theorem exists_compact_prescribed_metric_kernel_adjoint_floor
    (gV : ContinuousRiemannianMetric S V) (gE : ContinuousRiemannianMetric R E)
    (H : (z : P × K) → V z →L[ℝ] W z)
    (A : (z : P × K) → V z →L[ℝ] E z) :
    ∃ D : (z : P × K) → E z →L[ℝ] (H z).ker,
      (∀ (z : P × K) (y : E z) (w : (H z).ker),
        gV.inner z (D z y : V z) (w : V z) = gE.inner z y (A z (w : V z))) ∧
      (Continuous (fun z : P × K => TotalSpace.mk' (S →L[ℝ] T)
          (E := fun t => V t →L[ℝ] W t) z (H z)) →
        Continuous (fun z : P × K => TotalSpace.mk' (S →L[ℝ] R)
          (E := fun t => V t →L[ℝ] E t) z (A z)) →
        (∀ z : P × K, Function.Surjective (H z) ∧
          Function.Surjective ((A z).toLinearMap.domRestrict (H z).ker)) →
        ∃ κ : ℝ, 0 < κ ∧ ∀ (z : P × K) (y : E z),
          κ * Real.sqrt (gE.inner z y y) ≤
            Real.sqrt (gV.inner z (D z y : V z) (D z y : V z))) := by
  obtain ⟨D, hpair, hcenters⟩ := exists_prescribed_metric_kernel_adjoint_floor
    (S := S) (T := T) (R := R) (V := V) (W := W) (E := E) gV gE H A
  refine ⟨D, hpair, ?_⟩
  intro hH hA honto
  let Good (c : ℝ) (p : P) : Prop := ∀ (k : K) (y : E (p, k)),
    c * Real.sqrt (gE.inner (p, k) y y) ≤
      Real.sqrt (gV.inner (p, k) (D (p, k) y : V (p, k)) (D (p, k) y : V (p, k)))
  let HasFloor (s : Set P) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ p ∈ s, Good c p
  have hcompact : HasFloor Set.univ := by
    apply (isCompact_univ : IsCompact (Set.univ : Set P)).induction_on (p := HasFloor)
    · exact ⟨1, zero_lt_one, fun _ hp => hp.elim⟩
    · rintro s t hst ⟨c, hc, hbound⟩
      exact ⟨c, hc, fun p hp => hbound p (hst hp)⟩
    · rintro s t ⟨a, ha, hs⟩ ⟨b, hb, ht⟩
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro p hp k y
      rcases hp with hp | hp
      · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (Real.sqrt_nonneg _)).trans
          (hs p hp k y)
      · exact (mul_le_mul_of_nonneg_right (min_le_right a b) (Real.sqrt_nonneg _)).trans
          (ht p hp k y)
    · intro p₀ _
      obtain ⟨c, hc, hnear⟩ := hcenters p₀ (fun _ => hH.continuousAt)
        (fun _ => hA.continuousAt) (fun k => honto (p₀, k))
      have hmem : {p | Good c p} ∈ 𝓝 p₀ := hnear
      exact ⟨{p | Good c p}, by simpa only [nhdsWithin_univ] using hmem,
        c, hc, fun _ hp => hp⟩
  obtain ⟨c, hc, hall⟩ := hcompact
  refine ⟨c, hc, ?_⟩
  rintro ⟨p, k⟩ y
  exact hall p (Set.mem_univ p) k y

#print axioms exists_compact_prescribed_metric_kernel_adjoint_floor

end CriticalEmbedding.NewBatch05

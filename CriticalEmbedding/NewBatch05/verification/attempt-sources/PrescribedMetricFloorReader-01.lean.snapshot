import CriticalEmbedding.NewBatch05.PrescribedMetricFloor

noncomputable section
open Bundle Filter
open scoped Topology
open CriticalEmbedding.NewBatch05

-- Distinct metrics can be supplied on the very same original bundle.
variable {P K S T : Type*}
  [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {V W : P × K → Type*}
  [∀ z, TopologicalSpace (V z)] [∀ z, AddCommGroup (V z)]
  [∀ z, Module ℝ (V z)] [∀ z, IsTopologicalAddGroup (V z)]
  [∀ z, ContinuousSMul ℝ (V z)]
  [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T W)] [FiberBundle T W] [VectorBundle ℝ T W]

example
    (gV : ContinuousRiemannianMetric S V) (gE : ContinuousRiemannianMetric S V)
    (H : (z : P × K) → V z →L[ℝ] W z)
    (A : (z : P × K) → V z →L[ℝ] V z) :
    ∃ D : (z : P × K) → V z →L[ℝ] (H z).ker,
      (∀ (z : P × K) (y : V z) (w : (H z).ker),
        gV.inner z (D z y : V z) (w : V z) = gE.inner z y (A z (w : V z))) ∧
      ∀ p₀ : P,
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] T)
            (E := fun t => V t →L[ℝ] W t) z (H z)) (p₀, k)) →
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] S)
            (E := fun t => V t →L[ℝ] V t) z (A z)) (p₀, k)) →
        (∀ k : K, Function.Surjective (H (p₀, k)) ∧
          Function.Surjective ((A (p₀, k)).toLinearMap.domRestrict (H (p₀, k)).ker)) →
        ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ (k : K) (y : V (p, k)),
          κ * Real.sqrt (gE.inner (p, k) y y) ≤
            Real.sqrt (gV.inner (p, k) (D (p, k) y : V (p, k))
              (D (p, k) y : V (p, k))) :=
  exists_prescribed_metric_kernel_adjoint_floor gV gE H A

#print axioms CriticalEmbedding.NewBatch05.exists_prescribed_metric_kernel_adjoint_floor

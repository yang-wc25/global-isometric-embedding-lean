import CriticalEmbedding.Foundations.Phase1.Interfaces

/-!
# Endpoint interface checks

These lemmas use the phase-one Foundations declarations to check the witness required by the
endpoint in manuscript lines 3673–3676 and 3711–3715. The construction of the limiting map and
the proof of its global injectivity belong upstream.
-/

noncomputable section

open Bundle Manifold Topology
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IC" => 𝓘(ℝ, E (criticalDim n))

/-- Exact realization of a positive metric rules out a kernel of the actual differential. -/
theorem injective_mfderiv_of_prescribedMetric {N : ℕ}
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → E N)
    (hMetric : GlobalEmbedding.Paper.inducedMetric (I := IM) F =
      (fun x => (g.inner x).toLinearMap₁₂)) (x : M) :
    Function.Injective (mfderiv IM 𝓘(ℝ, E N) F x) :=
  Phase1.mfderiv_injective_of_prescribed_metric g F hMetric x

/-- Package the conclusions for the given limiting map in the order used by
`PrescribedMetricAt`. The hypothesis of global injectivity includes pairs in different components. -/
theorem sameMap_conclusion [CompactSpace M]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → E (criticalDim n)) (hSmooth : ContMDiff IM IC ∞ F)
    (hInjective : Function.Injective F)
    (hMetric : GlobalEmbedding.Paper.inducedMetric (I := IM) F =
      (fun x => (g.inner x).toLinearMap₁₂)) :
    ContMDiff IM IC ∞ F ∧ IsEmbedding F ∧
      (∀ x : M, Function.Injective (mfderiv IM IC F x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) F =
        (fun x => (g.inner x).toLinearMap₁₂) := by
  obtain ⟨hEmbedding, hImmersion⟩ :=
    Phase1.embedding_and_injective_mfderiv_of_prescribed_metric g F hSmooth hInjective hMetric
  exact ⟨hSmooth, hEmbedding, hImmersion, hMetric⟩

omit [IsManifold IM ∞ M] in
/-- The empty source admits a witness for every dimension, including zero. -/
theorem exists_witness_of_isEmpty [CompactSpace M] [IsEmpty M]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _)) :
    ∃ F : M → E (criticalDim n),
      ContMDiff IM IC ∞ F ∧ IsEmbedding F ∧
      (∀ x : M, Function.Injective (mfderiv IM IC F x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) F =
        (fun x => (g.inner x).toLinearMap₁₂) :=
  Phase1.empty_witness g

#print axioms injective_mfderiv_of_prescribedMetric
#print axioms sameMap_conclusion
#print axioms exists_witness_of_isEmpty

end CriticalEmbedding.Endpoint

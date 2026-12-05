import CriticalEmbedding.NewBatch02.ImmersionAdapter
import CriticalEmbedding.Reference.CriticalSeed

/-! The strictly short reference embedding from a smooth tangent monomorphism. -/

noncomputable section
open Manifold Bundle Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

/-- A smooth fiberwise injection into the horizontal target supplies the immersion for the
reference seed. Its fixed height readout and the embedding have the same two margins. -/
theorem exists_strictly_short_critical_embedding_of_tangent_monomorphism {n : ℕ} (hn : 7 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Reference.Draft.Metric n M)
    (A : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] E (2 * n - 1))
    (hA : ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E (2 * n - 1)) ∞
      (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ A z.proj z.2))
    (hinj : ∀ x, Function.Injective (A x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E n) x) := fun x ↦
      letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
        (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
          (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
      SeminormedAddGroup.toESeminormedAddMonoid.toENorm
    ∃ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
      (∀ x v, (1 / 4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
      ∃ cb db : ℝ,
        Reference.Draft.heightMargins (Reference.criticalHeightReadout n hn ∘ F)
          (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db ∧
        Reference.Draft.heightMargins F
          (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  have hdim : Module.finrank ℝ (E n) < Module.finrank ℝ (E (2 * n - 1)) := by
    simpa using (show n < 2 * n - 1 by omega)
  have hstart : Reference.Draft.horizontalStart n M :=
    exists_immersion_of_tangent_monomorphism (I := 𝓘(ℝ, E n)) hdim A hA hinj
  exact Reference.exists_strictly_short_critical_embedding_of_horizontalStart hn g hstart

#print axioms exists_strictly_short_critical_embedding_of_tangent_monomorphism

end CriticalEmbedding.NewBatch02

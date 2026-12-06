import CriticalEmbedding.ThirdBatch02.ContractionReserve.Physical
import CriticalEmbedding.ThirdBatch02.NormalTube.OffsetChord

/-! Check the two registered interfaces and uniqueness for the local normal addition map. -/

noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.ThirdBatch02

open CriticalEmbedding.Phase1

universe u

section Contraction

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]

example (g' : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (Fhat : M → E (2 * n - 1))
    (hFhat : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n - 1)) ∞ Fhat)
    {C L A : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 < A)
    (hsmall : (1 + C + L) * A ^ 2 ≤ 1 / 2)
    (hdebit : ∀ x v, |H x v v| ≤ L * A ^ 2 * g'.inner x v v)
    (happrox : ∀ x v, |GlobalEmbedding.Paper.inducedMetric
        (I := 𝓘(ℝ, E n)) Fhat x v v - g'.inner x v v| ≤ C * A ^ 2 * g'.inner x v v) :
    let K := 1 + C + L
    let P : M → E (2 * n - 1) := fun x => (1 - K * A ^ 2) • Fhat x
    let Γ := fun (Q : M → E (2 * n - 1)) =>
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) Q
    ∃ t : Reference.Draft.Metric n M, t.inner = g'.inner - H ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n - 1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n - 1)) P x)) ∧
      (∀ x v w, Γ P x v w = (1 - K * A ^ 2) ^ 2 * Γ Fhat x v w) ∧
      ∀ x v, A ^ 2 * g'.inner x v v ≤ t.inner x v v - Γ P x v v ∧
        t.inner x v v - Γ P x v v ≤ (2 * K + C + L) * A ^ 2 * g'.inner x v v ∧
        g'.inner x v v / 8 ≤ Γ P x v v :=
  contracted_horizontal_metric_reserve g' H hH Fhat hFhat hC hL hA hsmall hdebit happrox

end Contraction

section NormalTube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}

example (hf : ContDiffAt ℝ 2 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ U ∈ 𝓝 a,
      ∀ x ∈ U, ∀ y ∈ U, ∀ v w : F,
        v ∈ (LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ →
        w ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ →
        ‖v‖ ≤ r → c * ‖x - y‖ ≤ ‖(f x + v) - (f y + w)‖ :=
  exists_local_normal_offset_chord_lower hf hinj

-- The second fiber can use any offset, also beyond the radius of the first fiber.
example (hf : ContDiffAt ℝ 2 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ r : ℝ, 0 < r ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, ∀ v w : F,
      v ∈ (LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ →
      w ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ →
      ‖v‖ ≤ r → f x + v = f y + w → x = y ∧ v = w := by
  obtain ⟨r, c, hr, hc, U, hU, hchord⟩ := exists_local_normal_offset_chord_lower hf hinj
  refine ⟨r, hr, U, hU, ?_⟩
  intro x hx y hy v w hv hw hvr heq
  have hz := hchord x hx y hy v w hv hw hvr
  rw [heq, sub_self, norm_zero] at hz
  have hxy : x = y := by
    by_contra hne
    exact (not_lt_of_ge hz) (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  subst y
  exact ⟨rfl, add_left_cancel heq⟩

end NormalTube

end CriticalEmbedding.ThirdBatch02

#check @CriticalEmbedding.ThirdBatch02.contracted_horizontal_metric_reserve
#check @CriticalEmbedding.ThirdBatch02.exists_local_normal_offset_chord_lower
#print axioms CriticalEmbedding.ThirdBatch02.contracted_horizontal_metric_reserve
#print axioms CriticalEmbedding.ThirdBatch02.exists_local_normal_offset_chord_lower

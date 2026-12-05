import CriticalEmbedding.NewBatch02.ImmersionAdapter
import CriticalEmbedding.NewBatch02.NormalImmersionCancellation
import CriticalEmbedding.Reference.MetricReserve

/-! A horizontal immersion and a strict metric reserve from two actual normal fields. -/

noncomputable section
open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "I" => 𝓘(ℝ, E n)
local notation "J" => 𝓘(ℝ, E (2 * n + 1))
local notation "K" => 𝓘(ℝ, E (2 * n - 1))

/-- From the supplied immersion and its two actual orthonormal normal fields,
obtain a genuine horizontal immersion in the rank from the manuscript. -/
theorem exists_horizontal_immersion_of_two_normal_fields (hn : 2 ≤ n)
    (b : M → E (2 * n + 1)) (hb : ContMDiff I J ∞ b)
    (hinj : ∀ x, Function.Injective (mfderiv I J b x))
    (k₁ k₂ : M → E (2 * n + 1)) (hs₁ : ContMDiff I J ∞ k₁) (hs₂ : ContMDiff I J ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0)
    (hnormal : ∀ x, k₁ x ∈ GlobalEmbedding.Paper.normalSpace («I» := I) b x ∧
      k₂ x ∈ GlobalEmbedding.Paper.normalSpace («I» := I) b x) :
    ∃ u : M → E (2 * n - 1), ContMDiff I K ∞ u ∧
      ∀ x, Function.Injective (mfderiv I K u x) := by
  obtain ⟨_, G, hG, hinjG, _, _⟩ :=
    exists_formal_monomorphism_of_two_normal_fields hn b hb hinj k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth hnormal
  apply exists_immersion_of_tangent_monomorphism («I» := I) _ G hG hinjG
  simpa using (show n < 2 * n - 1 by omega)

/-- The same actual horizontal immersion can be scaled to leave at least
half of any given positive metric as the deficit on each tangent vector. -/
theorem exists_short_horizontal_immersion_of_two_normal_fields (hn : 2 ≤ n)
    (g : Reference.Draft.Metric n M)
    (b : M → E (2 * n + 1)) (hb : ContMDiff I J ∞ b)
    (hinj : ∀ x, Function.Injective (mfderiv I J b x))
    (k₁ k₂ : M → E (2 * n + 1)) (hs₁ : ContMDiff I J ∞ k₁) (hs₂ : ContMDiff I J ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0)
    (hnormal : ∀ x, k₁ x ∈ GlobalEmbedding.Paper.normalSpace («I» := I) b x ∧
      k₂ x ∈ GlobalEmbedding.Paper.normalSpace («I» := I) b x) :
    ∃ (u : M → E (2 * n - 1)) (t : ℝ), 0 < t ∧ ContMDiff I K ∞ u ∧
      (∀ x, Function.Injective (mfderiv I K u x)) ∧
      ContMDiff I K ∞ (fun x ↦ t • u x) ∧
      (∀ x, Function.Injective (mfderiv I K (fun y ↦ t • u y) x)) ∧
      ∀ x v, (1 / 2 : ℝ) * g.inner x v v ≤
        g.inner x v v - GlobalEmbedding.Paper.inducedMetric («I» := I) (fun y ↦ t • u y) x v v := by
  obtain ⟨u, hu, hi⟩ :=
    exists_horizontal_immersion_of_two_normal_fields hn b hb hinj k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth hnormal
  obtain ⟨t, ht, htu, hti, hreserve⟩ := Reference.exists_scaled_short_immersion g u hu hi
  exact ⟨u, t, ht, hu, hi, htu, hti, hreserve⟩

end CriticalEmbedding.NewBatch02

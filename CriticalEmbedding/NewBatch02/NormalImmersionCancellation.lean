import CriticalEmbedding.NewBatch02.TangentCancellation
import GlobalEmbedding.Paper.NormalSpace
import GlobalEmbedding.Paper.InducedMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Cancelling two actual normal columns of a given smooth immersion. -/

noncomputable section
open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

open GlobalEmbedding.Paper

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "I" => 𝓘(ℝ, E n)
local notation "J" => 𝓘(ℝ, E (2 * n + 1))

/-- Analyze the derivative of the given immersion in the actual common normal
complement. The resulting formal injection has the original immersion's full
Gram form; its synthesis is the given derivative at each tangent vector. -/
theorem exists_formal_monomorphism_of_two_normal_fields (hn : 2 ≤ n)
    (b : M → E (2 * n + 1)) (hb : ContMDiff I J ∞ b)
    (hinj : ∀ x, Function.Injective (mfderiv I J b x))
    (k₁ k₂ : M → E (2 * n + 1)) (hs₁ : ContMDiff I J ∞ k₁) (hs₂ : ContMDiff I J ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0)
    (hnormal : ∀ x, k₁ x ∈ normalSpace («I» := I) b x ∧ k₂ x ∈ normalSpace («I» := I) b x) :
    ∃ (c : TwoColumnCoordinates (n := n) (2 * n - 1) k₁ k₂)
      (G : ∀ x : M, TangentSpace I x →L[ℝ] E (2 * n - 1)),
      ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E (2 * n - 1)) ∞
        (fun z : TangentBundle I M ↦ G z.proj z.2) ∧
      (∀ x, Function.Injective (G x)) ∧
      (∀ x v, c.synthesis x (G x v) = mfderiv I J b x v) ∧
      ∀ x u v, inner ℝ (G x u) (G x v) = inducedMetric («I» := I) b x u v := by
  let F (x : M) : TangentSpace I x →L[ℝ] E (2 * n + 1) := mfderiv I J b x
  have hs : ContMDiff (𝓘(ℝ, E n)).tangent J ∞ (fun z : TangentBundle I M ↦ F z.proj z.2) :=
    (contMDiff_snd_tangentBundle_modelSpace (E (2 * n + 1)) J).comp
      (hb.contMDiff_tangentMap (by simp))
  have hperp (x : M) (v : TangentSpace I x) :
      inner ℝ (k₁ x) (F x v) = 0 ∧ inner ℝ (k₂ x) (F x v) = 0 := by
    have hk (p : E (2 * n + 1)) (hp : p ∈ normalSpace («I» := I) b x) :
        inner ℝ p (F x v) = 0 := by
      exact (Submodule.mem_orthogonal' _ p).mp hp _ ⟨v, rfl⟩
    exact ⟨hk _ (hnormal x).1, hk _ (hnormal x).2⟩
  obtain ⟨c, hc⟩ := exists_critical_tangent_cancellation hn k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth
  have hG := hc F hs hinj hperp
  exact ⟨c, c.tangentAnalysis F, hG.smooth, hG.injective, hG.reconstruct, hG.gram⟩

#print axioms exists_formal_monomorphism_of_two_normal_fields

end CriticalEmbedding.NewBatch02

import CriticalEmbedding.NewBatch10.Checks
import CriticalEmbedding.NewBatch10.ObliqueTangentCancellation

/-!
# Verification of the critical tangent injection

These checks additionally require the published NewBatch02 coordinate construction.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff
open CriticalEmbedding.NewBatch02

namespace CriticalEmbedding.NewBatch10.Checks

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (2 * n + 1)
local notation "R" => E (2 * n - 1)

/-- For one given stable trivialization, the critical coordinates recover the
projected tangent vector and subtract the two normal contributions to its Gram form. -/
theorem critical_injection_gram_from_stable_trivialization (hn : 2 ≤ n)
    {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] V)
    (he : ContMDiff ((IM).tangent.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, V) ∞
      (stableTangentRestriction e)) :
    ∃ (a b : M → V) (c : TwoColumnCoordinates (n := n) (2 * n - 1) a b)
      (D : (x : M) → TangentSpace IM x →L[ℝ] R),
      ContMDiff (IM).tangent 𝓘(ℝ, R) ∞ (fun z : TangentBundle IM M ↦ D z.proj z.2) ∧
      (∀ x, Function.Injective (D x)) ∧
      (∀ x, Submodule.span ℝ {stableFirstColumn (e x), stableSecondColumn (e x)} =
        Submodule.span ℝ {a x, b x}) ∧
      (∀ x v, c.synthesis x (D x v) =
        twoNormalProjection (a x) (b x) (stableTangentPart (e x) v)) ∧
      (∀ x v w, inner ℝ (D x v) (D x w) =
        inner ℝ (stableTangentPart (e x) v) (stableTangentPart (e x) w) -
        inner ℝ (a x) (stableTangentPart (e x) v) * inner ℝ (a x) (stableTangentPart (e x) w) -
        inner ℝ (b x) (stableTangentPart (e x) v) * inner ℝ (b x) (stableTangentPart (e x) w)) := by
  obtain ⟨hA, h₁, h₂, hJ⟩ := smooth_stable_columns_and_tangent e he
  obtain ⟨a, b, c, D, _, _, hu, hspan, _, hD, hinj, hrec, hgram⟩ :=
    exists_critical_oblique_tangent_cancellation hn
      (fun x ↦ stableFirstColumn (e x)) (fun x ↦ stableSecondColumn (e x)) h₁ h₂
      (fun x ↦ (stableTangentPart (e x)).toContinuousLinearMap) hA hJ
  refine ⟨a, b, c, D, hD, hinj, hspan, hrec, ?_⟩
  intro x v w
  exact (hgram x v w).trans (twoNormalProjection_gram (a x) (b x)
    (hu x).1 (hu x).2.1 (hu x).2.2 (stableTangentPart (e x) v) (stableTangentPart (e x) w))

#print axioms exists_critical_oblique_tangent_cancellation
#print axioms exists_critical_tangent_injection_of_stable_trivialization
#print axioms exists_critical_tangent_injection_of_full_stable_bundle
#print axioms critical_injection_gram_from_stable_trivialization

end CriticalEmbedding.NewBatch10.Checks

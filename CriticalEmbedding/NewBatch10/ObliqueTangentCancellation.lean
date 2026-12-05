import CriticalEmbedding.NewBatch10.StableBundleRestriction
import CriticalEmbedding.NewBatch02.TangentCancellation

/-!
# Formal critical tangent injections from an ordinary stable trivialization

The original tangent family is first projected using the same two orthonormal
columns obtained from its distinguished stable summands. B02 supplies coordinates
on their common orthogonal complement. Both reconstruction and the Gram formula
refer to the projected family, not to the original non-isometric splitting.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff
open CriticalEmbedding.NewBatch02

namespace CriticalEmbedding.NewBatch10

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (2 * n + 1)
local notation "R" => E (2 * n - 1)

/-- An actual smooth joint stable injection yields the same explicit analyzed
family in the critical formal target. The output includes the projection and
reconstruction formulas, so no preservation of the unprojected metric is assumed. -/
theorem exists_critical_oblique_tangent_cancellation (hn : 2 ≤ n)
    (s₁ s₂ : M → V)
    (hs₁ : ContMDiff IM 𝓘(ℝ, V) ∞ s₁) (hs₂ : ContMDiff IM 𝓘(ℝ, V) ∞ s₂)
    (A : (x : M) → TangentSpace IM x →L[ℝ] V)
    (hA : ContMDiff (IM).tangent 𝓘(ℝ, V) ∞
      (fun z : TangentBundle IM M ↦ A z.proj z.2))
    (hJ : ∀ x, Function.Injective (jointStableMap (A x).toLinearMap (s₁ x) (s₂ x))) :
    ∃ (a b : M → V) (c : TwoColumnCoordinates (n := n) (2 * n - 1) a b)
      (D : (x : M) → TangentSpace IM x →L[ℝ] R),
      ContMDiff IM 𝓘(ℝ, V) ∞ a ∧ ContMDiff IM 𝓘(ℝ, V) ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      (∀ x, Submodule.span ℝ {s₁ x, s₂ x} = Submodule.span ℝ {a x, b x}) ∧
      (∀ x, D x = (c.synthesis x).adjoint.comp
        ((twoNormalProjection (a x) (b x)).comp (A x))) ∧
      ContMDiff (IM).tangent 𝓘(ℝ, R) ∞ (fun z : TangentBundle IM M ↦ D z.proj z.2) ∧
      (∀ x, Function.Injective (D x)) ∧
      (∀ x v, c.synthesis x (D x v) = twoNormalProjection (a x) (b x) (A x v)) ∧
      (∀ x v w, inner ℝ (D x v) (D x w) =
        inner ℝ (twoNormalProjection (a x) (b x) (A x v))
          (twoNormalProjection (a x) (b x) (A x w))) := by
  obtain ⟨a, b, A', ha, hb, hunit, hspan, hA', hproj, hinj, hperp⟩ :=
    exists_smooth_transverse_tangent_data s₁ s₂ hs₁ hs₂ A hA hJ
  obtain ⟨c, hc⟩ := exists_critical_tangent_cancellation hn a b ha hb
    (fun x ↦ (hunit x).1) (fun x ↦ (hunit x).2.1) (fun x ↦ (hunit x).2.2)
  have hD := hc A' hA' hinj hperp
  refine ⟨a, b, c, c.tangentAnalysis A', ha, hb, hunit, hspan, ?_,
    hD.smooth, hD.injective, ?_, ?_⟩
  · intro x
    simp only [TwoColumnCoordinates.tangentAnalysis, hproj]
  · intro x v
    simpa only [hproj, ContinuousLinearMap.comp_apply] using hD.reconstruct x v
  · intro x v w
    simpa only [hproj, ContinuousLinearMap.comp_apply] using hD.gram x v w

/-- Ordinary smooth stable trivializations suffice for the formal injection.
This theorem does not construct the stable trivialization or integrate the
formal injection to an immersion. -/
theorem exists_critical_tangent_injection_of_stable_trivialization (hn : 2 ≤ n)
    {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] V)
    (he : ContMDiff ((IM).tangent.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, V) ∞
      (stableTangentRestriction e)) :
    ∃ D : (x : M) → TangentSpace IM x →L[ℝ] R,
      ContMDiff (IM).tangent 𝓘(ℝ, R) ∞ (fun z : TangentBundle IM M ↦ D z.proj z.2) ∧
      ∀ x, Function.Injective (D x) := by
  obtain ⟨hA, h₁, h₂, hJ⟩ := smooth_stable_columns_and_tangent e he
  obtain ⟨a, b, c, D, ha, hb, hu, hspan, hformula, hD, hinj, hrec, hgram⟩ :=
    exists_critical_oblique_tangent_cancellation hn
      (fun x ↦ stableFirstColumn (e x)) (fun x ↦ stableSecondColumn (e x)) h₁ h₂
      (fun x ↦ (stableTangentPart (e x)).toContinuousLinearMap) hA hJ
  exact ⟨D, hD, hinj⟩

/-- The input may instead be the smooth forward map on the genuine full stable
bundle, with a possibly nontrivial auxiliary bundle. -/
theorem exists_critical_tangent_injection_of_full_stable_bundle (hn : 2 ≤ n)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : M → Type*) [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F U)]
    [FiberBundle F U] [VectorBundle ℝ F U]
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] V)
    (he : ContMDiff ((IM).prod 𝓘(ℝ, (E n × F) × (ℝ × ℝ))) 𝓘(ℝ, V) ∞
      (fun z : TotalSpace ((E n × F) × (ℝ × ℝ))
        (((TangentSpace IM : M → Type _) ×ᵇ U) ×ᵇ Bundle.Trivial M (ℝ × ℝ)) ↦
          e z.proj z.2)) :
    ∃ D : (x : M) → TangentSpace IM x →L[ℝ] R,
      ContMDiff (IM).tangent 𝓘(ℝ, R) ∞ (fun z : TangentBundle IM M ↦ D z.proj z.2) ∧
      ∀ x, Function.Injective (D x) :=
  exists_critical_tangent_injection_of_stable_trivialization hn e
    (contMDiff_stableTangentRestriction_of_full F U e he)

#print axioms exists_critical_oblique_tangent_cancellation
#print axioms exists_critical_tangent_injection_of_stable_trivialization
#print axioms exists_critical_tangent_injection_of_full_stable_bundle

end CriticalEmbedding.NewBatch10

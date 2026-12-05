import CriticalEmbedding.NewBatch02.TwoColumnCancellation
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Cancelling the two columns on an actual tangent-bundle monomorphism. -/

noncomputable section
open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {n r a : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "I" => 𝓘(ℝ, E n)

/-- The actual fiber map obtained by applying the adjoint coordinates to `F`. -/
def TwoColumnCoordinates.tangentAnalysis {k₁ k₂ : M → E a}
    (c : TwoColumnCoordinates (n := n) r k₁ k₂)
    (F : ∀ x : M, TangentSpace I x →L[ℝ] E a) (x : M) :
    TangentSpace I x →L[ℝ] E r :=
  (c.synthesis x).adjoint.comp (F x)

/-- Properties of the same analyzed family on the original tangent bundle. -/
structure TangentCancellation {k₁ k₂ : M → E a}
    (c : TwoColumnCoordinates (n := n) r k₁ k₂)
    (F : ∀ x : M, TangentSpace I x →L[ℝ] E a) : Prop where
  smooth : ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E r) ∞
    (fun z : TangentBundle I M ↦ c.tangentAnalysis F z.proj z.2)
  reconstruct : ∀ x v, c.synthesis x (c.tangentAnalysis F x v) = F x v
  injective : ∀ x, Function.Injective (c.tangentAnalysis F x)
  gram : ∀ x u v, inner ℝ (c.tangentAnalysis F x u) (c.tangentAnalysis F x v) =
    inner ℝ (F x u) (F x v)

/-- One set of coordinates works for every smooth tangent monomorphism with
image in the specified common orthogonal complement. -/
def CancelsTangentMonomorphisms {k₁ k₂ : M → E a}
    (c : TwoColumnCoordinates (n := n) r k₁ k₂) : Prop :=
  ∀ F : ∀ x : M, TangentSpace I x →L[ℝ] E a,
    ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E a) ∞ (fun z : TangentBundle I M ↦ F z.proj z.2) →
    (∀ x, Function.Injective (F x)) →
    (∀ x v, inner ℝ (k₁ x) (F x v) = 0 ∧ inner ℝ (k₂ x) (F x v) = 0) →
    TangentCancellation c F

theorem TwoColumnCoordinates.cancelsTangentMonomorphisms {k₁ k₂ : M → E a}
    (c : TwoColumnCoordinates (n := n) r k₁ k₂) : CancelsTangentMonomorphisms c := by
  intro F hF hinj hperp
  have hπ : ContMDiff (𝓘(ℝ, E n)).tangent I ∞ (fun z : TangentBundle I M ↦ z.proj) :=
    contMDiff_proj (TangentSpace I : M → Type _)
  have hrec (x : M) (v : TangentSpace I x) :
      c.synthesis x (c.tangentAnalysis F x v) = F x v :=
    c.reconstruct x (F x v) (hperp x v).1 (hperp x v).2
  refine ⟨(c.smooth_analysis.comp hπ).clm_apply hF, hrec, ?_, ?_⟩
  · intro x u v heq
    apply hinj x
    exact (hrec x u).symm.trans ((congrArg (c.synthesis x) heq).trans (hrec x v))
  · intro x u v
    have hinner := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (c.synthesis x)).mp
      (c.norm_synthesis x)
    exact (hinner _ _).symm.trans (congrArg₂ (inner ℝ) (hrec x u) (hrec x v))

/-- Rank `r` coordinates are chosen from the two smooth columns before the
choice of a tangent monomorphism to cancel. -/
theorem exists_tangent_cancellation [CompactSpace M] (k₁ k₂ : M → E (r + 2))
    (hs₁ : ContMDiff I 𝓘(ℝ, E (r + 2)) ∞ k₁)
    (hs₂ : ContMDiff I 𝓘(ℝ, E (r + 2)) ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0) (hd : n < r) :
    ∃ c : TwoColumnCoordinates (n := n) r k₁ k₂, CancelsTangentMonomorphisms c := by
  obtain ⟨c⟩ := exists_smooth_two_column_coordinates k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth hd
  exact ⟨c, c.cancelsTangentMonomorphisms⟩

/-- At the ranks in manuscript lines 164–174, the analyzed tangent family has
codomain `E (2*n-1)` and recovers the original family in `E (2*n+1)`. -/
theorem exists_critical_tangent_cancellation [CompactSpace M]
    (hn : 2 ≤ n) (k₁ k₂ : M → E (2 * n + 1))
    (hs₁ : ContMDiff I 𝓘(ℝ, E (2 * n + 1)) ∞ k₁)
    (hs₂ : ContMDiff I 𝓘(ℝ, E (2 * n + 1)) ∞ k₂)
    (hu₁ : ∀ x, ‖k₁ x‖ = 1) (hu₂ : ∀ x, ‖k₂ x‖ = 1)
    (horth : ∀ x, inner ℝ (k₁ x) (k₂ x) = 0) :
    ∃ c : TwoColumnCoordinates (n := n) (2 * n - 1) k₁ k₂, CancelsTangentMonomorphisms c := by
  obtain ⟨c⟩ := exists_critical_two_column_coordinates hn k₁ k₂ hs₁ hs₂ hu₁ hu₂ horth
  exact ⟨c, c.cancelsTangentMonomorphisms⟩

#print axioms TwoColumnCoordinates.tangentAnalysis
#print axioms TwoColumnCoordinates.cancelsTangentMonomorphisms
#print axioms exists_tangent_cancellation
#print axioms exists_critical_tangent_cancellation

end CriticalEmbedding.NewBatch02

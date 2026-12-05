import CriticalEmbedding.NewBatch10.ObliqueTangentProjection

/-!
# Smooth data from a single stable tangent trivialization

In manuscript lines 162–174 the stable trivialization acts on the tangent
summand, an auxiliary summand, and two real lines. Only its restriction to
the tangent summand and the two lines is evaluated here. Taking the zero
tangent section gives the two original columns. Setting both scalar
coordinates to zero gives the original tangent map.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {n N : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

variable {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]

/-- The restriction of the stable trivialization to the actual tangent
bundle and its two distinguished real coordinates. -/
def stableTangentRestriction
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E N)
    (z : TangentBundle IM M × (ℝ × ℝ)) : E N :=
  e z.1.proj ((z.1.2, 0), z.2)

/-- The columns and the tangent restriction inherit smoothness from one
total-space map. Injectivity on their joint domain follows from the
original linear equivalence in every fiber. -/
theorem smooth_stable_columns_and_tangent
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E N)
    (he : ContMDiff ((IM).tangent.prod 𝓘(ℝ, ℝ × ℝ)) IV ∞ (stableTangentRestriction e)) :
    ContMDiff (IM).tangent IV ∞
        (fun z : TangentBundle IM M ↦ (stableTangentPart (e z.proj)).toContinuousLinearMap z.2) ∧
      ContMDiff IM IV ∞ (fun x ↦ stableFirstColumn (e x)) ∧
      ContMDiff IM IV ∞ (fun x ↦ stableSecondColumn (e x)) ∧
      ∀ x, Function.Injective (jointStableMap (stableTangentPart (e x))
        (stableFirstColumn (e x)) (stableSecondColumn (e x))) := by
  have hz : ContMDiff IM (IM).tangent ∞ (zeroSection (E n) (TangentSpace IM : M → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace IM : M → Type _)
  have hcols (t : ℝ × ℝ) : ContMDiff IM IV ∞ (fun x ↦ e x ((0, 0), t)) :=
    he.comp (hz.prodMk (contMDiff_const (c := t)))
  refine ⟨?_, hcols (1, 0), hcols (0, 1), fun x ↦ stable_jointStableMap_injective (e x)⟩
  exact he.comp (contMDiff_id.prodMk (contMDiff_const (c := ((0, 0) : ℝ × ℝ))))

/-- Produce smooth orthonormal columns and an injective tangent map into
their common orthogonal complement. The span in the conclusion refers to
the two columns of the very same stable trivialization given as input. -/
theorem exists_orthogonal_tangent_data_of_stable_trivialization
    (e : (x : M) → ((TangentSpace IM x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E N)
    (he : ContMDiff ((IM).tangent.prod 𝓘(ℝ, ℝ × ℝ)) IV ∞ (stableTangentRestriction e)) :
    ∃ (a b : M → E N) (A : (x : M) → TangentSpace IM x →L[ℝ] E N),
      ContMDiff IM IV ∞ a ∧ ContMDiff IM IV ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      (∀ x, Submodule.span ℝ {stableFirstColumn (e x), stableSecondColumn (e x)} =
        Submodule.span ℝ {a x, b x}) ∧
      ContMDiff (IM).tangent IV ∞ (fun z : TangentBundle IM M ↦ A z.proj z.2) ∧
      (∀ x, A x = (twoNormalProjection (a x) (b x)).comp
        (stableTangentPart (e x)).toContinuousLinearMap) ∧
      (∀ x, Function.Injective (A x)) ∧
      (∀ x v, inner ℝ (a x) (A x v) = 0 ∧ inner ℝ (b x) (A x v) = 0) := by
  obtain ⟨hA, h₁, h₂, hJ⟩ := smooth_stable_columns_and_tangent e he
  exact exists_smooth_transverse_tangent_data
    (fun x ↦ stableFirstColumn (e x)) (fun x ↦ stableSecondColumn (e x))
    h₁ h₂ (fun x ↦ (stableTangentPart (e x)).toContinuousLinearMap) hA hJ

#print axioms smooth_stable_columns_and_tangent
#print axioms exists_orthogonal_tangent_data_of_stable_trivialization

end CriticalEmbedding.NewBatch10

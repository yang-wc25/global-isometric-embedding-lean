module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Basic.Real.Basic

/-!
# The actual transverse data in a stable splitting

These elementary statements extract the columns and the tangent summand from
one arbitrary linear stable trivialization. The trivialization is not assumed
to preserve an inner product.
-/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch10

variable {W U V : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- The same tangent map and two named columns, combined before any projection. -/
def jointStableMap (A : W →ₗ[ℝ] V) (s₁ s₂ : V) (z : W × (ℝ × ℝ)) : V :=
  A z.1 + z.2.1 • s₁ + z.2.2 • s₂

theorem jointStableMap_left_injective (A : W →ₗ[ℝ] V) (s₁ s₂ : V)
    (hJ : Function.Injective (jointStableMap A s₁ s₂)) : Function.Injective A := by
  intro v w hvw
  have h : jointStableMap A s₁ s₂ (v, (0, 0)) =
      jointStableMap A s₁ s₂ (w, (0, 0)) := by simpa [jointStableMap] using hvw
  exact congrArg Prod.fst (hJ h)

theorem jointStableMap_columns_independent (A : W →ₗ[ℝ] V) (s₁ s₂ : V)
    (hJ : Function.Injective (jointStableMap A s₁ s₂)) :
    LinearIndependent ℝ ![s₁, s₂] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro hs₂
    change s₂ = 0 at hs₂
    have h : jointStableMap A s₁ s₂ (0, (0, 1)) =
        jointStableMap A s₁ s₂ (0, (0, 0)) := by simp [jointStableMap, hs₂]
    have h10 : (1 : ℝ) = 0 := congrArg (fun z : W × (ℝ × ℝ) ↦ z.2.2) (hJ h)
    exact one_ne_zero h10
  · intro t ht
    have h : jointStableMap A s₁ s₂ (0, (0, t)) =
        jointStableMap A s₁ s₂ (0, (1, 0)) := by
      simpa [jointStableMap] using ht
    have h01 : (0 : ℝ) = 1 := congrArg (fun z : W × (ℝ × ℝ) ↦ z.2.1) (hJ h)
    exact zero_ne_one h01

theorem jointStableMap_transverse (A : W →ₗ[ℝ] V) (s₁ s₂ : V)
    (hJ : Function.Injective (jointStableMap A s₁ s₂)) :
    Disjoint A.range (Submodule.span ℝ {s₁, s₂}) := by
  apply Submodule.disjoint_def.mpr
  rintro z ⟨v, rfl⟩ hv
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hv
  have h : jointStableMap A s₁ s₂ (v, (0, 0)) =
      jointStableMap A s₁ s₂ (0, (s, t)) := by
    simpa [jointStableMap] using hst.symm
  have hv0 : v = 0 := congrArg Prod.fst (hJ h)
  rw [hv0, map_zero]

/-- Restrict a genuine stable trivialization to its tangent summand. -/
def stableTangentPart (e : ((W × U) × (ℝ × ℝ)) ≃ₗ[ℝ] V) : W →ₗ[ℝ] V :=
  e.toLinearMap.comp ((LinearMap.inl ℝ (W × U) (ℝ × ℝ)).comp (LinearMap.inl ℝ W U))

/-- The first named trivial column of the same stable trivialization. -/
def stableFirstColumn (e : ((W × U) × (ℝ × ℝ)) ≃ₗ[ℝ] V) : V :=
  e ((0, 0), (1, 0))

/-- The second named trivial column of the same stable trivialization. -/
def stableSecondColumn (e : ((W × U) × (ℝ × ℝ)) ≃ₗ[ℝ] V) : V :=
  e ((0, 0), (0, 1))

theorem stable_jointStableMap_apply (e : ((W × U) × (ℝ × ℝ)) ≃ₗ[ℝ] V)
    (z : W × (ℝ × ℝ)) :
    jointStableMap (stableTangentPart e) (stableFirstColumn e) (stableSecondColumn e) z =
      e ((z.1, 0), z.2) := by
  change e ((z.1, 0), (0, 0)) + z.2.1 • e ((0, 0), (1, 0)) +
    z.2.2 • e ((0, 0), (0, 1)) = e ((z.1, 0), z.2)
  rw [← e.map_smul, ← e.map_smul, ← e.map_add, ← e.map_add]
  congr 1
  ext <;> simp

/-- The full joint injectivity is inherited from the original stable
trivialization; it is not assumed for a new map into the smaller target. -/
theorem stable_jointStableMap_injective (e : ((W × U) × (ℝ × ℝ)) ≃ₗ[ℝ] V) :
    Function.Injective
      (jointStableMap (stableTangentPart e) (stableFirstColumn e) (stableSecondColumn e)) := by
  intro z w h
  rw [stable_jointStableMap_apply, stable_jointStableMap_apply] at h
  have he := e.injective h
  exact Prod.ext (congrArg (fun q : (W × U) × (ℝ × ℝ) ↦ q.1.1) he)
    (congrArg (fun q : (W × U) × (ℝ × ℝ) ↦ q.2) he)

end CriticalEmbedding.NewBatch10

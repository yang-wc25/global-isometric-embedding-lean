module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Smooth projections from a fiberwise product of bundles -/

public section

namespace CriticalEmbedding.NewBatch10

open Bundle Manifold
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ b, Zero (E₁ b)] [∀ b, Zero (E₂ b)]
  [∀ b, TopologicalSpace (E₁ b)] [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] {k : ℕ∞ω}

/-- The first projection from a fiberwise product of bundles preserves the base point
and is smooth of order `k`. -/
theorem contMDiff_fiberwiseProd_fst :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₁)) k
      (fun z : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
        TotalSpace.mk' F₁ (E := E₁) z.proj z.2.1) := by
  intro z
  let J := I.prod 𝓘(𝕜, F₁ × F₂)
  have hid : ContMDiffAt J J k id z := contMDiffAt_id
  have h := Bundle.contMDiffAt_totalSpace.mp hid
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨h.1,
    (ContinuousLinearMap.fst 𝕜 F₁ F₂).contDiff.comp_contMDiffAt h.2⟩

/-- The second projection from a fiberwise product of bundles preserves the base point
and is smooth of order `k`. -/
theorem contMDiff_fiberwiseProd_snd :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₂)) k
      (fun z : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
        TotalSpace.mk' F₂ (E := E₂) z.proj z.2.2) := by
  intro z
  let J := I.prod 𝓘(𝕜, F₁ × F₂)
  have hid : ContMDiffAt J J k id z := contMDiffAt_id
  have h := Bundle.contMDiffAt_totalSpace.mp hid
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨h.1,
    (ContinuousLinearMap.snd 𝕜 F₁ F₂).contDiff.comp_contMDiffAt h.2⟩

#print axioms contMDiff_fiberwiseProd_fst
#print axioms contMDiff_fiberwiseProd_snd

end CriticalEmbedding.NewBatch10

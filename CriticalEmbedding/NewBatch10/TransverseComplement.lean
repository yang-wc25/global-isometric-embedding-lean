module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Projection of a transverse summand

A stable trivialization sends the distinguished line to a line in Euclidean
space. Its image of the complementary summand need not already be orthogonal.
Projection along the line retains this summand and fills the whole normal
hyperplane when the original two summands span the ambient space (TeX 162–174).
-/

@[expose] public section
noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normal projection for a unit vector, given by a smooth polynomial in the vector. -/
def unitNormalProjection (u : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - InnerProductSpace.rankOne ℝ u u

theorem unitNormalProjection_eq_starProjection (u : V) (hu : ‖u‖ = 1) :
    unitNormalProjection u = (ℝ ∙ u)ᗮ.starProjection := by
  rw [Submodule.starProjection_orthogonal]
  ext v
  change v - inner ℝ u v • u = v - (ℝ ∙ u).starProjection v
  rw [Submodule.starProjection_unit_singleton ℝ hu]

theorem unitNormalProjection_range (u : V) (hu : ‖u‖ = 1) :
    (unitNormalProjection u).range = (ℝ ∙ u)ᗮ := by
  rw [unitNormalProjection_eq_starProjection u hu, Submodule.range_starProjection]

theorem unitNormalProjection_mem (u : V) (hu : ‖u‖ = 1) (v : V) :
    unitNormalProjection u v ∈ (ℝ ∙ u)ᗮ := by
  rw [← unitNormalProjection_range u hu]
  exact ⟨v, rfl⟩

theorem unitNormalProjection_idempotent (u : V) (hu : ‖u‖ = 1) :
    IsIdempotentElem (unitNormalProjection u) := by
  rw [unitNormalProjection_eq_starProjection u hu]
  exact Submodule.isIdempotentElem_starProjection _

theorem unitNormalProjection_eq_self (u : V) (hu : ‖u‖ = 1)
    {v : V} (hv : v ∈ (ℝ ∙ u)ᗮ) : unitNormalProjection u v = v := by
  rw [unitNormalProjection_eq_starProjection u hu]
  exact Submodule.starProjection_eq_self_iff.mpr hv

theorem unitNormalProjection_ker (u : V) (hu : ‖u‖ = 1) :
    (unitNormalProjection u).ker = ℝ ∙ u := by
  rw [unitNormalProjection_eq_starProjection u hu, Submodule.ker_starProjection,
    Submodule.orthogonal_orthogonal]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Projection preserves an injected fiber transverse to the distinguished line. -/
theorem unitNormalProjection_comp_injective (u : V) (hu : ‖u‖ = 1)
    (A : W →ₗ[ℝ] V) (hA : Function.Injective A) (htrans : Disjoint A.range (ℝ ∙ u)) :
    Function.Injective (fun w ↦ unitNormalProjection u (A w)) := by
  intro a b h
  have hker : A (a - b) ∈ (unitNormalProjection u).ker := by
    change unitNormalProjection u (A (a - b)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact h
  rw [unitNormalProjection_ker u hu] at hker
  have hz := Submodule.disjoint_def.mp htrans _ ⟨a - b, rfl⟩ hker
  exact sub_eq_zero.mp (hA (hz.trans A.map_zero.symm))

/-- Spanning together with the line makes the projected fiber equal to the
whole orthogonal hyperplane. No orthogonality of the input is required. -/
theorem unitNormalProjection_range_comp (u : V) (hu : ‖u‖ = 1)
    (A : W →ₗ[ℝ] V) (hspan : A.range ⊔ ℝ ∙ u = ⊤) :
    ((unitNormalProjection u).toLinearMap.comp A).range = (ℝ ∙ u)ᗮ := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    exact unitNormalProjection_mem u hu (A a)
  · intro hw
    have hmem : w ∈ A.range ⊔ ℝ ∙ u := by rw [hspan]; trivial
    obtain ⟨v, ⟨a, rfl⟩, t, ht, heq⟩ := Submodule.mem_sup.mp hmem
    rw [← unitNormalProjection_ker u hu] at ht
    change unitNormalProjection u t = 0 at ht
    refine ⟨a, ?_⟩
    change unitNormalProjection u (A a) = w
    calc
      unitNormalProjection u (A a) = unitNormalProjection u (A a + t) := by rw [map_add, ht, add_zero]
      _ = w := (congrArg (unitNormalProjection u) heq).trans (unitNormalProjection_eq_self u hu hw)

/-- In a stable trivialization the left factor is transverse automatically.
The designated unit vector may be any generator of the image of the right line. -/
theorem unitNormalProjection_left_injective (e : (W × ℝ) ≃ₗ[ℝ] V)
    (u : V) (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) :
    Function.Injective (fun w : W ↦ unitNormalProjection u (e (w, 0))) := by
  let A : W →ₗ[ℝ] V := e.toLinearMap.comp (LinearMap.inl ℝ W ℝ)
  apply unitNormalProjection_comp_injective u hu A
  · intro a b h
    exact congrArg Prod.fst (e.injective h)
  · rw [hline, Submodule.disjoint_def]
    rintro v ⟨a, rfl⟩ hv
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv
    change t • e (0, 1) = e (a, 0) at ht
    rw [← e.map_smul] at ht
    have ha : 0 = a := by simpa using congrArg Prod.fst (e.injective ht)
    rw [← ha, map_zero]

/-- The projected left factor of an actual stable trivialization spans the normal fiber. -/
theorem unitNormalProjection_left_range (e : (W × ℝ) ≃ₗ[ℝ] V)
    (u : V) (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) :
    ((unitNormalProjection u).toLinearMap.comp
      (e.toLinearMap.comp (LinearMap.inl ℝ W ℝ))).range = (ℝ ∙ u)ᗮ := by
  apply unitNormalProjection_range_comp u hu
  apply top_unique
  intro v _
  obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective v
  have hsplit : e (a, t) = e (a, 0) + t • e (0, 1) := by
    rw [← e.map_smul, ← e.map_add]
    congr 1
    ext <;> simp
  rw [hsplit]
  apply Submodule.add_mem_sup
  · exact ⟨a, rfl⟩
  · rw [hline, Submodule.mem_span_singleton]
    exact ⟨t, rfl⟩

/-- Fiberwise cancellation for an arbitrary linear stable trivialization. -/
def projectedStableEquiv (e : (W × ℝ) ≃ₗ[ℝ] V)
    (u : V) (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) :
    W ≃ₗ[ℝ] (ℝ ∙ u)ᗮ := by
  let A := (unitNormalProjection u).toLinearMap.comp (e.toLinearMap.comp (LinearMap.inl ℝ W ℝ))
  refine LinearEquiv.ofBijective
    (A.codRestrict (ℝ ∙ u)ᗮ (fun w ↦ unitNormalProjection_mem u hu (e (w, 0)))) ⟨?_, ?_⟩
  · intro a b h
    exact unitNormalProjection_left_injective e u hu hline (congrArg Subtype.val h)
  · intro v
    have heq : A.range = (ℝ ∙ u)ᗮ := unitNormalProjection_left_range e u hu hline
    have hv : (v : V) ∈ A.range := heq.ge v.property
    obtain ⟨a, ha⟩ := hv
    exact ⟨a, Subtype.ext ha⟩

@[simp] theorem projectedStableEquiv_apply (e : (W × ℝ) ≃ₗ[ℝ] V)
    (u : V) (hu : ‖u‖ = 1) (hline : ℝ ∙ u = ℝ ∙ (e (0, 1))) (w : W) :
    (projectedStableEquiv e u hu hline w : V) = unitNormalProjection u (e (w, 0)) := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_unitNormalProjection (u : M → V) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun x ↦ unitNormalProjection (u x)) := by
  have hrank : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun x ↦ InnerProductSpace.rankOne ℝ (u x) (u x)) :=
    ((InnerProductSpace.rankOne ℝ (E := V) (F := V)).contMDiff.comp hu).clm_apply hu
  have hid : ContDiff ℝ ∞ (fun A : V →L[ℝ] V ↦ ContinuousLinearMap.id ℝ V - A) :=
    contDiff_const.sub contDiff_id
  exact hid.contMDiff.comp hrank

end CriticalEmbedding.NewBatch10

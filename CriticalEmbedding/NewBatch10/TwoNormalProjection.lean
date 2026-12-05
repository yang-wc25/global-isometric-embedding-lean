module

public import CriticalEmbedding.NewBatch10.TransverseComplement

/-!
# Removing the two distinguished normal lines

TeX 162–174 uses two cancellations. The two columns of an orthonormalized
frame determine one smooth projection in the original ambient Euclidean
space. Its kernel is exactly their plane, even when the remaining summand
of the original stable trivialization is an oblique complement.
-/

@[expose] public section
noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two projections are taken on the same ambient vector. -/
def twoNormalProjection (a b : V) : V →L[ℝ] V :=
  (unitNormalProjection b).comp (unitNormalProjection a)

theorem twoNormalProjection_apply (a b : V) (hab : inner ℝ a b = 0) (v : V) :
    twoNormalProjection a b v = v - inner ℝ a v • a - inner ℝ b v • b := by
  change v - inner ℝ a v • a - inner ℝ b (v - inner ℝ a v • a) • b = _
  have hba : inner ℝ b a = 0 := inner_eq_zero_symm.mp hab
  rw [inner_sub_right, real_inner_smul_right, hba, mul_zero, sub_zero]

theorem twoNormalProjection_range (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = 0) :
    (twoNormalProjection a b).range = (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_,
      unitNormalProjection_mem b hb (unitNormalProjection a v)⟩
    change inner ℝ a (unitNormalProjection a v - inner ℝ b (unitNormalProjection a v) • b) = 0
    rw [inner_sub_right, real_inner_smul_right, hab, mul_zero, sub_zero]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (unitNormalProjection_mem a ha v)
  · intro hw
    refine ⟨w, ?_⟩
    change unitNormalProjection b (unitNormalProjection a w) = w
    rw [unitNormalProjection_eq_self a ha hw.1, unitNormalProjection_eq_self b hb hw.2]

theorem twoNormalProjection_ker (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = 0) :
    (twoNormalProjection a b).ker = ℝ ∙ a ⊔ ℝ ∙ b := by
  apply le_antisymm
  · intro v hv
    change twoNormalProjection a b v = 0 at hv
    rw [twoNormalProjection_apply a b hab, sub_eq_zero] at hv
    rw [sub_eq_iff_eq_add.mp hv, add_comm]
    exact Submodule.add_mem_sup
      ((ℝ ∙ a).smul_mem _ (Submodule.mem_span_singleton_self a))
      ((ℝ ∙ b).smul_mem _ (Submodule.mem_span_singleton_self b))
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      have hak : a ∈ (unitNormalProjection a).ker := by
        rw [unitNormalProjection_ker a ha]
        exact Submodule.mem_span_singleton_self a
      change unitNormalProjection b (unitNormalProjection a a) = 0
      change unitNormalProjection a a = 0 at hak
      rw [hak, map_zero]
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      have hbk : b ∈ (unitNormalProjection b).ker := by
        rw [unitNormalProjection_ker b hb]
        exact Submodule.mem_span_singleton_self b
      change unitNormalProjection b (unitNormalProjection a b) = 0
      rw [unitNormalProjection_eq_self a ha (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hab)]
      exact hbk

/-- The two-column compression preserves the injection of every transverse fiber. -/
theorem twoNormalProjection_comp_injective {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (A : W →ₗ[ℝ] V) (hA : Function.Injective A)
    (htrans : Disjoint A.range (ℝ ∙ a ⊔ ℝ ∙ b)) :
    Function.Injective (fun w ↦ twoNormalProjection a b (A w)) := by
  intro x y h
  have hker : A (x - y) ∈ (twoNormalProjection a b).ker := by
    change twoNormalProjection a b (A (x - y)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact h
  rw [twoNormalProjection_ker a b ha hb hab] at hker
  have hz := Submodule.disjoint_def.mp htrans _ ⟨x - y, rfl⟩ hker
  exact sub_eq_zero.mp (hA (hz.trans A.map_zero.symm))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_twoNormalProjection (a b : M → V) (ha : ContMDiff I 𝓘(ℝ, V) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, V) ∞ b) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun x ↦ twoNormalProjection (a x) (b x)) :=
  (contMDiff_unitNormalProjection b hb).clm_comp (contMDiff_unitNormalProjection a ha)

end CriticalEmbedding.NewBatch10

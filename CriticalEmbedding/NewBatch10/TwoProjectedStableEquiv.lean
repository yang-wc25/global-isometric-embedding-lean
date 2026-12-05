module

public import CriticalEmbedding.NewBatch10.TwoNormalProjection
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inverse of the two-column projection on an oblique stable summand

The right factor of the original splitting supplies the two input columns.
The orthonormal columns span the same plane. Projection onto its orthogonal
complement preserves precisely the first coordinate of the splitting.
-/

@[expose] public section
noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Linear

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem stableFst_zero_of_mem_raw_plane (e : (W × (ℝ × ℝ)) ≃ₗ[ℝ] V) {v : V}
    (hv : v ∈ Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))}) :
    (e.symm v).1 = 0 := by
  obtain ⟨s, t, heq⟩ := Submodule.mem_span_pair.mp hv
  rw [← heq, map_add, map_smul, map_smul, e.symm_apply_apply, e.symm_apply_apply]
  simp

/-- The first original coordinate is invariant under the projection along
the two-dimensional right summand. -/
theorem stableFst_twoNormalProjection (e : (W × (ℝ × ℝ)) ≃ₗ[ℝ] V) (a b : V)
    (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b})
    (v : V) : (e.symm (twoNormalProjection a b v)).1 = (e.symm v).1 := by
  have ha : a ∈ Submodule.span ℝ ({a, b} : Set V) := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℝ ({a, b} : Set V) := Submodule.subset_span (by simp)
  have hza := stableFst_zero_of_mem_raw_plane e (hspan.ge ha)
  have hzb := stableFst_zero_of_mem_raw_plane e (hspan.ge hb)
  rw [twoNormalProjection_apply a b hab]
  simp [map_sub, map_smul, hza, hzb]

/-- Fiberwise equivalence on the original summand. The source fiber requires
only its real module structure, including when it varies over the base. -/
def twoProjectedStableLinearEquiv (e : (W × (ℝ × ℝ)) ≃ₗ[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b}) :
    W ≃ₗ[ℝ] ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ : Submodule ℝ V) := by
  let K := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ
  let Q := twoNormalProjection a b
  let left : W →ₗ[ℝ] V := e.toLinearMap.comp (LinearMap.inl ℝ W (ℝ × ℝ))
  have hrange : Q.range = K := twoNormalProjection_range a b ha hb hab
  let forward : W →ₗ[ℝ] K := (Q.toLinearMap.comp left).codRestrict K
    (fun w ↦ hrange.le (LinearMap.mem_range_self Q.toLinearMap (left w)))
  let backward : K →ₗ[ℝ] W := (LinearMap.fst ℝ W (ℝ × ℝ)).comp
    (e.symm.toLinearMap.comp K.subtype)
  refine { forward with invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro w
    change (e.symm (twoNormalProjection a b (e (w, 0)))).1 = w
    rw [stableFst_twoNormalProjection e a b hab hspan, e.symm_apply_apply]
  · intro v
    apply Subtype.ext
    let w := e.symm (v : V)
    have hsum : e (w.1, (0 : ℝ × ℝ)) + e (0, w.2) = (v : V) := by
      rw [← e.map_add]
      simp [w]
    have hk : Q.ker = Submodule.span ℝ {a, b} := by
      simpa only [Submodule.span_insert] using twoNormalProjection_ker a b ha hb hab
    have hright : Q (e (0, w.2)) = 0 := by
      change e (0, w.2) ∈ Q.ker
      apply hk.ge
      apply hspan.le
      apply Submodule.mem_span_pair.mpr
      refine ⟨w.2.1, w.2.2, ?_⟩
      rw [← e.map_smul, ← e.map_smul, ← e.map_add]
      congr 1
      ext <;> simp
    have hfix : Q (v : V) = v := by
      change unitNormalProjection b (unitNormalProjection a (v : V)) = (v : V)
      rw [unitNormalProjection_eq_self a ha v.2.1, unitNormalProjection_eq_self b hb v.2.2]
    change Q (e (w.1, 0)) = (v : V)
    calc
      Q (e (w.1, 0)) = Q (e (w.1, 0) + e (0, w.2)) := by rw [map_add, hright, add_zero]
      _ = (v : V) := (congrArg Q hsum).trans hfix

@[simp] theorem twoProjectedStableLinearEquiv_apply (e : (W × (ℝ × ℝ)) ≃ₗ[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b}) (w : W) :
    (twoProjectedStableLinearEquiv e a b ha hb hab hspan w : V) = twoNormalProjection a b (e (w, 0)) := rfl

@[simp] theorem twoProjectedStableLinearEquiv_symm_apply (e : (W × (ℝ × ℝ)) ≃ₗ[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b})
    (v : ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ : Submodule ℝ V)) :
    (twoProjectedStableLinearEquiv e a b ha hb hab hspan).symm v = (e.symm (v : V)).1 := rfl

end Linear

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same algebraic cancellation becomes a bounded linear equivalence
for a bounded stable trivialization on a normed source fiber. -/
def twoProjectedStableEquiv (e : (W × (ℝ × ℝ)) ≃L[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b}) :
    W ≃L[ℝ] ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ : Submodule ℝ V) where
  toLinearEquiv := twoProjectedStableLinearEquiv e.toLinearEquiv a b ha hb hab hspan
  continuous_toFun := by
    exact ((twoNormalProjection a b).continuous.comp
      (e.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ × ℝ)))))).subtype_mk _
  continuous_invFun := continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)

@[simp] theorem twoProjectedStableEquiv_apply (e : (W × (ℝ × ℝ)) ≃L[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b}) (w : W) :
    (twoProjectedStableEquiv e a b ha hb hab hspan w : V) = twoNormalProjection a b (e (w, 0)) := rfl

@[simp] theorem twoProjectedStableEquiv_symm_apply (e : (W × (ℝ × ℝ)) ≃L[ℝ] V) (a b : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} = Submodule.span ℝ {a, b})
    (v : ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ : Submodule ℝ V)) :
    (twoProjectedStableEquiv e a b ha hb hab hspan).symm v = (e.symm (v : V)).1 := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Ambient evaluation of the inverse, smooth already on the fixed product
before restriction to the moving common normal fibers. -/
theorem contMDiff_twoProjectedStableInverse_eval [CompleteSpace W]
    (e : M → (W × (ℝ × ℝ)) ≃L[ℝ] V)
    (he : ContMDiff I 𝓘(ℝ, (W × (ℝ × ℝ)) →L[ℝ] V) ∞ (fun x ↦ (e x).toContinuousLinearMap)) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) ∞ (fun z : M × V ↦ ((e z.1).symm z.2).1) := by
  have hinv : ContMDiff I 𝓘(ℝ, V →L[ℝ] (W × (ℝ × ℝ))) ∞
      (fun x ↦ (e x).symm.toContinuousLinearMap) := by
    intro x
    have hi := (contDiffAt_map_inverse (n := ∞) (e x)).contMDiffAt.comp x (he x)
    apply hi.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y ↦ (ContinuousLinearMap.inverse_equiv (e y)).symm)
  exact (ContinuousLinearMap.fst ℝ W (ℝ × ℝ)).contMDiff.comp
    ((hinv.comp contMDiff_fst).clm_apply contMDiff_snd)

#print axioms stableFst_twoNormalProjection
#print axioms twoProjectedStableLinearEquiv
#print axioms twoProjectedStableLinearEquiv_apply
#print axioms twoProjectedStableLinearEquiv_symm_apply
#print axioms twoProjectedStableEquiv
#print axioms twoProjectedStableEquiv_apply
#print axioms twoProjectedStableEquiv_symm_apply
#print axioms contMDiff_twoProjectedStableInverse_eval

end CriticalEmbedding.NewBatch10

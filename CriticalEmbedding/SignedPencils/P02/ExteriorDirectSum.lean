import CriticalEmbedding.SignedPencils.P02.ExteriorBidegree
import CriticalEmbedding.SignedPencils.P02.ExteriorProjectorBundle
import CriticalEmbedding.SignedPencils.P02.ProjectorTensor

/-!
# Exterior powers of a sum of two finite projection bundles

The algebraic bidegree equivalence conjugates the actual block diagonal
projection to the direct sum of the tensor projections. Consequently the
coefficient relation holds in the additive group of actual bundles.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module FiniteProjectorBundle
open scoped TensorProduct

namespace FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

/-- A finite sum in the product coordinate model, allowing different
ambient spaces for its summands. -/
def indexedSum {n : ℕ} (P : Fin n → FiniteProjectorBundle.{u,v} B) : FiniteProjectorBundle.{u,v} B where
  space := (i : Fin n) → (P i).space
  projection x := ContinuousLinearMap.piMap fun i => (P i).projection x
  continuous_projection := continuous_clm_apply.mpr fun w =>
    continuous_pi fun i => (P i).continuous_projection.clm_apply (continuous_const (y := w i))
  idempotent x := by
    apply ContinuousLinearMap.ext
    intro w
    funext i
    exact DFunLike.congr_fun ((P i).idempotent x) (w i)

theorem kClass_indexedSum {n : ℕ} (P : Fin n → FiniteProjectorBundle.{u,v} B) :
    kClass (indexedSum P) = ∑ i, kClass (P i) := by
  induction n with
  | zero =>
    have h : classOf (indexedSum P) = 0 :=
      (classOf_eq_iff _ zeroBundle).mpr ⟨Iso.ofAmbientEquiv
        ((LinearEquiv.ofSubsingleton (R := ℂ) ((i : Fin 0) → (P i).space)
          (ULift.{v} (Fin 0 → ℂ))).toContinuousLinearEquiv) (fun _ _ => @Subsingleton.elim (ULift.{v} (Fin 0 → ℂ)) inferInstance _ _)⟩
    simp [kClass, h]
  | succ n ih =>
    let tail (i : Fin n) := P i.succ
    have e : Iso (indexedSum P) ((P 0).directSum (indexedSum tail)) :=
      Iso.ofAmbientEquiv (Fin.consEquivL ℂ (fun i => (P i).space)).symm (fun _ _ => rfl)
    have he := congrArg Algebra.GrothendieckAddGroup.of ((classOf_eq_iff _ _).mpr ⟨e⟩)
    change kClass (indexedSum P) = kClass ((P 0).directSum (indexedSum tail)) at he
    rw [he, kClass_directSum, ih tail, Fin.sum_univ_succ]

end FiniteProjectorBundle

section Coordinates

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

def exteriorBidegreeCoordinates (q : ℕ) (i : Fin (q+1)) :
    ExteriorBidegree E F q i ≃ₗ[ℂ]
      TensorCoordinates (ExteriorCoordinates i.val E) (ExteriorCoordinates (q-i.val) F) :=
  (TensorProduct.congr (exteriorCoordinatesEquiv i.val E)
    (exteriorCoordinatesEquiv (q-i.val) F)).trans (tensorModelEquiv _ _)

theorem exteriorBidegreeCoordinates_tmul (q : ℕ) (i : Fin (q+1))
    (x : ⋀[ℂ]^i.val E) (y : ⋀[ℂ]^(q-i.val) F) :
    exteriorBidegreeCoordinates E F q i (x ⊗ₜ[ℂ] y) =
      tensorModelEquiv _ _ (exteriorCoordinatesEquiv i.val E x ⊗ₜ[ℂ]
        exteriorCoordinatesEquiv (q-i.val) F y) := by
  simp [exteriorBidegreeCoordinates]

theorem exteriorBidegreeCoordinates_natural (q : ℕ) (i : Fin (q+1))
    (S : E →L[ℂ] E) (T : F →L[ℂ] F) (v : ExteriorBidegree E F q i) :
    tensorOperator (exteriorOperator i.val S) (exteriorOperator (q-i.val) T)
      (exteriorBidegreeCoordinates E F q i v) =
    exteriorBidegreeCoordinates E F q i
      (TensorProduct.map (exteriorPower.map i.val S.toLinearMap)
        (exteriorPower.map (q-i.val) T.toLinearMap) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, exteriorBidegreeCoordinates_tmul, tensorOperator_tmul,
      exteriorOperator_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

def exteriorDirectSumCoordinates (q : ℕ) :
    ((i : Fin (q+1)) → TensorCoordinates (ExteriorCoordinates i.val E)
      (ExteriorCoordinates (q-i.val) F)) ≃ₗ[ℂ] ExteriorCoordinates q (E × F) :=
  (LinearEquiv.piCongrRight fun i => (exteriorBidegreeCoordinates E F q i).symm).trans
    ((exteriorBidegreeEquiv E F q).trans (exteriorCoordinatesEquiv q (E × F)))

theorem exteriorDirectSumCoordinates_apply (q : ℕ)
    (v : (i : Fin (q+1)) → ExteriorBidegree E F q i) :
    exteriorDirectSumCoordinates E F q (fun i => exteriorBidegreeCoordinates E F q i (v i)) =
      exteriorCoordinatesEquiv q (E × F) (exteriorBidegreeSum E F q v) := by
  change exteriorCoordinatesEquiv q (E × F) (exteriorBidegreeSum E F q
    (fun i => (exteriorBidegreeCoordinates E F q i).symm (exteriorBidegreeCoordinates E F q i (v i)))) = _
  simp only [LinearEquiv.symm_apply_apply]

set_option maxRecDepth 4096 in
private theorem exteriorDirectSumCoordinates_natural (q : ℕ) (S : E →L[ℂ] E) (T : F →L[ℂ] F)
    (w : (i : Fin (q+1)) → TensorCoordinates (ExteriorCoordinates i.val E)
      (ExteriorCoordinates (q-i.val) F)) :
    exteriorDirectSumCoordinates E F q (fun i => tensorOperator
      (exteriorOperator i.val S) (exteriorOperator (q-i.val) T) (w i)) =
    exteriorOperator q (S.prodMap T) (exteriorDirectSumCoordinates E F q w) := by
  let v (i : Fin (q+1)) := (exteriorBidegreeCoordinates E F q i).symm (w i)
  have hw : w = fun i => exteriorBidegreeCoordinates E F q i (v i) :=
    funext fun i => ((exteriorBidegreeCoordinates E F q i).apply_symm_apply (w i)).symm
  let a (i : Fin (q+1)) := TensorProduct.map (exteriorPower.map i.val S.toLinearMap)
    (exteriorPower.map (q-i.val) T.toLinearMap) (v i)
  have hp : (fun i : Fin (q+1) => tensorOperator (exteriorOperator i.val S)
      (exteriorOperator (q-i.val) T) (w i)) =
      fun i => exteriorBidegreeCoordinates E F q i (a i) := by
    funext i
    exact (congrArg (tensorOperator (exteriorOperator i.val S) (exteriorOperator (q-i.val) T))
      (congrFun hw i)).trans (exteriorBidegreeCoordinates_natural E F q i S T (v i))
  have hcoord := (congrArg (exteriorDirectSumCoordinates E F q) hw).trans
    (exteriorDirectSumCoordinates_apply E F q v)
  rw [hp, exteriorDirectSumCoordinates_apply, hcoord, exteriorOperator_apply]
  apply congrArg (exteriorCoordinatesEquiv q (E × F))
  have hst : (S.prodMap T).toLinearMap = S.toLinearMap.prodMap T.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl rfl
  rw [hst]
  simp only [exteriorBidegreeSum,LinearMap.lsum_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    exteriorBidegreeInclude_natural E F q i S.toLinearMap T.toLinearMap (v i)

end Coordinates

namespace FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

set_option maxRecDepth 4096 in
/-- The full bidegree decomposition of the q-th exterior power. The
isomorphism uses a single fixed ambient coordinate change on all fibers. -/
def exteriorDirectSumIso (P Q : FiniteProjectorBundle.{u,v} B) (q : ℕ) :
    Iso (indexedSum (fun i : Fin (q+1) => (P.exterior i.val).tensor (Q.exterior (q-i.val))))
      ((P.directSum Q).exterior q) := by
  apply Iso.ofAmbientEquiv (exteriorDirectSumCoordinates P.space Q.space q).toContinuousLinearEquiv
  intro b w
  exact exteriorDirectSumCoordinates_natural P.space Q.space q (P.projection b) (Q.projection b) w

/-- The additive coefficient identity. Once tensor is written as the
multiplication in K-theory, this is the Cauchy product formula. -/
theorem kClass_exteriorDirectSum (P Q : FiniteProjectorBundle.{u,v} B) (q : ℕ) :
    kClass ((P.directSum Q).exterior q) =
      ∑ i : Fin (q+1), kClass ((P.exterior i.val).tensor (Q.exterior (q-i.val))) := by
  rw [← kClass_indexedSum]
  exact congrArg Algebra.GrothendieckAddGroup.of
    ((classOf_eq_iff _ _).mpr ⟨(exteriorDirectSumIso P Q q).symm⟩)

end FiniteProjectorBundle

#print axioms FiniteProjectorBundle.exteriorDirectSumIso
#print axioms FiniteProjectorBundle.kClass_exteriorDirectSum

end CriticalEmbedding.SignedPencils.P02

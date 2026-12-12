import CriticalEmbedding.SignedPencils.P03.NativeRegisteredFrameVelocity

/-! # Smoothness of the ambient reader in a moving physical normal frame -/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Manifold
open scoped BigOperators ContDiff InnerProductSpace Topology

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
variable {N L : ℕ}

def physicalFrameNormalReader (S : Submodule ℝ (Eu N)) (e : Eu L ≃ₗᵢ[ℝ] S) :
    Eu N →L[ℝ] Eu L :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S.orthogonalProjectionOnto

/-- Reading a normal vector in the ambient space agrees with applying the
inverse frame to that same vector in the normal fiber. -/
theorem physicalFrameNormalReader_apply_subtype (S : Submodule ℝ (Eu N))
    (e : Eu L ≃ₗᵢ[ℝ] S) (u : S) :
    physicalFrameNormalReader S e (u : Eu N) = e.symm u := by
  change e.symm (S.orthogonalProjectionOnto (u : Eu N)) = e.symm u
  exact congrArg e.symm (S.orthogonalProjectionOnto_mem_subspace_eq_self u)

theorem physicalFrameNormalReader_eq_sum (S : Submodule ℝ (Eu N)) (e : Eu L ≃ₗᵢ[ℝ] S) :
    physicalFrameNormalReader S e = ∑ i : Fin L,
      InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun (Fin L) ℝ i)
        (e (EuclideanSpace.basisFun (Fin L) ℝ i)).val := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  let b := EuclideanSpace.basisFun (Fin L) ℝ
  let v := S.orthogonalProjectionOnto u
  change e.symm v = _
  rw [ContinuousLinearMap.sum_apply]
  calc
    _ = ∑ i, inner ℝ (b i) (e.symm v) • b i := (b.sum_repr' _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h : inner ℝ (b i) (e.symm v)=inner ℝ (e (b i)).val u := by
        calc
          _ = inner ℝ (e (b i)) (e (e.symm v)) := (e.inner_map_map _ _).symm
          _ = inner ℝ (e (b i)) v := by rw [e.apply_symm_apply]
          _ = _ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
      exact congrArg (fun t : ℝ => t • b i) h

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only the ambient basis axes of the actual physical frame enter.
Both the subspace and its orthogonal projection are allowed to move. -/
theorem physicalFrameNormalReader_smooth (S : Z → Submodule ℝ (Eu N))
    (e : ∀ x, Eu L ≃ₗᵢ[ℝ] S x) (U : Set Z)
    (haxis : ∀ i, ContDiffOn ℝ ∞ (fun x => (e x (EuclideanSpace.basisFun (Fin L) ℝ i)).val) U) :
    ContDiffOn ℝ ∞ (fun x => physicalFrameNormalReader (S x) (e x)) U := by
  let b := EuclideanSpace.basisFun (Fin L) ℝ
  let R (i : Fin L) : Eu N →L[ℝ] (Eu N →L[ℝ] Eu L) :=
    (show Eu N →ₗ[ℝ] (Eu N →L[ℝ] Eu L) from
      { toFun := fun v => InnerProductSpace.rankOne ℝ (b i) v
        map_add' := by
          intro x y
          apply ContinuousLinearMap.ext
          intro v
          simp only [InnerProductSpace.rankOne_apply,ContinuousLinearMap.add_apply,inner_add_left,add_smul]
        map_smul' := by
          intro t x
          apply ContinuousLinearMap.ext
          intro v
          simp only [InnerProductSpace.rankOne_apply,ContinuousLinearMap.smul_apply,real_inner_smul_left,
            smul_eq_mul,smul_smul,RingHom.id_apply] }).toContinuousLinearMap
  have H : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin L, R i (e x (b i)).val) U :=
    ContDiffOn.sum fun i _ => (R i).contDiff.comp_contDiffOn (haxis i)
  exact H.congr fun x _ => physicalFrameNormalReader_eq_sum (S x) (e x)

theorem physicalFrameNormalReader_differentiableAt (S : Z → Submodule ℝ (Eu N))
    (e : ∀ x, Eu L ≃ₗᵢ[ℝ] S x) (U : Set Z) (hU : IsOpen U)
    (haxis : ∀ i, ContDiffOn ℝ ∞ (fun x => (e x (EuclideanSpace.basisFun (Fin L) ℝ i)).val) U)
    (x : Z) (hx : x∈U) :
    DifferentiableAt ℝ (fun w => (e w).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (S w).orthogonalProjectionOnto) x :=
  ((physicalFrameNormalReader_smooth S e U haxis).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.physicalFrameNormalReader_apply_subtype
#print axioms CriticalEmbedding.SignedPencils.P03.physicalFrameNormalReader_smooth

import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.Coefficients.NormalBlockConjugacy
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading

/-! Transfer the actual normal block through changes of angular and stress
coordinates. The two changes need not preserve either inner product. The
operator and its entire variation family are conjugated together. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical InnerProductSpace

section OriginalPencil

variable {X E V S N : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance originalMixedFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E) (j : S ≃ₗ[ℝ] SymmetricSquare V) (shape : S →L[ℝ] N)

local notation "Coord" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "encode" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "op" => originalDirectionOperator W C
local notation "mixed" => mixedStressRieszPencil j shape

/-- Decode the functional on the original kernel, pull it to the actual
shape kernel, and apply the latter kernel's own Riesz inverse. -/
def originalMixedOutputEquiv (r : C.ker ≃ₗ[ℝ] shape.ker) : Coord ≃L[ℝ] shape.ker :=
  (encode.symm.trans
    ((r.arrowCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearMap.toContinuousLinearMap.trans
        (InnerProductSpace.toDual ℝ shape.ker).symm.toContinuousLinearEquiv.toLinearEquiv))).toContinuousLinearEquiv

theorem originalMixedOutputEquiv_dual (r : C.ker ≃ₗ[ℝ] shape.ker) (y : Coord) :
    (InnerProductSpace.toDual ℝ shape.ker) (originalMixedOutputEquiv W C shape r y)=
      ((r.arrowCongr (LinearEquiv.refl ℝ ℝ)) (encode.symm y)).toContinuousLinearMap := by
  exact (InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply _

theorem originalMixedOutputEquiv_pair (r : C.ker ≃ₗ[ℝ] shape.ker) (y : Coord) (Q : shape.ker) :
    ⟪originalMixedOutputEquiv W C shape r y,Q⟫_ℝ=encode.symm y (r.symm Q) := by
  have identity := DFunLike.congr_fun (originalMixedOutputEquiv_dual W C shape r y) Q
  exact identity

variable (l : X ≃ₗ[ℝ] StrongDual ℝ V) (r : C.ker ≃ₗ[ℝ] shape.ker)

/-- This hypothesis records all three arguments of the original tensor.
It is the actual chart identity consumed by the transfer. -/
def OriginalMixedPencilIdentity : Prop :=
  ∀ a b Q,pencilAt W C a b Q=mixedStressCovector j (l a) (l b) (r Q).val

variable (pair : OriginalMixedPencilIdentity W C j shape l r)

/-- The two Riesz-valued pencils are conjugate under the decoded dual
map, rather than under the stress map itself. -/
theorem original_mixed_operator (a b : X) :
    mixed (l a) (l b)=originalMixedOutputEquiv W C shape r (op a b) := by
  apply (InnerProductSpace.toDual ℝ shape.ker).injective
  apply ContinuousLinearMap.ext
  intro Q
  calc
    (InnerProductSpace.toDual ℝ shape.ker) (mixed (l a) (l b)) Q =
        mixedStressCovector j (l a) (l b) Q.val := by
      change (InnerProductSpace.toDual ℝ shape.ker)
        ((InnerProductSpace.toDual ℝ shape.ker).symm
          (mixedStressPencil j shape (l a) (l b))) Q=_
      rw [(InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply]
      rfl
    _ = pencilAt W C a b (r.symm Q) := by
      simpa only [r.apply_symm_apply] using (pair a b (r.symm Q)).symm
    _ = (InnerProductSpace.toDual ℝ shape.ker)
        (originalMixedOutputEquiv W C shape r (op a b)) Q := by
      rw [originalMixedOutputEquiv_dual,originalDirectionOperator_apply]
      change pencilAt W C a b (r.symm Q)=encode.symm (encode (pencilAt W C a b)) (r.symm Q)
      rw [encode.symm_apply_apply]

/-- Every right kernel vector is transported by the same angular map. -/
theorem original_mixed_right_iff (u v : X) :
    l v∈(mixedStressPencil j shape (l u)).ker ↔ v∈rightAt W C u := by
  constructor
  · intro h
    change pencilAt W C u v=0
    apply LinearMap.ext
    intro Q
    have hz := DFunLike.congr_fun (show mixedStressPencil j shape (l u) (l v)=0 from h) (r Q)
    change mixedStressCovector j (l u) (l v) (r Q).val=0 at hz
    exact (pair u v Q).trans hz
  · intro h
    change mixedStressPencil j shape (l u) (l v)=0
    apply ContinuousLinearMap.ext
    intro Q
    obtain ⟨Q,rfl⟩ := r.surjective Q
    change mixedStressCovector j (l u) (l v) (r Q).val=0
    rw [←pair u v Q]
    exact DFunLike.congr_fun (show pencilAt W C u v=0 from h) Q

/-- The actual right spaces, including dimension zero, are linearly
equivalent. No basis or orientation has been chosen. -/
def originalMixedRightEquiv (u : X) :
    rightAt W C u ≃ₗ[ℝ] (mixedStressPencil j shape (l u)).ker where
  toFun v := ⟨l v,(original_mixed_right_iff W C j shape l r pair u v).mpr v.property⟩
  invFun v := ⟨l.symm v,(original_mixed_right_iff W C j shape l r pair u (l.symm v)).mp
    (by simpa only [l.apply_symm_apply] using v.property)⟩
  left_inv v := Subtype.ext (l.symm_apply_apply v)
  right_inv v := Subtype.ext (l.apply_symm_apply v)
  map_add' v w := Subtype.ext (l.map_add v w)
  map_smul' a v := Subtype.ext (l.map_smul a v)

theorem original_mixed_kernel_finrank (u : X) :
    finrank ℝ (mixedStressPencil j shape (l u)).ker=finrank ℝ (rightAt W C u) :=
  (originalMixedRightEquiv W C j shape l r pair u).symm.finrank_eq

/-- Left annihilation is evaluated against all actual covectors. -/
theorem original_mixed_left_iff (u : X) (Q : C.ker) :
    (∀ v : StrongDual ℝ V,mixedStressCovector j (l u) v (r Q).val=0) ↔
      Q∈leftAt W C u := by
  constructor
  · intro h
    change (kernelForm W C).flip u Q=0
    apply LinearMap.ext
    intro v
    exact (pair u v Q).trans (h (l v))
  · intro h v
    obtain ⟨v,rfl⟩ := l.surjective v
    rw [←pair u v Q]
    exact DFunLike.congr_fun (show (kernelForm W C).flip u Q=0 from h) v

/-- A signed diagonal is the same original tensor evaluation. -/
theorem original_mixed_signed_iff (u : X) (Q : C.ker) (sign : ℝ) :
    0<sign*mixedStressCovector j (l u) (l u) (r Q).val ↔
      0<sign*kernelForm W C Q u u := by
  rw [←pair u u Q]
  rfl

/-- Preserve the already chosen right rows, without selecting a new
frame for the target kernel. -/
theorem original_mixed_right_rows {I : Type*} (u : X) (rows : I → X)
    (inside : ∀ i,rows i∈rightAt W C u) (independent : LinearIndependent ℝ rows) :
    (∀ i,l (rows i)∈(mixedStressPencil j shape (l u)).ker) ∧
      LinearIndependent ℝ (fun i => l (rows i)) := by
  refine ⟨fun i => (original_mixed_right_iff W C j shape l r pair u (rows i)).mpr (inside i),?_⟩
  exact independent.map' l.toLinearMap (LinearMap.ker_eq_bot.mpr l.injective)

/-- The original left stresses remain independent in the actual ambient
stress space and annihilate the entire actual right domain. -/
theorem original_mixed_left_rows {I : Type*} (u : X) (rows : I → C.ker)
    (inside : ∀ i,rows i∈leftAt W C u) (independent : LinearIndependent ℝ rows) :
    (∀ i,(r (rows i)).val∈shape.ker ∧
      ∀ v : StrongDual ℝ V,mixedStressCovector j (l u) v (r (rows i)).val=0) ∧
      LinearIndependent ℝ (fun i => (r (rows i)).val) := by
  refine ⟨fun i => ⟨(r (rows i)).property,
    (original_mixed_left_iff W C j shape l r pair u (rows i)).mpr (inside i)⟩,?_⟩
  let map := shape.ker.subtype.comp r.toLinearMap
  have inj : Injective map := shape.ker.subtype_injective.comp r.injective
  exact independent.map' map (LinearMap.ker_eq_bot.mpr inj)

/-- The same permitted angular plane pays the true normal block of
the actual mixed-stress pencil. -/
theorem original_schur_mixed_normal_on
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u)) :
    Surjective ((rankQNormalBlock (mixed (l u))).comp
      (mixed.comp (l.toContinuousLinearEquiv.toContinuousLinearMap.comp T.subtypeL))) := by
  let lc := l.toContinuousLinearEquiv
  let e := originalMixedOutputEquiv W C shape r
  let old := op.comp T.subtypeL
  let actual := mixed.comp (lc.toContinuousLinearMap.comp T.subtypeL)
  apply angular_normal_of_conjugacy (op u) (mixed (l u)) old actual lc e
  · intro v
    exact original_mixed_operator W C j shape l r pair u v
  · intro p v
    exact original_mixed_operator W C j shape l r pair p v
  · exact (original_schur_normal_onto_iff W C square T u).mpr onto

/-- In particular the full actual angular family is normally onto.
The witness is the image of a direction in the original allowed plane. -/
theorem original_schur_mixed_normal
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u)) :
    Surjective ((rankQNormalBlock (mixed (l u))).comp mixed) := by
  have restrict := original_schur_mixed_normal_on W C j shape l r pair square T u onto
  intro Q
  obtain ⟨v,hv⟩ := restrict Q
  exact ⟨l (v:X),hv⟩

/-- The ordinary or high nullity, signed original stress, all nominated
right and left rows, and the actual normal derivative are transferred
together at this one material mark. -/
theorem original_mixed_group_geometry
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u))
    {k : ℕ} (rank : finrank ℝ (rightAt W C u)=k)
    (stress : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C stress u u)
    (right : Fin 2 → X) (right_in : ∀ i,right i∈rightAt W C u)
    (right_ind : LinearIndependent ℝ right)
    (left : Fin k → C.ker) (left_in : ∀ i,left i∈leftAt W C u)
    (left_ind : LinearIndependent ℝ left) :
    finrank ℝ (mixedStressPencil j shape (l u)).ker=k ∧
      0<sign*mixedStressCovector j (l u) (l u) (r stress).val ∧
      (∀ i,mixedStressPencil j shape (l u) (l (right i))=0) ∧
      (∀ i,(r (left i)).val∈shape.ker ∧
        ∀ v,mixedStressCovector j (l u) v (r (left i)).val=0) ∧
      LinearIndependent ℝ (fun i => l (right i)) ∧
      LinearIndependent ℝ (fun i => (r (left i)).val) ∧
      Surjective ((rankQNormalBlock (mixed (l u))).comp mixed) := by
  obtain ⟨right_zero,right_frame⟩ := original_mixed_right_rows W C j shape l r pair u right right_in right_ind
  obtain ⟨left_zero,left_frame⟩ := original_mixed_left_rows W C j shape l r pair u left left_in left_ind
  exact ⟨(original_mixed_kernel_finrank W C j shape l r pair u).trans rank,
    (original_mixed_signed_iff W C j shape l r pair u stress sign).mpr positive,
    right_zero,left_zero,right_frame,left_frame,
    original_schur_mixed_normal W C j shape l r pair square T u onto⟩

end OriginalPencil

#print axioms original_mixed_operator
#print axioms original_mixed_kernel_finrank
#print axioms original_schur_mixed_normal
#print axioms original_mixed_group_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

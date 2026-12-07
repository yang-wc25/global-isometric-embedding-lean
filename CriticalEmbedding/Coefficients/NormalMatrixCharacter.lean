import CriticalEmbedding.Coefficients.NormalSuspensionNaturality
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Integer character of changes of normal coordinates

The endomorphism of the top relative group is read at its actual integral
generator. Its value on all other classes and its product rule follow from
ℤ-linearity. Coordinate scalings and elementary shears are evaluated on
the same original pair.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalMatrixCharacter

open CategoryTheory CategoryTheory.Limits Function Set Matrix
open LocalRelativeHomology NormalProductSuspension NormalSuspensionNaturality SingularChainComparison
open scoped Classical BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def integerMap (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E) : IntObject ⟶ IntObject :=
  e.inv ≫ (integral k).map (normalLinear A) ≫ e.hom

def weight (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E) : ℤ :=
  integerMap e A 1

theorem integerMap_apply (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E) (z : ℤ) :
    integerMap e A z=weight e A*z := by
  let f := integerMap e A
  calc
    f z=f (z • (1:ℤ)) := by simp
    _ = z • f 1 := f.hom.map_smul z 1
    _ = weight e A*z := by change z*weight e A=weight e A*z; exact mul_comm _ _

theorem action_eq (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E)
    (x : (integral k).obj (normalPair E)) : e.hom ((integral k).map (normalLinear A) x)=weight e A*e.hom x := by
  have hx : e.inv (e.hom x)=x :=
    congrArg (fun m : (integral k).obj (normalPair E) ⟶ (integral k).obj (normalPair E) => m x) e.hom_inv_id
  have h := integerMap_apply e A (e.hom x)
  change e.hom ((integral k).map (normalLinear A) (e.inv (e.hom x)))=_ at h
  rwa [hx] at h

theorem lookup (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E) (a : ℤ)
    (action : ∀ x,e.hom ((integral k).map (normalLinear A) x)=a*e.hom x) : weight e A=a := by
  have h := action (e.inv (1:ℤ))
  have he : e.hom (e.inv (1:ℤ))=1 :=
    congrArg (fun m : IntObject ⟶ IntObject => m (1:ℤ)) e.inv_hom_id
  change weight e A=a*e.hom (e.inv (1:ℤ)) at h
  simpa only [he,mul_one] using h

theorem weight_trans (e : (integral k).obj (normalPair E) ≅ IntObject) (A B : E ≃L[ℝ] E) :
    weight e (A.trans B)=weight e A*weight e B := by
  apply lookup
  intro x
  rw [← normalLinear_comp,Functor.map_comp]
  change e.hom ((integral k).map (normalLinear B) ((integral k).map (normalLinear A) x))=_
  rw [action_eq,action_eq]
  ring

theorem refl_pair : normalLinear (ContinuousLinearEquiv.refl ℝ E)=𝟙 (normalPair E) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

theorem weight_refl (e : (integral k).obj (normalPair E) ≅ IntObject) : weight e (ContinuousLinearEquiv.refl ℝ E)=1 := by
  apply lookup
  intro x
  rw [refl_pair,(integral k).map_id,one_mul] <;> rfl

theorem weight_inverse (e : (integral k).obj (normalPair E) ≅ IntObject) (A : E ≃L[ℝ] E) :
    weight e A*weight e A.symm=1 := by
  have eq : A.trans A.symm=ContinuousLinearEquiv.refl ℝ E := ContinuousLinearEquiv.ext (funext A.symm_apply_apply)
  rw [← weight_trans,eq,weight_refl]

theorem weight_conjugate (e : (integral k).obj (normalPair E) ≅ IntObject) (C A : E ≃L[ℝ] E) :
    weight e (conjugate C A)=weight e A := by
  rw [conjugate,weight_trans,weight_trans]
  calc
    _=weight e A*(weight e C*weight e C.symm) := by ring
    _=weight e A := by rw [weight_inverse,mul_one]

theorem homotopy_weight (e : (integral k).obj (normalPair E) ≅ IntObject) (A B : E ≃L[ℝ] E)
    (H : TopPair.Homotopy (normalLinear A) (normalLinear B)) : weight e A=weight e B := by
  unfold weight integerMap
  rw [normal_homotopy_eq H IntObject k]

def scalar (a : ℝ) (ha : a≠0) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => a*x
      invFun := fun x => a⁻¹*x
      left_inv := fun x => by change a⁻¹*(a*x)=x; rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
      right_inv := fun x => by change a*(a⁻¹*x)=x; rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun z x => by change a*(z*x)=z*(a*x); ring }

abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

theorem last_apply (A : ℝ ≃L[ℝ] ℝ) (n : ℕ) (x : Vec n) (i : Fin (n+1)) :
    lastAction A n x i=if i=Fin.last n then A (x i) else x i := by
  induction n with
  | zero =>
    have eq : i=0 := Fin.ext (show i.val=0 by have bound := i.isLt; omega)
    subst i
    change A (x 0)=if (0 : Fin 1)=Fin.last 0 then A (x 0) else x 0
    rw [if_pos (show (0 : Fin 1)=Fin.last 0 by rfl)]
  | succ n ih =>
    change (Fin.cons (α := fun _ => ℝ) (x 0) (lastAction A n (Fin.tail x))) i=_
    refine Fin.cases ?_ (fun j => ?_) i
    · have nz : (0 : Fin (n+2))≠Fin.last (n+1) := by intro h; have := congrArg Fin.val h; simpa using this
      rw [Fin.cons_zero,if_neg nz]
    · rw [Fin.cons_succ,ih]
      have comp : j.succ=Fin.last (n+1) ↔ j=Fin.last n := by
        change j.succ=(Fin.last n).succ ↔ _
        exact (Fin.succ_injective _).eq_iff
      simp only [comp,Fin.tail]

def permute {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Vec n ≃L[ℝ] Vec n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => x (p i)
      invFun := fun x i => x (p.symm i)
      left_inv := fun x => funext fun i => congrArg x (p.apply_symm_apply i)
      right_inv := fun x => funext fun i => congrArg x (p.symm_apply_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def atIndex {n : ℕ} (i : Fin (n+1)) (a : ℝ) (ha : a≠0) : Vec n ≃L[ℝ] Vec n :=
  conjugate (permute (Equiv.swap (Fin.last n) i)) (lastAction (scalar a ha) n)

theorem atIndex_apply {n : ℕ} (i : Fin (n+1)) (a : ℝ) (ha : a≠0) (x : Vec n) (j : Fin (n+1)) :
    atIndex i a ha x j=if j=i then a*x j else x j := by
  let p := Equiv.swap (Fin.last n) i
  change lastAction (scalar a ha) n (permute p x) (p.symm j)=_
  rw [last_apply]
  have visit : p.symm j=Fin.last n ↔ j=i := by
    change p.symm j=Fin.last n ↔ j=i
    rw [Equiv.symm_apply_eq]
    simp [p]
  simp only [visit]
  change (if j=i then a*x (p (p.symm j)) else x (p (p.symm j)))=_
  rw [p.apply_symm_apply]

theorem coordinate_weight {n : ℕ} (i : Fin (n+1)) (a : ℝ) (ha : a≠0) :
    weight (coordinateGenerator n) (atIndex i a ha)=IncidenceOrientation.sign a := by
  unfold atIndex
  rw [weight_conjugate]
  apply lookup
  intro x
  have h := last_action (scalar a ha) n x
  change _=IncidenceOrientation.sign (a*1)*_ at h
  simpa only [mul_one] using h

def matrixAction {n : ℕ} (M : Mat n) (hm : M.det≠0) : Vec n ≃L[ℝ] Vec n :=
  (M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hm))).toContinuousLinearEquiv

theorem matrix_apply {n : ℕ} (M : Mat n) (hm : M.det≠0) (x : Vec n) :
    matrixAction M hm x=M.mulVec x := rfl

theorem matrix_mul {n : ℕ} (A B : Mat n) (ha : A.det≠0) (hb : B.det≠0)
    (hab : (A*B).det≠0) : matrixAction (A*B) hab=(matrixAction B hb).trans (matrixAction A ha) := by
  apply ContinuousLinearEquiv.ext
  funext x
  exact (Matrix.mulVec_mulVec x A B).symm

/-- Restrict a continuous normal deformation to the genuine punctured
normal space at each time. -/
def normalPath (A B : E ≃L[ℝ] E) (H : unitInterval → E → E)
    (cont : Continuous (Function.uncurry H)) (nz : ∀ s x,x≠0 → H s x≠0)
    (start : ∀ x,H 0 x=A x) (finish : ∀ x,H 1 x=B x) :
    TopPair.Homotopy (normalLinear A) (normalLinear B) where
  fst :=
    { toFun := Function.uncurry H
      continuous_toFun := cont
      map_zero_left := start
      map_one_left := finish }
  snd :=
    { toFun := fun p => ⟨H p.1 p.2.val,nz _ _ p.2.property⟩
      continuous_toFun := (cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (start x.val)
      map_one_left := fun x => Subtype.ext (finish x.val) }
  w := rfl

def shear {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) (s : unitInterval) (x : Vec n) : Vec n :=
  x+(((s:ℝ)*t.c)*x t.j) • Pi.single t.i (1:ℝ)

theorem shear_continuous {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) :
    Continuous (Function.uncurry (shear t)) := by
  have hs : Continuous (fun p : unitInterval × Vec n => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  exact continuous_snd.add (((hs.mul continuous_const).mul ((continuous_apply t.j).comp continuous_snd)).smul continuous_const)

def shearAt {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) (s : unitInterval) : TransvectionStruct (Fin (n+1)) ℝ :=
  {t with c := (s:ℝ)*t.c}

theorem shear_eq {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) (s : unitInterval) (x : Vec n) :
    shear t s x=(shearAt t s).toMatrix.mulVec x := by
  change x+_=(1+Matrix.single t.i t.j ((s:ℝ)*t.c)).mulVec x
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq]

theorem shear_nonzero {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) (s : unitInterval) (x : Vec n) (hx : x≠0) :
    shear t s x≠0 := by
  let a := matrixAction (shearAt t s).toMatrix (by rw [TransvectionStruct.det]; exact one_ne_zero)
  have eq : shear t s x=a x := shear_eq t s x
  exact fun h => hx (a.injective ((eq.symm.trans h).trans (map_zero a).symm))

theorem shear_weight {n : ℕ} (t : TransvectionStruct (Fin (n+1)) ℝ) (ht : t.toMatrix.det≠0) :
    weight (coordinateGenerator n) (matrixAction t.toMatrix ht)=1 := by
  let A := matrixAction t.toMatrix ht
  let id := ContinuousLinearEquiv.refl ℝ (Vec n)
  have start (x : Vec n) : shear t 0 x=id x := by simp [shear,id]
  have finish (x : Vec n) : shear t 1 x=A x := by
    rw [shear_eq]
    change (Matrix.transvection t.i t.j ((1:ℝ)*t.c)).mulVec x=(Matrix.transvection t.i t.j t.c).mulVec x
    rw [one_mul]
  let H := normalPath id A (shear t) (shear_continuous t) (shear_nonzero t) start finish
  exact (homotopy_weight (coordinateGenerator n) id A H).symm.trans (weight_refl _)

def partialScale {n : ℕ} (D : Fin (n+1) → ℝ) (hD : ∀ i,D i≠0) (s : Finset (Fin (n+1))) :
    Vec n ≃L[ℝ] Vec n :=
  (LinearEquiv.piCongrRight (fun i : Fin (n+1) =>
    (if i∈s then (scalar (D i) (hD i)).toLinearEquiv else LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv

theorem partial_apply {n : ℕ} (D : Fin (n+1) → ℝ) (hD : ∀ i,D i≠0) (s : Finset (Fin (n+1)))
    (x : Vec n) (i : Fin (n+1)) : partialScale D hD s x i=if i∈s then D i*x i else x i := by
  by_cases hi : i∈s <;> simp [partialScale,LinearEquiv.piCongrRight,hi,scalar]

theorem partial_empty {n : ℕ} (D : Fin (n+1) → ℝ) (hD : ∀ i,D i≠0) :
    partialScale D hD ∅=ContinuousLinearEquiv.refl ℝ (Vec n) := by
  apply ContinuousLinearEquiv.ext
  funext x
  funext j
  simp [partial_apply]

theorem partial_insert {n : ℕ} (D : Fin (n+1) → ℝ) (hD : ∀ i,D i≠0) (s : Finset (Fin (n+1)))
    (i : Fin (n+1)) (hi : i∉s) : partialScale D hD (insert i s)=(partialScale D hD s).trans (atIndex i (D i) (hD i)) := by
  apply ContinuousLinearEquiv.ext
  funext x
  funext j
  change partialScale D hD (insert i s) x j=atIndex i (D i) (hD i) (partialScale D hD s x) j
  rw [atIndex_apply,partial_apply,partial_apply]
  by_cases eq : j=i
  · subst j
    simp [hi]
  · simp [eq]

theorem partial_weight {n : ℕ} (D : Fin (n+1) → ℝ) (hD : ∀ i,D i≠0) (s : Finset (Fin (n+1))) :
    weight (coordinateGenerator n) (partialScale D hD s)=IncidenceOrientation.sign (∏ i∈s,D i) := by
  induction s using Finset.induction_on with
  | empty => simp [partial_empty,weight_refl]
  | @insert i s hi ih =>
    have prod : (∏ j∈s,D j)≠0 := Finset.prod_ne_zero_iff.mpr fun j _ => hD j
    rw [partial_insert D hD s i hi,weight_trans,ih,coordinate_weight,Finset.prod_insert hi,
      IncidenceOrientation.sign_mul _ _ (hD i) prod,mul_comm]

theorem diagonal_weight {n : ℕ} (D : Fin (n+1) → ℝ) (hd : (diagonal D).det≠0) :
    weight (coordinateGenerator n) (matrixAction (diagonal D) hd)=IncidenceOrientation.sign (diagonal D).det := by
  have prod : (∏ i,D i)≠0 := by simpa only [det_diagonal] using hd
  have hD (i) : D i≠0 := Finset.prod_ne_zero_iff.mp prod i (Finset.mem_univ _)
  have eq : matrixAction (diagonal D) hd=partialScale D hD Finset.univ := by
    apply ContinuousLinearEquiv.ext
    funext x
    funext i
    rw [matrix_apply,Matrix.mulVec_diagonal,partial_apply,if_pos (Finset.mem_univ _)]
  rw [eq,partial_weight,det_diagonal]

/-- The integral action of an arbitrary invertible real matrix equals
the sign of its actual determinant. The elementary-matrix induction
uses a fixed genuine homotopy of shears and the one-coordinate actions. -/
theorem matrix_weight {n : ℕ} (M : Mat n) (hm : M.det≠0) :
    weight (coordinateGenerator n) (matrixAction M hm)=IncidenceOrientation.sign M.det := by
  let P : Mat n → Prop := fun A => ∀ h : A.det≠0,
    weight (coordinateGenerator n) (matrixAction A h)=IncidenceOrientation.sign A.det
  have all : P M := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P M hm
    · intro D hd h
      exact diagonal_weight D h
    · intro t ht
      rw [shear_weight,TransvectionStruct.det,IncidenceOrientation.sign_one]
    · intro A B ha hb hA hB hab
      rw [matrix_mul A B ha hb hab,weight_trans,hA ha,hB hb,Matrix.det_mul,
        IncidenceOrientation.sign_mul _ _ ha hb,mul_comm]
  exact all hm

theorem matrix_action_sign {n : ℕ} (M : Mat n) (hm : M.det≠0) (x : (integral (n+1)).obj (normalPair (Vec n))) :
    (coordinateGenerator n).hom ((integral (n+1)).map (normalLinear (matrixAction M hm)) x)=
      IncidenceOrientation.sign M.det*(coordinateGenerator n).hom x := by
  rw [action_eq,matrix_weight]

#print axioms coordinate_weight
#print axioms shear_weight
#print axioms matrix_weight
#print axioms matrix_action_sign

end CriticalEmbedding.Coefficients.NormalMatrixCharacter

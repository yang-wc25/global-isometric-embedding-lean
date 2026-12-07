import CriticalEmbedding.Coefficients.IntegralOrientationCover
import CriticalEmbedding.Coefficients.SignedCoinvariantChains

/-!
# The signed module of a generator fiber

The free integral module on the two primitive classes, with opposite
classes identified up to sign, is the original group. The evaluation
map sends a sheet to the class it actually represents. A choice of
reading proves that this map is invertible. Every integral group
isomorphism preserves the evaluation and intertwines the deck actions.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedOrientationFiber

open Function IntegralOrientationCover SignedCoinvariant
open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def opposite (v : Primitive A) : Primitive A := by
  refine ⟨-v.val,?_⟩
  obtain ⟨e,h⟩ := v.property
  refine ⟨e.trans minus,?_⟩
  change -e (-v.val)=1
  simp [h]

@[simp] theorem opposite_val (v : Primitive A) : (opposite v).val= -v.val := rfl

def move (f : A ≃+ B) (v : Primitive A) : Primitive B := by
  refine ⟨f v.val,?_⟩
  obtain ⟨g,h⟩ := v.property
  exact ⟨f.symm.trans g,by change g (f.symm (f v.val))=1; rwa [f.symm_apply_apply]⟩

theorem move_opposite (f : A ≃+ B) (v : Primitive A) : move f (opposite v)=opposite (move f v) :=
  Subtype.ext (map_neg f v.val)

abbrev Free (A : Type*) [AddCommGroup A] := Primitive A →₀ ℤ

def atom (v : Primitive A) : Free A := Finsupp.single v 1

def extend (h : Primitive A → B) : Free A →ₗ[ℤ] B := Finsupp.linearCombination ℤ h

@[simp] theorem extend_atom (h : Primitive A → B) (v : Primitive A) : extend h (atom v)=h v := by
  simp [extend,atom]

theorem atoms (f g : Free A →ₗ[ℤ] B) (h : ∀ v,f (atom v)=g (atom v)) : f=g := by
  apply Finsupp.lhom_ext
  intro v a
  have eq : Finsupp.single v a=a • atom v := by simp [atom,Finsupp.smul_single]
  rw [eq,map_smul,map_smul,h]

def flipFree (A : Type*) [AddCommGroup A] : Free A →ₗ[ℤ] Free A := extend (fun v => atom (opposite v))
def value (A : Type*) [AddCommGroup A] : Free A →ₗ[ℤ] A := extend Subtype.val

@[simp] theorem flip_atom (v : Primitive A) : flipFree A (atom v)=atom (opposite v) := extend_atom _ v
@[simp] theorem value_atom (v : Primitive A) : value A (atom v)=v.val := extend_atom _ v

theorem value_flip : (value A).comp (flipFree A)= -(value A) := by
  apply atoms
  intro v
  simp only [LinearMap.comp_apply,flip_atom,value_atom,LinearMap.neg_apply,opposite_val]

abbrev Coefficient (A : Type*) [AddCommGroup A] := Group (flipFree A)

def read (A : Type*) [AddCommGroup A] : Coefficient A →ₗ[ℤ] A :=
  (relation (flipFree A)).liftQ (value A) (by
    rintro _ ⟨x,rfl⟩
    change value A (flipFree A x+x)=0
    rw [map_add]
    have h : value A (flipFree A x)= -value A x := DFunLike.congr_fun (value_flip (A := A)) x
    rw [h,neg_add_cancel])

def classOf (v : Primitive A) : Coefficient A := project (flipFree A) (atom v)

@[simp] theorem read_project (v : Free A) : read A (project (flipFree A) v)=value A v := rfl

@[simp] theorem read_class (v : Primitive A) : read A (classOf v)=v.val := value_atom v

theorem class_opposite (v : Primitive A) : classOf (opposite v)= -classOf v := by
  change project (flipFree A) (atom (opposite v))= -project (flipFree A) (atom v)
  rw [← flip_atom]
  exact project_deck (flipFree A) (atom v)

def reference (e : A ≃+ ℤ) : Primitive A := ⟨e.symm 1,e,e.apply_symm_apply _⟩

theorem primitive_cases (e : A ≃+ ℤ) (v : Primitive A) :
    v=reference e ∨ v=opposite (reference e) := by
  rcases (primEquiv e v).property with h|h
  · left
    apply Subtype.ext
    apply e.injective
    exact h.trans (e.apply_symm_apply _).symm
  · right
    apply Subtype.ext
    apply e.injective
    change e v.val=e (-e.symm 1)
    rw [map_neg,e.apply_symm_apply]
    exact h

def put (e : A ≃+ ℤ) : A →ₗ[ℤ] Coefficient A :=
  (LinearMap.id.smulRight (classOf (reference e))).comp e.toAddMonoidHom.toIntLinearMap

theorem put_read (e : A ≃+ ℤ) (x : Coefficient A) : put e (read A x)=x := by
  obtain ⟨u,rfl⟩ := project_surjective (flipFree A) x
  have all : ((put e).comp (read A)).comp (project (flipFree A))=project (flipFree A) := by
    apply atoms
    intro v
    change put e (read A (classOf v))=classOf v
    rw [read_class]
    rcases primitive_cases e v with rfl|rfl
    · change e (e.symm 1) • classOf (reference e)=classOf (reference e)
      rw [e.apply_symm_apply,one_smul]
    · change e (-e.symm 1) • classOf (reference e)=classOf (opposite (reference e))
      rw [map_neg,e.apply_symm_apply,neg_one_smul,class_opposite]
  exact DFunLike.congr_fun all u

theorem read_put (e : A ≃+ ℤ) (x : A) : read A (put e x)=x := by
  change read A (e x • classOf (reference e))=x
  rw [map_smul,read_class]
  apply e.injective
  change e (e x • e.symm 1)=e x
  simp [map_zsmul,zsmul_eq_mul]

/-- The forward map does not depend on the coordinate used to prove
bijectivity. -/
def coefficientEquiv (e : A ≃+ ℤ) : Coefficient A ≃ₗ[ℤ] A :=
  LinearEquiv.ofBijective (read A) ⟨fun x y h => (put_read e x).symm.trans ((congrArg (put e) h).trans (put_read e y)),
    fun x => ⟨put e x,read_put e x⟩⟩

def moveFree (f : A ≃+ B) : Free A →ₗ[ℤ] Free B := extend (fun v => atom (move f v))

theorem move_commutes (f : A ≃+ B) (u : Free A) : moveFree f (flipFree A u)=flipFree B (moveFree f u) := by
  have h : (moveFree f).comp (flipFree A)=(flipFree B).comp (moveFree f) := by
    apply atoms
    intro v
    simp only [LinearMap.comp_apply,flip_atom,moveFree,extend_atom,move_opposite]
  exact DFunLike.congr_fun h u

def moveCoefficient (f : A ≃+ B) : Coefficient A →ₗ[ℤ] Coefficient B :=
  descend (flipFree A) (flipFree B) (moveFree f) (move_commutes f)

theorem move_class (f : A ≃+ B) (v : Primitive A) : moveCoefficient f (classOf v)=classOf (move f v) := by
  change project (flipFree B) (moveFree f (atom v))=_
  change project (flipFree B) (extend (fun w => atom (move f w)) (atom v))=project (flipFree B) (atom (move f v))
  rw [extend_atom]

theorem coefficient_natural (f : A ≃+ B) (x : Coefficient A) : read B (moveCoefficient f x)=f (read A x) := by
  obtain ⟨u,rfl⟩ := project_surjective (flipFree A) x
  have eq : ((read B).comp (moveCoefficient f)).comp (project (flipFree A))=
      (f.toAddMonoidHom.toIntLinearMap.comp (read A)).comp (project (flipFree A)) := by
    apply atoms
    intro v
    change read B (moveCoefficient f (classOf v))=f (read A (classOf v))
    rw [move_class,read_class,read_class]
    rfl
  exact DFunLike.congr_fun eq u

#print axioms coefficientEquiv
#print axioms coefficient_natural
#print axioms class_opposite

end CriticalEmbedding.Coefficients.SignedOrientationFiber

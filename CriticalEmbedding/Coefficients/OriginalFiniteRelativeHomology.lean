import CriticalEmbedding.Coefficients.FiniteRelativeSupports

/-!
# Finite support in the original relative integral homology

The finite subspaces are actual topological pairs, with their actual
inclusions into the given pair. The relative subdivision representatives
and fillings are transported through the proved native class isomorphisms.
In particular, a relation in the original homology is already a relation
after a finite enlargement. No compactness of the ambient space is used.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.OriginalFiniteRelativeHomology

open CategoryTheory CategoryTheory.Limits Set Function
open SingularChainComparison TwoOpenExcision SupportedSingular SupportedRelativeHomology
open RelativeExcision FiniteRelativeSupports
open scoped Classical

variable {X : TopCat.{0}} {J : Type*} (U : J → Set X) (A : Set X)

def finitePair (F : Finset J) : TopPair.{0} :=
  actualPair (inter_subset_left : finiteUnion U F∩A⊆finiteUnion U F)

abbrev FiniteGroup (F : Finset J) (k : ℕ) :=
  (LocalRelativeHomology.integral k).obj (finitePair U A F)

abbrev WholeGroup (k : ℕ) :=
  (LocalRelativeHomology.integral k).obj (TopPair.ofSubset A)

def finiteClassIso (F : Finset J) (k : ℕ) :
    FiniteGroup U A F k ≅ ModuleCat.of ℤ (Group X (finiteUnion U F) (finiteUnion U F∩A) k) :=
  nativeClassIso inter_subset_left k

def wholeClassIso (k : ℕ) : WholeGroup A k ≅ ModuleCat.of ℤ (Group X univ A k) :=
  ((LocalRelativeHomology.integral k).mapIso (univPairIso A)).symm ≪≫
    nativeClassIso (subset_univ A) k

def pairInclusion (F : Finset J) : finitePair U A F ⟶ TopPair.ofSubset A :=
  pairArrow inter_subset_left (subset_univ A) (subset_univ _) inter_subset_right ≫ (univPairIso A).hom

def pairTransition {F G : Finset J} (h : F⊆G) : finitePair U A F ⟶ finitePair U A G :=
  pairArrow inter_subset_left inter_subset_left (finiteUnion_mono U h)
    (fun _ hx => ⟨finiteUnion_mono U h hx.1,hx.2⟩)

def includeClass (F : Finset J) (k : ℕ) : FiniteGroup U A F k ⟶ WholeGroup A k :=
  (LocalRelativeHomology.integral k).map (pairInclusion U A F)

def transition {F G : Finset J} (h : F⊆G) (k : ℕ) : FiniteGroup U A F k ⟶ FiniteGroup U A G k :=
  (LocalRelativeHomology.integral k).map (pairTransition U A h)

theorem pairTransition_inclusion {F G : Finset J} (h : F⊆G) :
    pairTransition U A h ≫ pairInclusion U A G=pairInclusion U A F := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

theorem pairTransition_comp {F G H : Finset J} (h : F⊆G) (l : G⊆H) :
    pairTransition U A h ≫ pairTransition U A l=pairTransition U A (h.trans l) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

theorem pairTransition_id (F : Finset J) : pairTransition U A (show F⊆F from le_rfl)=𝟙 _ := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> rfl

theorem include_transition {F G : Finset J} (h : F⊆G) (k : ℕ) :
    transition U A h k ≫ includeClass U A G k=includeClass U A F k := by
  unfold transition includeClass
  rw [← Functor.map_comp,pairTransition_inclusion]

theorem transition_comp {F G H : Finset J} (h : F⊆G) (l : G⊆H) (k : ℕ) :
    transition U A h k ≫ transition U A l k=transition U A (h.trans l) k := by
  unfold transition
  rw [← Functor.map_comp,pairTransition_comp]

theorem transition_id (F : Finset J) (k : ℕ) : transition U A (show F⊆F from le_rfl) k=𝟙 _ := by
  rw [transition,pairTransition_id]
  exact (LocalRelativeHomology.integral k).map_id _

theorem wholeClassIso_square (k : ℕ) :
    (LocalRelativeHomology.integral k).map (univPairIso A).hom ≫ (wholeClassIso A k).hom=
      (nativeClassIso (subset_univ A) k).hom := by
  let e := (LocalRelativeHomology.integral k).mapIso (univPairIso A)
  change e.hom ≫ e.inv ≫ (nativeClassIso (subset_univ A) k).hom=_
  exact e.hom_inv_id_assoc _

/-- This square identifies the actual inclusion of topological pairs,
not merely an isomorphism between their homology modules. -/
theorem include_class_square (F : Finset J) (k : ℕ) :
    includeClass U A F k ≫ (wholeClassIso A k).hom=
      (finiteClassIso U A F k).hom ≫ ModuleCat.ofHom (includeClasses U A F k) := by
  let a : finitePair U A F ⟶ actualPair (subset_univ A) :=
    pairArrow inter_subset_left (subset_univ A) (subset_univ _) inter_subset_right
  have comp : includeClass U A F k=(LocalRelativeHomology.integral k).map a ≫
      (LocalRelativeHomology.integral k).map (univPairIso A).hom :=
    (LocalRelativeHomology.integral k).map_comp a (univPairIso A).hom
  rw [comp,Category.assoc,wholeClassIso_square]
  exact nativeClass_natural inter_subset_left (subset_univ A) (subset_univ _) inter_subset_right k

theorem transition_class_square {F G : Finset J} (h : F⊆G) (k : ℕ) :
    transition U A h k ≫ (finiteClassIso U A G k).hom=
      (finiteClassIso U A F k).hom ≫ ModuleCat.ofHom (transitionClasses U A h k) :=
  nativeClass_natural inter_subset_left inter_subset_left (finiteUnion_mono U h)
    (fun _ hx => ⟨finiteUnion_mono U h hx.1,hx.2⟩) k

variable (oU : ∀ j,IsOpen (U j)) (cover : ∀ x : X,∃ j,x∈U j)

include oU cover in
/-- Every original relative integral class is represented in a finite
union of the specified patches by its actual pair inclusion. -/
theorem classes_finite_support (k : ℕ) (x : WholeGroup A k) :
    ∃ F : Finset J,∃ y : FiniteGroup U A F k,includeClass U A F k y=x := by
  obtain ⟨F,q,hq⟩ := FiniteRelativeSupports.classes_finite_support U A oU cover k
    ((wholeClassIso A k).hom x)
  let e := finiteClassIso U A F k
  let y : FiniteGroup U A F k := e.inv q
  refine ⟨F,y,?_⟩
  apply (ModuleCat.mono_iff_injective (wholeClassIso A k).hom).mp inferInstance
  have read : (wholeClassIso A k).hom (includeClass U A F k y)=includeClasses U A F k (e.hom y) :=
    congrArg (fun g : FiniteGroup U A F k ⟶ ModuleCat.of ℤ (Group X univ A k) => g y)
      (include_class_square U A F k)
  have same : e.hom y=q :=
    congrArg (fun g : ModuleCat.of ℤ (Group X (finiteUnion U F) (finiteUnion U F∩A) k) ⟶
      ModuleCat.of ℤ (Group X (finiteUnion U F) (finiteUnion U F∩A) k) => g q) e.inv_hom_id
  exact read.trans ((congrArg (includeClasses U A F k) same).trans hq)

include oU cover in
/-- An original finite relative class which bounds globally already
bounds in a finite enlargement, through the original inclusion maps. -/
theorem zero_after_finite_enlargement (F : Finset J) (k : ℕ) (x : FiniteGroup U A F k)
    (zero : includeClass U A F k x=0) :
    ∃ G : Finset J,∃ h : F⊆G,transition U A h k x=0 := by
  let q := (finiteClassIso U A F k).hom x
  have read : (wholeClassIso A k).hom (includeClass U A F k x)=includeClasses U A F k q :=
    congrArg (fun g : FiniteGroup U A F k ⟶ ModuleCat.of ℤ (Group X univ A k) => g x)
      (include_class_square U A F k)
  have killed : includeClasses U A F k q=0 := by
    calc
      _ = (wholeClassIso A k).hom (includeClass U A F k x) := read.symm
      _ = 0 := by rw [zero,map_zero]
  obtain ⟨G,h,hq⟩ := FiniteRelativeSupports.zero_after_finite_enlargement U A oU cover k F q killed
  refine ⟨G,h,?_⟩
  apply (ModuleCat.mono_iff_injective (finiteClassIso U A G k).hom).mp inferInstance
  have same : (finiteClassIso U A G k).hom (transition U A h k x)=transitionClasses U A h k q :=
    congrArg (fun g : FiniteGroup U A F k ⟶
      ModuleCat.of ℤ (Group X (finiteUnion U G) (finiteUnion U G∩A) k) => g x)
      (transition_class_square U A h k)
  exact same.trans (hq.trans ((finiteClassIso U A G k).hom.hom.map_zero).symm)

include oU cover in
/-- Two finite representatives of the same original class become
equal after one actual common finite enlargement. -/
theorem equal_after_finite_enlargement (F G : Finset J) (k : ℕ)
    (x : FiniteGroup U A F k) (y : FiniteGroup U A G k)
    (same : includeClass U A F k x=includeClass U A G k y) :
    ∃ H : Finset J,∃ hF : F⊆H,∃ hG : G⊆H,transition U A hF k x=transition U A hG k y := by
  let T := F∪G
  have hF : F⊆T := Finset.subset_union_left
  have hG : G⊆T := Finset.subset_union_right
  let a := transition U A hF k x
  let b := transition U A hG k y
  have readF : includeClass U A T k a=includeClass U A F k x :=
    congrArg (fun q : FiniteGroup U A F k ⟶ WholeGroup A k => q x) (include_transition U A hF k)
  have readG : includeClass U A T k b=includeClass U A G k y :=
    congrArg (fun q : FiniteGroup U A G k ⟶ WholeGroup A k => q y) (include_transition U A hG k)
  have killed : includeClass U A T k (a-b)=0 := by rw [map_sub,readF,readG,same,sub_self]
  obtain ⟨H,h,hkill⟩ := zero_after_finite_enlargement U A oU cover T k (a-b) killed
  refine ⟨H,hF.trans h,hG.trans h,?_⟩
  have fEq : transition U A h k a=transition U A (hF.trans h) k x :=
    congrArg (fun q : FiniteGroup U A F k ⟶ FiniteGroup U A H k => q x) (transition_comp U A hF h k)
  have gEq : transition U A h k b=transition U A (hG.trans h) k y :=
    congrArg (fun q : FiniteGroup U A G k ⟶ FiniteGroup U A H k => q y) (transition_comp U A hG h k)
  rw [map_sub,fEq,gEq] at hkill
  exact sub_eq_zero.mp hkill

include oU cover in
/-- Morphisms from the actual relative group are determined by the
original finite pair inclusions. -/
theorem hom_ext (k : ℕ) {Z : IntMod} (f g : WholeGroup A k ⟶ Z)
    (same : ∀ F : Finset J,includeClass U A F k ≫ f=includeClass U A F k ≫ g) : f=g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨F,y,rfl⟩ := classes_finite_support U A oU cover k x
  exact congrArg (fun q : FiniteGroup U A F k ⟶ Z => q y) (same F)

#print axioms include_class_square
#print axioms classes_finite_support
#print axioms zero_after_finite_enlargement
#print axioms equal_after_finite_enlargement
#print axioms hom_ext

end CriticalEmbedding.Coefficients.OriginalFiniteRelativeHomology

import CriticalEmbedding.Coefficients.SignedFiniteSupports

/-!
# Descending compatible finite-cover maps to the original signed homology

Finite supports and finite fillings give the universal property on the
actual homology modules. Equality of two representatives is checked in
one finite enlargement before applying any member of the given family.
This constructs a single integer-linear global map and proves uniqueness.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedFiniteDescent

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularChainComparison SignedFiniteSupports
open scoped Classical

variable {X : TopCat.{0}} {J : Type*} (τ : X ⟶ X) (U : J → Set X)
  (oU : ∀ j,IsOpen (U j)) (cover : ∀ x : X,∃ j,x∈U j) (k : ℕ)
  (Z : IntMod) (f : (F : Finset J) → FiniteGroup τ U F k ⟶ Z)
  (compatible : ∀ (F G : Finset J) (h : F⊆G),transition τ U h k ≫ f G=f F)

include oU cover compatible in
/-- Two finite representatives of the same original class have the
same image because their difference bounds in a finite common enlargement. -/
theorem equal_images (F G : Finset J) (x : FiniteGroup τ U F k) (y : FiniteGroup τ U G k)
    (eq : includeClass τ U F k x=includeClass τ U G k y) : f F x=f G y := by
  let H := F∪G
  have hF : F⊆H := Finset.subset_union_left
  have hG : G⊆H := Finset.subset_union_right
  let a := transition τ U hF k x
  let b := transition τ U hG k y
  have readF : includeClass τ U H k a=includeClass τ U F k x :=
    congrArg (fun g : FiniteGroup τ U F k ⟶ (SignedChainComplex.complex τ).homology k => g x)
      (include_transition τ U hF k)
  have readG : includeClass τ U H k b=includeClass τ U G k y :=
    congrArg (fun g : FiniteGroup τ U G k ⟶ (SignedChainComplex.complex τ).homology k => g y)
      (include_transition τ U hG k)
  have zero : includeClass τ U H k (a-b)=0 := by rw [map_sub,readF,readG,eq,sub_self]
  obtain ⟨T,hT,killed⟩ := zero_after_finite_enlargement τ U oU cover H k (a-b) zero
  have killImage : f H (a-b)=0 := by
    have eq' := congrArg (fun g : FiniteGroup τ U H k ⟶ Z => g (a-b)) (compatible H T hT)
    change f T (transition τ U hT k (a-b))=f H (a-b) at eq'
    rw [killed,map_zero] at eq'
    exact eq'.symm
  have fF : f H a=f F x :=
    congrArg (fun g : FiniteGroup τ U F k ⟶ Z => g x) (compatible F H hF)
  have fG : f H b=f G y :=
    congrArg (fun g : FiniteGroup τ U G k ⟶ Z => g y) (compatible G H hG)
  rw [map_sub,fF,fG] at killImage
  exact sub_eq_zero.mp killImage

private def chosenSupport (x : (SignedChainComplex.complex τ).homology k) : Finset J :=
  (classes_finite_support τ U oU cover k x).choose

private def chosenClass (x : (SignedChainComplex.complex τ).homology k) :
    FiniteGroup τ U (chosenSupport τ U oU cover k x) k :=
  (classes_finite_support τ U oU cover k x).choose_spec.choose

private theorem chosen_read (x : (SignedChainComplex.complex τ).homology k) :
    includeClass τ U (chosenSupport τ U oU cover k x) k (chosenClass τ U oU cover k x)=x :=
  (classes_finite_support τ U oU cover k x).choose_spec.choose_spec

def value (x : (SignedChainComplex.complex τ).homology k) : Z :=
  f (chosenSupport τ U oU cover k x) (chosenClass τ U oU cover k x)

include compatible in
theorem value_include (F : Finset J) (x : FiniteGroup τ U F k) :
    value τ U oU cover k Z f (includeClass τ U F k x)=f F x :=
  equal_images τ U oU cover k Z f compatible _ F _ x
    (chosen_read τ U oU cover k (includeClass τ U F k x))

include compatible in
theorem value_add (x y : (SignedChainComplex.complex τ).homology k) :
    value τ U oU cover k Z f (x+y)=value τ U oU cover k Z f x+value τ U oU cover k Z f y := by
  obtain ⟨F,a,rfl⟩ := classes_finite_support τ U oU cover k x
  obtain ⟨G,b,rfl⟩ := classes_finite_support τ U oU cover k y
  let H := F∪G
  have hF : F⊆H := Finset.subset_union_left
  have hG : G⊆H := Finset.subset_union_right
  let a' := transition τ U hF k a
  let b' := transition τ U hG k b
  have readF : includeClass τ U H k a'=includeClass τ U F k a :=
    congrArg (fun g : FiniteGroup τ U F k ⟶ (SignedChainComplex.complex τ).homology k => g a)
      (include_transition τ U hF k)
  have readG : includeClass τ U H k b'=includeClass τ U G k b :=
    congrArg (fun g : FiniteGroup τ U G k ⟶ (SignedChainComplex.complex τ).homology k => g b)
      (include_transition τ U hG k)
  have merged : includeClass τ U H k (a'+b')=includeClass τ U F k a+includeClass τ U G k b := by
    rw [map_add,readF,readG]
  have fF : f H a'=f F a :=
    congrArg (fun g : FiniteGroup τ U F k ⟶ Z => g a) (compatible F H hF)
  have fG : f H b'=f G b :=
    congrArg (fun g : FiniteGroup τ U G k ⟶ Z => g b) (compatible G H hG)
  rw [← merged,value_include τ U oU cover k Z f compatible,map_add,fF,fG,
    value_include τ U oU cover k Z f compatible,value_include τ U oU cover k Z f compatible]

include compatible in
theorem value_smul (t : ℤ) (x : (SignedChainComplex.complex τ).homology k) :
    value τ U oU cover k Z f (t • x)=t • value τ U oU cover k Z f x := by
  obtain ⟨F,a,rfl⟩ := classes_finite_support τ U oU cover k x
  have read : includeClass τ U F k (t • a) = t • includeClass τ U F k a :=
    map_zsmul (includeClass τ U F k).hom t a
  calc
    _ = value τ U oU cover k Z f (includeClass τ U F k (t • a)) :=
      congrArg (value τ U oU cover k Z f) read.symm
    _ = f F (t • a) := value_include τ U oU cover k Z f compatible F (t • a)
    _ = t • f F a := map_zsmul (f F).hom t a
    _ = _ := congrArg (fun z : Z => t • z) (value_include τ U oU cover k Z f compatible F a).symm

/-- A single map on the original orientation homology, formed from
the actual compatible finite-cover maps. -/
def descend : (SignedChainComplex.complex τ).homology k ⟶ Z := ModuleCat.ofHom
  { toFun := value τ U oU cover k Z f
    map_add' := value_add τ U oU cover k Z f compatible
    map_smul' t x := by
      let g := value τ U oU cover k Z f
      exact (congrArg g (int_smul_eq_zsmul ((SignedChainComplex.complex τ).homology k).isModule t x)).trans
        ((value_smul τ U oU cover k Z f compatible t x).trans
          (int_smul_eq_zsmul Z.isModule t (g x)).symm) }

theorem descend_restricts (F : Finset J) :
    includeClass τ U F k ≫ descend τ U oU cover k Z f compatible=f F := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact value_include τ U oU cover k Z f compatible F

theorem descend_unique (g : (SignedChainComplex.complex τ).homology k ⟶ Z)
    (hg : ∀ F,includeClass τ U F k ≫ g=f F) : g=descend τ U oU cover k Z f compatible := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨F,a,rfl⟩ := classes_finite_support τ U oU cover k x
  change g (includeClass τ U F k a)=value τ U oU cover k Z f (includeClass τ U F k a)
  rw [value_include τ U oU cover k Z f compatible]
  exact congrArg (fun q : FiniteGroup τ U F k ⟶ Z => q a) (hg F)

/-- Naturality can be checked on every original finite support. -/
theorem postcompose (W : IntMod) (h : Z ⟶ W)
    (f' : (F : Finset J) → FiniteGroup τ U F k ⟶ W)
    (compatible' : ∀ (F G : Finset J) (a : F⊆G),transition τ U a k ≫ f' G=f' F)
    (onFinite : ∀ F,f F ≫ h=f' F) :
    descend τ U oU cover k Z f compatible ≫ h=descend τ U oU cover k W f' compatible' := by
  apply descend_unique τ U oU cover k W f' compatible'
  intro F
  rw [← Category.assoc,descend_restricts,onFinite]

/-- Actual finite representatives and actual finite kernel relations
suffice for the constructed global map itself to be an isomorphism. -/
theorem descend_isIso
    (onto : ∀ z : Z,∃ F : Finset J,∃ x : FiniteGroup τ U F k,f F x=z)
    (detect : ∀ (F : Finset J) (x : FiniteGroup τ U F k),f F x=0 →
      ∃ G : Finset J,∃ h : F⊆G,transition τ U h k x=0) :
    IsIso (descend τ U oU cover k Z f compatible) := by
  have inj : Injective (descend τ U oU cover k Z f compatible) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    change descend τ U oU cover k Z f compatible z=0 at hz
    obtain ⟨F,x,rfl⟩ := classes_finite_support τ U oU cover k z
    change value τ U oU cover k Z f (includeClass τ U F k x)=0 at hz
    rw [value_include τ U oU cover k Z f compatible] at hz
    obtain ⟨G,h,hx⟩ := detect F x hz
    have eq := congrArg (fun g : FiniteGroup τ U F k ⟶ (SignedChainComplex.complex τ).homology k => g x)
      (include_transition τ U h k)
    change includeClass τ U G k (transition τ U h k x)=includeClass τ U F k x at eq
    rw [hx,map_zero] at eq
    exact (Submodule.mem_bot ℤ).mpr eq.symm
  have surj : Surjective (descend τ U oU cover k Z f compatible) := by
    intro z
    obtain ⟨F,x,hx⟩ := onto z
    refine ⟨includeClass τ U F k x,?_⟩
    change value τ U oU cover k Z f (includeClass τ U F k x)=z
    rw [value_include τ U oU cover k Z f compatible,hx]
  letI : Mono (descend τ U oU cover k Z f compatible) := (ModuleCat.mono_iff_injective _).mpr inj
  letI : Epi (descend τ U oU cover k Z f compatible) := (ModuleCat.epi_iff_surjective _).mpr surj
  exact isIso_of_mono_of_epi _

#print axioms equal_images
#print axioms descend_restricts
#print axioms descend_unique
#print axioms postcompose
#print axioms descend_isIso

end CriticalEmbedding.Coefficients.SignedFiniteDescent

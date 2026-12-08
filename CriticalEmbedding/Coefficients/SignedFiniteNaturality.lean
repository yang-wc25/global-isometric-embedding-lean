import CriticalEmbedding.Coefficients.SignedFiniteDescent
import CriticalEmbedding.Coefficients.SignedCoverNaturality

/-!
# Finite-support descent preserves the actual equivariant map

A continuous equivariant map carries a finite union of source patches
into the finite image of their chosen target patches. Its supported
chain maps commute with enlargement and with the original inclusions.
Consequently every finite natural square descends to the square for
the original signed homology map. The concluding pair comparison uses
this square for the actual map of relative topological pairs.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedFiniteNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularChainComparison SignedSingular SignedSubspaceChains SignedCoverNaturality
open SignedFiniteSupports SignedFiniteDescent FiniteRelativeSupports
open scoped Classical

variable {X Y : TopCat.{0}} {J I : Type*}
  (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (equiv : τ ≫ f=f ≫ υ)
  (U : J → Set X) (V : I → Set Y) (r : J → I)
  (sends : ∀ j,MapsTo f (U j) (V (r j)))

theorem image_mono {F G : Finset J} (h : F⊆G) : F.image r⊆G.image r := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨j,h hj,rfl⟩

include sends in
theorem finite_sends (F : Finset J) :
    MapsTo f (finiteUnion U F) (finiteUnion V (F.image r)) := by
  rintro x ⟨j,hj,hx⟩
  exact ⟨r j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,sends j hx⟩

/-- The actual map on chains with finite original support. -/
def finiteComplex (F : Finset J) :
    subComplex τ (finiteUnion U F) ⟶ subComplex υ (finiteUnion V (F.image r)) :=
  supportComplexMap τ υ f equiv (finiteUnion U F) (finiteUnion V (F.image r))
    (finite_sends f U V r sends F)

def finiteMap (F : Finset J) (k : ℕ) :
    FiniteGroup τ U F k ⟶ FiniteGroup υ V (F.image r) k :=
  homologyMap (finiteComplex τ υ f equiv U V r sends F) k

theorem finite_ambient (F : Finset J) :
    finiteComplex τ υ f equiv U V r sends F ≫ ambient υ (finiteUnion V (F.image r))=
      ambient τ (finiteUnion U F) ≫ SignedChainComplex.mapComplex τ υ f equiv := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

theorem finite_original_square (F : Finset J) (k : ℕ) :
    finiteMap τ υ f equiv U V r sends F k ≫ includeClass υ V (F.image r) k=
      includeClass τ U F k ≫ homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k := by
  unfold finiteMap includeClass
  rw [← homologyMap_comp,← homologyMap_comp]
  exact congrArg (fun g : subComplex τ (finiteUnion U F) ⟶ SignedChainComplex.complex υ =>
    homologyMap g k) (finite_ambient τ υ f equiv U V r sends F)

theorem finite_enlargement {F G : Finset J} (h : F⊆G) :
    inclusionComplex τ (finiteUnion_mono U h) ≫ finiteComplex τ υ f equiv U V r sends G=
      finiteComplex τ υ f equiv U V r sends F ≫
        inclusionComplex υ (finiteUnion_mono V (image_mono r h)) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => rfl

theorem transition_natural {F G : Finset J} (h : F⊆G) (k : ℕ) :
    transition τ U h k ≫ finiteMap τ υ f equiv U V r sends G k=
      finiteMap τ υ f equiv U V r sends F k ≫ transition υ V (image_mono r h) k := by
  unfold transition finiteMap
  rw [← homologyMap_comp,← homologyMap_comp]
  exact congrArg (fun g : subComplex τ (finiteUnion U F) ⟶
    subComplex υ (finiteUnion V (G.image r)) => homologyMap g k)
    (finite_enlargement τ υ f equiv U V r sends h)

/-- The finite family obtained from the original map itself. -/
def finiteFamily (k : ℕ) (F : Finset J) :
    FiniteGroup τ U F k ⟶ (SignedChainComplex.complex υ).homology k :=
  finiteMap τ υ f equiv U V r sends F k ≫ includeClass υ V (F.image r) k

theorem finiteFamily_compatible (k : ℕ) (F G : Finset J) (h : F⊆G) :
    transition τ U h k ≫ finiteFamily τ υ f equiv U V r sends k G=
      finiteFamily τ υ f equiv U V r sends k F := by
  unfold finiteFamily
  rw [← Category.assoc,transition_natural,Category.assoc,SignedFiniteSupports.include_transition]

variable (oU : ∀ j,IsOpen (U j)) (coverU : ∀ x : X,∃ j,x∈U j)

/-- The unique descended finite family is exactly the homology map
of the given equivariant continuous map. -/
theorem descend_actual (k : ℕ) :
    descend τ U oU coverU k ((SignedChainComplex.complex υ).homology k)
      (finiteFamily τ υ f equiv U V r sends k)
      (finiteFamily_compatible τ υ f equiv U V r sends k)=
    homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k := by
  symm
  apply descend_unique τ U oU coverU k _
    (finiteFamily τ υ f equiv U V r sends k)
    (finiteFamily_compatible τ υ f equiv U V r sends k)
  intro F
  exact (finite_original_square τ υ f equiv U V r sends F k).symm

include oU coverU in
theorem hom_ext (k : ℕ) {Z : SignedSubspaceChains.IntMod} (g h : (SignedChainComplex.complex τ).homology k ⟶ Z)
    (same : ∀ F : Finset J,includeClass τ U F k ≫ g=includeClass τ U F k ≫ h) : g=h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨F,a,rfl⟩ := SignedFiniteSupports.classes_finite_support τ U oU coverU k x
  exact congrArg (fun q : FiniteGroup τ U F k ⟶ Z => q a) (same F)

variable (oV : ∀ i,IsOpen (V i)) (coverV : ∀ y : Y,∃ i,y∈V i)
  (k : ℕ) (Z W : SignedSubspaceChains.IntMod)
  (a : (F : Finset J) → FiniteGroup τ U F k ⟶ Z)
  (b : (G : Finset I) → FiniteGroup υ V G k ⟶ W)
  (aCompatible : ∀ (F G : Finset J) (h : F⊆G),transition τ U h k ≫ a G=a F)
  (bCompatible : ∀ (F G : Finset I) (h : F⊆G),transition υ V h k ≫ b G=b F)

/-- Naturality is derived on all original classes from the finite
commuting squares. The source arrow remains the actual signed map. -/
theorem descend_natural (j : Z ⟶ W)
    (finite_square : ∀ F : Finset J,a F ≫ j=
      finiteMap τ υ f equiv U V r sends F k ≫ b (F.image r)) :
    descend τ U oU coverU k Z a aCompatible ≫ j=
      homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k ≫
        descend υ V oV coverV k W b bCompatible := by
  apply hom_ext τ U oU coverU k
  intro F
  calc
    _ = a F ≫ j := by rw [← Category.assoc,descend_restricts]
    _ = finiteMap τ υ f equiv U V r sends F k ≫ b (F.image r) := finite_square F
    _ = finiteMap τ υ f equiv U V r sends F k ≫
        (includeClass υ V (F.image r) k ≫ descend υ V oV coverV k W b bCompatible) :=
      congrArg (fun q : FiniteGroup υ V (F.image r) k ⟶ W =>
        finiteMap τ υ f equiv U V r sends F k ≫ q)
        (descend_restricts υ V oV coverV k W b bCompatible (F.image r)).symm
    _ = _ := by rw [← Category.assoc,finite_original_square,Category.assoc]

/-- An actual commuting finite system gives the actual global
comparison, once the two descended generator maps are isomorphisms. -/
theorem comparison_isIso (j : Z ⟶ W)
    (finite_square : ∀ F : Finset J,a F ≫ j=
      finiteMap τ υ f equiv U V r sends F k ≫ b (F.image r))
    (left : IsIso (descend τ U oU coverU k Z a aCompatible))
    (right : IsIso (descend υ V oV coverV k W b bCompatible))
    (signed : IsIso (homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k)) : IsIso j := by
  letI := left
  letI := right
  letI := signed
  let e := asIso (descend τ U oU coverU k Z a aCompatible)
  have square := descend_natural τ υ f equiv U V r sends oU coverU oV coverV k Z W a b
    aCompatible bCompatible j finite_square
  have eq : j=e.inv ≫ homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k ≫
      descend υ V oV coverV k W b bCompatible := by
    apply (cancel_epi e.hom).mp
    calc
      _ = homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k ≫
          descend υ V oV coverV k W b bCompatible := square
      _ = _ := by simp only [← Category.assoc,e.hom_inv_id,Category.id_comp]
  rw [eq]
  infer_instance

section OriginalPairs

variable {P Q : TopPair.{0}} (pair : P ⟶ Q) (c : ℕ)
  (source : (F : Finset J) → FiniteGroup τ U F k ⟶
    (LocalRelativeHomology.integral (c+k)).obj P)
  (target : (G : Finset I) → FiniteGroup υ V G k ⟶
    (LocalRelativeHomology.integral (c+k)).obj Q)
  (sourceCompatible : ∀ (F G : Finset J) (h : F⊆G),transition τ U h k ≫ source G=source F)
  (targetCompatible : ∀ (F G : Finset I) (h : F⊆G),transition υ V h k ≫ target G=target F)

include oU coverU oV coverV sourceCompatible targetCompatible in
/-- The finite generators and finite fillings prove a comparison for
the original relative pair map. There is no separate global Thom map
or global naturality hypothesis in this criterion. -/
theorem original_pair_comparison_of_finite_generators
    (sourceOnto : ∀ z : (LocalRelativeHomology.integral (c+k)).obj P,
      ∃ F : Finset J,∃ x : FiniteGroup τ U F k,source F x=z)
    (sourceKernel : ∀ (F : Finset J) (x : FiniteGroup τ U F k),source F x=0 →
      ∃ G : Finset J,∃ h : F⊆G,transition τ U h k x=0)
    (targetOnto : ∀ z : (LocalRelativeHomology.integral (c+k)).obj Q,
      ∃ G : Finset I,∃ x : FiniteGroup υ V G k,target G x=z)
    (targetKernel : ∀ (F : Finset I) (x : FiniteGroup υ V F k),target F x=0 →
      ∃ G : Finset I,∃ h : F⊆G,transition υ V h k x=0)
    (finite_square : ∀ F : Finset J,
      source F ≫ (LocalRelativeHomology.integral (c+k)).map pair=
        finiteMap τ υ f equiv U V r sends F k ≫ target (F.image r))
    (signed : IsIso (homologyMap (SignedChainComplex.mapComplex τ υ f equiv) k)) :
    IsIso ((LocalRelativeHomology.integral (c+k)).map pair) := by
  apply comparison_isIso τ υ f equiv U V r sends oU coverU oV coverV k _ _ source target
    sourceCompatible targetCompatible ((LocalRelativeHomology.integral (c+k)).map pair) finite_square
  · exact descend_isIso τ U oU coverU k _ source sourceCompatible sourceOnto sourceKernel
  · exact descend_isIso υ V oV coverV k _ target targetCompatible targetOnto targetKernel
  · exact signed

end OriginalPairs

#print axioms finite_original_square
#print axioms descend_actual
#print axioms descend_natural
#print axioms original_pair_comparison_of_finite_generators

end CriticalEmbedding.Coefficients.SignedFiniteNaturality

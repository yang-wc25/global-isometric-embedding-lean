import CriticalEmbedding.Coefficients.RelativeSmallChains
import CriticalEmbedding.Coefficients.SignedCoverNaturality

/-!
# Naturality for actual relative small-chain comparisons

The same continuous map is used on every original simplex, on its
relative quotient and on the library relative complex. The cokernel
universal property identifies these maps. Thus an open-cover comparison
concludes with the homology map of the given map of topological pairs.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeMapNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision
open SingularChainComparison RelativeSmallChains
open SignedSingular

variable {X Y : TopCat.{0}} {J : Type*} {k : ℕ}
variable (f : X ⟶ Y) (A : Set X) (B : Set Y) (hA : MapsTo f A B)

def fullMap (k : ℕ) : FullGroup A k →ₗ[ℤ] FullGroup B k :=
  (inside X A k).mapQ _ (push f k) (SignedCoverNaturality.ordinary_push_inside f A B hA)

theorem fullMap_project (k : ℕ) (c : SingularChain X k) :
    fullMap f A B hA k (fullProjection A k c)=fullProjection B k (push f k c) := rfl

def fullComplexMap : fullComplex A ⟶ fullComplex B :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (fullMap f A B hA k)) (fun k => by
    rw [fullComplex_d,fullComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : FullGroup A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (inside X A (k+1)).mkQ_surjective q
    change fullProjection B k (differential Y k (push f (k+1) c))=
      fullProjection B k (push f k (differential X k c))
    exact congrArg (fullProjection B k) (push_differential f c).symm)

theorem fullProjection_natural :
    mapComplex f ≫ fullChainProjection B=fullChainProjection A ≫ fullComplexMap f A B hA := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

variable (U : J → Set X) (V : J → Set Y) (hU : ∀ j,MapsTo f (U j) (V j))

def smallChainMap (k : ℕ) : small X U k →ₗ[ℤ] small Y V k :=
  ((push f k).comp (small X U k).subtype).codRestrict _
    fun c => SignedCoverNaturality.ordinary_push_small f U V hU c.val c.property

def smallMap (k : ℕ) : SmallGroup U A k →ₗ[ℤ] SmallGroup V B k :=
  (dropped U A k).mapQ _ (smallChainMap f U V hU k) (fun c hc =>
    SignedCoverNaturality.ordinary_push_inside f A B hA c.val hc)

theorem smallMap_project (k : ℕ) (c : small X U k) :
    smallMap f A B hA U V hU k (smallProjection U A k c)=
      smallProjection V B k (smallChainMap f U V hU k c) := rfl

def smallComplexMap : smallComplex U A ⟶ smallComplex V B :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (smallMap f A B hA U V hU k)) (fun k => by
    rw [smallComplex_d,smallComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : SmallGroup U A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped U A (k+1)).mkQ_surjective q
    change smallProjection V B k (subBoundary V k (smallChainMap f U V hU (k+1) c))=
      smallProjection V B k (smallChainMap f U V hU k (subBoundary U k c))
    apply congrArg (smallProjection V B k)
    exact Subtype.ext (push_differential f c.val).symm)

theorem inclusion_natural :
    smallComplexMap f A B hA U V hU ≫ inclusion V B=
      inclusion U A ≫ fullComplexMap f A B hA := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ q : SmallGroup U A k, _
  intro q
  obtain ⟨c,rfl⟩ := (dropped U A k).mkQ_surjective q
  rfl

/-- The actual restriction of the given continuous map to A. -/
def pairMap : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom f (TopCat.ofHom ⟨fun a => ⟨f a.val,hA a.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

def quotientIso (A : Set X) : relative (TopPair.ofSubset A) ≅ fullComplex A :=
  (cokernelIsCokernel (mapComplex (SupportedSingular.embed A))).coconePointUniqueUpToIso (fullIsColimit A)

theorem quotient_projection (A : Set X) :
    cokernel.π (mapComplex (SupportedSingular.embed A)) ≫ (quotientIso A).hom=fullChainProjection A :=
  (cokernelIsCokernel (mapComplex (SupportedSingular.embed A))).comp_coconePointUniqueUpToIso_hom
    (fullIsColimit A) WalkingParallelPair.one

theorem original_projection (A : Set X) :
    nativeProjection (TopPair.ofSubset A) ≫ (nativeIso A).hom=(chainIso X).inv ≫ fullChainProjection A := by
  let P := TopPair.ofSubset A
  change nativeProjection P ≫ (nativeToRelative P).val ≫ (quotientIso A).hom=_
  rw [← Category.assoc,(nativeToRelative P).property]
  change ((chainIso X).inv ≫ cokernel.π (mapComplex (SupportedSingular.embed A))) ≫
    (quotientIso A).hom=(chainIso X).inv ≫ fullChainProjection A
  exact (Category.assoc _ _ _).trans
    (congrArg (fun q : complex X ⟶ fullComplex A => (chainIso X).inv ≫ q) (quotient_projection A))

private theorem descend_square {C : Type*} [Category C] {A B P Q R S T U : C}
    (p : A ⟶ P) (hp : Epi p) (q : B ⟶ Q) (a : A ⟶ R) (b : B ⟶ S)
    (r : R ⟶ T) (s : S ⟶ U) (u : P ⟶ T) (v : Q ⟶ U)
    (f : A ⟶ B) (g : P ⟶ Q) (h : R ⟶ S) (j : T ⟶ U)
    (pg : f ≫ q=p ≫ g) (ab : f ≫ b=a ≫ h) (rs : h ≫ s=r ≫ j)
    (pu : p ≫ u=a ≫ r) (qv : q ≫ v=b ≫ s) : g ≫ v=u ≫ j := by
  letI : Epi p := hp
  apply (cancel_epi p).mp
  calc
    p ≫ g ≫ v = f ≫ q ≫ v := by rw [←Category.assoc,←pg,Category.assoc]
    _ = a ≫ h ≫ s := by rw [qv,←Category.assoc,ab,Category.assoc]
    _ = p ≫ u ≫ j := by rw [rs,←Category.assoc,←pu,Category.assoc]

/-- Naturality is checked before passing to homology, using the
epimorphism from the original ambient singular chain complex. -/
theorem original_natural :
    nativeMap (pairMap f A B hA) ≫ (nativeIso B).hom=
      (nativeIso A).hom ≫ fullComplexMap f A B hA := by
  let P := TopPair.ofSubset A
  let Q := TopPair.ofSubset B
  have epi : Epi (nativeProjection P) := Cofork.IsColimit.epi
    ((LocalRelativeHomology.singularPair P).isColimitCokernelCoforkChainComplex IntObject)
  exact descend_square (C := ChainComplex IntMod ℕ)
    (A := Native X) (B := Native Y) (P := nativeRelative P) (Q := nativeRelative Q)
    (R := complex X) (S := complex Y) (T := fullComplex A) (U := fullComplex B)
    (nativeProjection P) epi (nativeProjection Q) (chainIso X).inv (chainIso Y).inv
    (fullChainProjection A) (fullChainProjection B) (nativeIso A).hom (nativeIso B).hom
    (SSet.chainComplexMap (TopCat.toSSet.map f) IntObject) (nativeMap (pairMap f A B hA))
    (mapComplex f) (fullComplexMap f A B hA) (nativeProjection_natural (pairMap f A B hA))
    (chainIso_inv_natural f) (fullProjection_natural f A B hA) (original_projection A) (original_projection B)

def originalHomologyIso (A : Set X) (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (TopPair.ofSubset A) ≅ (fullComplex A).homology k :=
  (HomologicalComplex.homologyFunctor IntMod _ k).mapIso (nativeIso A)

theorem originalHomology_natural (k : ℕ) :
    (LocalRelativeHomology.integral k).map (pairMap f A B hA) ≫ (originalHomologyIso B k).hom=
      (originalHomologyIso A k).hom ≫ homologyMap (fullComplexMap f A B hA) k := by
  let P := nativeRelative (TopPair.ofSubset A)
  let g : P ⟶ nativeRelative (TopPair.ofSubset B) := nativeMap (pairMap f A B hA)
  let u := (nativeIso A).hom
  let v := (nativeIso B).hom
  let j := fullComplexMap f A B hA
  have sq : g ≫ v=u ≫ j := original_natural f A B hA
  exact (homologyMap_comp g v k).symm.trans
    ((congrArg (fun F : P ⟶ fullComplex B => homologyMap F k) sq).trans (homologyMap_comp u j k))

/-- A homological comparison on two covering small complexes compares
the same map on the full relative quotient complexes. -/
theorem full_comparison (oU : ∀ j,IsOpen (U j)) (coverU : ∀ x,∃ j,x∈U j)
    (oV : ∀ j,IsOpen (V j)) (coverV : ∀ y,∃ j,y∈V j) (k : ℕ)
    (h : IsIso (homologyMap (smallComplexMap f A B hA U V hU) k)) :
    IsIso (homologyMap (fullComplexMap f A B hA) k) := by
  let e := smallHomologyIso U A oU coverU k
  let e' := smallHomologyIso V B oV coverV k
  letI := h
  have hn : homologyMap (smallComplexMap f A B hA U V hU) k ≫ e'.hom=
      e.hom ≫ homologyMap (fullComplexMap f A B hA) k := by
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k ≫ homologyMap _ k
    rw [← homologyMap_comp,← homologyMap_comp,inclusion_natural]
  have he : homologyMap (fullComplexMap f A B hA) k=
      e.inv ≫ homologyMap (smallComplexMap f A B hA U V hU) k ≫ e'.hom := by
    apply (cancel_epi e.hom).mp
    simpa only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] using hn.symm
  rw [he]
  infer_instance

/-- The conclusion concerns the original map of pairs, not a chosen
abstract isomorphism of the two relative homology groups. -/
theorem original_comparison (oU : ∀ j,IsOpen (U j)) (coverU : ∀ x,∃ j,x∈U j)
    (oV : ∀ j,IsOpen (V j)) (coverV : ∀ y,∃ j,y∈V j) (k : ℕ)
    (h : IsIso (homologyMap (smallComplexMap f A B hA U V hU) k)) :
    IsIso ((LocalRelativeHomology.integral k).map (pairMap f A B hA)) := by
  letI := full_comparison f A B hA U V hU oU coverU oV coverV k h
  let e := originalHomologyIso A k
  let e' := originalHomologyIso B k
  have he : (LocalRelativeHomology.integral k).map (pairMap f A B hA)=
      e.hom ≫ homologyMap (fullComplexMap f A B hA) k ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using
      originalHomology_natural f A B hA k
  rw [he]
  infer_instance

#print axioms inclusion_natural
#print axioms original_natural
#print axioms originalHomology_natural
#print axioms original_comparison

end CriticalEmbedding.Coefficients.RelativeMapNaturality

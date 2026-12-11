import CriticalEmbedding.Coefficients.RelativeCarrierResolution

/-! Horizontal faces of the actual relative carrier resolution, with
the inclusion of the first room when the first vertex is deleted. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution

open CategoryTheory HomologicalComplex Set Function
open NestedNormalFlags SingularChainComparison SingularSubdivision.Realization SingularSubdivision.SmallChains
open TwoOpenExcision (inside)
open SignedSingular
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
  {r k : ℕ}

def facetInclusion (v : Flag I (r+1)) (i : Fin (r+2)) :
    RoomAt room v ⟶ RoomAt room («omit» v i) :=
  NestedCarrierResolution.facetMap (𝟙 M) (nodes room) v i

theorem facet_good_image (v : Flag I (r+1)) (i : Fin (r+2)) :
    MapsTo (facetInclusion room v i) (localGood G room v) (localGood G room («omit» v i)) :=
  fun _ h => h

def facetFullMap (v : Flag I (r+1)) (i : Fin (r+2)) (k : ℕ) :=
  RelativeMapNaturality.fullMap (facetInclusion room v i) (localGood G room v)
    (localGood G room («omit» v i)) (facet_good_image G room v i) k

def facetPairMap (v : Flag I (r+1)) (i : Fin (r+2)) :
    TopPair.ofSubset (localGood G room v) ⟶ TopPair.ofSubset (localGood G room («omit» v i)) :=
  RelativeMapNaturality.pairMap (facetInclusion room v i) _ _ (facet_good_image G room v i)

set_option backward.isDefEq.respectTransparency false in
private theorem project_side_sum (v : Flag I (r+1))
    (q : SingularChain (NestedCarrierResolution.SheetAt (𝟙 M) (nodes room) v) k) :
    project G room r k (NestedCarrierResolution.sideSum (𝟙 M) (nodes room) v k q) =
      ∑ i : Fin (r+2), ((-1:ℤ)^i.val) •
        project G room r k (NestedCarrierResolution.attach (𝟙 M) (nodes room) («omit» v i) k
          (push (NestedCarrierResolution.facetMap (𝟙 M) (nodes room) v i) k q)) := by
  simp only [NestedCarrierResolution.sideSum, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]

theorem localInsert_horizontal (v : Flag I (r+1)) (z : RelativeSmallChains.FullGroup (localGood G room v) k) :
    horizontal G room r k (localInsert G room v k z)=
      ∑ i : Fin (r+2),((-1:ℤ)^i.val) •
        localInsert G room («omit» v i) k (facetFullMap G room v i k z) := by
  obtain ⟨q,rfl⟩ := (inside (RoomAt room v) (localGood G room v) k).mkQ_surjective z
  change horizontal G room r k (localInsert G room v k
    (RelativeSmallChains.fullProjection (localGood G room v) k q))=_
  refine (congrArg (project G room r k)
    (NestedCarrierResolution.attach_horizontal (𝟙 M) (nodes room) v q)).trans ?_
  exact project_side_sum G room v q

theorem localRelative_facet (v : Flag I (r+1)) (i : Fin (r+2)) :
    relativeMap (facetPairMap G room v i) ≫ (localRelativeIso G room («omit» v i)).hom=
      (localRelativeIso G room v).hom ≫
        RelativeMapNaturality.fullComplexMap (facetInclusion room v i) _ _ (facet_good_image G room v i) := by
  let P := TopPair.ofSubset (localGood G room v)
  let Q := TopPair.ofSubset (localGood G room («omit» v i))
  let f : P ⟶ Q := facetPairMap G room v i
  let h := RelativeMapNaturality.fullComplexMap (facetInclusion room v i) _ _ (facet_good_image G room v i)
  let x : relative P ⟶ nativeRelative P := (relativeIso P).hom
  let y : relative Q ⟶ nativeRelative Q := (relativeIso Q).hom
  let u := (RelativeSmallChains.nativeIso (localGood G room v)).hom
  let w := (RelativeSmallChains.nativeIso (localGood G room («omit» v i))).hom
  have xy : relativeMap f ≫ y=x ≫ nativeMap f := relative_natural f
  have uw : nativeMap f ≫ w=u ≫ h :=
    RelativeMapNaturality.original_natural (facetInclusion room v i) _ _ (facet_good_image G room v i)
  change relativeMap f ≫ y ≫ w=(x ≫ u) ≫ h
  exact (Category.assoc (relativeMap f) y w).symm.trans
    ((congrArg (fun z : relative P ⟶ nativeRelative Q => z ≫ w) xy).trans
      ((Category.assoc x (nativeMap f) w).trans
        ((congrArg (fun z : nativeRelative P ⟶ RelativeSmallChains.fullComplex (localGood G room («omit» v i)) =>
          x ≫ z) uw).trans (Category.assoc x u h).symm)))

theorem relativeInsert_horizontal (v : Flag I (r+1))
    (z : (relative (TopPair.ofSubset (localGood G room v))).X k) :
    horizontal G room r k (relativeInsert G room v k z)=
      ∑ i : Fin (r+2),((-1:ℤ)^i.val) •
        relativeInsert G room («omit» v i) k ((relativeMap (facetPairMap G room v i)).f k z) := by
  refine (localInsert_horizontal G room v ((localRelativeIso G room v).hom.f k z)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : RelativeSmallChains.FullGroup (localGood G room («omit» v i)) k =>
    ((-1:ℤ)^i.val) • localInsert G room («omit» v i) k x)
  exact (congrArg (fun f : relative (TopPair.ofSubset (localGood G room v)) ⟶
    RelativeSmallChains.fullComplex (localGood G room («omit» v i)) => f.f k z)
    (localRelative_facet G room v i)).symm

#print axioms facetInclusion
#print axioms facet_good_image
#print axioms facetFullMap
#print axioms facetPairMap
#print axioms localInsert_horizontal
#print axioms localRelative_facet
#print axioms relativeInsert_horizontal

end CriticalEmbedding.Coefficients.RelativeCarrierResolution

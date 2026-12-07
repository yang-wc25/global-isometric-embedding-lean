import CriticalEmbedding.Coefficients.NormalProductSuspension

/-!
# Relative cycle representatives under maps of spaces

A continuous map of two pairs of subsets sends the supported cycles in the
source to the supported cycles in the target. Under the original singular
homology comparison, its map is the postcomposition of each represented
singular simplex. This identifies the actual map of the normal line under
a nonzero dilation, including its sign.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeClassTransport

open CategoryTheory CategoryTheory.Limits Set Function
open SingularSubdivision.Realization SignedSingular TwoOpenExcision
open SingularChainComparison SupportedSingular SupportedRelativeHomology RelativeExcision
open LocalRelativeHomology
open scoped Classical

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  {U V : Set X} {U' V' : Set Y}

/-- Codomain restriction of the original continuous map to the two subspaces. -/
def restrictTo (h : MapsTo f U U') : TopCat.of U ⟶ TopCat.of U' :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,h x.property⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem restrict_embed (h : MapsTo f U U') : restrictTo f h ≫ embed U'=embed U ≫ f := rfl

theorem push_inside (h : MapsTo f U U') (k : ℕ) {c : SingularChain X k} (hc : c∈inside X U k) :
    push f k c∈inside Y U' k := by
  rw [← range_push] at hc ⊢
  obtain ⟨a,rfl⟩ := hc
  exact ⟨push (restrictTo f h) k a,by rw [push_comp,push_comp,restrict_embed]⟩

def supportedMap (h : MapsTo f U U') (k : ℕ) : inside X U k →ₗ[ℤ] inside Y U' k :=
  ((push f k).comp (inside X U k).subtype).codRestrict _ (fun c => push_inside f h k c.property)

def supportedComplexMap (h : MapsTo f U U') : subComplex U ⟶ subComplex U' :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (supportedMap f h k)) (fun k => by
    rw [subComplex_d,subComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact (push_differential f c.val).symm)

theorem supported_square (h : MapsTo f U U') :
    mapComplex (restrictTo f h) ≫ (supportedIso U').hom=(supportedIso U).hom ≫ supportedComplexMap f h := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change push (embed U') k (push (restrictTo f h) k c)=push f k (push (embed U) k c)
  let z : SingularChain (TopCat.of U) k := c
  exact (push_comp (restrictTo f h) (embed U') z).trans (push_comp (embed U) f z).symm

def quotientMap (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) :
    RelativeGroup U V k →ₗ[ℤ] RelativeGroup U' V' k :=
  (dropped U V k).mapQ _ (supportedMap f hU k) (fun _ hc => push_inside f hV k hc)

def quotientChainMap (hU : MapsTo f U U') (hV : MapsTo f V V') :
    quotientComplex U V ⟶ quotientComplex U' V' :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (quotientMap f hU hV k)) (fun k => by
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨c,rfl⟩ := (dropped U V (k+1)).mkQ_surjective q
    apply congrArg ((dropped U' V' k).mkQ)
    apply Subtype.ext
    exact (push_differential f c.val).symm)

theorem projection_square (hU : MapsTo f U U') (hV : MapsTo f V V') :
    supportedComplexMap f hU ≫ quotientProjection U' V'=quotientProjection U V ≫ quotientChainMap f hU hV := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

def restrictedPair (a : V⊆U) (b : V'⊆U') (hU : MapsTo f U U') (hV : MapsTo f V V') :
    actualPair a ⟶ actualPair b :=
  TopPair.ofHom (restrictTo f hU) (restrictTo f hV) rfl

/-- The square commutes already in the category of chain complexes.
The epimorphism used for cancellation is the cokernel projection from
the original singular chain complex. -/
theorem original_square (a : V⊆U) (b : V'⊆U') (hU : MapsTo f U U') (hV : MapsTo f V V') :
    SSetPair.chainComplexMap (singularPairMap (restrictedPair f a b hU hV)) IntObject ≫
      (actualRelativeIso b).hom=(actualRelativeIso a).hom ≫ quotientChainMap f hU hV := by
  let F : Native (TopCat.of U) ⟶ Native (TopCat.of U') :=
    SSet.chainComplexMap (TopCat.toSSet.map (restrictTo f hU)) IntObject
  let G : nativeRelative (actualPair a) ⟶ nativeRelative (actualPair b) := nativeMap (restrictedPair f a b hU hV)
  letI : Epi (originalProjection a) := Cofork.IsColimit.epi
    ((singularPair (actualPair a)).isColimitCokernelCoforkChainComplex IntObject)
  have h : F ≫ originalProjection b=originalProjection a ≫ G :=
    nativeProjection_natural (restrictedPair f a b hU hV)
  apply (cancel_epi (originalProjection a)).mp
  change originalProjection a ≫ G ≫ _=originalProjection a ≫ (actualRelativeIso a).hom ≫ _
  calc
    _ = F ≫ originalProjection b ≫ (actualRelativeIso b).hom := by rw [← Category.assoc,← h,Category.assoc]
    _ = (chainIso (TopCat.of U)).inv ≫ mapComplex (restrictTo f hU) ≫
        (supportedIso U').hom ≫ quotientProjection U' V' := by
      rw [original_projection,← Category.assoc]
      dsimp [F]
      rw [chainIso_inv_natural,Category.assoc]
    _ = (chainIso (TopCat.of U)).inv ≫ (supportedIso U).hom ≫ quotientProjection U V ≫ quotientChainMap f hU hV := by
      rw [← Category.assoc (mapComplex _),supported_square,Category.assoc,projection_square]
    _ = _ := by rw [← Category.assoc (originalProjection a),original_projection]; simp only [Category.assoc]

theorem outgoing_push (k : ℕ) (c : SingularChain X k) :
    outgoing Y k (push f k c)=push f (k-1) (outgoing X k c) := by
  cases k with
  | zero => simp [outgoing]
  | succ k => exact (push_differential f c).symm

def cyclePush (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) :
    cycles X U V k →ₗ[ℤ] cycles Y U' V' k :=
  ((push f k).comp (cycles X U V k).subtype).codRestrict _ (fun c =>
    ⟨push_inside f hU k c.property.1,by
      change outgoing Y k (push f k c.val)∈inside Y V' (k-1)
      rw [outgoing_push]
      exact push_inside f hV _ c.property.2⟩)

/-- Normalized short-complex map in the same degree on both original
spaces. Its middle component acts by the original postcomposition. -/
def shortMap (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) :
    short U V k ⟶ short U' V' k :=
  (atDegree U V k).inv ≫ (HomologicalComplex.shortComplexFunctor IntMod _ k).map
    (quotientChainMap f hU hV) ≫ (atDegree U' V' k).hom

theorem short_square (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) :
    HomologicalComplex.homologyMap (quotientChainMap f hU hV) k ≫ (actualShortIso U' V' k).hom=
      (actualShortIso U V k).hom ≫ ShortComplex.homologyMap (shortMap f hU hV k) := by
  rw [actualShort_hom,actualShort_hom]
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
  rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
  simp [shortMap]

theorem short_cycle (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) (c : cycles X U V k) :
    ShortComplex.homologyMap (shortMap f hU hV k) ((classIso U V k).hom ((cycleBoundaries X U V k).mkQ c))=
      (classIso U' V' k).hom ((cycleBoundaries Y U' V' k).mkQ (cyclePush f hU hV k c)) := by
  rw [classIso_mk,classIso_mk]
  let x : (short U V k).g.hom.ker := cycleMap U V k c
  let y : (short U' V' k).g.hom.ker := cycleMap U' V' k (cyclePush f hU hV k c)
  calc
    _ = ShortComplex.homologyMap (shortMap f hU hV k) (represented (short U V k) x) :=
      congrArg (ShortComplex.homologyMap (shortMap f hU hV k)) (represented_quotient (short U V k) x).symm
    _ = represented (short U' V' k) y := represented_natural _ x y rfl
    _ = _ := represented_quotient (short U' V' k) y

def uptoShort (a : V⊆U) (k : ℕ) : (integral k).obj (actualPair a) ≅ (short U V k).homology :=
  actualHomologyIso a k ≪≫ actualShortIso U V k

theorem upto_square (a : V⊆U) (b : V'⊆U') (hU : MapsTo f U U') (hV : MapsTo f V V') (k : ℕ) :
    (integral k).map (restrictedPair f a b hU hV) ≫ (uptoShort b k).hom=
      (uptoShort a k).hom ≫ ShortComplex.homologyMap (shortMap f hU hV k) := by
  let G := (integral k).map (restrictedPair f a b hU hV)
  let Q := quotientChainMap f hU hV
  have hn : G ≫ (actualHomologyIso b k).hom=
      (actualHomologyIso a k).hom ≫ HomologicalComplex.homologyMap Q k := by
    change HomologicalComplex.homologyMap (nativeMap (restrictedPair f a b hU hV)) k ≫
        HomologicalComplex.homologyMap (actualRelativeIso b).hom k =
      HomologicalComplex.homologyMap (actualRelativeIso a).hom k ≫
        HomologicalComplex.homologyMap (quotientChainMap f hU hV) k
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun q : nativeRelative (actualPair a) ⟶ quotientComplex U' V' =>
      HomologicalComplex.homologyMap q k) (original_square f a b hU hV)
  change G ≫ (actualHomologyIso b k).hom ≫ (actualShortIso U' V' k).hom=_
  rw [← Category.assoc,hn,Category.assoc,short_square]
  simp only [uptoShort,Iso.trans_hom,Category.assoc]

def originalClass (a : V⊆U) (k : ℕ) (c : cycles X U V k) : (integral k).obj (actualPair a) :=
  (nativeClassIso a k).inv ((cycleBoundaries X U V k).mkQ c)

theorem originalClass_short (a : V⊆U) (k : ℕ) (c : cycles X U V k) :
    (uptoShort a k).hom (originalClass a k c)=(classIso U V k).hom ((cycleBoundaries X U V k).mkQ c) := by
  have h : (nativeClassIso a k).inv ≫ (uptoShort a k).hom=(classIso U V k).hom := by
    simp [nativeClassIso,uptoShort]
  exact congrArg (fun g : ModuleCat.of ℤ (Group X U V k) ⟶ (short U V k).homology =>
    g ((cycleBoundaries X U V k).mkQ c)) h

theorem originalClass_surjective (a : V⊆U) (k : ℕ) : Surjective (originalClass a k) := by
  intro x
  let e := nativeClassIso a k
  obtain ⟨c,hc⟩ := (cycleBoundaries X U V k).mkQ_surjective (e.hom x)
  refine ⟨c,?_⟩
  change e.inv ((cycleBoundaries X U V k).mkQ c)=x
  rw [hc]
  exact congrArg (fun g : (integral k).obj (actualPair a) ⟶ (integral k).obj (actualPair a) => g x) e.hom_inv_id

/-- The induced map on original relative singular homology carries each
represented cycle to the class obtained by postcomposing every simplex.
All sets and both spaces may change. -/
theorem originalClass_map (a : V⊆U) (b : V'⊆U') (hU : MapsTo f U U') (hV : MapsTo f V V')
    (k : ℕ) (c : cycles X U V k) :
    (integral k).map (restrictedPair f a b hU hV) (originalClass a k c)=
      originalClass b k (cyclePush f hU hV k c) := by
  apply (ModuleCat.mono_iff_injective (uptoShort b k).hom).mp inferInstance
  have h := congrArg (fun g : (integral k).obj (actualPair a) ⟶ (short U' V' k).homology =>
    g (originalClass a k c)) (upto_square f a b hU hV k)
  change (uptoShort b k).hom ((integral k).map (restrictedPair f a b hU hV) (originalClass a k c)) =
    ShortComplex.homologyMap (shortMap f hU hV k) ((uptoShort a k).hom (originalClass a k c)) at h
  rw [h,originalClass_short,originalClass_short,short_cycle]

section Line

open NormalLineGenerator

def lineClass (c : cycles Line univ Removed 1) : (integral 1).obj (normalPair ℝ) :=
  ((integral 1).mapIso (univPairIso Removed)).hom (originalClass (subset_univ Removed) 1 c)

theorem lineClass_surjective : Surjective lineClass := by
  intro x
  let e := (integral 1).mapIso (univPairIso Removed)
  obtain ⟨c,h⟩ := originalClass_surjective (subset_univ Removed) 1 (e.inv x)
  refine ⟨c,?_⟩
  change e.hom (originalClass (subset_univ Removed) 1 c)=x
  rw [h]
  exact congrArg (fun g : (integral 1).obj (normalPair ℝ) ⟶ (integral 1).obj (normalPair ℝ) => g x) e.inv_hom_id

theorem lineClass_reading (c : cycles Line univ Removed 1) :
    normalLineIntegral.hom (lineClass c)=reading c := by
  let a := subset_univ Removed
  let e := (integral 1).mapIso (univPairIso Removed)
  have eq : (nativeClassIso a 1).inv ≫ e.hom ≫ normalLineIntegral.hom=degreeEquiv.toModuleIso.hom := by
    change (nativeClassIso a 1).inv ≫ e.hom ≫ e.inv ≫
      (nativeClassIso a 1).hom ≫ degreeEquiv.toModuleIso.hom = _
    rw [Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]
  exact congrArg (fun g : ModuleCat.of ℤ (Group Line univ Removed 1) ⟶ IntObject =>
    g ((cycleBoundaries Line univ Removed 1).mkQ c)) eq

theorem scalar_apply (A : ℝ ≃L[ℝ] ℝ) (x : ℝ) : A x=A 1*x := by
  calc
    A x = A (x • (1:ℝ)) := by simp
    _ = x • A 1 := A.map_smul x 1
    _ = A 1*x := mul_comm _ _

theorem scalar_ne_zero (A : ℝ ≃L[ℝ] ℝ) : A 1≠0 :=
  fun e => one_ne_zero (A.injective (e.trans (map_zero A).symm))

def preservesLine (A : ℝ ≃L[ℝ] ℝ) : MapsTo (dilation (A 1)) (univ : Set Line) univ :=
  fun _ _ => mem_univ _

def preservesPuncture (A : ℝ ≃L[ℝ] ℝ) : MapsTo (dilation (A 1)) Removed Removed :=
  fun _ hx => mul_ne_zero (scalar_ne_zero A) hx

theorem line_square (A : ℝ ≃L[ℝ] ℝ) :
    restrictedPair (dilation (A 1)) (subset_univ Removed) (subset_univ Removed) (preservesLine A) (preservesPuncture A) ≫
      (univPairIso Removed).hom=(univPairIso Removed).hom ≫ normalLinear A := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro x
    exact Subtype.ext (scalar_apply A x.val).symm
  · apply TopCat.ext
    intro x
    exact (scalar_apply A x.val).symm

theorem linear_lineClass (A : ℝ ≃L[ℝ] ℝ) (c : cycles Line univ Removed 1) :
    (integral 1).map (normalLinear A) (lineClass c)=
      lineClass (cyclePush (dilation (A 1)) (preservesLine A) (preservesPuncture A) 1 c) := by
  let e := univPairIso Removed
  let a := subset_univ Removed
  let g := restrictedPair (dilation (A 1)) a a (preservesLine A) (preservesPuncture A)
  have sq : (integral 1).map e.hom ≫ (integral 1).map (normalLinear A)=
      (integral 1).map g ≫ (integral 1).map e.hom := by
    exact ((integral 1).map_comp e.hom (normalLinear A)).symm.trans
      ((congrArg (fun q : actualPair a ⟶ normalPair ℝ => (integral 1).map q)
        (line_square A).symm).trans ((integral 1).map_comp g e.hom))
  have eq := congrArg (fun k : (integral 1).obj (actualPair a) ⟶ (integral 1).obj (normalPair ℝ) =>
    k (originalClass a 1 c)) sq
  change (integral 1).map (normalLinear A) (lineClass c)=
    (integral 1).map e.hom ((integral 1).map g (originalClass a 1 c)) at eq
  rw [eq,originalClass_map] <;> rfl

/-- The map of original relative homology under a linear isomorphism of
the real line multiplies each integral class by the sign of its scalar. -/
theorem line_action (A : ℝ ≃L[ℝ] ℝ) (x : (integral 1).obj (normalPair ℝ)) :
    normalLineIntegral.hom ((integral 1).map (normalLinear A) x)=
      IncidenceOrientation.sign (A 1)*normalLineIntegral.hom x := by
  obtain ⟨c,rfl⟩ := lineClass_surjective x
  rw [linear_lineClass,lineClass_reading,lineClass_reading]
  exact signed_reading (A 1) (scalar_ne_zero A) c

end Line

#print axioms original_square
#print axioms originalClass_map
#print axioms lineClass_surjective
#print axioms line_action

end CriticalEmbedding.Coefficients.RelativeClassTransport

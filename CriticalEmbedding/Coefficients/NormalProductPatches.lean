import CriticalEmbedding.Coefficients.NormalHomologyDegrees

/-!
# Relative local groups on actual normal product patches

The projection of the product of a contractible patch with a topological
pair is an isomorphism on original relative singular homology. This follows
from the absolute equivalences on its two spaces and the long exact
sequence of the pair. It applies equally to the whole normal space and to
any positive-radius disk. A family of fiber maps is read in a single
fiber, even if it varies over the patch.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalProductPatches

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function
open LocalRelativeHomology NormalDisk SingularChainComparison
open scoped Classical Topology

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- A morphism of genuine pairs inducing absolute isomorphisms on
each of the original spaces gives relative isomorphisms in every
degree. The conclusion follows in the abelian coefficient category. -/
theorem components_isIso {X Y : TopPair.{w}} (f : X ⟶ Y) (R : C)
    (ambient : ∀ k,IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R k))
    (sub : ∀ k,IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R k)) (k : ℕ) :
    IsIso ((relative R k).map f) := by
  let P := singularPair X
  let Q := singularPair Y
  let m := chainTripleMap (singularPairMap f) R
  have old (j : ℕ) : IsIso (HomologicalComplex.homologyMap m.τ₁ j) := sub j
  have whole (j : ℕ) : IsIso (HomologicalComplex.homologyMap m.τ₂ j) := ambient j
  exact HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ m
    (P.shortExact_chainComplexShortComplex R) (Q.shortExact_chainComplexShortComplex R) k
    (by letI := old k; infer_instance) (whole k) (fun j _ => old j)
    (fun j _ => by letI := whole j; infer_instance)

def absoluteIso {X Y : TopCat.{w}} (p : X ⟶ Y) (i : Y ⟶ X) (left : i ≫ p=𝟙 Y)
    (right : TopCat.Homotopy (p ≫ i) (𝟙 X)) (R : C) (k : ℕ) :
    (TopCat.toSSet.obj X).homology R k ≅ (TopCat.toSSet.obj Y).homology R k := by
  let H := (singularHomologyFunctor C k).obj R
  change H.obj X ≅ H.obj Y
  exact {
    hom := H.map p
    inv := H.map i
    hom_inv_id := by rw [← H.map_comp,← H.map_id]; exact right.congr_homologyMap_singularChainComplexFunctor R k
    inv_hom_id := by rw [← H.map_comp,left,H.map_id] }

/-- A deformation retraction on the two components supplies the
isomorphism of the actual original relative groups. -/
def pairIso {X Y : TopPair.{w}} (p : X ⟶ Y) (i : Y ⟶ X) (left : i ≫ p=𝟙 Y)
    (right : TopPair.Homotopy (p ≫ i) (𝟙 X)) (R : C) (k : ℕ) :
    (relative R k).obj X ≅ (relative R k).obj Y := by
  have la : TopPair.Hom.fst i ≫ TopPair.Hom.fst p=𝟙 Y.fst :=
    congrArg (fun h : Y ⟶ Y => TopPair.Hom.fst h) left
  have ls : TopPair.Hom.snd i ≫ TopPair.Hom.snd p=𝟙 Y.snd :=
    congrArg (fun h : Y ⟶ Y => TopPair.Hom.snd h) left
  let E₁ (j : ℕ) := absoluteIso (TopPair.Hom.fst p) (TopPair.Hom.fst i) la right.fst R j
  let E₂ (j : ℕ) := absoluteIso (TopPair.Hom.snd p) (TopPair.Hom.snd i) ls right.snd R j
  letI : IsIso ((relative R k).map p) := components_isIso p R
    (fun j => (show IsIso (E₁ j).hom from inferInstance))
    (fun j => (show IsIso (E₂ j).hom from inferInstance)) k
  exact asIso ((relative R k).map p)

theorem pairIso_inv {X Y : TopPair.{w}} (p : X ⟶ Y) (i : Y ⟶ X) (left : i ≫ p=𝟙 Y)
    (right : TopPair.Homotopy (p ≫ i) (𝟙 X)) (R : C) (k : ℕ) :
    (pairIso p i left right R k).inv=(relative R k).map i := by
  apply (cancel_mono (pairIso p i left right R k).hom).mp
  rw [Iso.inv_hom_id]
  change 𝟙 _=(relative R k).map i ≫ (relative R k).map p
  rw [← (relative R k).map_comp,left,(relative R k).map_id]

variable (B : TopCat.{w}) {X : TopCat.{w}} (U : Set X)

def tube : TopPair.{w} := TopPair.ofSubset (X := TopCat.of (B×X)) {p | p.2∈U}

def projection : tube B U ⟶ TopPair.ofSubset U :=
  TopPair.ofHom (TopCat.ofHom ⟨Prod.snd,continuous_snd⟩)
    (TopCat.ofHom ⟨fun p => ⟨p.val.2,p.property⟩,(continuous_snd.comp continuous_subtype_val).subtype_mk _⟩) rfl

def insertion (b : B) : TopPair.ofSubset U ⟶ tube B U :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x => (b,x),continuous_const.prodMk continuous_id⟩)
    (TopCat.ofHom ⟨fun x => ⟨(b,x.val),x.property⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩) rfl

theorem insert_project (b : B) : insertion B U b ≫ projection B U=𝟙 (TopPair.ofSubset U) := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

def baseSlide (b : B) (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B)) :
    TopPair.Homotopy (projection B U ≫ insertion B U b) (𝟙 (tube B U)) where
  fst :=
    { toFun := fun p => (H (p.1,p.2.1),p.2.2)
      continuous_toFun := (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
      map_zero_left := fun x => Prod.ext (H.map_zero_left x.1) rfl
      map_one_left := fun x => Prod.ext (H.map_one_left x.1) rfl }
  snd :=
    { toFun := fun p => ⟨(H (p.1,p.2.val.1),p.2.val.2),p.2.property⟩
      continuous_toFun := by
        have hv : Continuous (fun p : unitInterval × {z : B×X | z.2∈U} => p.2.val) :=
          continuous_subtype_val.comp continuous_snd
        exact ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp hv))).prodMk (continuous_snd.comp hv)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (Prod.ext (H.map_zero_left x.val.1) rfl)
      map_one_left := fun x => Subtype.ext (Prod.ext (H.map_one_left x.val.1) rfl) }
  w := by apply TopCat.ext; intro x; rfl

def tubeIso (b : B) (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B)) (R : C) (k : ℕ) :
    (relative R k).obj (tube B U) ≅ (relative R k).obj (TopPair.ofSubset U) :=
  pairIso (projection B U) (insertion B U b) (insert_project B U b) (baseSlide B U b H) R k

theorem tubeIso_inv (b : B) (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B)) (R : C) (k : ℕ) :
    (tubeIso B U b H R k).inv=(relative R k).map (insertion B U b) :=
  pairIso_inv _ _ _ _ _ _

section Convex

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (Z : Set V) (hZ : Convex ℝ Z) (a : Z)

/-- Linear contraction in the actual convex base patch. -/
def convexPatch : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const Z a)) (𝟙 (TopCat.of Z)) where
  toFun p := ⟨(1-(p.1:ℝ)) • a.val+(p.1:ℝ) • p.2.val,
    hZ a.property p.2.property (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  continuous_toFun := by
    have hs : Continuous (fun p : unitInterval × Z => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hs).smul continuous_const).add (hs.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left := fun x => Subtype.ext (by change (1-(0:ℝ)) • a.val+(0:ℝ) • x.val=a.val; simp)
  map_one_left := fun x => Subtype.ext (by change (1-(1:ℝ)) • a.val+(1:ℝ) • x.val=x.val; simp)

def convexTubeIso (R : C) (k : ℕ) :
    (relative R k).obj (tube (TopCat.of Z) U) ≅ (relative R k).obj (TopPair.ofSubset U) :=
  tubeIso _ U a (convexPatch Z hZ a) R k

end Convex

section Families

variable {D Y : TopCat.{w}} (V : Set Y)
  (base : C(B,D)) (value : C(B×X,Y)) (preserve : ∀ b x,x∈U → value (b,x)∈V)

/-- The actual total map can vary in the base and in the normal variable. -/
def family : tube B U ⟶ tube D V :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p => (base p.1,value p),(base.continuous.comp continuous_fst).prodMk value.continuous⟩)
    (TopCat.ofHom ⟨fun x => ⟨(base x.val.1,value x.val),preserve _ _ x.property⟩,
      (((base.continuous.comp continuous_fst).prodMk value.continuous).comp continuous_subtype_val).subtype_mk _⟩) rfl

def fiber (b : B) : TopPair.ofSubset U ⟶ TopPair.ofSubset V :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x => value (b,x),value.continuous.comp (continuous_const.prodMk continuous_id)⟩)
    (TopCat.ofHom ⟨fun x => ⟨value (b,x.val),preserve _ _ x.property⟩,
      (value.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩) rfl

theorem actual_fiber (b : B) :
    insertion B U b ≫ family B U V base value preserve ≫ projection D V=fiber B U V value preserve b := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

/-- Reading the varying map on the patch relative groups returns the
map on the original normal fiber at the source contraction point. -/
theorem family_on_patch (b : B) (d : D)
    (hb : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B))
    (hd : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const D d)) (𝟙 D)) (R : C) (k : ℕ) :
    (tubeIso B U b hb R k).inv ≫ (relative R k).map (family B U V base value preserve) ≫
      (tubeIso D V d hd R k).hom=(relative R k).map (fiber B U V value preserve b) := by
  rw [tubeIso_inv]
  change (relative R k).map _ ≫ (relative R k).map _ ≫ (relative R k).map _=_
  rw [← Functor.map_comp,← Functor.map_comp,actual_fiber]

end Families

end CriticalEmbedding.Coefficients.NormalProductPatches

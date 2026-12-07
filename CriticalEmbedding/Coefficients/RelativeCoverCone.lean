import CriticalEmbedding.Coefficients.RelativeCoverSequence
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Gluing actual relative chain maps by their overlap homotopy

The homotopy cofiber of the overlap injection computes the original
relative small-chain complex. Surjectivity is proved by lifting each
cycle and correcting its boundary in the overlap. Injectivity is proved
by lifting a given filling and correcting its two cone coordinates.
Thus a genuine overlap homotopy glues the local maps on original homology.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeCoverCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularChainComparison IntegralHomologyComparison

section Coordinates

variable {K L M : ChainComplex IntMod ℕ} (f : K ⟶ L)

abbrev Cone := homotopyCofiber f

def first (k : ℕ) : (Cone f).X (k+1) →ₗ[ℤ] K.X k :=
  (homotopyCofiber.fstX f (k+1) k rfl).hom

def second (k : ℕ) : (Cone f).X k →ₗ[ℤ] L.X k :=
  (homotopyCofiber.sndX f k).hom

def putFirst (k : ℕ) : K.X k →ₗ[ℤ] (Cone f).X (k+1) :=
  (homotopyCofiber.inlX f k (k+1) rfl).hom

def putSecond (k : ℕ) : L.X k →ₗ[ℤ] (Cone f).X k :=
  (homotopyCofiber.inrX f k).hom

@[simp] theorem first_putFirst (k : ℕ) (a : K.X k) : first f k (putFirst f k a)=a :=
  congrArg (fun g : K.X k ⟶ K.X k => g a) (homotopyCofiber.inlX_fstX f k (k+1) rfl)

@[simp] theorem second_putFirst (k : ℕ) (a : K.X k) : second f (k+1) (putFirst f k a)=0 :=
  congrArg (fun g : K.X k ⟶ L.X (k+1) => g a) (homotopyCofiber.inlX_sndX f k (k+1) rfl)

@[simp] theorem first_putSecond (k : ℕ) (b : L.X (k+1)) : first f k (putSecond f (k+1) b)=0 :=
  congrArg (fun g : L.X (k+1) ⟶ K.X k => g b) (homotopyCofiber.inrX_fstX f (k+1) k rfl)

@[simp] theorem second_putSecond (k : ℕ) (b : L.X k) : second f k (putSecond f k b)=b :=
  congrArg (fun g : L.X k ⟶ L.X k => g b) (homotopyCofiber.inrX_sndX f k)

theorem no_out_zero : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
  intro h
  change (ComplexShape.down ℕ).next 0+1=0 at h
  omega

theorem split_zero (x : (Cone f).X 0) : putSecond f 0 (second f 0 x)=x :=
  congrArg (fun g : (Cone f).X 0 ⟶ (Cone f).X 0 => g x)
    (homotopyCofiber.sndX_inrX f 0 no_out_zero)

theorem split_succ (k : ℕ) (x : (Cone f).X (k+1)) :
    putFirst f k (first f k x)+putSecond f (k+1) (second f (k+1) x)=x := by
  have h : homotopyCofiber.fstX f (k+1) k rfl ≫ homotopyCofiber.inlX f k (k+1) rfl+
      homotopyCofiber.sndX f (k+1) ≫ homotopyCofiber.inrX f (k+1)=𝟙 _ := by
    apply homotopyCofiber.ext_to_X f (k+1) k rfl
    · rw [Preadditive.add_comp,Category.id_comp,Category.assoc,Category.assoc,
        homotopyCofiber.inlX_fstX f k (k+1) rfl,
        homotopyCofiber.inrX_fstX f (k+1) k rfl,Category.comp_id,comp_zero,add_zero]
    · rw [Preadditive.add_comp,Category.id_comp,Category.assoc,Category.assoc,
        homotopyCofiber.inlX_sndX f k (k+1) rfl,
        homotopyCofiber.inrX_sndX f (k+1),comp_zero,Category.comp_id,zero_add]
  exact congrArg (fun g : (Cone f).X (k+1) ⟶ (Cone f).X (k+1) => g x) h

theorem ext_zero {x y : (Cone f).X 0} (h : second f 0 x=second f 0 y) : x=y := by
  rw [← split_zero f x,← split_zero f y,h]

theorem ext_succ (k : ℕ) {x y : (Cone f).X (k+1)}
    (h₁ : first f k x=first f k y) (h₂ : second f (k+1) x=second f (k+1) y) : x=y := by
  rw [← split_succ f k x,← split_succ f k y,h₁,h₂]

theorem first_boundary (k : ℕ) (x : (Cone f).X (k+2)) :
    first f k ((Cone f).d (k+2) (k+1) x)= -K.d (k+1) k (first f (k+1) x) :=
  congrArg (fun g : (Cone f).X (k+2) ⟶ K.X k => g x)
    (homotopyCofiber.d_fstX f (k+2) (k+1) k rfl rfl)

theorem second_boundary (k : ℕ) (x : (Cone f).X (k+1)) :
    second f k ((Cone f).d (k+1) k x)=f.f k (first f k x)+L.d (k+1) k (second f (k+1) x) :=
  congrArg (fun g : (Cone f).X (k+1) ⟶ L.X k => g x)
    (homotopyCofiber.d_sndX f (k+1) k rfl)

theorem boundary_putSecond (k : ℕ) (b : L.X (k+1)) :
    (Cone f).d (k+1) k (putSecond f (k+1) b)=putSecond f k (L.d (k+1) k b) :=
  congrArg (fun g : L.X (k+1) ⟶ (Cone f).X k => g b)
    (homotopyCofiber.inrX_d f (k+1) k)

theorem boundary_putFirst_zero (a : K.X 0) :
    (Cone f).d 1 0 (putFirst f 0 a)=putSecond f 0 (f.f 0 a) :=
  congrArg (fun g : K.X 0 ⟶ (Cone f).X 0 => g a)
    (homotopyCofiber.inlX_d' f 1 0 rfl no_out_zero)

theorem boundary_putFirst_succ (k : ℕ) (a : K.X (k+1)) :
    (Cone f).d (k+2) (k+1) (putFirst f (k+1) a)=
      -putFirst f k (K.d (k+1) k a)+putSecond f (k+1) (f.f (k+1) a) :=
  congrArg (fun g : K.X (k+1) ⟶ (Cone f).X (k+1) => g a)
    (homotopyCofiber.inlX_d f (k+2) (k+1) k rfl rfl)

theorem map_boundary (i j : ℕ) (a : K.X i) :
    L.d i j (f.f i a)=f.f j (K.d i j a) :=
  congrArg (fun g : K.X i ⟶ L.X j => g a) (f.comm i j)

theorem boundary_squared (K : ChainComplex IntMod ℕ) (i j k : ℕ) (a : K.X i) :
    K.d j k (K.d i j a)=0 :=
  congrArg (fun g : K.X i ⟶ K.X k => g a) (K.d_comp_d i j k)

variable (g : L ⟶ M) (zero : f ≫ g=0)

def collapse : Cone f ⟶ M := homotopyCofiber.desc f g (_root_.Homotopy.ofEq zero)

theorem collapse_apply (k : ℕ) (x : (Cone f).X k) :
    (collapse f g zero).f k x=g.f k (second f k x) := by
  have eq : (collapse f g zero).f k=homotopyCofiber.sndX f k ≫ g.f k := by
    cases k with
    | zero => exact homotopyCofiber.desc_f' f g (_root_.Homotopy.ofEq zero) 0 no_out_zero
    | succ k =>
      rw [collapse,homotopyCofiber.desc_f f g (_root_.Homotopy.ofEq zero) (k+1) k rfl]
      simp only [_root_.Homotopy.ofEq_hom]
      change homotopyCofiber.fstX f (k+1) k rfl ≫ (0 : K.X k ⟶ M.X (k+1))+
        homotopyCofiber.sndX f (k+1) ≫ g.f (k+1)= _
      rw [comp_zero,zero_add]
  exact congrArg (fun h : (Cone f).X k ⟶ M.X k => h x) eq

theorem collapse_left (k : ℕ) (a : K.X k) : (collapse f g zero).f (k+1) (putFirst f k a)=0 := by
  rw [collapse_apply,second_putFirst,map_zero]

theorem collapse_right (k : ℕ) (b : L.X k) : (collapse f g zero).f k (putSecond f k b)=g.f k b := by
  rw [collapse_apply,second_putSecond]

theorem inr_collapse : homotopyCofiber.inr f ≫ collapse f g zero=g :=
  homotopyCofiber.inr_desc f g (_root_.Homotopy.ofEq zero)

variable (exactAt : ∀ k,Function.Exact (f.f k) (g.f k))
  (injective : ∀ k,Injective (f.f k)) (surjective : ∀ k,Surjective (g.f k))

include exactAt injective surjective in
/-- Correct a lift of the supplied original cycle by one actual
overlap chain. Degree zero has no artificial incoming overlap term. -/
theorem lift_cycle (k : ℕ) (y : M.X k) (closed : M.d k (k-1) y=0) :
    ∃ x : (Cone f).X k,(Cone f).d k (k-1) x=0 ∧ (collapse f g zero).f k x=y := by
  obtain ⟨b,hb⟩ := surjective k y
  cases k with
  | zero =>
    refine ⟨putSecond f 0 b,?_,?_⟩
    · rw [(Cone f).shape 0 0 (by decide)]
      rfl
    · rw [collapse_right,hb]
  | succ k =>
    have kernel : g.f k (L.d (k+1) k b)=0 := by
      rw [← map_boundary g,hb]
      exact closed
    obtain ⟨a,ha⟩ := (exactAt k (L.d (k+1) k b)).mp kernel
    refine ⟨putSecond f (k+1) b-putFirst f k a,?_,?_⟩
    · change (Cone f).d (k+1) k (putSecond f (k+1) b-putFirst f k a)=0
      cases k with
      | zero => rw [map_sub,boundary_putSecond,boundary_putFirst_zero,ha,sub_self]
      | succ k =>
        have da : K.d (k+1) k a=0 := by
          apply injective k
          rw [map_zero,← map_boundary f,ha,boundary_squared]
        rw [map_sub,boundary_putSecond,boundary_putFirst_succ,da,map_zero,neg_zero,zero_add,ha,sub_self]
    · rw [map_sub,collapse_right,collapse_left,sub_zero,hb]

include exactAt injective surjective in
/-- A filling of the image is lifted first; exactness supplies the
remaining overlap coordinate. The cycle equation fixes its derivative. -/
theorem lift_filling (k : ℕ) (x : (Cone f).X k) (closed : (Cone f).d k (k-1) x=0)
    (w : M.X (k+1)) (dw : M.d (k+1) k w=(collapse f g zero).f k x) :
    ∃ z : (Cone f).X (k+1),(Cone f).d (k+1) k z=x := by
  obtain ⟨b,hb⟩ := surjective (k+1) w
  have kernel : g.f k (second f k x-L.d (k+1) k b)=0 := by
    rw [map_sub,← map_boundary g,hb,dw,collapse_apply,sub_self]
  obtain ⟨a,ha⟩ := (exactAt k (second f k x-L.d (k+1) k b)).mp kernel
  let z := putFirst f k a+putSecond f (k+1) b
  have hs : second f k ((Cone f).d (k+1) k z)=second f k x := by
    rw [second_boundary]
    simp only [z,map_add,first_putFirst,first_putSecond,second_putFirst,second_putSecond,add_zero,zero_add]
    rw [ha,sub_add_cancel]
  refine ⟨z,?_⟩
  cases k with
  | zero => exact ext_zero f hs
  | succ k =>
    apply ext_succ f k _ hs
    rw [first_boundary]
    simp only [z,map_add,first_putFirst,first_putSecond,add_zero]
    apply injective k
    have hc : f.f k (first f k x)+L.d (k+1) k (second f (k+1) x)=0 := by
      rw [← second_boundary]
      have closed₀ : (Cone f).d (k+1) k x=0 := closed
      exact (congrArg (second f k) closed₀).trans (map_zero _)
    have hd : f.f k (K.d (k+1) k a)=L.d (k+1) k (second f (k+1) x) := by
      rw [← map_boundary f,ha,map_sub,boundary_squared,sub_zero]
    rw [map_neg,hd]
    calc
      -L.d (k+1) k (second f (k+1) x)=
          (f.f k (first f k x)+L.d (k+1) k (second f (k+1) x))-
            L.d (k+1) k (second f (k+1) x) := by rw [hc,zero_sub]
      _ = f.f k (first f k x) := add_sub_cancel_right _ _

include exactAt injective surjective in
/-- This is the library homology map of the actual collapse, in every
degree, proved by genuine representatives and genuine fillings. -/
theorem collapse_homology (k : ℕ) : IsIso (homologyMap (collapse f g zero) k) := by
  apply chain_isIso
  apply isIso_of_representatives_and_fillings
  · intro y
    let y₀ : M.X k := y.val
    obtain ⟨x,hx,eq⟩ := lift_cycle f g zero exactAt injective surjective k y₀ y.property
    refine ⟨⟨x,hx⟩,0,?_⟩
    change M.d (k+1) k 0=y₀-(collapse f g zero).f k x
    rw [map_zero,eq,sub_self]
  · intro x hx
    obtain ⟨w,dw⟩ := hx
    exact lift_filling f g zero exactAt injective surjective k x.val x.property w dw

end Coordinates

section OriginalCover

open RelativeCoverSequence TwoOpenExcision SupportedSingular

variable {X : TopCat.{0}} (U V A : Set X)

abbrev coverCone := Cone (overlapComplex U V A)

def toSmall : coverCone U V A ⟶ RelativeSmallChains.smallComplex (pairCover U V) A :=
  collapse (overlapComplex U V A) (additionComplex U V A) (overlap_addition U V A)

theorem toSmall_homology (k : ℕ) : IsIso (homologyMap (toSmall U V A) k) :=
  collapse_homology (overlapComplex U V A) (additionComplex U V A) (overlap_addition U V A)
    (relative_exact U V A) (overlap_injective U V A) (addition_surjective U V A) k

def smallHomologyIso (k : ℕ) :
    (coverCone U V A).homology k ≅ (RelativeSmallChains.smallComplex (pairCover U V) A).homology k := by
  letI := toSmall_homology U V A k
  exact asIso (homologyMap (toSmall U V A) k)

/-- The comparison ends on the original ambient topological pair. -/
def originalHomologyIso (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (coverCone U V A).homology k ≅ (LocalRelativeHomology.integral k).obj (TopPair.ofSubset A) :=
  smallHomologyIso U V A k ≪≫ RelativeSmallChains.originalSmallHomologyIso (pairCover U V) A
    (pair_open U V oU oV) (pair_cover U V cover) k

variable {T : ChainComplex IntMod ℕ}
  (left : quotientComplex U A ⟶ T) (right : quotientComplex V A ⟶ T)

def fromDouble : doubleComplex U V A ⟶ T :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom
    ((left.f k).hom.coprod (right.f k).hom)) (fun k => by
      rw [doubleComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : DoubleGroup U V A (k+1), _
      rintro ⟨a,b⟩
      change T.d (k+1) k (left.f (k+1) a+right.f (k+1) b)=
        left.f k (diffQ U A k a)+right.f k (diffQ V A k b)
      rw [map_add]
      let a₀ : (quotientComplex U A).X (k+1) := a
      let b₀ : (quotientComplex V A).X (k+1) := b
      have da : (quotientComplex U A).d (k+1) k a₀=diffQ U A k a :=
        congrArg (fun q : (quotientComplex U A).X (k+1) ⟶ (quotientComplex U A).X k => q a₀)
          (quotientComplex_d U A k)
      have db : (quotientComplex V A).d (k+1) k b₀=diffQ V A k b :=
        congrArg (fun q : (quotientComplex V A).X (k+1) ⟶ (quotientComplex V A).X k => q b₀)
          (quotientComplex_d V A k)
      have ha := (map_boundary left (k+1) k a₀).trans (congrArg (left.f k) da)
      have hb := (map_boundary right (k+1) k b₀).trans (congrArg (right.f k) db)
      exact congrArg₂ (fun u v : T.X k => u+v) ha hb)

def restrictLeft : quotientComplex (U∩V) A ⟶ T :=
  patchInclusion inter_subset_left A ≫ left

def restrictRight : quotientComplex (U∩V) A ⟶ T :=
  patchInclusion inter_subset_right A ≫ right

theorem overlap_fromDouble : overlapComplex U V A ≫ fromDouble U V A left right=
    restrictLeft U V A left-restrictRight U V A right := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ q : RelativeGroup (U∩V) A k, _
  intro q
  let a : (quotientComplex U A).X k := patchMap inter_subset_left A k q
  let b : (quotientComplex V A).X k := patchMap inter_subset_right A k q
  change left.f k a+right.f k (-b)=left.f k a-right.f k b
  rw [map_neg,sub_eq_add_neg]

variable (H : _root_.Homotopy (restrictLeft U V A left) (restrictRight U V A right))

/-- The given overlap homotopy is used in the cone differential and
is not replaced by a hypothesis of strict equality of local maps. -/
def glue : coverCone U V A ⟶ T :=
  homotopyCofiber.desc (overlapComplex U V A) (fromDouble U V A left right)
    ((_root_.Homotopy.ofEq (overlap_fromDouble U V A left right)).trans
      (_root_.Homotopy.equivSubZero H))

theorem inr_glue : homotopyCofiber.inr (overlapComplex U V A) ≫ glue U V A left right H=
    fromDouble U V A left right := homotopyCofiber.inr_desc _ _ _

def gluedSmallHomology (k : ℕ) :
    (RelativeSmallChains.smallComplex (pairCover U V) A).homology k ⟶ T.homology k :=
  (smallHomologyIso U V A k).inv ≫ homologyMap (glue U V A left right H) k

theorem glued_restricts (k : ℕ) :
    homologyMap (additionComplex U V A) k ≫ gluedSmallHomology U V A left right H k=
      homologyMap (fromDouble U V A left right) k := by
  have eq : homologyMap (homotopyCofiber.inr (overlapComplex U V A)) k ≫
      (smallHomologyIso U V A k).hom=homologyMap (additionComplex U V A) k := by
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k
    rw [← homologyMap_comp]
    change homologyMap (homotopyCofiber.inr (overlapComplex U V A) ≫
      collapse (overlapComplex U V A) (additionComplex U V A) (overlap_addition U V A)) k= _
    rw [inr_collapse]
  unfold gluedSmallHomology
  rw [← eq]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← homologyMap_comp,inr_glue]

def gluedOriginalHomology (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (TopPair.ofSubset A) ⟶ T.homology k :=
  (originalHomologyIso U V A oU oV cover k).inv ≫ homologyMap (glue U V A left right H) k

theorem glued_original_square (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (RelativeSmallChains.originalSmallHomologyIso (pairCover U V) A
      (pair_open U V oU oV) (pair_cover U V cover) k).hom ≫
      gluedOriginalHomology U V A left right H oU oV cover k=
        gluedSmallHomology U V A left right H k := by
  simp only [gluedOriginalHomology,originalHomologyIso,Iso.trans_inv,Category.assoc,
    Iso.hom_inv_id_assoc,gluedSmallHomology]

end OriginalCover

#print axioms collapse_homology
#print axioms originalHomologyIso
#print axioms glued_restricts
#print axioms glued_original_square

end CriticalEmbedding.Coefficients.RelativeCoverCone

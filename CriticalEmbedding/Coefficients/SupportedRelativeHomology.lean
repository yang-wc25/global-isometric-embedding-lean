import CriticalEmbedding.Coefficients.SupportedSingularPairs
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Relative cycle classes in the actual integral homology

The outgoing differential of the supported quotient is induced by
the ordinary signed boundary. Its kernel is the image of the original
relative cycles, and a class in that kernel is an incoming boundary
precisely when its original relative representative belongs to the
sum of supported boundaries and chains in the deleted subspace.
These identifications also describe degree zero.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SupportedRelativeHomology

open CategoryTheory CategoryTheory.Limits Function Set
open SingularSubdivision.Realization TwoOpenExcision SupportedSingular SingularChainComparison
open scoped Classical

variable {X : TopCat.{0}} {k : ℕ}

def outQ (U V : Set X) : (k : ℕ) → RelativeGroup U V k →ₗ[ℤ] RelativeGroup U V (k-1)
  | 0 => 0
  | k+1 => diffQ U V k

theorem outQ_mk (U V : Set X) (k : ℕ) (c : inside X U k) :
    outQ U V k ((dropped U V k).mkQ c)=
      (dropped U V (k-1)).mkQ ⟨outgoing X k c.val,outgoing_inside c.property⟩ := by
  cases k with
  | zero => exact (map_zero (dropped U V 0).mkQ).symm
  | succ n => rfl

theorem outQ_diffQ (U V : Set X) (k : ℕ) (q : RelativeGroup U V (k+1)) :
    outQ U V k (diffQ U V k q)=0 := by
  obtain ⟨b,rfl⟩ := (dropped U V (k+1)).mkQ_surjective q
  rw [diffQ_mk,outQ_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change outgoing X k (differential X k b.val)∈inside X V (k-1)
  rw [outgoing_boundary]
  exact (inside X V _).zero_mem

def short (U V : Set X) (k : ℕ) : ShortComplex IntMod :=
  ShortComplex.mk (ModuleCat.ofHom (diffQ U V k)) (ModuleCat.ofHom (outQ U V k)) (by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (outQ_diffQ U V k))

/-- The explicit short complex uses degrees k+1,k,k-1. -/
def shortIso (U V : Set X) (k : ℕ) :
    (quotientComplex U V).sc' (k+1) k (k-1) ≅ short U V k :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
    change 𝟙 _ ≫ ModuleCat.ofHom (diffQ U V k)=(quotientComplex U V).d (k+1) k ≫ 𝟙 _
    rw [Category.id_comp,quotientComplex_d]
    exact (Category.comp_id (ModuleCat.ofHom (diffQ U V k))).symm) (by
    change 𝟙 _ ≫ ModuleCat.ofHom (outQ U V k)=(quotientComplex U V).d k (k-1) ≫ 𝟙 _
    rw [Category.comp_id,Category.id_comp]
    cases k with
    | zero =>
      change ModuleCat.ofHom 0=(quotientComplex U V).d 0 0
      rw [(quotientComplex U V).shape 0 0 (by decide)]
      rfl
    | succ k => exact (quotientComplex_d U V k).symm)

theorem next_degree (k : ℕ) : (ComplexShape.down ℕ).next k=k-1 := by
  cases k with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ChainComplex.next_nat_succ n

def actualShortIso (U V : Set X) (k : ℕ) :
    (quotientComplex U V).homology k ≅ (short U V k).homology :=
  (quotientComplex U V).homologyIsoSc' (k+1) k (k-1) (ChainComplex.prev ℕ k) (next_degree k) ≪≫
    ShortComplex.homologyMapIso (shortIso U V k)

/-- Send a relative cycle to the kernel of the outgoing map on the actual
quotient group. Only membership of its boundary in V is used. -/
def cycleQuotient (U V : Set X) (k : ℕ) : cycles X U V k →ₗ[ℤ] RelativeGroup U V k :=
  (dropped U V k).mkQ.comp (Submodule.inclusion
    (show cycles X U V k ≤ inside X U k from inf_le_left))

def cycleMap (U V : Set X) (k : ℕ) : cycles X U V k →ₗ[ℤ] (outQ U V k).ker :=
  (cycleQuotient U V k).codRestrict _ (fun c => by
    change outQ U V k ((dropped U V k).mkQ ⟨c.val,c.property.1⟩)=0
    rw [outQ_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr c.property.2)

theorem cycle_surjective (U V : Set X) (k : ℕ) : Surjective (cycleMap U V k) := by
  rintro ⟨q,hq⟩
  obtain ⟨c,rfl⟩ := (dropped U V k).mkQ_surjective q
  change outQ U V k ((dropped U V k).mkQ c)=0 at hq
  rw [outQ_mk] at hq
  have hd : (⟨outgoing X k c.val,outgoing_inside c.property⟩ : inside X U (k-1))∈dropped U V (k-1) :=
    (Submodule.Quotient.mk_eq_zero (dropped U V (k-1))).mp hq
  have hc : outgoing X k c.val∈inside X V (k-1) := hd
  exact ⟨⟨c.val,c.property,hc⟩,Subtype.ext rfl⟩

theorem image_cycle_iff (U V : Set X) (k : ℕ) (c : cycles X U V k) :
    cycleMap U V k c∈(short U V k).moduleCatToCycles.range ↔ c.val∈boundaries X U V k := by
  constructor
  · rintro ⟨q,e⟩
    obtain ⟨b,rfl⟩ := (dropped U V (k+1)).mkQ_surjective q
    have he := congrArg Subtype.val e
    change diffQ U V k ((dropped U V (k+1)).mkQ b)=(dropped U V k).mkQ ⟨c.val,c.property.1⟩ at he
    rw [diffQ_mk] at he
    have hv' : (⟨c.val,c.property.1⟩ : inside X U k)-subD U k b∈dropped U V k :=
      (Submodule.Quotient.eq (dropped U V k)).mp he.symm
    have hv : c.val-differential X k b.val∈inside X V k := hv'
    exact (mem_boundaries U V _).mpr ⟨b.val,b.property,_,hv,by abel⟩
  · intro hc
    obtain ⟨b,hb,v,hv,eq⟩ := (mem_boundaries U V _).mp hc
    refine ⟨(dropped U V (k+1)).mkQ ⟨b,hb⟩,?_⟩
    apply Subtype.ext
    change diffQ U V k ((dropped U V (k+1)).mkQ ⟨b,hb⟩)=(dropped U V k).mkQ ⟨c.val,c.property.1⟩
    rw [diffQ_mk]
    symm
    apply (Submodule.Quotient.eq _).mpr
    change c.val-differential X k b∈inside X V k
    rwa [← eq,add_sub_cancel_left]

/-- The change of representatives to mathlib's kernel/range model. -/
def quotientMap (U V : Set X) (k : ℕ) :
    Group X U V k →ₗ[ℤ] ((outQ U V k).ker ⧸ (short U V k).moduleCatToCycles.range) :=
  (cycleBoundaries X U V k).mapQ _ (cycleMap U V k) (fun c hc => (image_cycle_iff U V k c).mpr hc)

theorem quotientMap_bijective (U V : Set X) (k : ℕ) : Bijective (quotientMap U V k) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨c,rfl⟩ := (cycleBoundaries X U V k).mkQ_surjective q
    change ((short U V k).moduleCatToCycles.range).mkQ (cycleMap U V k c)=0 at hq
    have hc := (image_cycle_iff U V k c).mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
    exact (Submodule.mem_bot ℤ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hc)
  · intro q
    obtain ⟨v,rfl⟩ := ((short U V k).moduleCatToCycles.range).mkQ_surjective q
    obtain ⟨c,rfl⟩ := cycle_surjective U V k v
    exact ⟨(cycleBoundaries X U V k).mkQ c,rfl⟩

def classIso (U V : Set X) (k : ℕ) :
    ModuleCat.of ℤ (Group X U V k) ≅ (short U V k).homology :=
  (LinearEquiv.ofBijective (quotientMap U V k) (quotientMap_bijective U V k)).toModuleIso ≪≫
    (short U V k).moduleCatHomologyIso.symm

def nativeClassIso {U V : Set X} (h : V⊆U) (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (actualPair h) ≅ ModuleCat.of ℤ (Group X U V k) :=
  actualHomologyIso h k ≪≫ actualShortIso U V k ≪≫ (classIso U V k).symm

/-- The comparison retains the original integer class for every
representative, also when the dropped set or the cycle group is empty. -/
theorem classIso_mk (U V : Set X) (k : ℕ) (c : cycles X U V k) :
    (classIso U V k).hom ((cycleBoundaries X U V k).mkQ c)=
      (short U V k).moduleCatHomologyIso.inv (((short U V k).moduleCatToCycles.range).mkQ (cycleMap U V k c)) := rfl

/-- Isomorphism of the original categorical relative integral homology
groups for a two-open cover, with the maps on supported classes retained
between the canonical identifications. -/
def twoOpenNativeIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (LocalRelativeHomology.integral k).obj (actualPair (inter_subset_left : U∩V⊆U)) ≅
      (LocalRelativeHomology.integral k).obj (actualPair (subset_univ V)) :=
  nativeClassIso inter_subset_left k ≪≫ (twoOpenIso U V hU hV cover k).toModuleIso ≪≫
    (nativeClassIso (subset_univ V) k).symm

#print axioms cycle_surjective
#print axioms image_cycle_iff
#print axioms nativeClassIso
#print axioms twoOpenNativeIso

end CriticalEmbedding.Coefficients.SupportedRelativeHomology

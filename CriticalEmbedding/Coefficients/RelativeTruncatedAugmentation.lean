import CriticalEmbedding.Coefficients.RelativeVerticalTruncation
import CriticalEmbedding.Coefficients.RelativeCarrierAugmentation
import CriticalEmbedding.Coefficients.NormalCycleTruncation

/-! The shifted target augmentation forgets all rectangle flags and
maps the remaining relative chain to the original subset pair. Its
homology map is the unshifted augmentation in degree c+n under the
two actual cycle-truncation isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2300] Submodule.module
namespace CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SingularChainComparison IntegralHomologyComparison RelativeExcision RelativeCarrierResolution
open scoped Classical

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M) (c : ℕ)
local notation "D" => cutTotal G room c
local notation "T" => total G room
local notation "P" => TopPair.ofSubset G
local notation "A" => NormalCycleTruncation.complex P c

/-- Forgetting flags and reading the resulting original relative chain. -/
def direct : T ⟶ relative P :=
  nativeAugmentation G room ≫ (relativeIso P).inv

private theorem direct_comm (i j : ℕ) (q : (T).X i) :
    (relative P).d i j ((direct G room).f i q)=(direct G room).f j ((T).d i j q) :=
  congrArg (fun f : (T).X i ⟶ (relative P).X j => f q) ((direct G room).comm i j)

def value : (n : ℕ) → (D).X n ⟶ (A).X n
  | 0 => ModuleCat.ofHom ((((direct G room).f c).hom.comp (cutAt G room c 0).subtype).codRestrict
      (NormalChains.Cut P c).g.hom.ker (fun z => by
        change (relative P).d c (c-1) ((direct G room).f c z.val)=0
        have hz : (T).d c (c-1) z.val=0 := floor_zero_chain_closed G room c z
        rw [direct_comm,hz,map_zero]))
  | k+1 => cutInclusion G room c (k+1) ≫ (direct G room).f (c+k+1)

theorem value_read (n : ℕ) (z : (D).X n) :
    NormalCycleTruncation.inclusion P c n (value G room c n z)=(direct G room).f (c+n) z.val := by
  cases n <;> rfl

def chainMap : D ⟶ A :=
  ChainComplex.ofHom (value G room c) (fun k => by
    rw [cutTotal_d,NormalCycleTruncation.complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply NormalCycleTruncation.inclusion_injective P c k
    change NormalCycleTruncation.inclusion P c k (NormalCycleTruncation.boundary P c k (value G room c (k+1) z))=
      NormalCycleTruncation.inclusion P c k (value G room c k (cutBoundary G room c k z))
    rw [NormalCycleTruncation.boundary_read,value_read]
    change (relative P).d (c+k+1) (c+k) ((direct G room).f (c+k+1) z.val)=_
    rw [direct_comm,total_d] <;> rfl)

theorem chainMap_read (n : ℕ) (q : (D).X n) :
    NormalCycleTruncation.inclusion P c n ((chainMap G room c).f n q)=(direct G room).f (c+n) q.val :=
  value_read G room c n q

private theorem represented_square {S U V W : ShortComplex IntMod}
    (a : S ⟶ U) (b : U ⟶ W) (u : S ⟶ V) (v : V ⟶ W)
    (middle : ∀ x : S.X₂, b.τ₂ (a.τ₂ x) = v.τ₂ (u.τ₂ x)) :
    ShortComplex.homologyMap a ≫ ShortComplex.homologyMap b =
      ShortComplex.homologyMap u ≫ ShortComplex.homologyMap v := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨q,rfl⟩ := represented_surjective S x
  change ShortComplex.homologyMap b (ShortComplex.homologyMap a (represented S q)) =
    ShortComplex.homologyMap v (ShortComplex.homologyMap u (represented S q))
  rw [represented_move a,represented_move b,represented_move u,represented_move v]
  apply congrArg (represented W)
  exact Subtype.ext (middle q.val)

private theorem square (n : ℕ) :
    ShortComplex.homologyMap (chainArrow (chainMap G room c) n) ≫
        ShortComplex.homologyMap (NormalCycleTruncation.cutArrow P c n)=
      ShortComplex.homologyMap (cutArrow G room c n) ≫
        ShortComplex.homologyMap (chainArrow (direct G room) (c+n)) := by
  exact represented_square (chainArrow (chainMap G room c) n)
    (NormalCycleTruncation.cutArrow P c n) (cutArrow G room c n)
    (chainArrow (direct G room) (c+n)) (chainMap_read G room c n)

private theorem transport_square {S U V W S' U' V' W' Y : IntMod}
    (eS : S ≅ S') (eA : U ≅ U') (eT : V ≅ V') (eP : W ≅ W')
    (f : S ⟶ U) (g : V ⟶ W) (nf : S' ⟶ U') (ng : V' ⟶ W')
    (u : S' ⟶ V') (v : U' ⟶ W') (e : W ⟶ Y)
    (a : f ≫ eA.hom=eS.hom ≫ nf) (b : g ≫ eP.hom=eT.hom ≫ ng)
    (middle : nf ≫ v=u ≫ ng) :
    f ≫ (eA.hom ≫ v ≫ eP.inv ≫ e)=(eS.hom ≫ u ≫ eT.inv) ≫ g ≫ e := by
  have b' : eT.inv ≫ g=ng ≫ eP.inv := by
    apply (cancel_mono eP.hom).mp
    simp only [Category.assoc,b,eT.inv_hom_id_assoc,eP.inv_hom_id,Category.comp_id]
  simp only [Category.assoc]
  rw [←Category.assoc f eA.hom,a,Category.assoc,←Category.assoc nf v,middle,Category.assoc,
    ←Category.assoc eT.inv g,b',Category.assoc]

variable (fills : FillsBelow G room c)

include fills in
theorem homology_square (n : ℕ) :
    homologyMap (chainMap G room c) n ≫ (NormalCycleTruncation.homologyIso P c n).hom=
      (cutHomologyIso G room c fills n).hom ≫ homologyMap (direct G room) (c+n) ≫ (relativeHomologyIso P (c+n)).hom := by
  exact transport_square (ShortComplex.homologyMapIso (chainAt D n))
    (ShortComplex.homologyMapIso (chainAt A n))
    (ShortComplex.homologyMapIso (chainAt T (c+n)))
    (ShortComplex.homologyMapIso (chainAt (relative P) (c+n)))
    (homologyMap (chainMap G room c) n) (homologyMap (direct G room) (c+n))
    (ShortComplex.homologyMap (chainArrow (chainMap G room c) n))
    (ShortComplex.homologyMap (chainArrow (direct G room) (c+n)))
    (ShortComplex.homologyMap (cutArrow G room c n))
    (ShortComplex.homologyMap (NormalCycleTruncation.cutArrow P c n))
    (relativeHomologyIso P (c+n)).hom (chain_natural (chainMap G room c) n)
    (chain_natural (direct G room) (c+n)) (square G room c n)

variable [T2Space M] (openG : IsOpen G) (lower : BadLower G room)

include openG lower fills in
theorem chainMap_isIso (n : ℕ) : IsIso (homologyMap (chainMap G room c) n) := by
  letI := native_augmentation_isIso G room openG lower (c+n)
  letI : IsIso (homologyMap (direct G room) (c+n)) := by
    unfold direct
    rw [homologyMap_comp]
    infer_instance
  let e := NormalCycleTruncation.homologyIso P c n
  have eq : homologyMap (chainMap G room c) n=
    (cutHomologyIso G room c fills n).hom ≫ homologyMap (direct G room) (c+n) ≫ (relativeHomologyIso P (c+n)).hom ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc,e.inv_hom_id,Category.comp_id]
    exact homology_square G room c fills n
  rw [eq]
  infer_instance

#print axioms value_read
#print axioms chainMap_read
#print axioms homology_square
#print axioms chainMap_isIso

end CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation

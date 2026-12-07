import CriticalEmbedding.Coefficients.RelativeCoverCone
import CriticalEmbedding.Coefficients.SignedCoverSequence

/-!
# Gluing on the actual integral orientation cover

The signed overlap injection is exact by the proved invariant support
cut. Its cone computes the actual signed complex. Local chain maps and
their specified overlap homotopy therefore induce one homology map on
the original orientation coefficients, without choosing an orientation.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedCoverCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularChainComparison SignedSingular SignedExcision SignedSubspaceChains
open SignedCoverHomology SignedCoverSequence

variable {X : TopCat.{0}} (τ : X ⟶ X) (U V : Set X)

abbrev coverCone := RelativeCoverCone.Cone (overlapComplex τ U V)

def toSmall : coverCone τ U V ⟶ smallComplex τ (TwoOpenExcision.pairCover U V) :=
  RelativeCoverCone.collapse (overlapComplex τ U V) (additionComplex τ U V) (overlap_addition τ U V)

theorem toSmall_homology (iU : Invariant τ U) (k : ℕ) : IsIso (homologyMap (toSmall τ U V) k) :=
  RelativeCoverCone.collapse_homology (overlapComplex τ U V) (additionComplex τ U V)
    (overlap_addition τ U V) (support_exact τ U V iU) (overlap_injective τ U V)
    (add_surjective τ U V) k

def smallIso (iU : Invariant τ U) (k : ℕ) :
    (coverCone τ U V).homology k ≅ (smallComplex τ (TwoOpenExcision.pairCover U V)).homology k := by
  letI := toSmall_homology τ U V iU k
  exact asIso (homologyMap (toSmall τ U V) k)

def originalIso (iU : Invariant τ U) (oU : IsOpen U) (oV : IsOpen V)
    (cover : U∪V=univ) (k : ℕ) : (coverCone τ U V).homology k ≅ (SignedChainComplex.complex τ).homology k :=
  smallIso τ U V iU k ≪≫ smallHomologyIso τ (TwoOpenExcision.pairCover U V)
    (pair_open U V oU oV) (pair_cover U V cover) k

variable {T : ChainComplex SignedSubspaceChains.IntMod ℕ} (left : subComplex τ U ⟶ T) (right : subComplex τ V ⟶ T)

private theorem boundary_on_support (h : subComplex τ U ⟶ T) (k : ℕ) (z : inside τ U (k+1)) :
    T.d (k+1) k (h.f (k+1) z)=h.f k (subD τ U k z) := by
  let w : (subComplex τ U).X (k+1) := z
  have next := RelativeCoverCone.map_boundary h (k+1) k w
  have atD := congrArg (fun m : (subComplex τ U).X (k+1) ⟶ (subComplex τ U).X k => m w)
    (subComplex_d τ U k)
  exact next.trans (congrArg (fun y : (subComplex τ U).X k => h.f k y) atD)

def fromDouble : doubleComplex τ U V ⟶ T :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom ((left.f k).hom.coprod (right.f k).hom)) (fun k => by
    rw [doubleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : DoubleGroup τ U V (k+1), _
    rintro ⟨a,b⟩
    change T.d (k+1) k (left.f (k+1) a+right.f (k+1) b)=
      left.f k (subD τ U k a)+right.f k (subD τ V k b)
    exact ((T.d (k+1) k).hom.map_add _ _).trans
      (congrArg₂ (·+·) (boundary_on_support τ U left k a) (boundary_on_support τ V right k b)))

def restrictLeft : subComplex τ (U∩V) ⟶ T := inclusionComplex τ inter_subset_left ≫ left

def restrictRight : subComplex τ (U∩V) ⟶ T := inclusionComplex τ inter_subset_right ≫ right

theorem overlap_fromDouble : overlapComplex τ U V ≫ fromDouble τ U V left right=
    restrictLeft τ U V left-restrictRight τ U V right := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ q : inside τ (U∩V) k, _
  intro q
  change left.f k (subIncl τ inter_subset_left k q)+right.f k (-subIncl τ inter_subset_right k q)=
    left.f k (subIncl τ inter_subset_left k q)-right.f k (subIncl τ inter_subset_right k q)
  let z : (subComplex τ V).X k := subIncl τ (inter_subset_right : U∩V⊆V) k q
  let y : T.X k := left.f k (subIncl τ (inter_subset_left : U∩V⊆U) k q)
  exact (congrArg (fun b : T.X k => y+b) ((right.f k).hom.map_neg z)).trans
    (sub_eq_add_neg y (right.f k z)).symm

variable (H : _root_.Homotopy (restrictLeft τ U V left) (restrictRight τ U V right))

def glue : coverCone τ U V ⟶ T :=
  homotopyCofiber.desc (overlapComplex τ U V) (fromDouble τ U V left right)
    ((_root_.Homotopy.ofEq (overlap_fromDouble τ U V left right)).trans
      (_root_.Homotopy.equivSubZero H))

theorem inr_glue : homotopyCofiber.inr (overlapComplex τ U V) ≫ glue τ U V left right H=
    fromDouble τ U V left right := homotopyCofiber.inr_desc _ _ _

def smallMap (iU : Invariant τ U) (k : ℕ) :
    (smallComplex τ (TwoOpenExcision.pairCover U V)).homology k ⟶ T.homology k :=
  (smallIso τ U V iU k).inv ≫ homologyMap (glue τ U V left right H) k

theorem smallMap_restricts (iU : Invariant τ U) (k : ℕ) :
    homologyMap (additionComplex τ U V) k ≫ smallMap τ U V left right H iU k=
      homologyMap (fromDouble τ U V left right) k := by
  have eq : homologyMap (homotopyCofiber.inr (overlapComplex τ U V)) k ≫
      (smallIso τ U V iU k).hom=homologyMap (additionComplex τ U V) k := by
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k
    rw [← homologyMap_comp]
    exact congrArg (fun f => homologyMap f k)
      (RelativeCoverCone.inr_collapse (overlapComplex τ U V) (additionComplex τ U V) (overlap_addition τ U V))
  unfold smallMap
  rw [← eq,Category.assoc,Iso.hom_inv_id_assoc,← homologyMap_comp,inr_glue]

def originalMap (iU : Invariant τ U) (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    (SignedChainComplex.complex τ).homology k ⟶ T.homology k :=
  (originalIso τ U V iU oU oV cover k).inv ≫ homologyMap (glue τ U V left right H) k

theorem original_square (iU : Invariant τ U) (oU : IsOpen U) (oV : IsOpen V)
    (cover : U∪V=univ) (k : ℕ) :
    (smallHomologyIso τ (TwoOpenExcision.pairCover U V) (pair_open U V oU oV)
      (pair_cover U V cover) k).hom ≫ originalMap τ U V left right H iU oU oV cover k=
        smallMap τ U V left right H iU k := by
  simp only [originalMap,originalIso,Iso.trans_inv,Category.assoc,Iso.hom_inv_id_assoc,smallMap]

#print axioms toSmall_homology
#print axioms originalIso
#print axioms smallMap_restricts
#print axioms original_square

end CriticalEmbedding.Coefficients.SignedCoverCone

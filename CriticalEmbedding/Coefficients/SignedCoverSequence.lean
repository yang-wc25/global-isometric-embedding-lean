import CriticalEmbedding.Coefficients.SignedCoverHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The signed two-open chain sequence

The actual invariant intersection maps by `(c,-c)` into the two support
complexes, and addition maps onto the small complex of the two-open
cover. The intersection identity proved by equivariant support cuts
gives exactness on the signed quotient itself. This supplies the genuine
long exact sequence, with the ambient connecting map transported along
the original small-chain inclusion.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedCoverSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SignedSingular SignedExcision SignedSubspaceChains SignedCoverHomology

variable {X : TopCat.{0}} (τ : X ⟶ X) (U V : Set X)

abbrev DoubleGroup (k : ℕ) := inside τ U k × inside τ V k

def doubleD (k : ℕ) : DoubleGroup τ U V (k+1) →ₗ[ℤ] DoubleGroup τ U V k where
  toFun q := (subD τ U k q.1,subD τ V k q.2)
  map_add' q r := Prod.ext ((subD τ U k).map_add q.1 r.1) ((subD τ V k).map_add q.2 r.2)
  map_smul' z q := Prod.ext ((subD τ U k).map_smul z q.1) ((subD τ V k).map_smul z q.2)

def doubleComplex : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (DoubleGroup τ U V k))
    (fun k => ModuleCat.ofHom (doubleD τ U V k)) (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun q => Prod.ext
        (Subtype.ext (boundary_squared τ q.1.val)) (Subtype.ext (boundary_squared τ q.2.val)))

theorem doubleComplex_d (k : ℕ) :
    (doubleComplex τ U V).d (k+1) k=ModuleCat.ofHom (doubleD τ U V k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (DoubleGroup τ U V j))
    (fun j : ℕ => ModuleCat.ofHom (doubleD τ U V j)) k

def overlapMap (k : ℕ) : inside τ (U∩V) k →ₗ[ℤ] DoubleGroup τ U V k :=
  (subIncl τ (inter_subset_left : U∩V⊆U) k).prod
    (-subIncl τ (inter_subset_right : U∩V⊆V) k)

def addMap (k : ℕ) : DoubleGroup τ U V k →ₗ[ℤ] smallGroup τ (TwoOpenExcision.pairCover U V) k where
  toFun q := ⟨q.1.val+q.2.val,by
    rw [SignedExcision.small_pair]
    exact Submodule.mem_sup.mpr ⟨q.1.val,q.1.property,q.2.val,q.2.property,rfl⟩⟩
  map_add' q r := Subtype.ext (by
    change (q.1.val+r.1.val)+(q.2.val+r.2.val)=(q.1.val+q.2.val)+(r.1.val+r.2.val)
    abel)
  map_smul' z q := Subtype.ext (by change z • q.1.val+z • q.2.val=z • (q.1.val+q.2.val); rw [smul_add])

theorem add_overlap (k : ℕ) (q : inside τ (U∩V) k) :
    addMap τ U V k (overlapMap τ U V k q)=0 :=
  Subtype.ext (add_neg_cancel q.val)

theorem overlap_injective (k : ℕ) : Injective (overlapMap τ U V k) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun q : DoubleGroup τ U V k => q.1.val) h

theorem add_surjective (k : ℕ) : Surjective (addMap τ U V k) := by
  intro q
  let z : ChainGroup τ k := q.val
  have h : z∈smallGroup τ (TwoOpenExcision.pairCover U V) k := q.property
  rw [SignedExcision.small_pair] at h
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp h
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext eq⟩

/-- The only intersection step uses the proved support-cut identity,
not a supposed exactness property of taking signed coinvariants. -/
theorem support_exact (iU : Invariant τ U) (k : ℕ) :
    Function.Exact (overlapMap τ U V k) (addMap τ U V k) := by
  rintro ⟨a,b⟩
  constructor
  · intro h
    have hab : a.val+b.val=0 := congrArg Subtype.val h
    have ha : a.val= -b.val := eq_neg_of_add_eq_zero_left hab
    have hv : a.val∈inside τ V k := by rw [ha]; exact (inside τ V k).neg_mem b.property
    let c : inside τ (U∩V) k := ⟨a.val,by rw [inside_inter τ U V iU]; exact ⟨a.property,hv⟩⟩
    refine ⟨c,Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
    change -a.val=b.val
    rw [ha,neg_neg]
  · rintro ⟨c,hc⟩
    rw [← hc]
    exact add_overlap τ U V k c

def overlapComplex : subComplex τ (U∩V) ⟶ doubleComplex τ U V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (overlapMap τ U V k)) (fun k => by
    rw [subComplex_d,doubleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply Prod.ext <;> apply Subtype.ext
    · rfl
    · exact map_neg (boundary τ k) q.val)

def additionComplex : doubleComplex τ U V ⟶ smallComplex τ (TwoOpenExcision.pairCover U V) :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (addMap τ U V k)) (fun k => by
    rw [doubleComplex_d,smallComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Subtype.ext (map_add (boundary τ k) q.1.val q.2.val))

theorem overlap_addition : overlapComplex τ U V ≫ additionComplex τ U V=0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext (add_overlap τ U V k)

def sequence : ShortComplex (ChainComplex IntMod ℕ) :=
  ShortComplex.mk (overlapComplex τ U V) (additionComplex τ U V) (overlap_addition τ U V)

theorem sequence_shortExact (iU : Invariant τ U) : (sequence τ U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  exact ModuleCat.shortComplex_shortExact _ (support_exact τ U V iU k)
    (overlap_injective τ U V k) (add_surjective τ U V k)

def connecting (iU : Invariant τ U) (k : ℕ) :
    (smallComplex τ (TwoOpenExcision.pairCover U V)).homology (k+1) ⟶
      (subComplex τ (U∩V)).homology k :=
  (sequence_shortExact τ U V iU).δ (k+1) k rfl

theorem connecting_overlap (iU : Invariant τ U) (k : ℕ) :
    connecting τ U V iU k ≫ homologyMap (overlapComplex τ U V) k=0 :=
  (sequence_shortExact τ U V iU).δ_comp (k+1) k rfl

theorem addition_connecting (iU : Invariant τ U) (k : ℕ) :
    homologyMap (additionComplex τ U V) (k+1) ≫ connecting τ U V iU k=0 :=
  (sequence_shortExact τ U V iU).comp_δ (k+1) k rfl

theorem exact_intersection (iU : Invariant τ U) (k : ℕ) :
    (ShortComplex.mk (connecting τ U V iU k) (homologyMap (overlapComplex τ U V) k)
      (connecting_overlap τ U V iU k)).Exact :=
  (sequence_shortExact τ U V iU).homology_exact₁ (k+1) k rfl

theorem exact_double (iU : Invariant τ U) (k : ℕ) :
    (ShortComplex.mk (homologyMap (overlapComplex τ U V) k)
      (homologyMap (additionComplex τ U V) k) (by
        rw [← homologyMap_comp,overlap_addition,homologyMap_zero])).Exact :=
  (sequence_shortExact τ U V iU).homology_exact₂ k

theorem exact_cover (iU : Invariant τ U) (k : ℕ) :
    (ShortComplex.mk (homologyMap (additionComplex τ U V) (k+1)) (connecting τ U V iU k)
      (addition_connecting τ U V iU k)).Exact :=
  (sequence_shortExact τ U V iU).homology_exact₃ (k+1) k rfl

theorem pair_open (hU : IsOpen U) (hV : IsOpen V) :
    ∀ j,IsOpen (TwoOpenExcision.pairCover U V j) := by
  rintro (_|_) <;> assumption

theorem pair_cover (cover : U∪V=univ) : ∀ x : X,∃ j,x∈TwoOpenExcision.pairCover U V j := by
  intro x
  have h : x∈U∪V := cover.symm ▸ mem_univ x
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

def ambientConnecting (iU : Invariant τ U) (hU : IsOpen U) (hV : IsOpen V)
    (cover : U∪V=univ) (k : ℕ) :
    (SignedChainComplex.complex τ).homology (k+1) ⟶ (subComplex τ (U∩V)).homology k :=
  (smallHomologyIso τ (TwoOpenExcision.pairCover U V)
    (pair_open U V hU hV) (pair_cover U V cover) (k+1)).inv ≫ connecting τ U V iU k

theorem ambientConnecting_overlap (iU : Invariant τ U) (hU : IsOpen U) (hV : IsOpen V)
    (cover : U∪V=univ) (k : ℕ) :
    ambientConnecting τ U V iU hU hV cover k ≫ homologyMap (overlapComplex τ U V) k=0 := by
  rw [ambientConnecting,Category.assoc,connecting_overlap,comp_zero]

theorem ambient_exact_intersection (iU : Invariant τ U) (hU : IsOpen U) (hV : IsOpen V)
    (cover : U∪V=univ) (k : ℕ) :
    (ShortComplex.mk (ambientConnecting τ U V iU hU hV cover k)
      (homologyMap (overlapComplex τ U V) k) (ambientConnecting_overlap τ U V iU hU hV cover k)).Exact := by
  let e := smallHomologyIso τ (TwoOpenExcision.pairCover U V)
    (pair_open U V hU hV) (pair_cover U V cover) (k+1)
  let S := ShortComplex.mk (ambientConnecting τ U V iU hU hV cover k)
    (homologyMap (overlapComplex τ U V) k) (ambientConnecting_overlap τ U V iU hU hV cover k)
  let T := ShortComplex.mk (connecting τ U V iU k) (homologyMap (overlapComplex τ U V) k)
    (connecting_overlap τ U V iU k)
  have iso : S ≅ T := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    (by simp [S,T,ambientConnecting,e]) (by simp [S,T])
  exact ShortComplex.exact_of_iso iso.symm (exact_intersection τ U V iU k)

#print axioms support_exact
#print axioms sequence_shortExact
#print axioms exact_cover
#print axioms ambient_exact_intersection

end CriticalEmbedding.Coefficients.SignedCoverSequence

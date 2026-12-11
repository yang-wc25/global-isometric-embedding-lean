import CriticalEmbedding.Coefficients.RelativeCarrierPieces
import CriticalEmbedding.Coefficients.NormalCycleTruncation

/-! The normal product map on homology supplies genuine local cycle
representatives and fillings. Target flag projections in this file
take values directly in the same relative subset pair as that map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex Function
open IntegralHomologyComparison RelativeExcision SignedNormalChainComparison NormalProductHomology
open SingularChainComparison NormalChains
open scoped Classical BigOperators

namespace NormalProductHomology
variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}} (A : Operator τ c P) (k : ℕ)
variable (iso : IsIso (homologyMap (NormalCycleTruncation.chainMap A) k))

include iso in
private theorem arrow_isIso : IsIso (ShortComplex.homologyMap (arrow A k)) := by
  let e := ShortComplex.homologyMapIso (chainAt (SignedChainComplex.complex τ) k)
  let t := readIso P (c+k)
  letI := iso
  haveI : IsIso (induced A k) := by rw [←NormalCycleTruncation.chainMap_homology]; infer_instance
  have eq : ShortComplex.homologyMap (arrow A k)=e.inv ≫ induced A k ≫ t.inv := by
    change _=e.inv ≫ (e.hom ≫ ShortComplex.homologyMap (arrow A k) ≫ t.hom) ≫ t.inv
    simp only [Category.assoc,e.inv_hom_id_assoc,t.hom_inv_id,Category.comp_id]
  rw [eq]
  infer_instance

include iso in
theorem original_representative (q : Cycle P (c+k)) :
    ∃ p : (SourceCut τ k).g.hom.ker,∃ w : (relative P).X (c+k+1),
      (relative P).d (c+k+1) (c+k) w=
        (show (relative P).X (c+k) from q.val) - A.value k p.val := by
  let f := arrow A k
  letI := arrow_isIso A k iso
  have onto := (ModuleCat.epi_iff_surjective (ShortComplex.homologyMap f)).mp inferInstance
  obtain ⟨h,eq⟩ := onto (represented (Cut P (c+k)) q)
  obtain ⟨p,rfl⟩ := represented_surjective (SourceCut τ k) h
  rw [represented_move] at eq
  exact ⟨p,(represented_eq _ q (movedCycle f p)).mp eq.symm⟩

include iso in
theorem original_filling (p : (SourceCut τ k).g.hom.ker) (w : (relative P).X (c+k+1))
    (hw : (relative P).d (c+k+1) (c+k) w=A.value k p.val) :
    ∃ a : SignedSingular.ChainGroup τ (k+1),SignedSingular.boundary τ k a=p.val := by
  let f := arrow A k
  letI := arrow_isIso A k iso
  have inj := (ModuleCat.mono_iff_injective (ShortComplex.homologyMap f)).mp inferInstance
  have h : represented _ p=0 := by
    apply inj
    rw [represented_move,map_zero]
    exact (represented_eq_zero _ (movedCycle f p)).mpr ⟨w,hw⟩
  obtain ⟨a,ha⟩ := (represented_eq_zero _ p).mp h
  change (SignedChainComplex.complex τ).d (k+1) k a=p.val at ha
  rw [SignedChainComplex.complex_d] at ha
  exact ⟨a,ha⟩

end NormalProductHomology

namespace RelativeCarrierResolution
open NestedNormalFlags
variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M) {r : ℕ}
local notation:max "P" v:arg => TopPair.ofSubset (localGood G room v)
local notation:max "E" v:arg => localRelativeIso G room v

def relativePiece (v : Flag I r) (k : ℕ) :
    Group G room r k →ₗ[ℤ] (relative (P v)).X k :=
  ((E v).inv.f k).hom.comp (piece G room v k)

theorem relativePiece_self (v : Flag I r) (k : ℕ) (z : (relative (P v)).X k) :
    relativePiece G room v k (relativeInsert G room v k z)=z := by
  change (E v).inv.f k (piece G room v k (localInsert G room v k ((E v).hom.f k z)))=z
  rw [piece_self]
  exact congrArg (fun f : (relative (P v)).X k ⟶ (relative (P v)).X k => f z)
    ((HomologicalComplex.eval _ _ k).mapIso (E v)).hom_inv_id

theorem relativePiece_other {u v : Flag I r} (neq : u≠v) (k : ℕ) (z : (relative (P u)).X k) :
    relativePiece G room v k (relativeInsert G room u k z)=0 := by
  change (E v).inv.f k (piece G room v k (localInsert G room u k _))=0
  rw [piece_other G room neq,map_zero]

theorem finite_relativePieces {k : ℕ} (z : Group G room r k) :
    ∃ J : Finset (Flag I r),(∑ v∈J,relativeInsert G room v k (relativePiece G room v k z))=z := by
  obtain ⟨J,sum⟩ := finite_pieces G room z
  refine ⟨J,(Finset.sum_congr rfl ?_).trans sum⟩
  intro v _
  apply congrArg (localInsert G room v k)
  exact congrArg (fun f : (RelativeSmallChains.fullComplex (localGood G room v)).X k ⟶
    (RelativeSmallChains.fullComplex (localGood G room v)).X k => f (piece G room v k z))
      ((HomologicalComplex.eval _ _ k).mapIso (E v)).inv_hom_id

theorem relativePiece_boundary (v : Flag I r) (k : ℕ) (z : Group G room r (k+1)) :
    (relative (P v)).d (k+1) k (relativePiece G room v (k+1) z)=relativePiece G room v k (vertical G room r k z) := by
  have sq := congrArg (fun f : (RelativeSmallChains.fullComplex (localGood G room v)).X (k+1) ⟶ (relative (P v)).X k =>
    f (piece G room v (k+1) z)) ((E v).inv.comm (k+1) k)
  change _=(E v).inv.f k (piece G room v k (vertical G room r k z))
  rw [piece_vertical,←RelativeSmallChains.full_d_apply]
  exact sq

def roomRepresentative (v : Flag I r) (k : ℕ) (z : Group G room r k) (hz : VerticalCycle G room r k z) : Cycle (P v) k :=
  ⟨relativePiece G room v k z,by
    cases k with
    | zero => change (relative (P v)).d 0 0 _=0; rw [(relative (P v)).shape 0 0 (by decide)] <;> rfl
    | succ k =>
      change (relative (P v)).d (k+1) k _=0
      rw [relativePiece_boundary,show vertical G room r k z=0 from hz,map_zero]⟩

end RelativeCarrierResolution
end CriticalEmbedding.Coefficients

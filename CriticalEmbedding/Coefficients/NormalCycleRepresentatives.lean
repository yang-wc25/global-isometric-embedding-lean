import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-!
# Integral chains representing normal classes

The representative lives in the cokernel of the actual subspace chain
map. Equality after transport produces a chain in that same cokernel
whose differential is the stated difference.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalChains

open CategoryTheory CategoryTheory.Limits Function
open SingularChainComparison IntegralHomologyComparison RelativeExcision
open scoped Classical

abbrev Cut (P : TopPair.{0}) (k : ℕ) := (relative P).sc' (k+1) k (k-1)
abbrev Cycle (P : TopPair.{0}) (k : ℕ) := (Cut P k).g.hom.ker
abbrev Group (P : TopPair.{0}) (k : ℕ) := (LocalRelativeHomology.integral k).obj P

def readIso (P : TopPair.{0}) (k : ℕ) : (Cut P k).homology ≅ Group P k :=
  (ShortComplex.homologyMapIso (chainAt (relative P) k)).symm ≪≫ relativeHomologyIso P k

def classOf (P : TopPair.{0}) (k : ℕ) : Cycle P k →ₗ[ℤ] Group P k :=
  let f : Cycle P k →+ Group P k :=
    (readIso P k).hom.hom.toAddMonoidHom.comp
      ((Cut P k).homologyπ.hom.toAddMonoidHom.comp
        (Cut P k).moduleCatCyclesIso.inv.hom.toAddMonoidHom)
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun s z => by
      simpa only [Int.cast_id, RingHom.id_apply] using (map_intCast_smul f ℤ ℤ s z) }

theorem classOf_apply (P : TopPair.{0}) (k : ℕ) (z : Cycle P k) :
    classOf P k z=(readIso P k).hom (represented (Cut P k) z) := rfl

theorem classOf_surjective (P : TopPair.{0}) (k : ℕ) : Surjective (classOf P k) := by
  intro h
  obtain ⟨z,hz⟩ := represented_surjective (Cut P k) ((readIso P k).inv h)
  refine ⟨z,?_⟩
  rw [classOf_apply,hz]
  exact congrArg (fun f : Group P k ⟶ Group P k => f h) (readIso P k).inv_hom_id

theorem classOf_eq (P : TopPair.{0}) (k : ℕ) (x y : Cycle P k) :
    classOf P k x=classOf P k y ↔
      ∃ w : (relative P).X (k+1),(relative P).d (k+1) k w=x.val-y.val := by
  have inj : Injective (readIso P k).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [classOf_apply,classOf_apply,inj.eq_iff]
  exact represented_eq (Cut P k) x y

theorem classOf_eq_zero (P : TopPair.{0}) (k : ℕ) (z : Cycle P k) :
    classOf P k z=0 ↔ ∃ w : (relative P).X (k+1),(relative P).d (k+1) k w=z.val := by
  rw [← (classOf P k).map_zero,classOf_eq]
  simp only [ZeroMemClass.coe_zero,sub_zero]

theorem fill_of_vanishing (P : TopPair.{0}) (k : ℕ) (vanish : IsZero (Group P k)) (z : Cycle P k) :
    ∃ w : (relative P).X (k+1),(relative P).d (k+1) k w=z.val :=
  (classOf_eq_zero P k z).mp
    (congrArg (fun f : Group P k ⟶ Group P k => f (classOf P k z))
      (vanish.eq_of_src (𝟙 (Group P k)) 0))

def send {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (z : Cycle P k) : Cycle Q k :=
  movedCycle (chainArrow (relativeMap f) k) z

@[simp] theorem send_val {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (z : Cycle P k) :
    (send f k z).val=(relativeMap f).f k z.val := rfl

theorem readIso_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) :
    ShortComplex.homologyMap (chainArrow (relativeMap f) k) ≫ (readIso Q k).hom=
      (readIso P k).hom ≫ (LocalRelativeHomology.integral k).map f := by
  let a : (relative P).homology k ≅ (Cut P k).homology :=
    ShortComplex.homologyMapIso (chainAt (relative P) k)
  let b : (relative Q).homology k ≅ (Cut Q k).homology :=
    ShortComplex.homologyMapIso (chainAt (relative Q) k)
  let m := ShortComplex.homologyMap (chainArrow (relativeMap f) k)
  let F := HomologicalComplex.homologyMap (relativeMap f) k
  have sq : F ≫ b.hom=a.hom ≫ m := chain_natural (relativeMap f) k
  have back : m ≫ b.inv=a.inv ≫ F := by
    apply (cancel_mono b.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, sq, Iso.inv_hom_id_assoc]
  change m ≫ b.inv ≫ (relativeHomologyIso Q k).hom=
    (a.inv ≫ (relativeHomologyIso P k).hom) ≫ _
  rw [← Category.assoc m b.inv, back, Category.assoc a.inv F]
  exact (congrArg (fun g => a.inv ≫ g) (relativeHomology_natural f k)).trans
    (Category.assoc a.inv (relativeHomologyIso P k).hom ((LocalRelativeHomology.integral k).map f)).symm

theorem classOf_send {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (z : Cycle P k) :
    classOf Q k (send f k z)=(LocalRelativeHomology.integral k).map f (classOf P k z) := by
  rw [classOf_apply,classOf_apply]
  change (readIso Q k).hom (represented (Cut Q k) (movedCycle (chainArrow (relativeMap f) k) z))=_
  rw [← represented_move]
  exact congrArg (fun m : (Cut P k).homology ⟶ Group Q k => m (represented (Cut P k) z))
    (readIso_natural f k)

theorem fill_after_map {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ)
    (x : Cycle P k) (y : Cycle Q k)
    (agree : (LocalRelativeHomology.integral k).map f (classOf P k x)=classOf Q k y) :
    ∃ w : (relative Q).X (k+1),(relative Q).d (k+1) k w=(relativeMap f).f k x.val-(y.val : (relative Q).X k) :=
  (classOf_eq Q k (send f k x) y).mp ((classOf_send f k x).trans agree)

/-- Both sheets use integer multiples of one chosen relative cycle. -/
def representative {P : TopPair.{0}} {k : ℕ} (h : Group P k) : Cycle P k :=
  (classOf_surjective P k h).choose

theorem representative_read {P : TopPair.{0}} {k : ℕ} (h : Group P k) :
    classOf P k (representative h)=h := (classOf_surjective P k h).choose_spec

theorem signed_read {P : TopPair.{0}} {k : ℕ} (h : Group P k) (s : ℤ) :
    classOf P k (s • representative h)=s • h := by
  calc
    _ = s • classOf P k (representative h) := by
      first
      | exact (classOf P k).map_smul s (representative h)
      | exact map_zsmul (classOf P k).toAddMonoidHom (representative h) s
      | simpa only [int_smul_eq_zsmul] using (classOf P k).map_smul s (representative h)
    _ = _ := congrArg (fun z : Group P k => s • z) (representative_read h)

theorem relativeMap_id (P : TopPair.{0}) : relativeMap (𝟙 P)=𝟙 (relative P) := by
  apply (cancel_epi (cokernel.π (mapComplex P.map))).mp
  rw [relativeMap_projection,Category.comp_id]
  change mapComplex (𝟙 P.fst) ≫ _=_
  rw [mapComplex_id,Category.id_comp]

theorem relativeMap_comp {P Q R : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
    relativeMap (f ≫ g)=relativeMap f ≫ relativeMap g := by
  apply (cancel_epi (cokernel.π (mapComplex P.map))).mp
  rw [relativeMap_projection,← Category.assoc,relativeMap_projection,Category.assoc,relativeMap_projection]
  change mapComplex (TopPair.Hom.fst f ≫ TopPair.Hom.fst g) ≫ _=_
  rw [mapComplex_comp,Category.assoc]

theorem relative_comp_apply {P Q R : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ R) (k : ℕ)
    (z : (relative P).X k) :
    (relativeMap (f ≫ g)).f k z=(relativeMap g).f k ((relativeMap f).f k z) := by
  rw [relativeMap_comp]
  rfl

theorem relative_boundary {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) (z : (relative P).X (k+1)) :
    (relative Q).d (k+1) k ((relativeMap f).f (k+1) z)=
      (relativeMap f).f k ((relative P).d (k+1) k z) :=
  congrArg (fun F : (relative P).X (k+1) ⟶ (relative Q).X k => F z) ((relativeMap f).comm (k+1) k)

end CriticalEmbedding.Coefficients.NormalChains

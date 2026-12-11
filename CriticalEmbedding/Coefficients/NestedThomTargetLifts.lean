import CriticalEmbedding.Coefficients.SignedNormalTotals
import CriticalEmbedding.Coefficients.RelativeCarrierResolution
import CriticalEmbedding.Coefficients.RelativeVerticalNormalization

/-!
# Lifting the same normal operators to the actual target resolution

A cut of an original flag evaluates its initial part and retains its
remaining part as target carrier labels. The coefficient is the actual
total-complex sign. The last cut is precisely the original ambient
evaluation after augmentation, and the first cut is the original local
normal operator. No homological invertibility is assumed in this construction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedNormalFlags NestedCarrierResolution NestedFlagHomotopies
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains SingularChainComparison
open scoped Classical BigOperators

attribute [local instance 2300] NestedThomEvaluation.gradedModule

variable {I : Type} [Preorder I] {a b r k m : ℕ}

def front (a b : ℕ) (v : Flag I (a+b)) : Flag I a where
  toFun i := v ⟨i.val,by omega⟩
  monotone' _ _ h := v.monotone (show _≤_ from h)

def tailFlag (a b : ℕ) (v : Flag I (a+b)) : Flag I b where
  toFun j := v ⟨a+j.val,by omega⟩
  monotone' _ _ h := v.monotone (show _≤_ by exact Nat.add_le_add_left h a)

theorem front_first (v : Flag I (a+b)) : front a b v 0=v 0 := rfl

theorem cut_point (v : Flag I (a+b)) : front a b v (Fin.last a)=tailFlag a b v 0 := rfl

theorem tail_last (v : Flag I (a+b)) : tailFlag a b v (Fin.last b)=v (Fin.last (a+b)) := rfl

theorem front_all (v : Flag I (a+0)) : front a 0 v=v := by
  apply OrderHom.ext
  funext i
  rfl

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) (N : I →o Carrier τ M)

def rooms : I →o Set M where
  toFun i := (N i).val.2
  monotone' _ _ h := (N.monotone h).2

local notation "R" => rooms τ N
local notation "P" => TopPair.ofSubset G
local notation:max "TG" r:arg k:arg => RelativeCarrierResolution.Group G R r k

/-- Each cut uses the first actual lifted simplex and the actual last
rectangle of its initial flag. Its output keeps the remaining flag. -/
def splitAt (A : NestedNormalFlags.Array τ G N a k m) (v : Flag I (a+b)) :
    SingularChain (SheetAt τ N v) k →ₗ[ℤ] TG b m :=
  (RelativeCarrierResolution.relativeInsert G R (tailFlag a b v) m).comp
    ((A (front a b v)).hom.comp (projection (sideDeck τ N v) k))

def splitRaw (A : NestedNormalFlags.Array τ G N a k m) : Raw τ N (a+b) k →ₗ[ℤ] TG b m :=
  Finsupp.linearCombination ℤ fun s => splitAt τ G N A s.labels (atom (liftAtom τ N s))

private theorem splitOnAtoms {Y : TopCat.{0}} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : SingularChain Y k →ₗ[ℤ] M) (h : ∀ σ,f (atom σ)=g (atom σ)) (c : SingularChain Y k) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro σ a
    have ha : Finsupp.single σ a=a • atom σ := by simp [atom,Finsupp.smul_single]
    rw [ha,map_zsmul,map_zsmul,h]
  exact DFunLike.congr_fun e c

private theorem agreeOnFlags {B : Type*} [AddCommGroup B] [Module ℤ B] (f g : Raw τ N r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ N v) k),
      f (attach τ N v k z)=g (attach τ N v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ N s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_zsmul,map_zsmul,← attach_lift τ N s,h]

theorem splitRaw_attach (A : NestedNormalFlags.Array τ G N a k m) (v : Flag I (a+b))
    (z : SingularChain (SheetAt τ N v) k) :
    splitRaw τ G N A (attach τ N v k z)=splitAt τ G N A v z := by
  refine splitOnAtoms ((splitRaw τ G N A).comp (attach τ N v k)) (splitAt τ G N A v) ?_ z
  intro σ
  rw [LinearMap.comp_apply,attach_atom]
  simp only [splitRaw,gen,Finsupp.linearCombination_single,one_smul,lift_label] <;> rfl

theorem splitRaw_flip (A : NestedNormalFlags.Array τ G N a k m) (z : Raw τ N (a+b) k) :
    splitRaw τ G N A (NestedCarrierResolution.flip τ N (a+b) k z)= -splitRaw τ G N A z := by
  have eq : (splitRaw τ G N A).comp (NestedCarrierResolution.flip τ N (a+b) k)= -splitRaw τ G N A := by
    apply agreeOnFlags
    intro v q
    simp only [LinearMap.comp_apply,attach_flip,splitRaw_attach,LinearMap.neg_apply]
    change RelativeCarrierResolution.relativeInsert G R (tailFlag a b v) m
        (A (front a b v) (projection (sideDeck τ N v) k (push (sideDeck τ N v) k q)))= -_
    rw [deck_changes_sign,map_neg,map_neg] <;> rfl
  exact DFunLike.congr_fun eq z

def splitSigned (A : NestedNormalFlags.Array τ G N a k m) : Signed τ N (a+b) k →ₗ[ℤ] TG b m :=
  (SignedCoinvariant.relation (NestedCarrierResolution.flip τ N (a+b) k)).liftQ
    (splitRaw τ G N A) (by
      rintro _ ⟨z,rfl⟩
      change splitRaw τ G N A (NestedCarrierResolution.flip τ N (a+b) k z+z)=0
      rw [map_add,splitRaw_flip,neg_add_cancel])

theorem splitSigned_project (A : NestedNormalFlags.Array τ G N a k m) (z : Raw τ N (a+b) k) :
    splitSigned τ G N A (project τ N (a+b) k z)=splitRaw τ G N A z := rfl

theorem splitSigned_flag (A : NestedNormalFlags.Array τ G N a k m) (v : Flag I (a+b))
    (z : SingularChain (SheetAt τ N v) k) :
    splitSigned τ G N A (project τ N (a+b) k (attach τ N v k z))=splitAt τ G N A v z :=
  splitRaw_attach τ G N A v z

abbrev Grid := (r k : ℕ) → TG r k

def put (r k : ℕ) : TG r k →ₗ[ℤ] Grid τ G N :=
  (LinearMap.single ℤ (fun i => (j : ℕ) → TG i j) r).comp
    (LinearMap.single ℤ (fun j => TG r j) k)

theorem put_same (r k : ℕ) (z : TG r k) : put τ G N r k z r k=z := by simp [put]

theorem put_row_ne (r k i j : ℕ) (ne : i≠r) (z : TG r k) : put τ G N r k z i j=0 := by
  simp [put,ne]

theorem put_degree_ne (r k j : ℕ) (ne : j≠k) (z : TG r k) : put τ G N r k z r j=0 := by
  simp [put,ne]

theorem put_support (r k i j : ℕ) (ne : i+j≠r+k) (z : TG r k) : put τ G N r k z i j=0 := by
  by_cases row : i=r
  · subst i
    exact put_degree_ne τ G N r k j (by omega) z
  · exact put_row_ne τ G N r k i j row z

def splitGraded (A : NestedNormalFlags.Array τ G N a k m) : Signed τ N (a+b) k →ₗ[ℤ] Grid τ G N :=
  (put τ G N b m).comp (splitSigned τ G N A)

theorem splitGraded_support (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+b) k)
    (i j : ℕ) (ne : i+j≠b+m) : splitGraded τ G N A q i j=0 :=
  put_support τ G N b m i j ne _

theorem splitGraded_degree_ne (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+b) k)
    (i j : ℕ) (ne : j≠m) : splitGraded τ G N A q i j=0 := by
  by_cases row : i=b
  · subst i
    exact put_degree_ne τ G N b m j ne _
  · exact put_row_ne τ G N b m i j row _

theorem splitGraded_row_ne (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+b) k)
    (i j : ℕ) (ne : i≠b) : splitGraded τ G N A q i j=0 :=
  put_row_ne τ G N b m i j ne _

def fullIso : relative P ≅ RelativeSmallChains.fullComplex G :=
  relativeIso P ≪≫ RelativeSmallChains.nativeIso G

theorem fullIso_inv_hom (j : ℕ) (z : RelativeSmallChains.FullGroup G j) :
    (fullIso G).hom.f j ((fullIso G).inv.f j z)=z := by
  have e := congrArg (fun f : RelativeSmallChains.fullComplex G ⟶ RelativeSmallChains.fullComplex G => f.f j)
    (fullIso G).inv_hom_id
  exact congrArg (fun f : (RelativeSmallChains.fullComplex G).X j ⟶
    (RelativeSmallChains.fullComplex G).X j => f z) e

def forgetGrid : Grid τ G N →ₗ[ℤ] NestedThomEvaluation.Graded P :=
  LinearMap.pi fun j => (((fullIso G).inv.f j).hom.comp (RelativeCarrierResolution.forget G R j)).comp
    ((LinearMap.proj j).comp (LinearMap.proj 0))

theorem forgetGrid_put_zero (j : ℕ) (z : TG 0 j) :
    forgetGrid τ G N (put τ G N 0 j z)=
      NestedThomEvaluation.put P j ((fullIso G).inv.f j (RelativeCarrierResolution.forget G R j z)) := by
  funext k
  by_cases eq : k=j
  · subst k
    simp [forgetGrid,put,NestedThomEvaluation.put] <;> rfl
  · simp [forgetGrid,put,NestedThomEvaluation.put,eq]

theorem forgetGrid_put_succ (i j : ℕ) (z : TG (i+1) j) :
    forgetGrid τ G N (put τ G N (i+1) j z)=0 := by
  funext k
  simp [forgetGrid,put]

theorem forget_splitSigned (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+0) k) :
    RelativeCarrierResolution.forget G R m (splitSigned τ G N (b := 0) A q)=
      (fullIso G).hom.f m (NestedThomEvaluation.evaluate τ G N A q) := by
  have eq : (RelativeCarrierResolution.forget G R m).comp (splitRaw τ G N (b := 0) A)=
      ((fullIso G).hom.f m).hom.comp (NestedThomEvaluation.raw τ G N A) := by
    apply agreeOnFlags
    intro v z
    simp only [LinearMap.comp_apply,splitRaw_attach,NestedThomEvaluation.raw_attach]
    change RelativeCarrierResolution.forget G R m
      (RelativeCarrierResolution.relativeInsert G R (tailFlag a 0 v) m
        (A (front a 0 v) (projection (sideDeck τ N v) k z)))=_
    rw [RelativeCarrierResolution.forget_relativeInsert]
    exact congrArg (fun x ↦ ((fullIso G).hom.f m).hom x)
      (NestedThomEvaluation.raw_attach τ G N A v z).symm
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

theorem forget_splitGraded_zero (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+0) k) :
    forgetGrid τ G N (splitGraded τ G N (b := 0) A q)=NestedThomEvaluation.graded τ G N A q := by
  rw [show splitGraded τ G N (b := 0) A q=put τ G N 0 m (splitSigned τ G N A q) from rfl,
    forgetGrid_put_zero,forget_splitSigned]
  apply congrArg (NestedThomEvaluation.put P m)
  have e := congrArg (fun f : relative P ⟶ relative P => f.f m) (fullIso G).hom_inv_id
  exact congrArg (fun f : (relative P).X m ⟶ (relative P).X m =>
    f (NestedThomEvaluation.evaluate τ G N A q)) e

theorem forget_splitGraded_succ (A : NestedNormalFlags.Array τ G N a k m) (q : Signed τ N (a+(b+1)) k) :
    forgetGrid τ G N (splitGraded τ G N (b := b+1) A q)=0 :=
  forgetGrid_put_succ τ G N b m _

private theorem forget_splitGraded_pos (hb : 0<b) (A : NestedNormalFlags.Array τ G N a k m)
    (q : Signed τ N (a+b) k) : forgetGrid τ G N (splitGraded τ G N (b := b) A q)=0 := by
  cases b with
  | zero => omega
  | succ b => exact forget_splitGraded_succ τ G N A q

def castSource {r s : ℕ} (h : r=s) (k : ℕ) : Signed τ N r k →ₗ[ℤ] Signed τ N s k := by
  subst s
  exact LinearMap.id

theorem castSource_refl (r k : ℕ) (q : Signed τ N r k) : castSource τ N rfl k q=q := rfl

variable {c : ℕ} (A : NestedFlagHomotopies.System τ G N c)

/-- The leading column is the same vertex normal operator on each
original flag, before any higher flag corrections. -/
def leading (r k : ℕ) : Signed τ N r k →ₗ[ℤ] TG r (c+k) :=
  (splitSigned τ G N (a := 0) (b := r) (A.value 0 k (c+k) rfl)).comp
    (castSource τ N (show r=0+r by omega) k)

def liftAt (r k : ℕ) : Signed τ N r k →ₗ[ℤ] Grid τ G N :=
  ∑ i : Fin (r+1), ((-1:ℤ)^(i.val*(r-i.val))) •
    ((splitGraded τ G N (b := r-i.val) (A.value i.val k (c+i.val+k) rfl)).comp
      (castSource τ N (show r=i.val+(r-i.val) by omega) k))

theorem liftAt_support (r k : ℕ) (q : Signed τ N r k) (i j : ℕ)
    (ne : i+j≠c+r+k) : liftAt τ G N A r k q i j=0 := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  have hp : p.val ≤ r := Nat.le_of_lt_succ p.isLt
  rw [splitGraded_support τ G N (a := p.val) (b := r-p.val) (k := k) (m := c+p.val+k) _ _ i j (by omega),smul_zero]

theorem liftAt_below (r k : ℕ) (q : Signed τ N r k) (i j : ℕ) (low : j<c) :
    liftAt τ G N A r k q i j=0 := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [splitGraded_degree_ne τ G N (a := p.val) (b := r-p.val) (k := k) (m := c+p.val+k) _ _ i j (by omega),smul_zero]

theorem liftAt_above (r k : ℕ) (q : Signed τ N r k) (i j : ℕ) (high : r < i) :
    liftAt τ G N A r k q i j=0 := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [splitGraded_row_ne τ G N (a := p.val) (b := r-p.val) (k := k) (m := c+p.val+k) _ _ i j (by omega),smul_zero]

theorem liftAt_top (r k : ℕ) (q : Signed τ N r k) :
    liftAt τ G N A r k q r (c+k)=leading τ G N A r k q := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single (0 : Fin (r+1))]
  · simp only [Fin.val_zero,Nat.zero_mul,Nat.sub_zero,pow_zero,one_smul]
    exact put_same τ G N r (c+k) _
  · intro p _ ne
    have pos : 0<p.val := by
      have nz : p.val≠0 := fun e => ne (Fin.ext e)
      omega
    rw [splitGraded_row_ne τ G N (a := p.val) (b := r-p.val) (k := k) (m := c+p.val+k) _ _ r (c+k) (by omega),smul_zero]
  · simp

theorem leading_vertex_cycle (t r : ℕ) (D : NestedFlagHomotopies.System τ G N (t+1)) (q : Signed τ N r 0) :
    RelativeCarrierResolution.vertical G R r t (leading τ G N D r 0 q)=0 := by
  let V := D.value 0 0 (t+1) rfl
  have eq : (RelativeCarrierResolution.vertical G R r t).comp (splitRaw τ G N (b := r) V)=0 := by
    apply agreeOnFlags
    intro v z
    simp only [LinearMap.comp_apply,splitRaw_attach,LinearMap.zero_apply]
    change RelativeCarrierResolution.vertical G R r t
      (RelativeCarrierResolution.relativeInsert G R (tailFlag 0 r v) (t+1)
        (V (front 0 r v) (projection (sideDeck τ N v) 0 z)))=0
    rw [RelativeCarrierResolution.relativeInsert_vertical]
    have closed := congrArg (fun B : NestedNormalFlags.Array τ G N 0 0 t =>
      B (front 0 r v) (projection (sideDeck τ N v) 0 z)) D.vertex_zero
    change (relative (region τ G (N (front 0 r v (Fin.last 0))))).d (t+1) t
      (V (front 0 r v) (projection (sideDeck τ N v) 0 z))=0 at closed
    exact (congrArg (RelativeCarrierResolution.relativeInsert G R (tailFlag 0 r v) t) closed).trans (map_zero _)
  let q₀ := castSource τ N (show r=0+r by omega) 0 q
  obtain ⟨z,hz⟩ := SignedCoinvariant.project_surjective (NestedCarrierResolution.flip τ N (0+r) 0) q₀
  change RelativeCarrierResolution.vertical G R r t (splitSigned τ G N V q₀)=0
  rw [←hz,splitSigned_project]
  exact DFunLike.congr_fun eq z

private theorem forget_last_piece (r k b : ℕ) (hb : b=0) (eq : r=r+b) (q : Signed τ N r k) :
    forgetGrid τ G N (splitGraded τ G N (b := b) (A.value r k (c+r+k) rfl)
      (castSource τ N eq k q)) = SignedNormalTotals.terms τ G N A r k q := by
  subst b
  exact forget_splitGraded_zero τ G N (A.value r k (c+r+k) rfl) q

private theorem integer_zero {U : Type*} [AddCommGroup U] (j : ℤ) : j • (0 : U) = 0 :=
  smul_zero _

theorem forget_liftAt (r k : ℕ) (q : Signed τ N r k) :
    forgetGrid τ G N (liftAt τ G N A r k q)=
      SignedNormalTotals.terms τ G N A r k q := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,map_zsmul]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp only [Fin.val_last,Nat.sub_self,Nat.mul_zero,pow_zero,one_smul]
    exact forget_last_piece τ G N A r k (r-r) (Nat.sub_self r) (by omega) q
  · intro p _ ne
    have lt : p.val<r := by
      have neq : p.val≠r := fun e => ne (Fin.ext e)
      omega
    rw [forget_splitGraded_pos τ G N (b := r-p.val) (by omega)]
    exact integer_zero _
  · simp

def liftTotal (n : ℕ) : diagonal τ N n →ₗ[ℤ] Grid τ G N :=
  ∑ p∈Finset.antidiagonal n,(liftAt τ G N A p.1 p.2).comp
    (((LinearMap.proj p.2).comp (LinearMap.proj p.1)).comp (diagonal τ N n).subtype)

theorem liftTotal_support (n : ℕ) (z : diagonal τ N n) (i j : ℕ) (ne : i+j≠c+n) :
    liftTotal τ G N A n z i j=0 := by
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have sum : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
  exact liftAt_support τ G N A p.1 p.2 (z.val p.1 p.2) i j (by omega)

theorem liftTotal_below (n : ℕ) (z : diagonal τ N n) (i j : ℕ) (low : j<c) :
    liftTotal τ G N A n z i j=0 := by
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  exact liftAt_below τ G N A p.1 p.2 (z.val p.1 p.2) i j low

theorem liftTotal_top (n : ℕ) (z : diagonal τ N n) :
    liftTotal τ G N A n z n c=leading τ G N A n 0 (z.val n 0) := by
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single (n,0)]
  · exact liftAt_top τ G N A n 0 (z.val n 0)
  · intro p hp ne
    have sum : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
    have lt : p.1<n := by
      have hn : p.1≠n := by
        intro eq
        apply ne
        apply Prod.ext eq
        omega
      omega
    exact liftAt_above τ G N A p.1 p.2 (z.val p.1 p.2) n c lt
  · intro absent
    exact False.elim (absent (Finset.mem_antidiagonal.mpr (Nat.add_zero n)))

/-- This is a graded map into the original target resolution in degree
c+n. Its chain identity is proved after the cut-face cancellation. -/
def targetValue (n : ℕ) : diagonal τ N n →ₗ[ℤ] RelativeCarrierResolution.diagonal G R (c+n) :=
  (liftTotal τ G N A n).codRestrict _ (liftTotal_support τ G N A n)

theorem targetValue_above (n : ℕ) (z : diagonal τ N n) :
    RelativeCarrierResolution.AboveFloor G R c (targetValue τ G N A n z).val := by
  refine ⟨liftTotal_below τ G N A n z,?_⟩
  intro r
  cases c with
  | zero => trivial
  | succ c =>
    change RelativeCarrierResolution.vertical G R r c (liftTotal τ G N A n z r (c+1))=0
    by_cases eq : r=n
    · subst r
      rw [liftTotal_top]
      exact leading_vertex_cycle τ G N c n A (z.val n 0)
    · rw [liftTotal_support τ G N A n z r (c+1) (by omega),map_zero]

/-- The very same submodule as the vertical truncation in degree n.
Its carrier and submodule operations depend only on the floor predicate,
before any construction of the truncated differential or homology. -/
private abbrev aboveFloorPart (room : I →o Set M) (c n : ℕ) : Submodule ℤ (RelativeCarrierResolution.diagonal G room (c+n)) where
  carrier := {q | RelativeCarrierResolution.AboveFloor G room c q.val}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro r
    cases c with
    | zero => trivial
    | succ k => exact map_zero _
  add_mem' {a b} ha hb := by
    refine ⟨fun r k hk => ?_,?_⟩
    · change a.val r k+b.val r k=0
      rw [ha.1 r k hk,hb.1 r k hk,add_zero]
    · intro r
      cases c with
      | zero => trivial
      | succ c =>
        change RelativeCarrierResolution.vertical G room r c (a.val r (c+1)+b.val r (c+1))=0
        rw [map_add,show RelativeCarrierResolution.vertical G room r c (a.val r (c+1))=0 from ha.2 r,
          show RelativeCarrierResolution.vertical G room r c (b.val r (c+1))=0 from hb.2 r,add_zero]
  smul_mem' a q hq := by
    refine ⟨fun r k hk => ?_,?_⟩
    · change a • q.val r k=0
      rw [hq.1 r k hk,smul_zero]
    · intro r
      cases c with
      | zero => trivial
      | succ c =>
        change RelativeCarrierResolution.vertical G room r c (a • q.val r (c+1))=0
        rw [map_zsmul,show RelativeCarrierResolution.vertical G room r c (q.val r (c+1))=0 from hq.2 r,smul_zero]

/-- The original graded lift lands in the target with the exact degree-c
cycles used by the relative truncation comparison. -/
def cutValue (n : ℕ) : diagonal τ N n →ₗ[ℤ] aboveFloorPart G R c n :=
  (targetValue τ G N A n).codRestrict _ (targetValue_above τ G N A n)

theorem forget_liftTotal (n : ℕ) (z : diagonal τ N n) :
    forgetGrid τ G N (liftTotal τ G N A n z)=
      SignedNormalTotals.diagonalSum τ G N (SignedNormalTotals.terms τ G N A) n z := by
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,map_sum,forget_liftAt] <;> rfl

/-- Augmentation recovers precisely the previous evaluation, including
its original relative quotient identification. -/
theorem targetValue_augmentation (n : ℕ) (z : diagonal τ N n) :
    RelativeCarrierResolution.augmentAt G R (c+n) (targetValue τ G N A n z)=
      (fullIso G).hom.f (c+n) (SignedNormalTotals.component τ G N A n z) := by
  have h := congrArg (fun v : NestedThomEvaluation.Graded P => (fullIso G).hom.f (c+n) (v (c+n)))
    (forget_liftTotal τ G N A n z)
  change (fullIso G).hom.f (c+n) ((fullIso G).inv.f (c+n)
    (RelativeCarrierResolution.forget G R (c+n) (liftTotal τ G N A n z 0 (c+n))))=_ at h
  rw [fullIso_inv_hom] at h
  exact h

#print axioms splitSigned
#print axioms liftTotal_below
#print axioms targetValue_augmentation
#print axioms liftAt_top
#print axioms cutValue

end CriticalEmbedding.Coefficients.NestedThomTargetLifts

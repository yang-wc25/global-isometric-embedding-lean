import CriticalEmbedding.Coefficients.NestedSplitFaceBoundary
import CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation

/-! The filtered normal lift commutes with the two actual integral
differentials. In each target row the two internal cuts have a shared
face, and at the first cut only the ordinary local normal operator
remains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomLiftBoundary

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function
open NestedNormalFlags NestedFlagHomotopies NestedCarrierResolution NestedThomTargetLifts
open NestedFlagCuts NestedSplitBoundary SingularChainComparison
open scoped Classical BigOperators

variable {I : Type} [Preorder I] {X M : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) (N : I →o Carrier τ M)
  {c : ℕ} (A : NestedFlagHomotopies.System τ «G» N c)
local notation "R" => rooms τ N
local notation:max "TG" r:arg k:arg => RelativeCarrierResolution.Group «G» R r k
local notation:max "dH" b:arg k:arg => RelativeCarrierResolution.horizontal «G» R b k
local notation:max "dV" b:arg k:arg => RelativeCarrierResolution.vertical «G» R b k
local notation "at₀" => liftAt τ «G» N A
local notation "P" => TopPair.ofSubset «G»

theorem index_read (r k : ℕ) (i : Fin (r+1)) (q : Signed τ N r k) :
    at₀ r k q (r-i.val) (c+i.val+k)=cutSign i.val (r-i.val) •
      splitSigned τ «G» N (b := r-i.val) (A.value i.val k (c+i.val+k) rfl)
        (castSource τ N (show r=i.val+(r-i.val) by omega) k q) := by
  simp only [liftAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · exact congrArg (fun x : TG (r-i.val) (c+i.val+k) => cutSign i.val (r-i.val) • x) (put_same τ «G» N (r-i.val) (c+i.val+k) _)
  · intro j _ ne
    have distinct : i.val≠j.val := fun e => ne (Fin.ext e.symm)
    rw [splitGraded_row_ne τ «G» N (a := j.val) (b := r-j.val) (k := k) (m := c+j.val+k)
      _ _ (r-i.val) (c+i.val+k) (by have hi := i.isLt; have hj := j.isLt; omega),smul_zero]
  · simp

theorem slot {r k a b t : ℕ} (row : r=a+b) (deg : c+a+k=t) (q : Signed τ N r k) :
    at₀ r k q b t=cutSign a b • splitSigned τ «G» N (b := b) (A.value a k t deg) (castSource τ N row k q) := by
  subst t
  have cut : r-a=b := by omega
  subst b
  exact index_read τ «G» N A r k ⟨a,by omega⟩ q

theorem cast_vertical {r s : ℕ} (h : r=s) (k : ℕ) (q : Signed τ N r (k+1)) :
    verticalD τ N s k (castSource τ N h (k+1) q)=castSource τ N h k (verticalD τ N r k q) := by
  subst s
  rfl

def firstInput (b m : ℕ) : (r k : ℕ) → Signed τ N r k → TG b m
  | 0,_,_ => 0
  | r+1,k,q => at₀ r k (horizontalD τ N r k q) b m

def secondInput (b m : ℕ) : (r k : ℕ) → Signed τ N r k → TG b m
  | _,0,_ => 0
  | r,k+1,q => ((-1:ℤ)^r) • at₀ r k (verticalD τ N r k q) b m

local notation "hIn" => firstInput τ «G» N A
local notation "vIn" => secondInput τ «G» N A

private theorem split_smul {Z : Type*} [AddCommGroup Z] (a b : ℕ) (x y : Z) :
    ((-1:ℤ)^b) • (cutSign (a+1) b • (x+parity (a+1) • y))=
      (cutSign (a+1) b * (-1)^b) • x+
      ((-1:ℤ)^(a+b+1)) • (cutSign (a+1) b • y) := by
  rw [NestedThomEvaluation.parity_pow,smul_add,smul_add]
  simp only [←mul_smul]
  apply congrArg₂ (fun u v : Z => u+v)
  · exact congrArg (fun t : ℤ => t • x) (mul_comm _ _)
  · apply congrArg (fun t : ℤ => t • y)
    have e : ((-1:ℤ)^(a+b+1))=(-1)^b*(-1)^(a+1) := by
      rw [←pow_add]
      congr 1
      omega
    rw [e]
    ring

private theorem combine_zero {Z : Type*} [AddCommGroup Z] (a b : ℕ) {x y u : Z}
    (face : (cutSign (a+1) b * (-1)^b) • x + cutSign a (b+1) • y = cutSign a b • u) :
    cutSign a (b+1) • y + ((-1:ℤ)^b) • (cutSign (a+1) b • x) = cutSign a b • u := by
  rw [←mul_smul,mul_comm ((-1:ℤ)^b),add_comm]
  exact face

private theorem combine_succ {Z : Type*} [AddCommGroup Z] (a b : ℕ) {x y u : Z} (z : Z)
    (face : (cutSign (a+1) b * (-1)^b) • x + cutSign a (b+1) • y = cutSign a b • u) :
    cutSign a (b+1) • y + ((-1:ℤ)^b) • (cutSign (a+1) b • (x + parity (a+1) • z)) =
      cutSign a b • u + ((-1:ℤ)^(a+b+1)) • (cutSign (a+1) b • z) := by
  rw [split_smul,←add_assoc,add_comm (cutSign a (b+1) • y),face]

/-- Interior cut when there are no singular faces of the input. -/
private theorem interior_zero (a b : ℕ) (q : Signed τ N (a+b+1) 0) :
    dH b (c+a) (at₀ (a+b+1) 0 q (b+1) (c+a))+
    ((-1:ℤ)^b) • dV b (c+a) (at₀ (a+b+1) 0 q b (c+a+1))=
      hIn b (c+a) (a+b+1) 0 q+vIn b (c+a) (a+b+1) 0 q := by
  change _=at₀ (a+b) 0 (horizontalD τ N (a+b) 0 q) b (c+a)+0
  rw [add_zero,slot τ «G» N A (r := a+b+1) (a := a) (b := b+1) (k := 0) (t := c+a) rfl rfl q,
    slot τ «G» N A (a := a+1) (b := b) (r := a+b+1) (k := 0) (t := c+a+1) (by omega) (by omega) q,
    slot τ «G» N A (a := a) (b := b) (k := 0) (t := c+a) rfl rfl (horizontalD τ N (a+b) 0 q),
    map_zsmul,map_zsmul,split_target τ «G» N (a := a+1) (b := b) (k := 0) (m := c+a),
    A.next_zero a (c+a) rfl]
  exact combine_zero a b (split_horizontal τ «G» N (a := a) (b := b) (A.value a 0 (c+a) rfl) q)

private theorem interior_succ (a b k : ℕ) (q : Signed τ N (a+b+1) (k+1)) :
    dH b (c+a+(k+1)) (at₀ (a+b+1) (k+1) q (b+1) (c+a+(k+1)))+
    ((-1:ℤ)^b) • dV b (c+a+(k+1)) (at₀ (a+b+1) (k+1) q b (c+a+(k+1)+1))=
      hIn b (c+a+(k+1)) (a+b+1) (k+1) q+vIn b (c+a+(k+1)) (a+b+1) (k+1) q := by
  let m := c+a+(k+1)
  let h : c+(a+1)+k=m := by dsimp [m]; omega
  let U := A.value a (k+1) m rfl
  change dH b m (at₀ (a+b+1) (k+1) q (b+1) m)+
    ((-1:ℤ)^b) • dV b m (at₀ (a+b+1) (k+1) q b (m+1))=
    at₀ (a+b) (k+1) (horizontalD τ N (a+b) (k+1) q) b m+
      ((-1:ℤ)^(a+b+1)) • at₀ (a+b+1) k (verticalD τ N (a+b+1) k q) b m
  rw [slot τ «G» N A (r := a+b+1) (a := a) (b := b+1) (k := k+1) (t := m) rfl rfl q,
    slot τ «G» N A (a := a+1) (b := b) (r := a+b+1) (k := k+1) (t := m+1) (by omega) (by dsimp [m]; omega) q,
    slot τ «G» N A (a := a) (b := b) (k := k+1) (t := m) rfl rfl (horizontalD τ N (a+b) (k+1) q),
    slot τ «G» N A (a := a+1) (b := b) (r := a+b+1) (k := k) (t := m) (by omega) h (verticalD τ N (a+b+1) k q),
    map_zsmul,map_zsmul,split_target τ «G» N (a := a+1) (b := b) (k := k+1) (m := m),
    A.next_succ a k m h,split_add_scale,split_source,cast_vertical]
  exact combine_succ a b _ (split_horizontal τ «G» N (a := a) (b := b) U q)

private theorem leading_succ (b k : ℕ) (q : Signed τ N b (k+1)) :
    dV b (c+k) (leading τ «G» N A b (k+1) q)=leading τ «G» N A b k (verticalD τ N b k q) := by
  let h : b = 0+b := by omega
  change dV b (c+k) (splitSigned τ «G» N (a := 0) (b := b) (A.value 0 (k+1) (c+k+1) rfl)
      (castSource τ N h (k+1) q)) =
    splitSigned τ «G» N (a := 0) (b := b) (A.value 0 k (c+k) rfl)
      (castSource τ N h k (verticalD τ N b k q))
  rw [split_target τ «G» N (a := 0) (b := b) (k := k+1) (m := c+k),
    A.vertex_succ k,split_source,cast_vertical]

private theorem no_first_at_top (b m k : ℕ) (q : Signed τ N b k) :
    hIn b m b k q=0 := by
  cases b with
  | zero => rfl
  | succ b => exact liftAt_above τ «G» N A b k _ (b+1) m (by omega)

private theorem vertex_endpoint {S : ℕ → Type*} {Y Z : Type*} [Zero Z]
    {j t : ℕ} (e : j = t+1) (d : Y → Z)
    (x : (n : ℕ) → S n → Y) (v : S (t+1) → Y)
    (seen : ∀ u, x (t+1) u = v u) (closed : ∀ u, d (v u) = 0)
    (w : S j) : d (x j w) = 0 := by
  subst j
  exact (congrArg d (seen w)).trans (closed w)

private theorem successor_endpoint {Y Z : Type*} (d : Y → Z)
    {x y : Y} {u v : Z} (seen : x = y) (edge : d y = v) (back : u = v) :
    d x = u :=
  (congrArg d seen).trans (edge.trans back.symm)

private theorem top_vertical_zero (b m : ℕ) (e : c = m+1) (q : Signed τ N b 0) :
    dV b m (at₀ b 0 q b (m+1)) = 0 :=
  vertex_endpoint (S := NestedFlagHomotopies.System τ «G» N)
    (Y := TG b (m+1)) (Z := TG b m) (j := c) (t := m) e (dV b m)
    (fun _ D => liftAt τ «G» N D b 0 q b (m+1))
    (fun D => leading τ «G» N D b 0 q)
    (fun D => liftAt_top τ «G» N D b 0 q)
    (fun D => leading_vertex_cycle τ «G» N m b D q) A

private theorem top_vertical_succ (b k : ℕ) (q : Signed τ N b (k+1)) :
    dV b (c+k) (at₀ b (k+1) q b (c+k+1)) =
      at₀ b k (verticalD τ N b k q) b (c+k) :=
  successor_endpoint (Y := TG b (c+k+1)) (Z := TG b (c+k))
    (dV b (c+k)) (liftAt_top τ «G» N A b (k+1) q)
    (leading_succ τ «G» N A b k q)
    (liftAt_top τ «G» N A b k (verticalD τ N b k q))

private theorem top_row (b m k : ℕ) (deg : b+m+1=c+b+k) (q : Signed τ N b k) :
    dH b m (at₀ b k q (b+1) m)+((-1:ℤ)^b) • dV b m (at₀ b k q b (m+1))=
      hIn b m b k q+vIn b m b k q := by
  rw [liftAt_above τ «G» N A b k q (b+1) m (by omega),map_zero,zero_add,
    no_first_at_top,zero_add]
  cases k with
  | zero =>
    change _ = 0
    rw [top_vertical_zero τ «G» N A b m (by omega) q,smul_zero]
  | succ k =>
    have e : m = c+k := by omega
    subst m
    exact congrArg (fun z : TG b (c+k) => ((-1 : ℤ)^b) • z)
      (top_vertical_succ τ «G» N A b k q)

theorem cell_boundary (r k : ℕ) (q : Signed τ N r k) (b m : ℕ) :
    dH b m (at₀ r k q (b+1) m)+((-1:ℤ)^b) • dV b m (at₀ r k q b (m+1))=
      hIn b m r k q+vIn b m r k q := by
  by_cases deg : b+m+1=c+r+k
  · rcases lt_trichotomy r b with high | eq | low
    · rw [liftAt_above τ «G» N A r k q (b+1) m (by omega),
        liftAt_above τ «G» N A r k q b (m+1) high,map_zero,map_zero,smul_zero,add_zero]
      have h : hIn b m r k q=0 := by
        cases r with
        | zero => rfl
        | succ r => exact liftAt_above τ «G» N A r k _ b m (by omega)
      rw [h,zero_add]
      cases k with
      | zero => rfl
      | succ k =>
        change 0=((-1:ℤ)^r) • at₀ r k _ b m
        rw [liftAt_above τ «G» N A r k _ b m high,smul_zero]
    · subst r
      exact top_row τ «G» N A b m k deg q
    · obtain ⟨a,ea⟩ : ∃ a,r=a+b+1 := ⟨r-b-1,by omega⟩
      subst r
      have em : m=c+a+k := by omega
      subst m
      cases k with
      | zero => exact interior_zero τ «G» N A a b q
      | succ k => exact interior_succ τ «G» N A a b k q
  · rw [liftAt_support τ «G» N A r k q (b+1) m (by omega),
      liftAt_support τ «G» N A r k q b (m+1) (by omega),map_zero,map_zero,smul_zero,add_zero]
    have h : hIn b m r k q=0 := by
      cases r with
      | zero => rfl
      | succ r => exact liftAt_support τ «G» N A r k _ b m (by omega)
    rw [h,zero_add]
    cases k with
    | zero => rfl
    | succ k =>
      change 0=((-1:ℤ)^r) • at₀ r k _ b m
      rw [liftAt_support τ «G» N A r k _ b m (by omega),smul_zero]

theorem liftTotal_read (n : ℕ) (z : diagonal τ N n) (b m : ℕ) :
    liftTotal τ «G» N A n z b m=
      ∑ p∈Finset.antidiagonal n,at₀ p.1 p.2 (z.val p.1 p.2) b m := by
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]

theorem diagonal_inputs (n b m : ℕ) (z : diagonal τ N (n+1)) :
    (∑ p∈Finset.antidiagonal (n+1),hIn b m p.1 p.2 (z.val p.1 p.2))+
    (∑ p∈Finset.antidiagonal (n+1),vIn b m p.1 p.2 (z.val p.1 p.2))=
    liftTotal τ «G» N A n (totalD τ N n z) b m := by
  rw [liftTotal_read,
    Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => hIn b m p.1 p.2 (z.val p.1 p.2)),
    Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => vIn b m p.1 p.2 (z.val p.1 p.2))]
  simp only [firstInput,secondInput,add_zero,zero_add]
  rw [←Finset.sum_add_distrib]
  change (∑ p∈Finset.antidiagonal n,_)=∑ p∈Finset.antidiagonal n,_
  apply Finset.sum_congr rfl
  intro p _
  change at₀ p.1 p.2 (horizontalD τ N p.1 p.2 (z.val (p.1+1) p.2)) b m+
    ((-1:ℤ)^p.1) • at₀ p.1 p.2 (verticalD τ N p.1 p.2 (z.val p.1 (p.2+1))) b m=
    at₀ p.1 p.2 (horizontalD τ N p.1 p.2 (z.val (p.1+1) p.2)+
      ((-1:ℤ)^p.1) • verticalD τ N p.1 p.2 (z.val p.1 (p.2+1))) b m
  rw [map_add,map_zsmul] <;> rfl

theorem total_boundary (n : ℕ) (z : diagonal τ N (n+1)) :
    RelativeCarrierResolution.boundary «G» R (c+n) (targetValue τ «G» N A (n+1) z)=
      targetValue τ «G» N A n (totalD τ N n z) := by
  apply Subtype.ext
  funext b m
  change dH b m (liftTotal τ «G» N A (n+1) z (b+1) m)+
    ((-1:ℤ)^b) • dV b m (liftTotal τ «G» N A (n+1) z b (m+1))=
      liftTotal τ «G» N A n (totalD τ N n z) b m
  rw [←diagonal_inputs τ «G» N A n b m z,liftTotal_read,liftTotal_read,
    map_sum,map_sum,Finset.smul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => cell_boundary τ «G» N A p.1 p.2 (z.val p.1 p.2) b m

def liftChain : total τ N ⟶ RelativeCarrierResolution.cutTotal «G» R c :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (cutValue τ «G» N A n)) (fun n => by
    rw [total_d,RelativeCarrierResolution.cutTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (total_boundary τ «G» N A n z))

theorem liftChain_f (n : ℕ) :
    (liftChain τ «G» N A).f n=ModuleCat.ofHom (cutValue τ «G» N A n) := rfl

/-- Forgetting all carrier flags gives the actual original system map,
including its value in the module of cycles at the first degree. -/
theorem liftChain_augmentation :
    liftChain τ «G» N A ≫ RelativeTruncatedAugmentation.chainMap «G» R c=
      SignedNormalTotals.systemMap τ «G» N A := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply NormalCycleTruncation.inclusion_injective P c n
  change NormalCycleTruncation.inclusion P c n
    ((RelativeTruncatedAugmentation.chainMap «G» R c).f n (cutValue τ «G» N A n z))=
    NormalCycleTruncation.inclusion P c n (SignedNormalTotals.value τ «G» N A n z)
  rw [RelativeTruncatedAugmentation.chainMap_read,SignedNormalTotals.value_read]
  change (fullIso «G»).inv.f (c+n)
    (RelativeCarrierResolution.augmentAt «G» R (c+n) (targetValue τ «G» N A n z))=_
  rw [targetValue_augmentation]
  have e := congrArg (fun f : relative P ⟶ relative P => f.f (c+n)) (fullIso «G»).hom_inv_id
  exact congrArg (fun f : (relative P).X (c+n) ⟶ (relative P).X (c+n) =>
    f (SignedNormalTotals.component τ «G» N A n z)) e

#print axioms cell_boundary
#print axioms liftChain
#print axioms liftChain_augmentation
#print axioms index_read
#print axioms slot
#print axioms cast_vertical
#print axioms firstInput
#print axioms secondInput
#print axioms liftTotal_read
#print axioms diagonal_inputs
#print axioms total_boundary
#print axioms liftChain_f

end CriticalEmbedding.Coefficients.NestedThomLiftBoundary

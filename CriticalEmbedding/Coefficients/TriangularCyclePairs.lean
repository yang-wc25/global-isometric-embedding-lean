import CriticalEmbedding.Coefficients.TriangularColumnBounds
import CriticalEmbedding.Coefficients.LeadingColumnComparison
import CriticalEmbedding.Coefficients.OriginalCarrierAugmentation

/-! A relative cycle in the mapping cone consists of a signed cycle
and a target chain whose boundary is its actual triangular image.
Subtracting a signed source correction and a relative filling preserves
these two identities. The first correction clears the signed entry of
the highest horizontal column. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory Function NestedCarrierResolution NestedNormalFlags NestedFlagHomotopies
open SignedNormalChainComparison NormalProductHomology SignedSubspaceChains
open CategoryTheory.Limits HomologicalComplex
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M) {c : ℕ}
local notation "R" => rooms τ N
local notation "S" => diagonal τ N
local notation "T" => columnAt G R c
local notation "dS" => totalD τ N
local notation "dT" => columnBoundary G R c
variable (A : NestedFlagHomotopies.System τ G N c)
local notation "F" => cutValue τ G N A

def ChainLaw : Prop := ∀ n (a : S (n+1)),dT n (F (n+1) a)=F n (dS n a)

@[ext] structure CyclePair (n : ℕ) where
  source : S n
  target : T (n+1)
  closed : (total τ N).d n (n-1) source=0
  bound : dT n target=F n source

local notation:max "Pair" n:arg => CyclePair τ G N A n

theorem two_cut_boundaries (n : ℕ) (w : T (n+2)) : dT n (dT (n+1) w)=0 :=
  Subtype.ext (RelativeCarrierResolution.boundary_squared G R (c+n) w.val)

def CyclePair.remove (law : ChainLaw τ G N A) {n : ℕ} (x : Pair n) (a : S (n+1)) (b : T (n+2)) : Pair n where
  source := x.source-dS n a
  target := x.target-F (n+1) a-dT (n+1) b
  closed := by
    have d2 := congrArg (fun f : (total τ N).X (n+1) ⟶ (total τ N).X (n-1) => f a)
      ((total τ N).d_comp_d (n+1) n (n-1))
    rw [total_d] at d2
    rw [map_sub,x.closed,show (total τ N).d n (n-1) (dS n a)=0 from d2,sub_self]
  bound := by
    rw [map_sub,map_sub,x.bound,law,two_cut_boundaries,sub_zero,map_sub]

theorem CyclePair.remove_twice (law : ChainLaw τ G N A) {n : ℕ} (x : Pair n)
    (a d : S (n+1)) (b e : T (n+2)) :
    CyclePair.remove τ G N A law (CyclePair.remove τ G N A law x a b) d e=
      CyclePair.remove τ G N A law x (a+d) (b+e) := by
  apply CyclePair.ext
  · change (x.source-dS n a)-dS n d=x.source-dS n (a+d)
    rw [map_add]
    abel
  · change x.target-F (n+1) a-dT (n+1) b-F (n+1) d-dT (n+1) e=
      x.target-F (n+1) (a+d)-dT (n+1) (b+e)
    rw [map_add,map_add]
    abel

def PairBelow {n : ℕ} (r : ℕ) (x : Pair n) : Prop :=
  BelowRow r x.source.val ∧ BelowRow r x.target.val.val

theorem remove_below {n r : ℕ} {x : Pair n} (law : ChainLaw τ G N A) (bound : PairBelow τ G N A r x)
    (a : S (n+1)) (ha : BelowRow r a.val) (b : T (n+2)) (hb : BelowRow r b.val.val) :
    PairBelow τ G N A r (CyclePair.remove τ G N A law x a b) :=
  ⟨bound.1.sub (signedD_below τ N a ha),
    (bound.2.sub (cutValue_below τ G N A ha)).sub (normalD_below τ G N b hb)⟩

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i,Operator (deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
  (off : ∀ i k,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
local notation "E" => NestedFlagTransport.elected τ G N sq fr entry edge off
local notation "L" => leading τ G N E
local notation "rem" => CyclePair.remove τ G N E
variable (iso : ∀ i k,IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k))

include iso in
theorem clear_source_column {n r : ℕ} (law : ChainLaw τ G N E) (x : CyclePair τ G N E n)
    (bound : PairBelow τ G N E (r+1) x) :
    ∃ a : S (n+1),BelowRow (r+1) a.val ∧ BelowRow r (rem law x a 0).source.val := by
  by_cases fits : r≤n
  · let k := n-r
    have deg : r+k=n := by dsimp [k]; omega
    have cl : SignedColumnCycle τ N r k (x.source.val r k) := by
      cases e : k with
      | zero => trivial
      | succ j =>
        have h := (NestedCarrierResolution.Augmented.source_closed_iff τ N n x.source).mp x.closed r j
        rw [bound.1 (r+1) j le_rfl,map_zero,zero_add] at h
        change verticalD τ N r j (x.source.val r (j+1))=0
        exact (double_sign r _).symm.trans ((congrArg (fun q => ((-1:ℤ)^r) • q) h).trans (smul_zero _))
    let w := ((-1:ℤ)^r) • x.target.val.val r (c+k+1)
    have pay : RelativeCarrierResolution.vertical G R r (c+k) w=L r k (x.source.val r k) := by
      have h := congrArg (fun q : T n => q.val.val r (c+k)) x.bound
      rw [normalD_read τ G N x.target bound.2,cutValue_top τ G N E deg x.source bound.1] at h
      change RelativeCarrierResolution.vertical G R r (c+k) (((-1:ℤ)^r) • _)=_
      rw [map_smul]
      exact h
    obtain ⟨u,hu⟩ := leading_fillings τ G N sq fr entry edge off r k (fun i => iso i k) _ cl w pay
    let a := signedSlot τ N r (k+1) (show r+(k+1)=n+1 by omega) (((-1:ℤ)^r) • u)
    have ha : BelowRow (r+1) a.val := signedSlot_below τ N _ _
    refine ⟨a,ha,(bound.1.sub (signedD_below τ N a ha)).tighten ?_⟩
    intro j
    by_cases eq : j=k
    · subst j
      change x.source.val r k-(dS n a).val r k=0
      rw [signedD_read τ N a ha,signedSlot_at,map_smul,double_sign,hu,sub_self]
    · exact (rem law x a 0).source.property r j (by omega)
  · refine ⟨0,fun _ _ _ => rfl,?_⟩
    apply (bound.1.sub (signedD_below τ N (0 : S (n+1)) (fun _ _ _ => rfl))).tighten
    intro k
    exact (rem law x 0 0).source.property r k (by omega)

#print axioms ChainLaw
#print axioms CyclePair
#print axioms two_cut_boundaries
#print axioms CyclePair.remove
#print axioms CyclePair.remove_twice
#print axioms PairBelow
#print axioms remove_below
#print axioms clear_source_column

end CriticalEmbedding.Coefficients.NestedThomTargetLifts

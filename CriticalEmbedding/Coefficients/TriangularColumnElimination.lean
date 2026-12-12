import CriticalEmbedding.Coefficients.TriangularCyclePairs

/-! Once the source entry of the highest column is zero, the target
entry is a vertical cycle. A local signed representative cancels it up
to a vertical boundary. Each correction lowers the largest remaining
column of the cone cycle; finite induction gives an actual total
filling with both components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Function NestedCarrierResolution NestedNormalFlags
open SignedNormalChainComparison NormalProductHomology SignedSubspaceChains
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M) {c : ℕ}
local notation "R" => rooms τ N
local notation "S" => diagonal τ N
local notation "T" => columnAt G R c
local notation "dS" => totalD τ N
local notation "dT" => columnBoundary G R c

private theorem cyclic_slot {n r k : ℕ} (deg : r+k=n+1) (p : Signed τ N r k) (cl : SignedColumnCycle τ N r k p) :
    BelowRow r (dS n (signedSlot τ N r k deg p)).val := by
  apply (signedD_below τ N _ (signedSlot_below τ N deg p)).tighten
  intro j
  cases k with
  | zero => exact (dS n (signedSlot τ N r 0 deg p)).property r j (by omega)
  | succ k =>
    by_cases eq : j=k
    · subst j
      rw [signedD_read τ N _ (signedSlot_below τ N deg p),signedSlot_at,
        show verticalD τ N r k p=0 from cl,smul_zero]
    · exact (dS n (signedSlot τ N r (k+1) deg p)).property r j (by omega)

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i,Operator (deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
  (off : ∀ i k,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
local notation "E" => NestedFlagTransport.elected τ G N sq fr entry edge off
local notation "F" => cutValue τ G N E
local notation "L" => leading τ G N E
local notation:max "Pair" n:arg => CyclePair τ G N E n
local notation "rem" => CyclePair.remove τ G N E
local notation "band" => PairBelow τ G N E
variable (iso : ∀ i k,IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k))
variable (law : ChainLaw τ G N (NestedFlagTransport.elected τ G N sq fr entry edge off))

include iso in
theorem clear_target_column {n r : ℕ} (x : Pair n) (src : BelowRow r x.source.val)
    (bound : BelowRow (r+1) x.target.val.val) :
    ∃ a : S (n+1),∃ b : T (n+2),band r (rem law x a b) := by
  by_cases fits : r≤n+1
  · let k := n+1-r
    have deg : r+k=n+1 := by dsimp [k]; omega
    let q := x.target.val.val r (c+k)
    have cl : RelativeCarrierResolution.VerticalCycle G R r (c+k) q := by
      dsimp only [q]
      cases e : k with
      | zero => exact x.target.property.2 r
      | succ j =>
        have bnd := congrArg (fun t : T n => t.val.val r (c+j)) x.bound
        rw [normalD_read τ G N x.target bound] at bnd
        have h := bnd.trans (cutValue_below τ G N E src r (c+j) le_rfl)
        exact (double_sign r _).symm.trans ((congrArg (fun t => ((-1:ℤ)^r) • t) h).trans (smul_zero _))
    obtain ⟨p,cp,w,hw⟩ := leading_representatives τ G N sq fr entry edge off r k (fun i => iso i k) q cl
    let a := signedSlot τ N r k deg p
    let b := normalSlot τ G N r k (show r+(k+1)=n+2 by omega) (((-1:ℤ)^r) • w)
    have ha : BelowRow (r+1) a.val := signedSlot_below τ N _ _
    have hb : BelowRow (r+1) b.val.val := normalSlot_below τ G N _ _
    refine ⟨a,b,src.sub (cyclic_slot τ N deg p cp),?_⟩
    apply ((bound.sub (cutValue_below τ G N E ha)).sub (normalD_below τ G N b hb)).tighten
    intro j
    by_cases eq : j=c+k
    · subst j
      change q-(F (n+1) a).val.val r (c+k)-(dT (n+1) b).val.val r (c+k)=0
      rw [cutValue_top τ G N E deg a ha,signedSlot_at,normalD_read τ G N b hb,normalSlot_at,map_smul,
        double_sign,hw,sub_self]
    · exact (rem law x a b).target.val.property r j (by omega)
  · let y := rem law x 0 0
    have hs : y.source=x.source := by change x.source-dS n 0=x.source; rw [map_zero,sub_zero]
    have ht : y.target=x.target := by change x.target-F (n+1) 0-dT (n+1) 0=x.target; rw [map_zero,map_zero,sub_zero,sub_zero]
    refine ⟨0,0,?_,?_⟩
    · change BelowRow r y.source.val
      rwa [hs]
    · change BelowRow r y.target.val.val
      rw [ht]
      apply bound.tighten
      intro j
      by_cases low : j<c
      · exact x.target.property.1 r j low
      · exact x.target.val.property r j (by omega)

include iso in
theorem remove_column {n r : ℕ} (x : Pair n) (bound : band (r+1) x) :
    ∃ a : S (n+1),∃ b : T (n+2),band r (rem law x a b) := by
  obtain ⟨a,ha,clear⟩ := clear_source_column τ G N sq fr entry edge off iso law x bound
  let y := rem law x a 0
  have hy : band (r+1) y := remove_below τ G N E law bound a ha 0 (fun _ _ _ => rfl)
  obtain ⟨u,v,cleared⟩ := clear_target_column τ G N sq fr entry edge off iso law y clear hy.2
  refine ⟨a+u,v,?_⟩
  change band r (rem law (rem law x a 0) u v) at cleared
  rwa [CyclePair.remove_twice,zero_add] at cleared

include iso law in
theorem cone_filling_below {n : ℕ} (j : ℕ) (x : Pair n) (bound : band j x) :
    ∃ a : S (n+1),∃ b : T (n+2),dS n a=x.source ∧ dT (n+1) b=x.target-F (n+1) a := by
  induction j generalizing x with
  | zero =>
    have ps : x.source=0 := Subtype.ext (funext fun r => funext fun k => bound.1 r k (Nat.zero_le _))
    have pt : x.target=0 := Subtype.ext (Subtype.ext (funext fun r => funext fun k => bound.2 r k (Nat.zero_le _)))
    exact ⟨0,0,by rw [map_zero,ps],by rw [map_zero,map_zero,pt,sub_self]⟩
  | succ j ih =>
    obtain ⟨a,b,small⟩ := remove_column τ G N sq fr entry edge off iso law x bound
    obtain ⟨u,v,hu,hv⟩ := ih (rem law x a b) small
    change dS n u=x.source-dS n a at hu
    change dT (n+1) v=(x.target-F (n+1) a-dT (n+1) b)-F (n+1) u at hv
    refine ⟨a+u,b+v,?_,?_⟩
    · rw [map_add,hu]; abel
    · rw [map_add,hv,map_add]; abel

include iso law in
theorem cone_filling {n : ℕ} (x : Pair n) :
    ∃ a : S (n+1),∃ b : T (n+2),dS n a=x.source ∧ dT (n+1) b=x.target-F (n+1) a := by
  apply cone_filling_below τ G N sq fr entry edge off iso law (n+2) x
  constructor
  · exact fun r k high => x.source.property r k (by omega)
  · intro r k high
    by_cases low : k<c
    · exact x.target.property.1 r k low
    · exact x.target.val.property r k (by omega)

#print axioms clear_target_column
#print axioms remove_column
#print axioms cone_filling_below
#print axioms cone_filling

end CriticalEmbedding.Coefficients.NestedThomTargetLifts

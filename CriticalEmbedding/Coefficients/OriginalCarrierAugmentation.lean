import CriticalEmbedding.Coefficients.AugmentedCarrierFiltration
import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-!
# The original signed augmentation is a homology isomorphism

A filling of an original cycle in column zero gives a cycle in the
flag complex and a boundary between their augmentations. A filling
of an augmented flag cycle conversely gives a filling of that flag
cycle. The two constructions below read the indicated components of
the boundary produced in the original rectangular refinement.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex NestedNormalFlags SignedSingular
open IntegralHomologyComparison
open scoped Classical

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (nodes : I →o Carrier τ M)

def sourceGrid {n : ℕ} (q : diagonal τ nodes n) : Grid τ nodes
  | 0,_ => 0
  | s+1,k => q.val s k

theorem source_degree {n : ℕ} (q : diagonal τ nodes n) : degree τ nodes (n+1) (sourceGrid τ nodes q) := by
  intro s k off
  cases s with
  | zero => rfl
  | succ s => exact q.property s k (by omega)

def readFlags {n : ℕ} (w : Grid τ nodes) (dw : degree τ nodes (n+1) w) : diagonal τ nodes n :=
  ⟨fun s k => w (s+1) k,fun s k off => dw (s+1) k (by omega)⟩

def SourceClosed {n : ℕ} (q : diagonal τ nodes n) :=
  ∀ s k,horizontalD τ nodes s k (q.val (s+1) k)+((-1:ℤ)^s) • verticalD τ nodes s k (q.val s (k+1))=0

theorem source_closed_iff (n : ℕ) (q : diagonal τ nodes n) :
    (total τ nodes).d n (n-1) q=0 ↔ SourceClosed τ nodes q := by
  cases n with
  | zero =>
    constructor
    · intro _ s k
      rw [q.property (s+1) k (by omega),q.property s (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]
    · intro _
      rw [(total τ nodes).shape 0 0 (by decide)] <;> rfl
  | succ n =>
    change (total τ nodes).d (n+1) n q=0 ↔ _
    rw [total_d]
    constructor
    · intro e s k
      exact congrArg (fun t : diagonal τ nodes n => t.val s k) e
    · intro hc
      apply Subtype.ext
      exact funext fun s => funext fun k => hc s k

theorem differential_tail (x : Grid τ nodes) (s k : ℕ) :
    differential τ nodes x (s+1) k=
      -(horizontalD τ nodes s k (x (s+2) k)+((-1:ℤ)^s) • verticalD τ nodes s k (x (s+1) (k+1))) := by
  change -(horizontalD τ nodes s k (x (s+2) k)) +
    ((-1:ℤ)^(s+1)) • verticalD τ nodes s k (x (s+1) (k+1)) = _
  rw [pow_succ,mul_neg_one,neg_smul,neg_add_rev,add_comm]

theorem differential_head (x : Grid τ nodes) (k : ℕ) :
    differential τ nodes x 0 k=forget τ nodes k (x 1 k)+SignedSingular.boundary τ k (x 0 (k+1)) := by
  change forget τ nodes k (x 1 k) + ((-1:ℤ)^0) • SignedSingular.boundary τ k (x 0 (k+1)) = _
  rw [pow_zero,one_smul]

theorem source_tail_zero {n : ℕ} {q : diagonal τ nodes n} (closed : SourceClosed τ nodes q) (s k : ℕ) :
    differential τ nodes (sourceGrid τ nodes q) (s+1) k=0 := by
  rw [differential_tail]
  exact (congrArg Neg.neg (closed s k)).trans neg_zero

theorem source_head {n : ℕ} (q : diagonal τ nodes n) (k : ℕ) :
    differential τ nodes (sourceGrid τ nodes q) 0 k=forget τ nodes k (q.val 0 k) := by
  rw [differential_head]
  change forget τ nodes k (q.val 0 k) + SignedSingular.boundary τ k 0 = _
  rw [map_zero,add_zero]

theorem base_tail_zero {n : ℕ} (b : ChainGroup τ n) (s k : ℕ) :
    differential τ nodes (single τ nodes 0 n b) (s+1) k=0 := by
  rw [differential_tail,single_off _ _ _ (Or.inl (by omega)),single_off _ _ _ (Or.inl (by omega)),
    map_zero,map_zero,smul_zero,add_zero,neg_zero]

theorem base_head {n : ℕ} (b : ChainGroup τ (n+1)) :
    differential τ nodes (single τ nodes 0 (n+1) b) 0 n=SignedSingular.boundary τ n b := by
  rw [differential_head,single_self,single_off _ _ _ (Or.inl (by decide)),map_zero,zero_add]

theorem base_closed (n : ℕ) (b : ChainGroup τ n) (closed : (SignedChainComplex.complex τ).d n (n-1) b=0) :
    differential τ nodes (single τ nodes 0 n b)=0 := by
  funext s k
  cases s with
  | succ s => exact base_tail_zero τ nodes b s k
  | zero =>
    by_cases e : n=k+1
    · subst n
      rw [base_head]
      change (SignedChainComplex.complex τ).d (k+1) k b=0 at closed
      rw [SignedChainComplex.complex_d] at closed
      exact closed
    · rw [differential_head,single_off _ _ _ (Or.inl (by decide)),single_off _ _ _ (Or.inr (Ne.symm e)),
        map_zero,map_zero,add_zero] <;> rfl

variable (acyclic : ∀ n (x : Grid τ nodes),degree τ nodes n x → differential τ nodes x=0 →
  ∃ y : Grid τ nodes,degree τ nodes (n+1) y ∧ differential τ nodes y=x)

include acyclic in
theorem representative_of_acyclic (n : ℕ) (b : ChainGroup τ n)
    (closed : (SignedChainComplex.complex τ).d n (n-1) b=0) :
    ∃ q : diagonal τ nodes n,(total τ nodes).d n (n-1) q=0 ∧ ∃ y : ChainGroup τ (n+1),
      SignedSingular.boundary τ n y=b-augmentAt τ nodes n q := by
  let z := single τ nodes 0 n b
  have dz : degree τ nodes n z := single_degree τ nodes (a := 0) (b := n) b (Nat.zero_add n)
  obtain ⟨w,dw,eq⟩ := acyclic n z dz (base_closed τ nodes n b closed)
  let q := readFlags τ nodes w dw
  have cl : SourceClosed τ nodes q := by
    intro s k
    have e := congrFun (congrFun eq (s+1)) k
    change differential τ nodes w (s+1) k=single τ nodes 0 n b (s+1) k at e
    rw [differential_tail,single_off _ _ _ (Or.inl (by omega)),neg_eq_zero] at e
    exact e
  have e := congrFun (congrFun eq 0) n
  change differential τ nodes w 0 n=single τ nodes 0 n b 0 n at e
  rw [differential_head,single_self] at e
  refine ⟨q,(source_closed_iff τ nodes n q).mpr cl,w 0 (n+1),?_⟩
  change SignedSingular.boundary τ n (w 0 (n+1))=b-forget τ nodes n (w 1 n)
  rw [← e]
  abel

include acyclic in
theorem filling_of_acyclic (n : ℕ) (q : diagonal τ nodes n) (closed : (total τ nodes).d n (n-1) q=0)
    (b : ChainGroup τ (n+1)) (fills : SignedSingular.boundary τ n b=augmentAt τ nodes n q) :
    ∃ t : diagonal τ nodes (n+1),totalD τ nodes n t=q := by
  let z := single τ nodes 0 (n+1) b-sourceGrid τ nodes q
  have dz : degree τ nodes (n+1) z := degree_sub τ nodes (single_degree τ nodes (a := 0) (b := n+1) b (Nat.zero_add (n+1))) (source_degree τ nodes q)
  have cz : differential τ nodes z=0 := by
    funext s k
    cases s with
    | succ s =>
      change differential τ nodes (single τ nodes 0 (n+1) b-sourceGrid τ nodes q) (s+1) k=0
      rw [map_sub]
      change differential τ nodes (single τ nodes 0 (n+1) b) (s+1) k-differential τ nodes (sourceGrid τ nodes q) (s+1) k=0
      rw [base_tail_zero,source_tail_zero τ nodes ((source_closed_iff τ nodes n q).mp closed),sub_self]
    | zero =>
      by_cases e : k=n
      · subst k
        change differential τ nodes (single τ nodes 0 (n+1) b-sourceGrid τ nodes q) 0 n=0
        rw [map_sub]
        change differential τ nodes (single τ nodes 0 (n+1) b) 0 n-differential τ nodes (sourceGrid τ nodes q) 0 n=0
        exact sub_eq_zero.mpr ((base_head τ nodes b).trans (fills.trans (source_head τ nodes q n).symm))
      · exact differential_degree τ nodes dz 0 k (by omega)
  obtain ⟨w,dw,eq⟩ := acyclic (n+1) z dz cz
  refine ⟨readFlags τ nodes w dw,?_⟩
  apply Subtype.ext
  funext s k
  have e := congrFun (congrFun eq (s+1)) k
  change differential τ nodes w (s+1) k=
    (show Signed τ nodes s k from single τ nodes 0 (n+1) b (s+1) k) - q.val s k at e
  rw [differential_tail,single_off _ _ _ (Or.inl (by omega)),zero_sub,neg_inj] at e
  exact e

include acyclic in
theorem augmentation_isIso_of_acyclic (n : ℕ) :
    IsIso (homologyMap (augmentation τ nodes) n) := by
  apply chain_isIso
  apply isIso_of_representatives_and_fillings
  · intro b
    obtain ⟨q,closed,y,hy⟩ := representative_of_acyclic τ nodes acyclic n b.val b.property
    refine ⟨⟨q,closed⟩,y,?_⟩
    change (SignedChainComplex.complex τ).d (n+1) n y=(show ChainGroup τ n from b.val)-augmentAt τ nodes n q
    rw [SignedChainComplex.complex_d]
    exact hy
  · intro q hq
    obtain ⟨b,hb⟩ := hq
    change (SignedChainComplex.complex τ).d (n+1) n b=augmentAt τ nodes n q.val at hb
    rw [SignedChainComplex.complex_d] at hb
    obtain ⟨t,ht⟩ := filling_of_acyclic τ nodes acyclic n q.val q.property b hb
    refine ⟨t,?_⟩
    change (total τ nodes).d (n+1) n t=q.val
    rw [total_d]
    exact ht


section Original

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  («π» : X ⟶ TopCat.of E) («G» : Set E) (same : ∀ x,«π» (τ x)=«π» x)
  (bad : ∀ x,«π» x∉«G») (charts : ∀ x,∃ R : OriginalRectangle E Z «G»,R.atPoint=«π» x)
local notation "Γ" => actualNodes (Z := Z) τ «G» «π» same

include bad charts in
theorem augmentation_representative (n : ℕ) (b : ChainGroup τ n)
    (closed : (SignedChainComplex.complex τ).d n (n-1) b=0) :
    ∃ q : diagonal τ Γ n,(total τ Γ).d n (n-1) q=0 ∧ ∃ y : ChainGroup τ (n+1),
      SignedSingular.boundary τ n y=b-augmentAt τ Γ n q :=
  representative_of_acyclic τ Γ (homogeneous_cycles_bound τ «π» «G» same bad charts) n b closed

include bad charts in
theorem augmentation_filling (n : ℕ) (q : diagonal τ Γ n) (closed : (total τ Γ).d n (n-1) q=0)
    (b : ChainGroup τ (n+1)) (fills : SignedSingular.boundary τ n b=augmentAt τ Γ n q) :
    ∃ t : diagonal τ Γ (n+1),totalD τ Γ n t=q :=
  filling_of_acyclic τ Γ (homogeneous_cycles_bound τ «π» «G» same bad charts) n q closed b fills

include bad charts in
/-- The homology map itself, in every degree including zero, of the
actual signed carrier augmentation on the original loss locus. -/
theorem original_augmentation_isIso (n : ℕ) :
    IsIso (homologyMap (augmentation τ Γ) n) :=
  augmentation_isIso_of_acyclic τ Γ (homogeneous_cycles_bound τ «π» «G» same bad charts) n


end Original

#print axioms source_degree
#print axioms source_closed_iff
#print axioms differential_tail
#print axioms differential_head
#print axioms source_tail_zero
#print axioms source_head
#print axioms base_tail_zero
#print axioms base_head
#print axioms base_closed
#print axioms representative_of_acyclic
#print axioms filling_of_acyclic
#print axioms augmentation_isIso_of_acyclic
#print axioms augmentation_representative
#print axioms augmentation_filling
#print axioms original_augmentation_isIso

end CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

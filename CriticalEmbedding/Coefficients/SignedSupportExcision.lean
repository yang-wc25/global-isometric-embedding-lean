import CriticalEmbedding.Coefficients.TwoOpenRelativeExcision
import CriticalEmbedding.Coefficients.SignedCoinvariantChains

/-!
# Two-open excision with the original orientation signs

Support is measured inside the actual signed singular chain module.
For an invariant open set, cutting off the other singular generators
commutes with the deck map and hence descends to this module. This
proves the necessary intersection identity without assuming that
coinvariants preserve intersections. Subdivision and its signed prism
then give both relative representatives and relative fillings.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedExcision

open CategoryTheory Set Function SignedSingular SingularSubdivision.Realization
open scoped Classical

variable {X : TopCat} {k : ℕ}

def Invariant (τ : X ⟶ X) (U : Set X) : Prop := ∀ x,τ x∈U ↔ x∈U

/-- Every preimage from the base of a marking cover is invariant under
the original deck map. This does not select a local orientation. -/
theorem invariant_preimage {B : Type*} (τ : X ⟶ X) (π : X → B)
    (overBase : ∀ x,π (τ x)=π x) (U : Set B) : Invariant τ (π ⁻¹' U) := by
  intro x
  change π (τ x)∈U ↔ π x∈U
  rw [overBase]

def cut (U : Set X) (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain X k :=
  (TwoOpenExcision.inside X U k).subtype.comp
    (Finsupp.restrictDom ℤ ℤ {σ | range (TopCat.toSSetObjEquiv X _ σ)⊆U})

theorem cut_filter (U : Set X) (c : SingularChain X k) :
    cut U k c=c.filter (fun σ => range (TopCat.toSSetObjEquiv X _ σ)⊆U) := rfl

theorem cut_atom (U : Set X) (σ : Simplex X k) :
    cut U k (atom σ)=if range (TopCat.toSSetObjEquiv X _ σ)⊆U then atom σ else 0 := by
  rw [cut_filter]
  by_cases h : range (TopCat.toSSetObjEquiv X _ σ)⊆U
  · simp only [h,ite_true,atom,Finsupp.filter_single_of_pos]
  · simp only [h,ite_false]
    change (Finsupp.single σ (1:ℤ)).filter
      (fun s : Simplex X k => range (TopCat.toSSetObjEquiv X _ s)⊆U)=0
    exact Finsupp.filter_single_of_neg
      (fun s : Simplex X k => range (TopCat.toSSetObjEquiv X _ s)⊆U) h

theorem cut_inside (U : Set X) (c : SingularChain X k) :
    cut U k c∈TwoOpenExcision.inside X U k :=
  (Finsupp.restrictDom ℤ ℤ {σ | range (TopCat.toSSetObjEquiv X _ σ)⊆U} c).property

theorem cut_fixed (U : Set X) (c : SingularChain X k)
    (hc : c∈TwoOpenExcision.inside X U k) : cut U k c=c := by
  rw [cut_filter]
  apply (Finsupp.filter_eq_self_iff _ _).mpr
  intro σ hσ
  exact hc (Finsupp.mem_support_iff.mpr hσ)

theorem cut_inter (U V : Set X) (c : SingularChain X k)
    (hc : c∈TwoOpenExcision.inside X V k) :
    cut U k c∈TwoOpenExcision.inside X (U∩V) k := by
  rw [cut_filter]
  intro σ hσ
  have hs := Finset.mem_filter.mp hσ
  exact fun x hx => ⟨hs.2 hx,hc hs.1 hx⟩

theorem simplex_invariant (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (σ : Simplex X k) :
    range (TopCat.toSSetObjEquiv X _ (post τ σ))⊆U ↔ range (TopCat.toSSetObjEquiv X _ σ)⊆U := by
  simp only [range_subset_iff,post_map,ContinuousMap.comp_apply]
  constructor
  · intro h x
    exact (hU _).mp (h x)
  · intro h x
    exact (hU _).mpr (h x)

/-- Cutting commutes on every original generator, before quotienting. -/
theorem cut_push (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (c : SingularChain X k) :
    cut U k (push τ k c)=push τ k (cut U k c) := by
  refine on_atoms ((cut U k).comp (push τ k)) ((push τ k).comp (cut U k)) ?_ c
  intro σ
  simp only [LinearMap.comp_apply,push_atom,cut_atom]
  rw [simplex_invariant τ U hU]
  split_ifs <;> simp only [push_atom,map_zero]

def signedCut (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U) (k : ℕ) :
    ChainGroup τ k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend (push τ k) (push τ k) (cut U k) (cut_push τ U hU)

@[simp] theorem signedCut_project (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (c : SingularChain X k) :
    signedCut τ U hU k (projection τ k c)=projection τ k (cut U k c) := rfl

def inside (τ : X ⟶ X) (U : Set X) (k : ℕ) : Submodule ℤ (ChainGroup τ k) :=
  (TwoOpenExcision.inside X U k).map (projection τ k)

theorem inside_mono (τ : X ⟶ X) {U V : Set X} (h : U⊆V) : inside τ U k ≤ inside τ V k := by
  rintro q ⟨c,hc,rfl⟩
  exact ⟨c,TwoOpenExcision.in_mono h hc,rfl⟩

theorem inside_univ (τ : X ⟶ X) (k : ℕ) (q : ChainGroup τ k) : q∈inside τ univ k := by
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  exact ⟨c,TwoOpenExcision.in_univ X k c,rfl⟩

theorem signedCut_fixed (τ : X ⟶ X) (U : Set X) (hU : Invariant τ U)
    (q : ChainGroup τ k) (hq : q∈inside τ U k) : signedCut τ U hU k q=q := by
  obtain ⟨c,hc,rfl⟩ := hq
  rw [signedCut_project,cut_fixed U c hc]

/-- This intersection identity uses invariance and the actual cut map;
it is not an assumed exactness property of signed coinvariants. -/
theorem inside_inter (τ : X ⟶ X) (U V : Set X) (hU : Invariant τ U) (k : ℕ) :
    inside τ (U∩V) k=inside τ U k⊓inside τ V k := by
  ext q
  constructor
  · intro h
    exact ⟨inside_mono τ inter_subset_left h,inside_mono τ inter_subset_right h⟩
  · rintro ⟨hu,hv⟩
    have fixed := signedCut_fixed τ U hU q hu
    obtain ⟨c,hc,rfl⟩ := hv
    exact ⟨cut U k c,cut_inter U V c hc,fixed⟩

theorem small_constant (τ : X ⟶ X) (U : Set X) (k : ℕ) :
    smallGroup τ (fun _ : Unit => U) k=inside τ U k := by
  unfold smallGroup inside
  rw [TwoOpenExcision.small_const]

theorem small_pair (τ : X ⟶ X) (U V : Set X) (k : ℕ) :
    smallGroup τ (TwoOpenExcision.pairCover U V) k=inside τ U k⊔inside τ V k := by
  unfold smallGroup inside
  rw [TwoOpenExcision.small_pair,Submodule.map_sup]

theorem boundary_inside (τ : X ⟶ X) {U : Set X} {q : ChainGroup τ (k+1)}
    (hq : q∈inside τ U (k+1)) : boundary τ k q∈inside τ U k := by
  rw [← small_constant] at hq ⊢
  exact boundary_small τ _ q hq

theorem refine_inside (τ : X ⟶ X) {U : Set X} (r : ℕ) {q : ChainGroup τ k}
    (hq : q∈inside τ U k) : SignedSingular.refine τ r k q∈inside τ U k := by
  obtain ⟨c,hc,rfl⟩ := hq
  exact ⟨SingularSubdivision.SmallChains.refineChain X r k c,
    TwoOpenExcision.refine_inside r hc,rfl⟩

theorem deformation_inside (τ : X ⟶ X) {U : Set X} (r : ℕ) {q : ChainGroup τ k}
    (hq : q∈inside τ U k) : deformation τ r k q∈inside τ U (k+1) := by
  rw [← small_constant] at hq ⊢
  exact deformation_small τ _ r k q hq

theorem split_refinement (τ : X ⟶ X) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (cover : U∪V=univ) (q : ChainGroup τ k) :
    ∃ N : ℕ,∃ a∈inside τ U k,∃ b∈inside τ V k,a+b=SignedSingular.refine τ N k q := by
  have op : ∀ j,IsOpen (TwoOpenExcision.pairCover U V j) := by
    rintro (_|_)
    exacts [hU,hV]
  have covers : ∀ x : X,∃ j,x∈TwoOpenExcision.pairCover U V j := by
    intro x
    have h : x∈U∪V := cover.symm ▸ mem_univ x
    rcases h with hx|hx
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  obtain ⟨N,hN⟩ := SignedSingular.small_at_common_depth τ _ op covers q
  have h := hN N le_rfl
  rw [small_pair] at h
  exact ⟨N,Submodule.mem_sup.mp h⟩

def outgoing (τ : X ⟶ X) : (n : ℕ) → ChainGroup τ n →ₗ[ℤ] ChainGroup τ (n-1)
  | 0 => 0
  | n+1 => boundary τ n

theorem outgoing_inside (τ : X ⟶ X) {U : Set X} {q : ChainGroup τ k}
    (hq : q∈inside τ U k) : outgoing τ k q∈inside τ U (k-1) := by
  cases k with
  | zero => exact (inside τ U 0).zero_mem
  | succ k => exact boundary_inside τ hq

theorem outgoing_refine (τ : X ⟶ X) (r k : ℕ) (q : ChainGroup τ k) :
    outgoing τ k (SignedSingular.refine τ r k q)=
      SignedSingular.refine τ r (k-1) (outgoing τ k q) := by
  cases k with
  | zero => exact (map_zero _).symm
  | succ k => exact refine_boundary τ r k q

def correction (τ : X ⟶ X) (r : ℕ) : (k : ℕ) → ChainGroup τ k →ₗ[ℤ] ChainGroup τ k
  | 0 => 0
  | k+1 => (deformation τ r k).comp (boundary τ k)

theorem correction_inside (τ : X ⟶ X) {V : Set X} (r : ℕ) {q : ChainGroup τ k}
    (hq : outgoing τ k q∈inside τ V (k-1)) : correction τ r k q∈inside τ V k := by
  cases k with
  | zero => exact (inside τ V 0).zero_mem
  | succ k => exact deformation_inside τ r hq

theorem decomposition (τ : X ⟶ X) (r k : ℕ) (q : ChainGroup τ k) :
    q=SignedSingular.refine τ r k q+boundary τ k (deformation τ r k q)+correction τ r k q := by
  cases k with
  | zero =>
    simp only [correction,LinearMap.zero_apply,add_zero,SignedSingular.deformation_zero]
    abel
  | succ k =>
    rw [add_assoc]
    change q=SignedSingular.refine τ r (k+1) q+
      (boundary τ (k+1) (deformation τ r (k+1) q)+deformation τ r k (boundary τ k q))
    rw [SignedSingular.deformation_succ]
    abel

/-- Signed relative surjectivity uses the actual signed prism; no lift
of the relative cycle is assumed to be an ordinary relative cycle. -/
theorem relative_representative (τ : X ⟶ X) (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ)
    (q : ChainGroup τ k) (dq : outgoing τ k q∈inside τ V (k-1)) :
    ∃ a∈inside τ U k,outgoing τ k a∈inside τ (U∩V) (k-1) ∧
      ∃ b : ChainGroup τ (k+1),∃ v∈inside τ V k,q-a=boundary τ k b+v := by
  obtain ⟨N,a,ha,v,hv,e⟩ := split_refinement τ U V hU hV cover q
  refine ⟨a,ha,?_,deformation τ N k q,v+correction τ N k q,
    (inside τ V k).add_mem hv (correction_inside τ N dq),?_⟩
  · rw [inside_inter τ U V inv]
    refine ⟨outgoing_inside τ ha,?_⟩
    have ht : outgoing τ k (SignedSingular.refine τ N k q)∈inside τ V (k-1) := by
      rw [outgoing_refine]
      exact refine_inside τ N dq
    have h := (inside τ V (k-1)).sub_mem ht (outgoing_inside τ hv)
    rwa [← e,map_add,add_sub_cancel_right] at h
  · calc
      q-a=(SignedSingular.refine τ N k q+boundary τ k (deformation τ N k q)+correction τ N k q)-a :=
        congrArg (fun t => t-a) (decomposition τ N k q)
      _ = _ := by rw [← e]; abel

/-- Every actual signed filling can be moved into the first open set,
while the error stays in the actual signed intersection module. -/
theorem relative_filling (τ : X ⟶ X) (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ)
    (q : ChainGroup τ k) (hq : q∈inside τ U k)
    (dq : outgoing τ k q∈inside τ (U∩V) (k-1))
    (b : ChainGroup τ (k+1)) (v : ChainGroup τ k) (hv : v∈inside τ V k)
    (eq : boundary τ k b+v=q) :
    ∃ a∈inside τ U (k+1),∃ t∈inside τ (U∩V) k,boundary τ k a+t=q := by
  obtain ⟨N,a,ha,b',hb',e⟩ := split_refinement τ U V hU hV cover b
  let A := a+deformation τ N k q
  have hA : A∈inside τ U (k+1) := (inside τ U (k+1)).add_mem ha (deformation_inside τ N hq)
  refine ⟨A,hA,q-boundary τ k A,?_,by abel⟩
  rw [inside_inter τ U V inv]
  refine ⟨(inside τ U k).sub_mem hq (boundary_inside τ hA),?_⟩
  have he : SignedSingular.refine τ N k q=
      boundary τ k a+boundary τ k b'+SignedSingular.refine τ N k v := by
    rw [← eq,map_add,← refine_boundary,← e,map_add]
  have hd := correction_inside τ N (inside_mono τ inter_subset_right dq)
  have ht := (inside τ V k).add_mem
    ((inside τ V k).add_mem (boundary_inside τ hb') (refine_inside τ N hv)) hd
  suffices h : q-boundary τ k A=boundary τ k b'+SignedSingular.refine τ N k v+correction τ N k q by
    rwa [h]
  calc
    q-boundary τ k A=(SignedSingular.refine τ N k q+
      boundary τ k (deformation τ N k q)+correction τ N k q)-boundary τ k A :=
      congrArg (fun c => c-boundary τ k A) (decomposition τ N k q)
    _ = _ := by rw [he]; dsimp [A]; rw [map_add]; abel

def cycles (τ : X ⟶ X) (U V : Set X) (k : ℕ) : Submodule ℤ (ChainGroup τ k) :=
  inside τ U k ⊓ (inside τ V (k-1)).comap (outgoing τ k)

def boundaries (τ : X ⟶ X) (U V : Set X) (k : ℕ) : Submodule ℤ (ChainGroup τ k) :=
  (inside τ U (k+1)).map (boundary τ k) ⊔ inside τ V k

def cycleBoundaries (τ : X ⟶ X) (U V : Set X) (k : ℕ) : Submodule ℤ (cycles τ U V k) :=
  (boundaries τ U V k).comap (cycles τ U V k).subtype

abbrev Group (τ : X ⟶ X) (U V : Set X) (k : ℕ) := cycles τ U V k ⧸ cycleBoundaries τ U V k

theorem mem_boundaries (τ : X ⟶ X) (U V : Set X) (q : ChainGroup τ k) :
    q∈boundaries τ U V k ↔ ∃ a∈inside τ U (k+1),∃ b∈inside τ V k,boundary τ k a+b=q := by
  constructor
  · intro h
    obtain ⟨_,⟨a,ha,rfl⟩,b,hb,eq⟩ := Submodule.mem_sup.mp h
    exact ⟨a,ha,b,hb,eq⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨a,ha,rfl⟩,b,hb,eq⟩

def includeCycles (τ : X ⟶ X) (U V : Set X) (k : ℕ) :
    cycles τ U (U∩V) k →ₗ[ℤ] cycles τ univ V k :=
  Submodule.inclusion fun q hq => ⟨inside_univ τ _ q,inside_mono τ inter_subset_right hq.2⟩

theorem boundaries_include (τ : X ⟶ X) (U V : Set X) (k : ℕ) :
    cycleBoundaries τ U (U∩V) k≤(cycleBoundaries τ univ V k).comap (includeCycles τ U V k) := by
  intro q hq
  obtain ⟨a,_,b,hb,eq⟩ := (mem_boundaries τ U (U∩V) q.val).mp hq
  exact (mem_boundaries τ univ V q.val).mpr
    ⟨a,inside_univ τ _ _,b,inside_mono τ inter_subset_right hb,eq⟩

def inclusion (τ : X ⟶ X) (U V : Set X) (k : ℕ) : Group τ U (U∩V) k →ₗ[ℤ] Group τ univ V k :=
  (cycleBoundaries τ U (U∩V) k).mapQ _ (includeCycles τ U V k) (boundaries_include τ U V k)

theorem inclusion_surjective (τ : X ⟶ X) (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    Surjective (inclusion τ U V k) := by
  intro q
  obtain ⟨c,rfl⟩ := (cycleBoundaries τ univ V k).mkQ_surjective q
  obtain ⟨a,ha,da,b,v,hv,eq⟩ := relative_representative τ U V inv hU hV cover c.val c.property.2
  let a' : cycles τ U (U∩V) k := ⟨a,ha,da⟩
  refine ⟨(cycleBoundaries τ U (U∩V) k).mkQ a',?_⟩
  symm
  apply (Submodule.Quotient.eq _).mpr
  change c.val-a∈boundaries τ univ V k
  exact (mem_boundaries τ univ V _).mpr ⟨b,inside_univ τ _ _,v,hv,eq.symm⟩

theorem inclusion_injective (τ : X ⟶ X) (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    Injective (inclusion τ U V k) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro q hq
  obtain ⟨c,rfl⟩ := (cycleBoundaries τ U (U∩V) k).mkQ_surjective q
  change (cycleBoundaries τ univ V k).mkQ (includeCycles τ U V k c)=0 at hq
  have hb' : includeCycles τ U V k c∈cycleBoundaries τ univ V k :=
    (Submodule.Quotient.mk_eq_zero (cycleBoundaries τ univ V k)).mp hq
  have hb : c.val∈boundaries τ univ V k := hb'
  obtain ⟨b,_,v,hv,eq⟩ := (mem_boundaries τ univ V _).mp hb
  obtain ⟨a,ha,t,ht,e⟩ := relative_filling τ U V inv hU hV cover _ c.property.1 c.property.2 b v hv eq
  apply (Submodule.mem_bot ℤ).mpr
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (mem_boundaries τ U (U∩V) _).mpr ⟨a,ha,t,ht,e⟩

/-- Excision on the actual signed relative chain classes, in every
degree, including zero. Invariance is automatic for pulled-back opens. -/
def twoOpenIso (τ : X ⟶ X) (U V : Set X) (inv : Invariant τ U)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U∪V=univ) (k : ℕ) :
    Group τ U (U∩V) k ≃ₗ[ℤ] Group τ univ V k :=
  LinearEquiv.ofBijective (inclusion τ U V k)
    ⟨inclusion_injective τ U V inv hU hV cover k,inclusion_surjective τ U V inv hU hV cover k⟩

#print axioms cut_push
#print axioms inside_inter
#print axioms relative_representative
#print axioms relative_filling
#print axioms twoOpenIso

end CriticalEmbedding.Coefficients.SignedExcision

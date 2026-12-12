import CriticalEmbedding.Coefficients.RelativeVerticalNormalization
import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-! The degree-n module of the truncated relative target is a
submodule of the original total degree c+n. Its vertical degree-c
entries are cycles, including in degree zero of the shifted complex.
The inclusion on the three terms of each homology computation induces
an isomorphism by normalization of representatives and fillings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularChainComparison IntegralHomologyComparison
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
local notation "B" => columnGrid G room
local notation "dₜ" => CarrierGrid.differential B
local notation "T" => total G room
variable (c : ℕ)

def cutAt (n : ℕ) : Submodule ℤ (diagonal G room (c+n)) where
  carrier := {q | AboveFloor G room c q.val}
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
        change vertical G room r c (a.val r (c+1)+b.val r (c+1))=0
        rw [map_add,show vertical G room r c (a.val r (c+1))=0 from ha.2 r,
          show vertical G room r c (b.val r (c+1))=0 from hb.2 r,add_zero]
  smul_mem' a q hq := by
    refine ⟨fun r k hk => ?_,?_⟩
    · change a • q.val r k=0
      rw [hq.1 r k hk,smul_zero]
    · intro r
      cases c with
      | zero => trivial
      | succ c =>
        change vertical G room r c (a • q.val r (c+1))=0
        rw [map_zsmul,show vertical G room r c (q.val r (c+1))=0 from hq.2 r,smul_zero]

theorem boundary_above {z : CarrierGrid.Grid B} (floor : AboveFloor G room c z) :
    AboveFloor G room c (dₜ z) := by
  have cl : Clear G room c (dₜ z) := by
    intro r k hk
    change horizontal G room r k (z (r+1) k)+((-1:ℤ)^r) • vertical G room r k (z r (k+1))=0
    rw [floor.1 (r+1) k hk,map_zero,zero_add]
    by_cases eq : c=k+1
    · subst c
      rw [show vertical G room r k (z r (k+1))=0 from floor.2 r,smul_zero]
    · rw [floor.1 r (k+1) (by omega),map_zero,smul_zero]
  refine ⟨cl,cycle_at_floor G room c _ cl ?_⟩
  rw [CarrierGrid.differential_squared]
  exact fun _ _ _ => rfl

def cutBoundary (n : ℕ) : cutAt G room c (n+1) →ₗ[ℤ] cutAt G room c n :=
  ((boundary G room (c+n)).comp (cutAt G room c (n+1)).subtype).codRestrict _
    (fun z => boundary_above G room c z.property)

/-- A chain in degree n has its original total degree c+n. -/
def cutTotal : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun n : ℕ => ModuleCat.of ℤ (cutAt G room c n))
    (fun n => ModuleCat.ofHom (cutBoundary G room c n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact boundary_squared G room (c+n) z.val)

theorem cutTotal_d (n : ℕ) :
    (cutTotal G room c).d (n+1) n=ModuleCat.ofHom (cutBoundary G room c n) := by
  unfold cutTotal
  exact ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (cutAt G room c j))
    (fun j : ℕ => ModuleCat.ofHom (cutBoundary G room c j)) n

def cutInclusion (n : ℕ) : (cutTotal G room c).X n ⟶ (T).X (c+n) := ModuleCat.ofHom (cutAt G room c n).subtype

private theorem closed_iff {n : ℕ} (q : diagonal G room n) :
    (T).d n (n-1) q=0 ↔ dₜ q.val=0 := by
  cases n with
  | zero =>
    constructor
    · intro _
      funext r k
      change horizontal G room r k (q.val (r+1) k)+((-1:ℤ)^r) • vertical G room r k (q.val r (k+1))=0
      rw [q.property (r+1) k (by omega),q.property r (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]
    · intro _
      rw [(total G room).shape 0 0 (by decide)] <;> rfl
  | succ n =>
    change (total G room).d (n+1) n q=0 ↔ _
    rw [total_d]
    constructor
    · intro eq
      exact congrArg (fun t : diagonal G room n => t.val) eq
    · intro eq
      exact Subtype.ext eq

theorem floor_zero_chain_closed (q : cutAt G room c 0) : (T).d (c+0) (c+0-1) q.val=0 := by
  apply (closed_iff G room _).mpr
  have cl := (boundary_above G room c q.property).1
  funext r k
  by_cases hk : k<c
  · exact cl r k hk
  · change horizontal G room r k (q.val.val (r+1) k)+((-1:ℤ)^r) • vertical G room r k (q.val.val r (k+1))=0
    rw [q.val.property (r+1) k (by omega),q.val.property r (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]

local notation "D" => cutTotal G room c
private def cutRight : (k : ℕ) → (D).X (k-1) ⟶ (T).X (c+k-1)
  | 0 => 0
  | j+1 => cutInclusion G room c j

def cutArrow (n : ℕ) : (D).sc' (n+1) n (n-1) ⟶ (T).sc' (c+n+1) (c+n) (c+n-1) where
  τ₁ := cutInclusion G room c (n+1)
  τ₂ := cutInclusion G room c n
  τ₃ := cutRight G room c n
  comm₁₂ := by
    change cutInclusion G room c (n+1) ≫ (T).d (c+n+1) (c+n)=
      (D).d (n+1) n ≫ cutInclusion G room c n
    rw [cutTotal_d,total_d] <;> rfl
  comm₂₃ := by
    cases n with
    | zero =>
      change cutInclusion G room c 0 ≫ (T).d (c+0) (c+0-1)=
        (D).d 0 0 ≫ (0 : (D).X 0 ⟶ (T).X (c+0-1))
      rw [comp_zero]
      apply ModuleCat.hom_ext
      exact LinearMap.ext (floor_zero_chain_closed G room c)
    | succ k =>
      change cutInclusion G room c (k+1) ≫ (T).d (c+k+1) (c+k)=
        (D).d (k+1) k ≫ cutInclusion G room c k
      rw [cutTotal_d,total_d] <;> rfl

private theorem lifted_closed (n : ℕ) (q : cutAt G room c n) (closed : dₜ q.val.val=0) :
    (D).d n (n-1) q=0 := by
  cases n with
  | zero => rw [(D).shape 0 0 (by decide)] <;> rfl
  | succ n =>
    change (D).d (n+1) n q=0
    rw [cutTotal_d]
    apply Subtype.ext
    apply Subtype.ext
    exact closed

variable (fills : FillsBelow G room c)

/- Keep both differences in the carrier grid before forming the two
subtypes.  The new representative has exactly the original boundary. -/
include fills in
private theorem normalized_grid_representative (n : ℕ) (z : CarrierGrid.Grid B)
    (hz : CarrierGrid.degree B n z) (clear : Clear G room c (dₜ z)) :
    ∃ w q : CarrierGrid.Grid B, CarrierGrid.degree B (n+1) w ∧
      CarrierGrid.degree B n q ∧ AboveFloor G room c q ∧
      dₜ q = dₜ z ∧ dₜ w = z - q := by
  obtain ⟨w,hw,above⟩ := normalize G room c fills n z hz clear
  refine ⟨w,z - dₜ w,hw,CarrierGrid.degree_sub B hz
    (CarrierGrid.differential_degree B hw),above,?_,?_⟩
  · rw [map_sub,CarrierGrid.differential_squared,sub_zero]
  · abel

include fills in
theorem cutArrow_isIso (n : ℕ) : IsIso (ShortComplex.homologyMap (cutArrow G room c n)) := by
  apply isIso_of_representatives_and_fillings
  · intro b
    let z : diagonal G room (c+n) := b.val
    have dz : dₜ z.val=0 := (closed_iff G room z).mp b.property
    have cl : Clear G room c (dₜ z.val) := by rw [dz]; exact fun _ _ _ => rfl
    obtain ⟨w,q₀,hw,hq,above,boundary_eq,difference⟩ :=
      normalized_grid_representative G room c fills (c+n) z.val z.property cl
    let q : diagonal G room (c+n) := ⟨q₀,hq⟩
    have cq : dₜ q.val=0 := boundary_eq.trans dz
    let a : cutAt G room c n := ⟨q,above⟩
    refine ⟨⟨a,lifted_closed G room c n a cq⟩,⟨w,hw⟩,?_⟩
    change (T).d (c+n+1) (c+n) (⟨w,hw⟩ : diagonal G room (c+n+1))=z-q
    rw [total_d]
    apply Subtype.ext
    exact difference
  · rintro z ⟨w,hw⟩
    let w₀ : diagonal G room (c+n+1) := w
    let z₀ : cutAt G room c n := z.val
    change (T).d (c+n+1) (c+n) w₀=z₀.val at hw
    rw [total_d] at hw
    have eq : dₜ w₀.val=z₀.val.val := congrArg (fun x : diagonal G room (c+n) => x.val) hw
    have cl : Clear G room c (dₜ w₀.val) := by rw [eq]; exact z₀.property.1
    obtain ⟨_,q₀,_,hq,above,boundary_eq,_⟩ :=
      normalized_grid_representative G room c fills (c+n+1) w₀.val w₀.property cl
    let q : diagonal G room (c+n+1) := ⟨q₀,hq⟩
    refine ⟨(⟨q,above⟩ : cutAt G room c (n+1)),?_⟩
    change (D).d (n+1) n (⟨q,above⟩ : cutAt G room c (n+1))=z₀
    rw [cutTotal_d]
    apply Subtype.ext
    apply Subtype.ext
    exact boundary_eq.trans eq

include fills in
def cutHomologyIso (n : ℕ) : (D).homology n ≅ (T).homology (c+n) :=
  letI := cutArrow_isIso G room c fills n
  ShortComplex.homologyMapIso (chainAt D n) ≪≫ asIso (ShortComplex.homologyMap (cutArrow G room c n)) ≪≫
    (ShortComplex.homologyMapIso (chainAt T (c+n))).symm

#print axioms cutAt
#print axioms boundary_above
#print axioms cutBoundary
#print axioms cutTotal
#print axioms cutTotal_d
#print axioms cutInclusion
#print axioms floor_zero_chain_closed
#print axioms cutArrow
#print axioms cutArrow_isIso
#print axioms cutHomologyIso

end CriticalEmbedding.Coefficients.RelativeCarrierResolution

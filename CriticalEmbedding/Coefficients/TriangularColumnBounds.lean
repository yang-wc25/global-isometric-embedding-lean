import CriticalEmbedding.Coefficients.NestedThomTargetLifts
import CriticalEmbedding.Coefficients.RelativeVerticalNormalization

/-! The map on a chain supported through horizontal column r has its
highest component in that same column. The concrete source and target
insertions used to remove it preserve every higher-column bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory Function NestedCarrierResolution NestedNormalFlags NestedFlagHomotopies
open scoped Classical BigOperators

section Columns

open RelativeCarrierResolution
variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
local notation "gridD" => CarrierGrid.differential (columnGrid G room)

/-- A chain belongs to the vertical truncation precisely when neither
the chain nor its actual boundary has an entry in the deleted rows. -/
theorem aboveFloor_iff_clear_boundary (c : ℕ) (z : CarrierGrid.Grid (columnGrid G room)) :
    AboveFloor G room c z ↔ Clear G room c z ∧ Clear G room c (gridD z) := by
  constructor
  · rintro ⟨below,cycles⟩
    refine ⟨below,?_⟩
    intro r k hk
    change RelativeCarrierResolution.horizontal G room r k (z (r+1) k)+((-1:ℤ)^r) • RelativeCarrierResolution.vertical G room r k (z r (k+1))=0
    rw [below (r+1) k hk,map_zero,zero_add]
    rcases Nat.eq_or_lt_of_le (show k+1≤c from hk) with eq|lt
    · subst c
      rw [show RelativeCarrierResolution.vertical G room r k (z r (k+1))=0 from cycles r,smul_zero]
    · rw [below r (k+1) lt,map_zero,smul_zero]
  · exact fun h => ⟨h.1,cycle_at_floor G room c z h.1 h.2⟩

private def clearRows (c : ℕ) : Submodule ℤ (CarrierGrid.Grid (columnGrid G room)) where
  carrier := {z | Clear G room c z}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {x y} hx hy := by
    intro r k h
    change x r k + y r k = 0
    rw [hx r k h,hy r k h,add_zero]
  smul_mem' m x hx := by
    intro r k h
    change m • x r k = 0
    rw [hx r k h,smul_zero]

/-- Restrict the original diagonal to the largest subcomplex supported
in vertical degrees at least c. Keep the floor-cycle predicate as the
carrier so that both projections of an element remain literal. -/
abbrev columnAt (c n : ℕ) : Submodule ℤ (RelativeCarrierResolution.diagonal G room (c+n)) where
  carrier := {z | AboveFloor G room c z.val}
  zero_mem' := by
    apply (aboveFloor_iff_clear_boundary G room c 0).mpr
    rw [map_zero]
    exact ⟨(clearRows G room c).zero_mem,(clearRows G room c).zero_mem⟩
  add_mem' {x y} hx hy := by
    let U := clearRows G room c
    have a := (aboveFloor_iff_clear_boundary G room c x.val).mp hx
    have b := (aboveFloor_iff_clear_boundary G room c y.val).mp hy
    apply (aboveFloor_iff_clear_boundary G room c (x.val+y.val)).mpr
    rw [map_add]
    exact ⟨U.add_mem a.1 b.1,U.add_mem a.2 b.2⟩
  smul_mem' m x hx := by
    let U := clearRows G room c
    have a := (aboveFloor_iff_clear_boundary G room c x.val).mp hx
    apply (aboveFloor_iff_clear_boundary G room c (m • x.val)).mpr
    rw [map_smul]
    exact ⟨U.smul_mem m a.1,U.smul_mem m a.2⟩

/-- The unmodified differential restricts because its square vanishes. -/
abbrev columnBoundary (c n : ℕ) : columnAt G room c (n+1) →ₗ[ℤ] columnAt G room c n :=
  ((RelativeCarrierResolution.boundary G room (c+n)).comp
    (columnAt G room c (n+1)).subtype).codRestrict _ (by
      intro z
      have h := (aboveFloor_iff_clear_boundary G room c z.val.val).mp z.property
      apply (aboveFloor_iff_clear_boundary G room c (gridD z.val.val)).mpr
      rw [CarrierGrid.differential_squared]
      exact ⟨h.2,fun _ _ _ => rfl⟩)

end Columns

def BelowRow {C : ℕ → ℕ → Type*} [∀ r k,Zero (C r k)] (b : ℕ) (z : ∀ r k,C r k) : Prop :=
  ∀ r k,b≤r → z r k=0

theorem BelowRow.sub {C : ℕ → ℕ → Type*} [∀ r k,AddCommGroup (C r k)]
    {b : ℕ} {z w : ∀ r k,C r k} (a : BelowRow b z) (d : BelowRow b w) : BelowRow b (z-w) := by
  intro r k hr
  change z r k-w r k=0
  rw [a _ _ hr,d _ _ hr,sub_self]

theorem BelowRow.tighten {C : ℕ → ℕ → Type*} [∀ r k,Zero (C r k)] {b : ℕ} {z : ∀ r k,C r k}
    (a : BelowRow (b+1) z) (row : ∀ k,z b k=0) : BelowRow b z := by
  intro r k h
  rcases Nat.eq_or_lt_of_le h with e|lt
  · exact e ▸ row k
  · exact a r k lt

theorem BelowRow.weaken {C : ℕ → ℕ → Type*} [∀ r k,Zero (C r k)] {a b : ℕ} {z : ∀ r k,C r k}
    (h : BelowRow a z) (le : a≤b) : BelowRow b z := fun r k d => h r k (le.trans d)

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M) {c : ℕ}
local notation "R" => rooms τ N
local notation "Sv" => verticalD τ N
local notation "Tv" => RelativeCarrierResolution.vertical G R
local notation "B" => RelativeCarrierResolution.columnGrid G R
local notation "diagS" => diagonal τ N
local notation "diagT" => columnAt G R c
section CutBounds
variable (A : NestedFlagHomotopies.System τ G N c)

theorem cutValue_below {n b : ℕ} {z : diagS n} (h : BelowRow b z.val) :
    BelowRow b (cutValue τ G N A n z).val.val := by
  intro r j high
  change liftTotal τ G N A n z r j=0
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases old : b≤p.1
  · rw [h _ _ old,map_zero] <;> rfl
  · exact liftAt_above τ G N A p.1 p.2 _ r j (by omega)

theorem cutValue_top {n r k : ℕ} (sum : r+k=n) (z : diagS n) (h : BelowRow (r+1) z.val) :
    (cutValue τ G N A n z).val.val r (c+k)=leading τ G N A r k (z.val r k) := by
  change liftTotal τ G N A n z r (c+k)=_
  simp only [liftTotal,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (r,k) (Finset.mem_antidiagonal.mpr sum)]
  · exact liftAt_top τ G N A r k _
  · intro p hp ne
    have deg : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
    by_cases high : r+1≤p.1
    · rw [h _ _ high,map_zero] <;> rfl
    · apply liftAt_above
      by_contra h'
      apply ne
      apply Prod.ext <;> omega

end CutBounds

def signedSlot {n : ℕ} (r k : ℕ) (total : r+k=n) (z : Signed τ N r k) : diagS n :=
  ⟨Pi.single r (Pi.single k z),by
    intro u j off
    by_cases e : u=r
    · subst u
      simp [Pi.single_eq_same,show j≠k by omega]
    · simp [e]⟩

theorem signedSlot_at {n r k : ℕ} (sum : r+k=n) (z : Signed τ N r k) :
    (signedSlot τ N r k sum z).val r k=z := by simp [signedSlot]

theorem signedSlot_below {n r k : ℕ} (sum : r+k=n) (z : Signed τ N r k) :
    BelowRow (r+1) (signedSlot τ N r k sum z).val := by
  intro u j hu
  simp [signedSlot,show u≠r by omega]

def normalSlot {n : ℕ} (r k : ℕ) (sum : r+(k+1)=n) (z : RelativeCarrierResolution.Group G R r (c+k+1)) : diagT n := by
  let w := CarrierGrid.single B r (c+k+1) z
  have deg : CarrierGrid.degree B (c+n) w := CarrierGrid.single_degree B z (by omega)
  refine ⟨⟨w,deg⟩,?_,?_⟩
  · intro u j low
    exact CarrierGrid.single_off B z (Or.inr (by omega))
  · intro u
    have e : (show RelativeCarrierResolution.Group G R u c from w u c)=0 :=
      CarrierGrid.single_off B z (Or.inr (by omega))
    change RelativeCarrierResolution.VerticalCycle G R u c (w u c)
    refine (congrArg (RelativeCarrierResolution.VerticalCycle G R u c) e).mpr ?_
    cases c with
    | zero => trivial
    | succ c => exact map_zero (Tv u c)

theorem normalSlot_at {n r k : ℕ} (sum : r+(k+1)=n) (z : RelativeCarrierResolution.Group G R r (c+k+1)) :
    (normalSlot τ G N r k sum z).val.val r (c+k+1)=z := CarrierGrid.single_self B r (c+k+1) z

theorem normalSlot_below {n r k : ℕ} (sum : r+(k+1)=n) (z : RelativeCarrierResolution.Group G R r (c+k+1)) :
    BelowRow (r+1) (normalSlot τ G N r k sum z).val.val :=
  fun u j h => CarrierGrid.single_off B z (Or.inl (by omega))

theorem signedD_below {n b : ℕ} (q : diagS (n+1)) (h : BelowRow b q.val) :
    BelowRow b (totalD τ N n q).val := by
  intro r j high
  change horizontalD τ N r j (q.val (r+1) j)+_ • Sv r j (q.val r (j+1))=0
  rw [h _ _ (by omega),h _ _ high,map_zero,map_zero,smul_zero,add_zero]

theorem normalD_below {n b : ℕ} (q : diagT (n+1)) (h : BelowRow b q.val.val) :
    BelowRow b (columnBoundary G R c n q).val.val := by
  intro r j high
  change RelativeCarrierResolution.horizontal G R r j (q.val.val (r+1) j)+_ • Tv r j (q.val.val r (j+1))=0
  rw [h _ _ (by omega),h _ _ high,map_zero,map_zero,smul_zero,add_zero]

theorem signedD_read {n r : ℕ} (q : diagS (n+1)) (h : BelowRow (r+1) q.val) (k : ℕ) :
    (totalD τ N n q).val r k=((-1:ℤ)^r) • Sv r k (q.val r (k+1)) := by
  change horizontalD τ N r k _+_ = _
  rw [h _ _ le_rfl,map_zero,zero_add]

theorem normalD_read {n r : ℕ} (q : diagT (n+1)) (h : BelowRow (r+1) q.val.val) (k : ℕ) :
    (columnBoundary G R c n q).val.val r k=((-1:ℤ)^r) • Tv r k (q.val.val r (k+1)) := by
  change RelativeCarrierResolution.horizontal G R r k (q.val.val (r+1) k)+
    ((-1:ℤ)^r) • Tv r k (q.val.val r (k+1)) = _
  rw [h _ _ le_rfl,map_zero,zero_add]

theorem double_sign {V : Type*} [AddCommGroup V] (r : ℕ) (x : V) : ((-1:ℤ)^r) • (((-1:ℤ)^r) • x)=x := by
  rw [smul_smul,←mul_pow]
  norm_num

#print axioms aboveFloor_iff_clear_boundary
#print axioms columnAt
#print axioms columnBoundary
#print axioms BelowRow
#print axioms BelowRow.sub
#print axioms BelowRow.tighten
#print axioms BelowRow.weaken
#print axioms cutValue_below
#print axioms cutValue_top
#print axioms signedSlot
#print axioms signedSlot_at
#print axioms signedSlot_below
#print axioms normalSlot
#print axioms normalSlot_at
#print axioms normalSlot_below
#print axioms signedD_below
#print axioms normalD_below
#print axioms signedD_read
#print axioms normalD_read
#print axioms double_sign

end CriticalEmbedding.Coefficients.NestedThomTargetLifts

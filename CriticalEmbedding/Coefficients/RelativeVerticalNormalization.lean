import CriticalEmbedding.Coefficients.RelativeCarrierPieces
import CriticalEmbedding.Coefficients.RelativeCarrierSubdivision
import CriticalEmbedding.Coefficients.CarrierGridFilling

/-! Starting with the smallest vertical degree, subtract a vertical
filling in its flag column. The horizontal face of this correction
has one higher vertical degree. Correcting each low degree once thus
makes an original total chain vanish below c, without changing its
total boundary. Its remaining entry in degree c is a vertical cycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory Function Set NestedNormalFlags SignedSingular
open SingularSubdivision.Realization SingularSubdivision.SmallChains
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)

/-- The unaugmented double complex in its original grading. -/
def columnGrid : CarrierGrid where
  Cell := fun r k => ModuleCat.of ℤ (Group G room r k)
  h := horizontal G room
  v := vertical G room
  refine := subdivide G room
  deform := prism G room
  hh := horizontal_squared G room
  vv := vertical_squared G room
  hv := commute G room
  h_refine := fun m r k q => horizontal_operator G room (fun Y => refineChain Y m k)
      (fun _ _ _ hz => TwoOpenExcision.refine_inside m hz) (fun f z => push_refine f m k z) r q
  v_refine := subdivision_vertical G room
  h_deform := fun m r k q => horizontal_operator G room (fun Y => SingularSubdivision.SmallChains.deformation Y m k)
      (fun _ _ _ hz => TwoOpenExcision.deformation_inside m hz) (fun f z => push_deformation f m k z) r q
  v_deform_zero := prism_vertical_zero G room
  v_deform_succ := prism_vertical_succ G room

local notation "B" => columnGrid G room
local notation "RawGrid" => CarrierGrid.Grid B
local notation "dₜ" => CarrierGrid.differential B

def Clear (t : ℕ) (z : RawGrid) : Prop := ∀ r k,k<t → z r k=0

def AboveFloor (c : ℕ) (z : RawGrid) : Prop :=
  Clear G room c z ∧ ∀ r,VerticalCycle G room r c (z r c)

private theorem sign_twice {U : Type*} [AddCommGroup U] (r : ℕ) (z : U) :
    ((-1:ℤ)^r) • (((-1:ℤ)^r) • z)=z := by
  rw [smul_smul,←mul_pow]
  norm_num

theorem cycle_at_floor (t : ℕ) (z : RawGrid) (clear : Clear G room t z)
    (dclear : Clear G room t (dₜ z)) (r : ℕ) : VerticalCycle G room r t (z r t) := by
  cases t with
  | zero => trivial
  | succ k =>
    have eq := dclear r k (Nat.lt_succ_self _)
    change horizontal G room r k (z (r+1) k)+((-1:ℤ)^r) • vertical G room r k (z r (k+1))=0 at eq
    rw [clear _ _ (Nat.lt_succ_self _),map_zero,zero_add] at eq
    exact (sign_twice r _).symm.trans ((congrArg (fun a => ((-1:ℤ)^r) • a) eq).trans (smul_zero _))

private theorem low_delta {s t k : ℕ} (b : Group G room s (t+1) ) (r : ℕ) (below : k<t) :
    dₜ (CarrierGrid.single B s (t+1) b) r k=0 := by
  change horizontal G room r k (CarrierGrid.single B s (t+1) b (r+1) k)+
    ((-1:ℤ)^r) • vertical G room r k (CarrierGrid.single B s (t+1) b r (k+1))=0
  rw [CarrierGrid.single_off B _ (Or.inr (by omega)),CarrierGrid.single_off B _ (Or.inr (by omega)),
    map_zero,map_zero,smul_zero,add_zero]

private theorem pivot_delta (r t : ℕ) (y : Group G room r (t+1)) :
    dₜ (CarrierGrid.single B r (t+1) (((-1:ℤ)^r) • y)) r t=vertical G room r t y := by
  change horizontal G room r t (CarrierGrid.single B r (t+1) _ (r+1) t)+
    ((-1:ℤ)^r) • vertical G room r t (CarrierGrid.single B r (t+1) _ r (t+1))=_
  rw [CarrierGrid.single_off B _ (Or.inr (Nat.ne_of_lt (Nat.lt_succ_self t))),
    CarrierGrid.single_self,map_zero,zero_add,map_zsmul,sign_twice]

/-- The vertical chains in every degree below the threshold can be
chosen from the original relative rooms. -/
def FillsBelow (c : ℕ) : Prop :=
  ∀ r k,k<c → ∀ q : Group G room r k,VerticalCycle G room r k q → ∃ y,vertical G room r k y=q

variable (c : ℕ) (fills : FillsBelow G room c)

include fills in
theorem normalize_to (n : ℕ) (z : RawGrid) (degree : CarrierGrid.degree B n z)
    (dclear : Clear G room c (dₜ z)) (t : ℕ) (le : t≤c) :
    ∃ w : RawGrid,CarrierGrid.degree B (n+1) w ∧ Clear G room t (z-dₜ w) := by
  induction t with
  | zero => exact ⟨0,fun _ _ _ => rfl,fun _ k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ t ih =>
    obtain ⟨w,hw,hclear⟩ := ih (by omega)
    let q := z-dₜ w
    have deg : CarrierGrid.degree B n q := CarrierGrid.degree_sub B degree (CarrierGrid.differential_degree B hw)
    have dq : dₜ q=dₜ z := by
      change dₜ (z-dₜ w)=_
      rw [map_sub,CarrierGrid.differential_squared,sub_zero]
    by_cases nonnegative : t≤n
    · let s := n-t
      have sum : s+t=n := by dsimp [s]; omega
      have localCycle := cycle_at_floor G room t q hclear
        (fun r k hk => by rw [dq]; exact dclear r k (by omega)) s
      obtain ⟨y,hy⟩ := fills s t (by omega) (q s t) localCycle
      let u := CarrierGrid.single B s (t+1) (((-1:ℤ)^s) • y)
      have du : CarrierGrid.degree B (n+1) u := CarrierGrid.single_degree B (a:=s) (b:=t+1) (((-1:ℤ)^s) • y) (by omega)
      have both : CarrierGrid.degree B n (q-dₜ u) :=
        CarrierGrid.degree_sub B deg (CarrierGrid.differential_degree B du)
      refine ⟨w+u,CarrierGrid.degree_add B hw du,?_⟩
      have eval : z-dₜ (w+u)=q-dₜ u := by rw [map_add]; dsimp only [q]; abel
      rw [eval]
      intro r k hk
      by_cases lower : k<t
      · change q r k-dₜ (CarrierGrid.single B s (t+1) (((-1:ℤ)^s) • y)) r k=0
        rw [show q r k=0 from hclear r k lower,
          low_delta G room (s:=s) (((-1:ℤ)^s) • y) r lower,sub_self]
      · have ek : k=t := by omega
        subst k
        by_cases er : r=s
        · subst r
          change q s t-dₜ (CarrierGrid.single B s (t+1) (((-1:ℤ)^s) • y)) s t=0
          rw [pivot_delta,hy,sub_self]
        · exact both r t (by omega)
    · refine ⟨w,hw,?_⟩
      intro r k hk
      by_cases lt : k<t
      · exact hclear r k lt
      · exact deg r k (by omega)

include fills in
theorem normalize (n : ℕ) (z : RawGrid) (degree : CarrierGrid.degree B n z)
    (dclear : Clear G room c (dₜ z)) :
    ∃ w : RawGrid,CarrierGrid.degree B (n+1) w ∧ AboveFloor G room c (z-dₜ w) := by
  obtain ⟨w,hw,clear⟩ := normalize_to G room c fills n z degree dclear c le_rfl
  refine ⟨w,hw,clear,cycle_at_floor G room c _ clear ?_⟩
  rwa [map_sub,CarrierGrid.differential_squared,sub_zero]

theorem fillsBelow_of_localGroups
    (off : ∀ i : I,∀ k,k<c →
      CategoryTheory.Limits.IsZero (NormalChains.Group (TopPair.ofSubset (X := TopCat.of (room i)) {x | x.val∈G}) k)) :
    FillsBelow G room c :=
  fun r k hk => column_off G room r k (fun i => off i k hk)

end CriticalEmbedding.Coefficients.RelativeCarrierResolution

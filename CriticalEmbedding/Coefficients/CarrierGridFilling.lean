import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-! Horizontal fillings after subdivision imply that a homogeneous
cycle of the augmented grid bounds. A single vertical prism compares
each common subdivision with the input chain. The same degree
induction applies to the signed source and the relative target. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients

/-- Grid operators and their identities in the two chain degrees. -/
structure CarrierGrid where
  Cell : ℕ → ℕ → ModuleCat ℤ
  h : (s k : ℕ) → Cell (s+1) k →ₗ[ℤ] Cell s k
  v : (s k : ℕ) → Cell s (k+1) →ₗ[ℤ] Cell s k
  refine : (m s k : ℕ) → Cell s k →ₗ[ℤ] Cell s k
  deform : (m s k : ℕ) → Cell s k →ₗ[ℤ] Cell s (k+1)
  hh : ∀ s k x,h s k (h (s+1) k x)=0
  vv : ∀ s k x,v s k (v s (k+1) x)=0
  hv : ∀ s k x,h s k (v (s+1) k x)=v s k (h s (k+1) x)
  h_refine : ∀ m s k x,h s k (refine m (s+1) k x)=refine m s k (h s k x)
  v_refine : ∀ m s k x,v s k (refine m s (k+1) x)=refine m s k (v s k x)
  h_deform : ∀ m s k x,h s (k+1) (deform m (s+1) k x)=deform m s k (h s k x)
  v_deform_zero : ∀ m s x,v s 0 (deform m s 0 x)=x-refine m s 0 x
  v_deform_succ : ∀ m s k x,v s (k+1) (deform m s (k+1) x)+deform m s k (v s k x)=x-refine m s (k+1) x

namespace CarrierGrid
open scoped Classical BigOperators
variable (D : CarrierGrid)

/- The scalar multiplication used by the integral differential is the
additive group's integer action. A bundled ModuleCat object can also
offer its own module structure, so the identities below select the
integer action before applying them to a cell. -/
private theorem integer_add {A : Type*} [AddCommGroup A] (n : ℤ) (x y : A) :
    n • (x+y)=n • x+n • y := smul_add n x y

private theorem integer_zero {A : Type*} [AddCommGroup A] (n : ℤ) :
    n • (0 : A)=0 := smul_zero n

private theorem integer_comm {A : Type*} [AddCommGroup A] (m n : ℤ) (x : A) :
    m • (n • x)=n • (m • x) := smul_comm m n x

private theorem integer_neg {A : Type*} [AddCommGroup A] (n : ℤ) (x : A) :
    (-n) • x= -(n • x) := neg_smul n x

private theorem integer_map {A B : ModuleCat ℤ} (f : A →ₗ[ℤ] B) (n : ℤ) (x : A) :
    f (n • x)=n • f x := by
  exact map_zsmul f.toAddMonoidHom _ _

def RowCycle : (s k : ℕ) → D.Cell s k → Prop
  | 0,_,_ => True
  | s+1,k,x => D.h s k x=0

abbrev Grid := (s k : ℕ) → Cell D s k

def degree (n : ℕ) (x : Grid D) : Prop := ∀ s k,s+k≠n → x s k=0

theorem degree_add {n : ℕ} {x y : Grid D} (hx : degree D n x) (hy : degree D n y) :
    degree D n (x+y) := fun s k h => by change x s k+y s k=0; rw [hx _ _ h,hy _ _ h,add_zero]

theorem degree_sub {n : ℕ} {x y : Grid D} (hx : degree D n x) (hy : degree D n y) :
    degree D n (x-y) := fun s k h => by change x s k-y s k=0; rw [hx _ _ h,hy _ _ h,sub_self]

def differential : Grid D →ₗ[ℤ] Grid D where
  toFun x s k := h D s k (x (s+1) k)+((-1:ℤ)^s) • v D s k (x s (k+1))
  map_add' x y := by
    funext s k
    change (h D s k (_+_)+_ • v D s k (_+_))=(_+_)+(_+_)
    rw [map_add,map_add,integer_add]
    abel
  map_smul' a x := by
    funext s k
    change h D s k (a • _)+_ • v D s k (a • _)=a • (_+_)
    rw [integer_map,integer_map,integer_add,integer_comm a]

theorem differential_degree {n : ℕ} {x : Grid D} (hx : degree D (n+1) x) :
    degree D n (differential D x) := by
  intro s k off
  change h D s k (x (s+1) k)+((-1:ℤ)^s) • v D s k (x s (k+1))=0
  rw [hx _ _ (by omega),hx _ _ (by omega),map_zero,map_zero,integer_zero,add_zero]

theorem differential_squared (x : Grid D) : differential D (differential D x)=0 := by
  funext s k
  change h D s k (h D (s+1) k (x (s+2) k)+((-1:ℤ)^(s+1)) • v D (s+1) k (x (s+1) (k+1)))+
    ((-1:ℤ)^s) • v D s k (h D s (k+1) (x (s+1) (k+1))+((-1:ℤ)^s) • v D s (k+1) (x s (k+2)))=0
  rw [map_add,integer_map,hh,zero_add,map_add,integer_map,vv,integer_zero,add_zero,hv,pow_succ,
    mul_neg_one,integer_neg,neg_add_cancel]

def refineGrid (m : ℕ) (x : Grid D) : Grid D := fun s k => refine D m s k (x s k)

def prismGrid (m : ℕ) (x : Grid D) : Grid D := fun s k =>
  match k with
  | 0 => 0
  | k+1 => ((-1:ℤ)^s) • deform D m s k (x s k)

theorem refine_degree (m : ℕ) {n : ℕ} {x : Grid D} (hx : degree D n x) :
    degree D n (refineGrid D m x) := by
  intro s k h
  simp only [refineGrid,hx _ _ h,map_zero]

theorem prism_degree (m : ℕ) {n : ℕ} {x : Grid D} (hx : degree D n x) :
    degree D (n+1) (prismGrid D m x) := by
  intro s k off
  cases k with
  | zero => rfl
  | succ k => simp only [prismGrid,hx _ _ (show s+k≠n by omega),map_zero,integer_zero]

theorem refine_closed (m : ℕ) {x : Grid D} (closed : differential D x=0) :
    differential D (refineGrid D m x)=0 := by
  funext s k
  have eq := congrFun (congrFun closed s) k
  change h D s k (x (s+1) k)+((-1:ℤ)^s) • v D s k (x s (k+1))=0 at eq
  change h D s k (refine D m (s+1) k _)+((-1:ℤ)^s) • v D s k (refine D m s (k+1) _)=0
  rw [h_refine,v_refine,← integer_map,← map_add,eq,map_zero]

private theorem twice_sign {B : Type*} [AddCommGroup B] (s : ℕ) (a : B) :
    ((-1:ℤ)^s) • (((-1:ℤ)^s) • a)=a := by
  rw [smul_smul,← mul_pow]
  norm_num

theorem prism_identity (m : ℕ) (x : Grid D) :
    differential D (prismGrid D m x)+prismGrid D m (differential D x)=x-refineGrid D m x := by
  funext s k
  cases k with
  | zero =>
    change (h D s 0 0+((-1:ℤ)^s) • v D s 0 (((-1:ℤ)^s) • deform D m s 0 _))+0=_
    rw [map_zero,zero_add,add_zero,integer_map,twice_sign,v_deform_zero] <;> rfl
  | succ k =>
    change (h D s (k+1) (((-1:ℤ)^(s+1)) • deform D m (s+1) k (x (s+1) k))+
        ((-1:ℤ)^s) • v D s (k+1) (((-1:ℤ)^s) • deform D m s (k+1) (x s (k+1))))+
      ((-1:ℤ)^s) • deform D m s k
        (h D s k (x (s+1) k)+((-1:ℤ)^s) • v D s k (x s (k+1)))=_
    rw [integer_map,integer_map,twice_sign,map_add,integer_map,integer_add,twice_sign,pow_succ,mul_neg_one,
      integer_neg,h_deform]
    change (-_+_)+(_+_)=x s (k+1)-refine D m s (k+1) (x s (k+1))
    rw [← v_deform_succ D m s k (x s (k+1))]
    abel

theorem prism_of_closed (m : ℕ) {x : Grid D} (closed : differential D x=0) :
    differential D (prismGrid D m x)=x-refineGrid D m x := by
  have hz : prismGrid D m 0=0 := by
    funext s k
    cases k with
    | zero => rfl
    | succ k =>
      change ((-1:ℤ)^s) • D.deform m s k 0=0
      rw [map_zero,integer_zero]
  simpa only [closed,hz,add_zero] using prism_identity D m x

def single (a b : ℕ) (y : Cell D a b) : Grid D :=
  Function.update (fun _ => 0) a (Function.update (fun _ => 0) b y)

theorem single_self (a b : ℕ) (y : Cell D a b) : single D a b y a b=y := by
  simp [single]

theorem single_off {a b s k : ℕ} (y : Cell D a b) (off : s≠a ∨ k≠b) : single D a b y s k=0 := by
  rcases off with hs|hk
  · simp [single,Function.update_of_ne hs]
  · by_cases eq : s=a
    · subst s
      simp [single,Function.update_of_ne hk]
    · simp [single,Function.update_of_ne eq]

theorem single_degree {a b n : ℕ} (y : Cell D a b) (sum : a+b=n) : degree D n (single D a b y) := by
  intro s k off
  apply single_off
  omega

theorem single_boundary_top (s k : ℕ) (y : Cell D (s+1) k) :
    differential D (single D (s+1) k y) s k=h D s k y := by
  change h D s k (single D (s+1) k y (s+1) k)+
    ((-1:ℤ)^s) • v D s k (single D (s+1) k y s (k+1))=_
  rw [single_self,single_off _ _ (Or.inl (Nat.ne_of_lt (Nat.lt_succ_self s))),map_zero,integer_zero,add_zero]

theorem single_boundary_above {a b k : ℕ} (y : Cell D a b) (s : ℕ) (above : b<k) :
    differential D (single D a b y) s k=0 := by
  change h D s k (single D a b y (s+1) k)+
    ((-1:ℤ)^s) • v D s k (single D a b y s (k+1))=0
  rw [single_off _ _ (Or.inr (Nat.ne_of_gt above)),single_off _ _ (Or.inr (by omega)),map_zero,map_zero,integer_zero,add_zero]

def Below (j : ℕ) (x : Grid D) : Prop := ∀ s k,j≤k → x s k=0

variable (rows : ∀ s k (x : Cell D s k),RowCycle D s k x →
  ∃ N : ℕ,∀ m≥N,∃ y,h D s k y=refine D m s k x)

include rows in
theorem fill_below_of_rows (n j : ℕ) (x : Grid D) (deg : degree D n x) (closed : differential D x=0)
    (band : Below D j x) : ∃ y : Grid D,degree D (n+1) y ∧ differential D y=x := by
  induction j generalizing x with
  | zero =>
    refine ⟨0,fun _ _ _ => rfl,?_⟩
    rw [map_zero]
    exact funext fun s => funext fun k => (band s k (Nat.zero_le k)).symm
  | succ j ih =>
    by_cases le : j≤n
    · let s := n-j
      have eqn : s+j=n := by dsimp [s]; omega
      have cyc : RowCycle D s j (x s j) := by
        cases e : s with
        | zero => trivial
        | succ t =>
          have eq := congrFun (congrFun closed t) j
          change h D t j (x (t+1) j)+((-1:ℤ)^t) • v D t j (x t (j+1))=0 at eq
          rw [band _ _ le_rfl,map_zero,integer_zero,add_zero] at eq
          exact eq
      obtain ⟨N,fills⟩ := rows s j (x s j) cyc
      obtain ⟨u,hu⟩ := fills N le_rfl
      let w := single D (s+1) j u
      let x' := refineGrid D N x-differential D w
      have dw : degree D (n+1) w := single_degree D u (by omega)
      have dx' : degree D n x' := degree_sub D (refine_degree D N deg) (differential_degree D dw)
      have cx' : differential D x'=0 := by
        change differential D (_-differential D w)=0
        rw [map_sub,refine_closed _ _ closed,differential_squared,sub_self]
      have bx' : Below D j x' := by
        intro t k hk
        by_cases up : j<k
        · change refine D N t k (x t k)-differential D w t k=0
          rw [band _ _ (by omega),map_zero,single_boundary_above _ _ _ up,sub_self]
        · have ek : k=j := by omega
          subst k
          by_cases et : t=s
          · subst t
            change refine D N s j (x s j)-differential D (single D (s+1) j u) s j=0
            rw [single_boundary_top,hu,sub_self]
          · exact dx' t j (by omega)
      obtain ⟨y,hy,ey⟩ := ih x' dx' cx' bx'
      refine ⟨prismGrid D N x+w+y,degree_add D (degree_add D (prism_degree D N deg) dw) hy,?_⟩
      rw [map_add,map_add,prism_of_closed D N closed,ey]
      change (x-refineGrid D N x+differential D w)+(refineGrid D N x-differential D w)=x
      abel
    · exact ih x deg closed (fun s k hk => deg s k (by omega))

include rows in
theorem cycles_bound_of_rows (n : ℕ) (x : Grid D) (deg : degree D n x)
    (closed : differential D x=0) :
    ∃ y : Grid D,degree D (n+1) y ∧ differential D y=x :=
  fill_below_of_rows D rows n (n+1) x deg closed (fun s k hk => deg s k (by omega))

end CarrierGrid
end CriticalEmbedding.Coefficients

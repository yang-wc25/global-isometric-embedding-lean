import CriticalEmbedding.Coefficients.AugmentedCarrierRows

/-!
# Filling the mapping cone by the highest singular degree

A homogeneous chain is stored with both degrees as indices, so removing
its highest singular degree introduces no index transports. Subdivision
acts on the entire current cycle. Its prism restores that same cycle
after its highest row has been filled. The number of required steps is
bounded by the total degree plus one.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

open Set Function CategoryTheory NestedNormalFlags SignedSingular
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (nodes : I →o Carrier τ M)

abbrev Grid := (s k : ℕ) → Cell τ nodes s k

def degree (n : ℕ) (x : Grid τ nodes) : Prop := ∀ s k,s+k≠n → x s k=0

theorem degree_add {n : ℕ} {x y : Grid τ nodes} (hx : degree τ nodes n x) (hy : degree τ nodes n y) :
    degree τ nodes n (x+y) := fun s k h => by change x s k+y s k=0; rw [hx _ _ h,hy _ _ h,add_zero]

theorem degree_sub {n : ℕ} {x y : Grid τ nodes} (hx : degree τ nodes n x) (hy : degree τ nodes n y) :
    degree τ nodes n (x-y) := fun s k h => by change x s k-y s k=0; rw [hx _ _ h,hy _ _ h,sub_self]

def differential : Grid τ nodes →ₗ[ℤ] Grid τ nodes where
  toFun x s k := h τ nodes s k (x (s+1) k)+((-1:ℤ)^s) • v τ nodes s k (x s (k+1))
  map_add' x y := by
    funext s k
    change (h τ nodes s k (_+_)+_ • v τ nodes s k (_+_))=(_+_)+(_+_)
    rw [map_add,map_add,smul_add]
    abel
  map_smul' a x := by
    funext s k
    change h τ nodes s k (a • _)+_ • v τ nodes s k (a • _)=a • (_+_)
    rw [map_smul,map_smul,smul_add,smul_comm a]

theorem differential_degree {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes (n+1) x) :
    degree τ nodes n (differential τ nodes x) := by
  intro s k off
  change h τ nodes s k (x (s+1) k)+((-1:ℤ)^s) • v τ nodes s k (x s (k+1))=0
  rw [hx _ _ (by omega),hx _ _ (by omega),map_zero,map_zero,smul_zero,add_zero]

theorem differential_squared (x : Grid τ nodes) : differential τ nodes (differential τ nodes x)=0 := by
  funext s k
  change h τ nodes s k (h τ nodes (s+1) k (x (s+2) k)+((-1:ℤ)^(s+1)) • v τ nodes (s+1) k (x (s+1) (k+1)))+
    ((-1:ℤ)^s) • v τ nodes s k (h τ nodes s (k+1) (x (s+1) (k+1))+((-1:ℤ)^s) • v τ nodes s (k+1) (x s (k+2)))=0
  rw [map_add,map_smul,hh,zero_add,map_add,map_smul,vv,smul_zero,add_zero,hv,pow_succ,
    mul_neg_one,neg_smul,neg_add_cancel]

def refineGrid (m : ℕ) (x : Grid τ nodes) : Grid τ nodes := fun s k => refine τ nodes m s k (x s k)

def prismGrid (m : ℕ) (x : Grid τ nodes) : Grid τ nodes := fun s k =>
  match k with
  | 0 => 0
  | k+1 => ((-1:ℤ)^s) • deform τ nodes m s k (x s k)

theorem refine_degree (m : ℕ) {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes n x) :
    degree τ nodes n (refineGrid τ nodes m x) := by
  intro s k h
  simp only [refineGrid,hx _ _ h,map_zero]

theorem prism_degree (m : ℕ) {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes n x) :
    degree τ nodes (n+1) (prismGrid τ nodes m x) := by
  intro s k off
  cases k with
  | zero => rfl
  | succ k => simp only [prismGrid,hx _ _ (show s+k≠n by omega),map_zero,smul_zero]

theorem refine_closed (m : ℕ) {x : Grid τ nodes} (closed : differential τ nodes x=0) :
    differential τ nodes (refineGrid τ nodes m x)=0 := by
  funext s k
  have eq := congrFun (congrFun closed s) k
  change h τ nodes s k (x (s+1) k)+((-1:ℤ)^s) • v τ nodes s k (x s (k+1))=0 at eq
  change h τ nodes s k (refine τ nodes m (s+1) k _)+((-1:ℤ)^s) • v τ nodes s k (refine τ nodes m s (k+1) _)=0
  rw [h_refine,v_refine,← map_smul,← map_add,eq,map_zero]

private theorem twice_sign {B : Type*} [AddCommGroup B] (s : ℕ) (a : B) :
    ((-1:ℤ)^s) • (((-1:ℤ)^s) • a)=a := by
  rw [smul_smul,← mul_pow]
  norm_num

theorem prism_identity (m : ℕ) (x : Grid τ nodes) :
    differential τ nodes (prismGrid τ nodes m x)+prismGrid τ nodes m (differential τ nodes x)=x-refineGrid τ nodes m x := by
  funext s k
  cases k with
  | zero =>
    change (h τ nodes s 0 0+((-1:ℤ)^s) • v τ nodes s 0 (((-1:ℤ)^s) • deform τ nodes m s 0 _))+0=_
    rw [map_zero,zero_add,add_zero,map_smul,twice_sign,v_deform_zero] <;> rfl
  | succ k =>
    change (h τ nodes s (k+1) (((-1:ℤ)^(s+1)) • deform τ nodes m (s+1) k (x (s+1) k))+
        ((-1:ℤ)^s) • v τ nodes s (k+1) (((-1:ℤ)^s) • deform τ nodes m s (k+1) (x s (k+1))))+
      ((-1:ℤ)^s) • deform τ nodes m s k
        (h τ nodes s k (x (s+1) k)+((-1:ℤ)^s) • v τ nodes s k (x s (k+1)))=_
    rw [map_smul,map_smul,twice_sign,map_add,map_smul,smul_add,twice_sign,pow_succ,mul_neg_one,
      neg_smul,h_deform]
    change (-_+_)+(_+_)=x s (k+1)-refine τ nodes m s (k+1) (x s (k+1))
    rw [← v_deform_succ τ nodes m s k (x s (k+1))]
    abel

theorem prism_of_closed (m : ℕ) {x : Grid τ nodes} (closed : differential τ nodes x=0) :
    differential τ nodes (prismGrid τ nodes m x)=x-refineGrid τ nodes m x := by
  have hz : prismGrid τ nodes m 0=0 := by
    funext s k
    cases k <;> simp [prismGrid]
  simpa only [closed,hz,add_zero] using prism_identity τ nodes m x

def single (a b : ℕ) (y : Cell τ nodes a b) : Grid τ nodes :=
  Function.update (fun _ => 0) a (Function.update (fun _ => 0) b y)

theorem single_self (a b : ℕ) (y : Cell τ nodes a b) : single τ nodes a b y a b=y := by
  simp [single]

theorem single_off {a b s k : ℕ} (y : Cell τ nodes a b) (off : s≠a ∨ k≠b) : single τ nodes a b y s k=0 := by
  rcases off with hs|hk
  · simp [single,Function.update_of_ne hs]
  · by_cases eq : s=a
    · subst s
      simp [single,Function.update_of_ne hk]
    · simp [single,Function.update_of_ne eq]

theorem single_degree {a b n : ℕ} (y : Cell τ nodes a b) (sum : a+b=n) : degree τ nodes n (single τ nodes a b y) := by
  intro s k off
  apply single_off
  omega

theorem single_boundary_top (s k : ℕ) (y : Cell τ nodes (s+1) k) :
    differential τ nodes (single τ nodes (s+1) k y) s k=h τ nodes s k y := by
  change h τ nodes s k (single τ nodes (s+1) k y (s+1) k)+
    ((-1:ℤ)^s) • v τ nodes s k (single τ nodes (s+1) k y s (k+1))=_
  rw [single_self,single_off _ _ _ (Or.inl (Nat.ne_of_lt (Nat.lt_succ_self s))),map_zero,smul_zero,add_zero]

theorem single_boundary_above {a b k : ℕ} (y : Cell τ nodes a b) (s : ℕ) (above : b<k) :
    differential τ nodes (single τ nodes a b y) s k=0 := by
  change h τ nodes s k (single τ nodes a b y (s+1) k)+
    ((-1:ℤ)^s) • v τ nodes s k (single τ nodes a b y s (k+1))=0
  rw [single_off _ _ _ (Or.inr (Nat.ne_of_gt above)),single_off _ _ _ (Or.inr (by omega)),map_zero,map_zero,smul_zero,add_zero]

def Below (j : ℕ) (x : Grid τ nodes) : Prop := ∀ s k,j≤k → x s k=0

variable (rows : ∀ s k (x : Cell τ nodes s k),RowCycle τ nodes s k x →
  ∃ N : ℕ,∀ m≥N,∃ y,h τ nodes s k y=refine τ nodes m s k x)

include rows in
theorem fill_below_of_rows (n j : ℕ) (x : Grid τ nodes) (deg : degree τ nodes n x) (closed : differential τ nodes x=0)
    (band : Below τ nodes j x) : ∃ y : Grid τ nodes,degree τ nodes (n+1) y ∧ differential τ nodes y=x := by
  induction j generalizing x with
  | zero =>
    refine ⟨0,fun _ _ _ => rfl,?_⟩
    rw [map_zero]
    exact funext fun s => funext fun k => (band s k (Nat.zero_le k)).symm
  | succ j ih =>
    by_cases le : j≤n
    · let s := n-j
      have eqn : s+j=n := by dsimp [s]; omega
      have cyc : RowCycle τ nodes s j (x s j) := by
        cases e : s with
        | zero => trivial
        | succ t =>
          have eq := congrFun (congrFun closed t) j
          change h τ nodes t j (x (t+1) j)+((-1:ℤ)^t) • v τ nodes t j (x t (j+1))=0 at eq
          rw [band _ _ le_rfl,map_zero,smul_zero,add_zero] at eq
          exact eq
      obtain ⟨N,fills⟩ := rows s j (x s j) cyc
      obtain ⟨u,hu⟩ := fills N le_rfl
      let w := single τ nodes (s+1) j u
      let x' := refineGrid τ nodes N x-differential τ nodes w
      have dw : degree τ nodes (n+1) w := single_degree τ nodes u (by omega)
      have dx' : degree τ nodes n x' := degree_sub τ nodes (refine_degree τ nodes N deg) (differential_degree τ nodes dw)
      have cx' : differential τ nodes x'=0 := by
        change differential τ nodes (_-differential τ nodes w)=0
        rw [map_sub,refine_closed _ _ _ closed,differential_squared,sub_self]
      have bx' : Below τ nodes j x' := by
        intro t k hk
        by_cases up : j<k
        · change refine τ nodes N t k (x t k)-differential τ nodes w t k=0
          rw [band _ _ (by omega),map_zero,single_boundary_above _ _ _ _ up,sub_self]
        · have ek : k=j := by omega
          subst k
          by_cases et : t=s
          · subst t
            change refine τ nodes N s j (x s j)-differential τ nodes (single τ nodes (s+1) j u) s j=0
            rw [single_boundary_top,hu,sub_self]
          · exact dx' t j (by omega)
      obtain ⟨y,hy,ey⟩ := ih x' dx' cx' bx'
      refine ⟨prismGrid τ nodes N x+w+y,degree_add τ nodes (degree_add τ nodes (prism_degree τ nodes N deg) dw) hy,?_⟩
      rw [map_add,map_add,prism_of_closed τ nodes N closed,ey]
      change (x-refineGrid τ nodes N x+differential τ nodes w)+(refineGrid τ nodes N x-differential τ nodes w)=x
      abel
    · exact ih x deg closed (fun s k hk => deg s k (by omega))

include rows in
theorem cycles_bound_of_rows (n : ℕ) (x : Grid τ nodes) (deg : degree τ nodes n x)
    (closed : differential τ nodes x=0) :
    ∃ y : Grid τ nodes,degree τ nodes (n+1) y ∧ differential τ nodes y=x :=
  fill_below_of_rows τ nodes rows n (n+1) x deg closed (fun s k hk => deg s k (by omega))

section Original

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (π : X ⟶ TopCat.of E) (G : Set E) (same : ∀ x,π (τ x)=π x)
  (bad : ∀ x,π x∉G) (charts : ∀ x,∃ R : OriginalRectangle E Z G,R.atPoint=π x)
local notation "Γ" => actualNodes (Z := Z) τ G π same

include bad charts in
theorem fill_below (n j : ℕ) (x : Grid τ Γ) (deg : degree τ Γ n x) (closed : differential τ Γ x=0)
    (band : Below τ Γ j x) : ∃ y : Grid τ Γ,degree τ Γ (n+1) y ∧ differential τ Γ y=x :=
  fill_below_of_rows τ Γ (row_fills τ π G same bad charts) n j x deg closed band

include bad charts in
/-- All homogeneous cycles of the augmented total complex bound,
including total degree zero. -/
theorem homogeneous_cycles_bound (n : ℕ) (x : Grid τ Γ) (deg : degree τ Γ n x)
    (closed : differential τ Γ x=0) :
    ∃ y : Grid τ Γ,degree τ Γ (n+1) y ∧ differential τ Γ y=x :=
  fill_below τ π G same bad charts n (n+1) x deg closed (fun s k hk => deg s k (by omega))

end Original
end CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

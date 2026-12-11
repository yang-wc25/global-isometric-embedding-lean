import CriticalEmbedding.Coefficients.AugmentedCarrierRows
import CriticalEmbedding.Coefficients.CarrierGridFilling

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
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

open Set Function CategoryTheory NestedNormalFlags SignedSingular
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (nodes : I →o Carrier τ M)

def signedGrid : CarrierGrid where
  Cell := Cell τ nodes
  h := h τ nodes
  v := v τ nodes
  refine := refine τ nodes
  deform := deform τ nodes
  hh := hh τ nodes
  vv := vv τ nodes
  hv := hv τ nodes
  h_refine := h_refine τ nodes
  v_refine := v_refine τ nodes
  h_deform := h_deform τ nodes
  v_deform_zero := v_deform_zero τ nodes
  v_deform_succ := v_deform_succ τ nodes

abbrev Grid := CarrierGrid.Grid (signedGrid τ nodes)

def degree (n : ℕ) (x : Grid τ nodes) : Prop :=
  CarrierGrid.degree (signedGrid τ nodes) n x

theorem degree_add {n : ℕ} {x y : Grid τ nodes} (hx : degree τ nodes n x) (hy : degree τ nodes n y) :
    degree τ nodes n (x+y) :=
  CarrierGrid.degree_add (signedGrid τ nodes) hx hy

theorem degree_sub {n : ℕ} {x y : Grid τ nodes} (hx : degree τ nodes n x) (hy : degree τ nodes n y) :
    degree τ nodes n (x-y) :=
  CarrierGrid.degree_sub (signedGrid τ nodes) hx hy

def differential : Grid τ nodes →ₗ[ℤ] Grid τ nodes :=
  CarrierGrid.differential (signedGrid τ nodes) 

theorem differential_degree {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes (n+1) x) :
    degree τ nodes n (differential τ nodes x) :=
  CarrierGrid.differential_degree (signedGrid τ nodes) hx

theorem differential_squared (x : Grid τ nodes) : differential τ nodes (differential τ nodes x)=0 :=
  CarrierGrid.differential_squared (signedGrid τ nodes) x

def refineGrid (m : ℕ) (x : Grid τ nodes) : Grid τ nodes :=
  CarrierGrid.refineGrid (signedGrid τ nodes) m x

def prismGrid (m : ℕ) (x : Grid τ nodes) : Grid τ nodes :=
  CarrierGrid.prismGrid (signedGrid τ nodes) m x

theorem refine_degree (m : ℕ) {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes n x) :
    degree τ nodes n (refineGrid τ nodes m x) :=
  CarrierGrid.refine_degree (signedGrid τ nodes) m hx

theorem prism_degree (m : ℕ) {n : ℕ} {x : Grid τ nodes} (hx : degree τ nodes n x) :
    degree τ nodes (n+1) (prismGrid τ nodes m x) :=
  CarrierGrid.prism_degree (signedGrid τ nodes) m hx

theorem refine_closed (m : ℕ) {x : Grid τ nodes} (closed : differential τ nodes x=0) :
    differential τ nodes (refineGrid τ nodes m x)=0 :=
  CarrierGrid.refine_closed (signedGrid τ nodes) m closed

theorem prism_identity (m : ℕ) (x : Grid τ nodes) :
    differential τ nodes (prismGrid τ nodes m x)+prismGrid τ nodes m (differential τ nodes x)=x-refineGrid τ nodes m x :=
  CarrierGrid.prism_identity (signedGrid τ nodes) m x

theorem prism_of_closed (m : ℕ) {x : Grid τ nodes} (closed : differential τ nodes x=0) :
    differential τ nodes (prismGrid τ nodes m x)=x-refineGrid τ nodes m x :=
  CarrierGrid.prism_of_closed (signedGrid τ nodes) m closed

def single (a b : ℕ) (y : Cell τ nodes a b) : Grid τ nodes :=
  CarrierGrid.single (signedGrid τ nodes) a b y

theorem single_self (a b : ℕ) (y : Cell τ nodes a b) : single τ nodes a b y a b=y :=
  CarrierGrid.single_self (signedGrid τ nodes) a b y

theorem single_off {a b s k : ℕ} (y : Cell τ nodes a b) (off : s≠a ∨ k≠b) : single τ nodes a b y s k=0 :=
  CarrierGrid.single_off (signedGrid τ nodes) y off

theorem single_degree {a b n : ℕ} (y : Cell τ nodes a b) (sum : a+b=n) : degree τ nodes n (single τ nodes a b y) :=
  CarrierGrid.single_degree (signedGrid τ nodes) y sum

theorem single_boundary_top (s k : ℕ) (y : Cell τ nodes (s+1) k) :
    differential τ nodes (single τ nodes (s+1) k y) s k=h τ nodes s k y :=
  CarrierGrid.single_boundary_top (signedGrid τ nodes) s k y

theorem single_boundary_above {a b k : ℕ} (y : Cell τ nodes a b) (s : ℕ) (above : b<k) :
    differential τ nodes (single τ nodes a b y) s k=0 :=
  CarrierGrid.single_boundary_above (signedGrid τ nodes) y s above

def Below (j : ℕ) (x : Grid τ nodes) : Prop :=
  CarrierGrid.Below (signedGrid τ nodes) j x

variable (rows : ∀ s k (x : Cell τ nodes s k),RowCycle τ nodes s k x →
  ∃ N : ℕ,∀ m≥N,∃ y,h τ nodes s k y=refine τ nodes m s k x)

include rows in
theorem fill_below_of_rows (n j : ℕ) (x : Grid τ nodes) (deg : degree τ nodes n x) (closed : differential τ nodes x=0)
    (band : Below τ nodes j x) : ∃ y : Grid τ nodes,degree τ nodes (n+1) y ∧ differential τ nodes y=x := by
  refine CarrierGrid.fill_below_of_rows (signedGrid τ nodes) ?_ n j x deg closed band
  intro a b q hq
  apply rows a b q
  cases a <;> exact hq

include rows in
theorem cycles_bound_of_rows (n : ℕ) (x : Grid τ nodes) (deg : degree τ nodes n x)
    (closed : differential τ nodes x=0) :
    ∃ y : Grid τ nodes,degree τ nodes (n+1) y ∧ differential τ nodes y=x :=
  fill_below_of_rows τ nodes rows n (n+1) x deg closed (fun s k hk => deg s k (by omega))

section Original

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  («π» : X ⟶ TopCat.of E) («G» : Set E) (same : ∀ x,«π» (τ x)=«π» x)
  (bad : ∀ x,«π» x∉«G») (charts : ∀ x,∃ R : OriginalRectangle E Z «G»,R.atPoint=«π» x)
local notation "Γ" => actualNodes (Z := Z) τ «G» «π» same

include bad charts in
theorem fill_below (n j : ℕ) (x : Grid τ Γ) (deg : degree τ Γ n x) (closed : differential τ Γ x=0)
    (band : Below τ Γ j x) : ∃ y : Grid τ Γ,degree τ Γ (n+1) y ∧ differential τ Γ y=x :=
  fill_below_of_rows τ Γ (row_fills τ «π» «G» same bad charts) n j x deg closed band

include bad charts in
/-- All homogeneous cycles of the augmented total complex bound,
including total degree zero. -/
theorem homogeneous_cycles_bound (n : ℕ) (x : Grid τ Γ) (deg : degree τ Γ n x)
    (closed : differential τ Γ x=0) :
    ∃ y : Grid τ Γ,degree τ Γ (n+1) y ∧ differential τ Γ y=x :=
  fill_below τ «π» «G» same bad charts n (n+1) x deg closed (fun s k hk => deg s k (by omega))

end Original

#print axioms degree_add
#print axioms degree_sub
#print axioms differential_degree
#print axioms differential_squared
#print axioms refine_degree
#print axioms prism_degree
#print axioms refine_closed
#print axioms prism_identity
#print axioms prism_of_closed
#print axioms single_self
#print axioms single_off
#print axioms single_degree
#print axioms single_boundary_top
#print axioms single_boundary_above
#print axioms fill_below_of_rows
#print axioms cycles_bound_of_rows
#print axioms fill_below
#print axioms homogeneous_cycles_bound

end CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

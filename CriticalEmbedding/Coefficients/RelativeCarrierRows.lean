import CriticalEmbedding.Coefficients.RelativeCarrierContractions
import CriticalEmbedding.Coefficients.CarrierGridFilling

/-! The relative rectangle grid has the original relative quotient as
column zero. The actual subdivided horizontal fillings and vertical
prism give a filling of every homogeneous augmented cycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution.Augmented
open CategoryTheory Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains SignedSingular SupportedSingular
open TwoOpenExcision (inside)
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)

def Cell : ℕ → ℕ → ModuleCat ℤ
  | 0,k => ModuleCat.of ℤ (RelativeSmallChains.FullGroup G k)
  | r+1,k => ModuleCat.of ℤ (Group G room r k)

def h : (s k : ℕ) → Cell G room (s+1) k →ₗ[ℤ] Cell G room s k
  | 0,k => forget G room k
  | r+1,k => -horizontal G room r k

def v : (s k : ℕ) → Cell G room s (k+1) →ₗ[ℤ] Cell G room s k
  | 0,k => RelativeSmallChains.fullBoundary G k
  | r+1,k => vertical G room r k

def refine (m : ℕ) : (s k : ℕ) → Cell G room s k →ₗ[ℤ] Cell G room s k
  | 0,k => subdivideFull G m k
  | r+1,k => RelativeCarrierResolution.subdivide G room m r k

def deform (m : ℕ) : (s k : ℕ) → Cell G room s k →ₗ[ℤ] Cell G room s (k+1)
  | 0,k => prismFull G m k
  | r+1,k => RelativeCarrierResolution.prism G room m r k

theorem hh (s k : ℕ) (x : Cell G room (s+2) k) :
    h G room s k (h G room (s+1) k x)=0 := by
  cases s with
  | zero =>
    change forget G room k (-(horizontal G room 0 k x))=0
    rw [map_neg,forget_horizontal,neg_zero]
  | succ s =>
    change -(horizontal G room s k (-(horizontal G room (s+1) k x)))=0
    rw [map_neg,neg_neg,horizontal_squared]

theorem vv (s k : ℕ) (x : Cell G room s (k+2)) :
    v G room s k (v G room s (k+1) x)=0 := by
  cases s with
  | zero =>
    change RelativeSmallChains.FullGroup G (k+2) at x
    obtain ⟨z,rfl⟩ := (inside M G (k+2)).mkQ_surjective x
    change RelativeSmallChains.fullBoundary G k (RelativeSmallChains.fullBoundary G (k+1)
      (RelativeSmallChains.fullProjection G (k+2) z))=0
    rw [RelativeSmallChains.fullBoundary_project,RelativeSmallChains.fullBoundary_project,
      differential_squared,map_zero]
  | succ s => exact vertical_squared G room s k x

theorem hv (s k : ℕ) (x : Cell G room (s+1) (k+1)) :
    h G room s k (v G room (s+1) k x)=v G room s k (h G room s (k+1) x) := by
  cases s with
  | zero => exact forget_vertical G room k x
  | succ s =>
    change -(horizontal G room s k (vertical G room (s+1) k x))=
      vertical G room s k (-(horizontal G room s (k+1) x))
    rw [map_neg,commute]

theorem h_refine (m s k : ℕ) (x : Cell G room (s+1) k) :
    h G room s k (refine G room m (s+1) k x)=refine G room m s k (h G room s k x) := by
  cases s with
  | zero => exact subdivide_forget G room m k x
  | succ s =>
    change -(horizontal G room s k (RelativeCarrierResolution.subdivide G room m (s+1) k x))=
      RelativeCarrierResolution.subdivide G room m s k (-(horizontal G room s k x))
    rw [map_neg,subdivide_horizontal]

theorem v_refine (m s k : ℕ) (x : Cell G room s (k+1)) :
    v G room s k (refine G room m s (k+1) x)=refine G room m s k (v G room s k x) := by
  cases s with
  | zero => exact full_refine_boundary G m k x
  | succ s => exact subdivision_vertical G room m s k x

theorem h_deform (m s k : ℕ) (x : Cell G room (s+1) k) :
    h G room s (k+1) (deform G room m (s+1) k x)=deform G room m s k (h G room s k x) := by
  cases s with
  | zero =>
    exact forget_operator G room (fun Y => SingularSubdivision.SmallChains.deformation Y m k)
      (fun _ _ _ hz => TwoOpenExcision.deformation_inside m hz) (fun f z => push_deformation f m k z) x
  | succ s =>
    change -(horizontal G room s (k+1) (RelativeCarrierResolution.prism G room m (s+1) k x))=
      RelativeCarrierResolution.prism G room m s k (-(horizontal G room s k x))
    rw [map_neg]
    apply congrArg Neg.neg
    exact horizontal_operator G room (fun Y => SingularSubdivision.SmallChains.deformation Y m k)
      (fun _ _ _ hz => TwoOpenExcision.deformation_inside m hz) (fun f z => push_deformation f m k z) s x

theorem v_deform_zero (m s : ℕ) (x : Cell G room s 0) :
    v G room s 0 (deform G room m s 0 x)=x-refine G room m s 0 x := by
  cases s with
  | zero => exact full_prism_zero G m x
  | succ s => exact prism_vertical_zero G room m s x

theorem v_deform_succ (m s k : ℕ) (x : Cell G room s (k+1)) :
    v G room s (k+1) (deform G room m s (k+1) x)+deform G room m s k (v G room s k x)=
      x-refine G room m s (k+1) x := by
  cases s with
  | zero => exact full_prism_succ G m k x
  | succ s => exact prism_vertical_succ G room m s k x


def relativeGrid : CarrierGrid where
  Cell := Cell G room
  h := h G room
  v := v G room
  refine := refine G room
  deform := deform G room
  hh := hh G room
  vv := vv G room
  hv := hv G room
  h_refine := h_refine G room
  v_refine := v_refine G room
  h_deform := h_deform G room
  v_deform_zero := v_deform_zero G room
  v_deform_succ := v_deform_succ G room

variable [T2Space M] (openG : IsOpen G) (lower : BadLower G room)

include openG lower in
theorem row_fills (s k : ℕ) (x : Cell G room s k)
    (cycle : CarrierGrid.RowCycle (relativeGrid G room) s k x) :
    ∃ N : ℕ,∀ m≥N,∃ y,h G room s k y=refine G room m s k x := by
  cases s with
  | zero => exact unlabelled_after_refining G room openG lower (k := k) x
  | succ s =>
    cases s with
    | zero =>
      change forget G room k x = 0 at cycle
      obtain ⟨N,fill⟩ := refined_kernel_filling G room openG lower (k := k) x cycle
      refine ⟨N,?_⟩
      intro m hm
      obtain ⟨y,hy⟩ := fill m hm
      exact ⟨-y,by change -(horizontal G room 0 k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩
    | succ s =>
      change -(horizontal G room s k x) = 0 at cycle
      have killed : horizontal G room s k x=0 := neg_eq_zero.mp cycle
      obtain ⟨N,fill⟩ := refined_horizontal_filling G room openG lower (r := s) (k := k) x killed
      refine ⟨N,?_⟩
      intro m hm
      obtain ⟨y,hy⟩ := fill m hm
      exact ⟨-y,by change -(horizontal G room (s+1) k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩

include openG lower in
theorem homogeneous_cycles_bound (n : ℕ) (x : CarrierGrid.Grid (relativeGrid G room))
    (deg : CarrierGrid.degree (relativeGrid G room) n x)
    (closed : CarrierGrid.differential (relativeGrid G room) x=0) :
    ∃ y,CarrierGrid.degree (relativeGrid G room) (n+1) y ∧ CarrierGrid.differential (relativeGrid G room) y=x :=
  CarrierGrid.cycles_bound_of_rows (relativeGrid G room) (row_fills G room openG lower) n x deg closed

#print axioms hh
#print axioms vv
#print axioms hv
#print axioms h_refine
#print axioms v_refine
#print axioms h_deform
#print axioms v_deform_zero
#print axioms v_deform_succ
#print axioms row_fills
#print axioms homogeneous_cycles_bound

end CriticalEmbedding.Coefficients.RelativeCarrierResolution.Augmented

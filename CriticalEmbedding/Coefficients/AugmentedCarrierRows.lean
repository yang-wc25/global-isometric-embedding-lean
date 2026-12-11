import CriticalEmbedding.Coefficients.NestedCarrierHorizontalExactness

/-!
# The augmented rows and signed prisms of the original carrier complex

Column zero consists of the original signed chains. Higher columns
carry all their rectangle labels. The horizontal differential out of
column one is the actual augmentation. The minus sign on the other
horizontal differentials gives the mapping cone convention.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

open Set Function CategoryTheory NestedNormalFlags SignedSingular SupportedSingular
open SingularSubdivision.Realization SingularSubdivision.SmallChains
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (nodes : I →o Carrier τ M)

def Cell : ℕ → ℕ → ModuleCat ℤ
  | 0,k => ModuleCat.of ℤ (ChainGroup τ k)
  | r+1,k => ModuleCat.of ℤ (Signed τ nodes r k)

def h : (s k : ℕ) → Cell τ nodes (s+1) k →ₗ[ℤ] Cell τ nodes s k
  | 0,k => forget τ nodes k
  | r+1,k => -horizontalD τ nodes r k

def v : (s k : ℕ) → Cell τ nodes s (k+1) →ₗ[ℤ] Cell τ nodes s k
  | 0,k => SignedSingular.boundary τ k
  | r+1,k => verticalD τ nodes r k

def refine (m : ℕ) : (s k : ℕ) → Cell τ nodes s k →ₗ[ℤ] Cell τ nodes s k
  | 0,k => SignedSingular.refine τ m k
  | r+1,k => NestedCarrierResolution.subdivide τ nodes m r k

def deform (m : ℕ) : (s k : ℕ) → Cell τ nodes s k →ₗ[ℤ] Cell τ nodes s (k+1)
  | 0,k => SignedSingular.deformation τ m k
  | r+1,k => NestedCarrierResolution.prism τ nodes m r k

theorem hh (s k : ℕ) (x : Cell τ nodes (s+2) k) :
    h τ nodes s k (h τ nodes (s+1) k x)=0 := by
  cases s with
  | zero =>
    change forget τ nodes k (-(horizontalD τ nodes 0 k x))=0
    rw [map_neg,forget_horizontal,neg_zero]
  | succ s =>
    change -(horizontalD τ nodes s k (-(horizontalD τ nodes (s+1) k x)))=0
    rw [map_neg,neg_neg,horizontalD_squared]

theorem vv (s k : ℕ) (x : Cell τ nodes s (k+2)) :
    v τ nodes s k (v τ nodes s (k+1) x)=0 := by
  cases s with
  | zero => exact SignedSingular.boundary_squared τ x
  | succ s => exact verticalD_squared τ nodes s k x

theorem hv (s k : ℕ) (x : Cell τ nodes (s+1) (k+1)) :
    h τ nodes s k (v τ nodes (s+1) k x)=v τ nodes s k (h τ nodes s (k+1) x) := by
  cases s with
  | zero => exact forget_vertical τ nodes k x
  | succ s =>
    change -(horizontalD τ nodes s k (verticalD τ nodes (s+1) k x))=
      verticalD τ nodes s k (-(horizontalD τ nodes s (k+1) x))
    rw [map_neg,signed_commute]

private theorem forget_refine (m k : ℕ) (z : Signed τ nodes 0 k) :
    forget τ nodes k (NestedCarrierResolution.subdivide τ nodes m 0 k z)=
      SignedSingular.refine τ m k (forget τ nodes k z) := by
  let f := (forgetRaw τ nodes k).comp (onSheets τ nodes (fun Y => refineChain Y m k) 0)
  let g := (refineChain X m k).comp (forgetRaw τ nodes k)
  have eq : f=g := by
    apply equal_on_labels
    intro v c
    simp only [f,g,LinearMap.comp_apply,onSheets_attach,attach_forget,push_refine]
  obtain ⟨c,rfl⟩ := SignedCoinvariant.project_surjective _ z
  exact congrArg (projection τ k) (DFunLike.congr_fun eq c)

private theorem forget_deform (m k : ℕ) (z : Signed τ nodes 0 k) :
    forget τ nodes (k+1) (NestedCarrierResolution.prism τ nodes m 0 k z)=
      SignedSingular.deformation τ m k (forget τ nodes k z) := by
  let f := (forgetRaw τ nodes (k+1)).comp (onSheets τ nodes (fun Y => SingularSubdivision.SmallChains.deformation Y m k) 0)
  let g := (SingularSubdivision.SmallChains.deformation X m k).comp (forgetRaw τ nodes k)
  have eq : f=g := by
    apply equal_on_labels
    intro v c
    simp only [f,g,LinearMap.comp_apply,onSheets_attach,attach_forget,push_deformation]
  obtain ⟨c,rfl⟩ := SignedCoinvariant.project_surjective _ z
  exact congrArg (projection τ (k+1)) (DFunLike.congr_fun eq c)

theorem h_refine (m s k : ℕ) (x : Cell τ nodes (s+1) k) :
    h τ nodes s k (refine τ nodes m (s+1) k x)=refine τ nodes m s k (h τ nodes s k x) := by
  cases s with
  | zero => exact forget_refine τ nodes m k x
  | succ s =>
    change -(horizontalD τ nodes s k (NestedCarrierResolution.subdivide τ nodes m (s+1) k x))=
      NestedCarrierResolution.subdivide τ nodes m s k (-(horizontalD τ nodes s k x))
    rw [map_neg,subdivision_horizontal]

theorem v_refine (m s k : ℕ) (x : Cell τ nodes s (k+1)) :
    v τ nodes s k (refine τ nodes m s (k+1) x)=refine τ nodes m s k (v τ nodes s k x) := by
  cases s with
  | zero => exact SignedSingular.refine_boundary τ m k x
  | succ s => exact subdivision_vertical τ nodes m s k x

theorem h_deform (m s k : ℕ) (x : Cell τ nodes (s+1) k) :
    h τ nodes s (k+1) (deform τ nodes m (s+1) k x)=deform τ nodes m s k (h τ nodes s k x) := by
  cases s with
  | zero => exact forget_deform τ nodes m k x
  | succ s =>
    change -(horizontalD τ nodes s (k+1) (NestedCarrierResolution.prism τ nodes m (s+1) k x))=
      NestedCarrierResolution.prism τ nodes m s k (-(horizontalD τ nodes s k x))
    rw [map_neg,prism_horizontal]

theorem v_deform_zero (m s : ℕ) (x : Cell τ nodes s 0) :
    v τ nodes s 0 (deform τ nodes m s 0 x)=x-refine τ nodes m s 0 x := by
  cases s with
  | zero => exact SignedSingular.deformation_zero τ m x
  | succ s => exact prism_vertical_zero τ nodes m s x

theorem v_deform_succ (m s k : ℕ) (x : Cell τ nodes s (k+1)) :
    v τ nodes s (k+1) (deform τ nodes m s (k+1) x)+deform τ nodes m s k (v τ nodes s k x)=
      x-refine τ nodes m s (k+1) x := by
  cases s with
  | zero => exact SignedSingular.deformation_succ τ m k x
  | succ s => exact prism_vertical_succ τ nodes m s k x

/-- Column zero has no preceding horizontal differential. -/
def RowCycle : (s k : ℕ) → Cell τ nodes s k → Prop
  | 0,_,_ => True
  | r+1,k,x => h τ nodes r k x=0

section Original

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  («π» : X ⟶ TopCat.of E) («G» : Set E) (same : ∀ x,«π» (τ x)=«π» x)
  (bad : ∀ x,«π» x∉«G») (charts : ∀ x,∃ R : OriginalRectangle E Z «G»,R.atPoint=«π» x)
local notation "Γ" => actualNodes (Z := Z) τ «G» «π» same

include bad charts in
/-- The exactness needed by the degree filtration, for all columns
including the original unlabelled singular chains. -/
theorem row_fills (s k : ℕ) (x : Cell τ Γ s k) (cycle : RowCycle τ Γ s k x) :
    ∃ N : ℕ,∀ m≥N,∃ y,h τ Γ s k y=refine τ Γ m s k x := by
  cases s with
  | zero => exact subdivided_augmentation_surjective «π» «G» τ same charts x
  | succ s =>
    cases s with
    | zero =>
      obtain ⟨N,fill⟩ := subdivided_augmentation_kernel «π» «G» τ same bad charts x cycle
      refine ⟨N,?_⟩
      intro m hm
      obtain ⟨y,hy⟩ := fill m hm
      exact ⟨-y,by change -(horizontalD τ Γ 0 k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩
    | succ s =>
      have killed : horizontalD τ Γ s k x=0 := neg_eq_zero.mp cycle
      obtain ⟨N,fill⟩ := subdivided_horizontal_cycle «π» «G» τ same bad charts x killed
      refine ⟨N,?_⟩
      intro m hm
      obtain ⟨y,hy⟩ := fill m hm
      exact ⟨-y,by change -(horizontalD τ Γ (s+1) k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩

end Original

#print axioms hh
#print axioms vv
#print axioms hv
#print axioms h_refine
#print axioms v_refine
#print axioms h_deform
#print axioms v_deform_zero
#print axioms v_deform_succ
#print axioms row_fills

end CriticalEmbedding.Coefficients.NestedCarrierResolution.Augmented

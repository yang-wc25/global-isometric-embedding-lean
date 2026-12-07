import CriticalEmbedding.SignedPencils.P04.RegisteredMaterialResidualJet

/-! # Read the same registered residual in a second normal chart

Only the residual coordinate of the physical target splitting is
postcomposed. The change of chart may vary with material position.
The derivative includes that motion and the derivative of the column.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04
open Manifold Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped BigOperators

variable {Reg Lab Donor Copy F Y Z S : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] {n q m s v d p : ℕ}

local notation "Data" T:arg => RegisteredMaterialGroupData Reg Lab Donor Copy F T n q m s v d p
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)

/-- The nominated residual chart applied to the actual primitive datum. -/
def registeredResidualCoordinates (A : Data Y) (e : Y ≃L[ℝ] Z) : Data Z :=
  {window := A.window,old := A.old,rows := A.rows,slots := A.slots,primal := A.primal,
   coefficients := A.coefficients,first := A.first,point := A.point,output := A.output,
   split := A.split.trans ((LinearEquiv.refl ℝ _).prodCongr e.toLinearEquiv)}

theorem registered_residual_coordinates_held (A : Data Y) (e : Y ≃L[ℝ] Z) :
    (registeredResidualCoordinates A e).held = A.held := rfl

theorem registered_residual_coordinates_full [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S]
    (A : Data Y) (e : Y ≃L[ℝ] Z) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    (registeredResidualCoordinates A e).full j = A.full j := rfl

theorem registered_residual_coordinates_primitive (A : Data Y) (e : Y ≃L[ℝ] Z)
    (h : Fin ((n+1).choose 2)) :
    registeredPrimitiveResidual (registeredResidualCoordinates A e) h = e (registeredPrimitiveResidual A h) := rfl

/-- The coordinate conversion from the initial weak orthonormal frame to
the actual finite-atlas reader uses the same normal vector in every summand. -/
theorem registered_residual_coordinates_on_normal_sum {N J : Type*} [Fintype J] [NormedAddCommGroup N]
    [NormedSpace ℝ N] (frame : Y ≃L[ℝ] N) (coord : N ≃L[ℝ] Z) (c : J → ℝ) (u : J → N) :
    (frame.trans coord) (∑ i, c i • frame.symm (u i)) = ∑ i, c i • coord (u i) := by
  simp only [map_sum,map_smul,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]

/-- Postcomposing the residual chart in a moving material family adds
the derivative of the actual coordinate change. A constant chart is a
special case of this formula. -/
theorem registered_residual_coordinates_jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → Data Y) (e : X → Y ≃L[ℝ] Z) (h : Fin ((n+1).choose 2)) (x : X)
    (de : DifferentiableAt ℝ (fun z => (e z).toContinuousLinearMap) x)
    (da : DifferentiableAt ℝ (fun z => registeredPrimitiveResidual (A z) h) x) :
    let col := fun z => registeredPrimitiveResidual (registeredResidualCoordinates (A z) (e z)) h
    DifferentiableAt ℝ col x ∧ ∀ v, fderiv ℝ col x v =
      e x (fderiv ℝ (fun z => registeredPrimitiveResidual (A z) h) x v) +
        fderiv ℝ (fun z => (e z).toContinuousLinearMap) x v (registeredPrimitiveResidual (A x) h) := by
  intro col
  have jet := de.hasFDerivAt.clm_apply da.hasFDerivAt
  refine ⟨jet.differentiableAt,?_⟩
  intro v
  exact DFunLike.congr_fun jet.fderiv v

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_residual_coordinates_jet

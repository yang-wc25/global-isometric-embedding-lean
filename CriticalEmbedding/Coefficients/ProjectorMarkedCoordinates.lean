import CriticalEmbedding.Coefficients.MarkEquationGenerators
import CriticalEmbedding.Coefficients.ResidualMarkedGerm

/-!
# Intrinsic tangent and equation coordinates at an original projector

Evaluating a projective tangent on its left representative identifies
the quotient of the homogeneous tangent by its radial line. The actual
derivative of the normalized chart meets that radial line only at zero.
Its dimension therefore identifies the full chart tangent with the
intrinsic tangent at the mark. Each equation coordinate evaluates on
the same representative and on the actual material held basis.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Matrix Module IncidenceOrientation Incidence.FundedGraph
open scoped Classical Topology ContDiff

variable {n h w : ℕ} {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (b : Basis (Fin h) ℝ E) (j : Fin h) (k : ProjectorModel n h)
local notation "M₀" => chartMark A b j k
local notation "L₀" => markLine A M₀
local notation "left₀" => chartLeft b j (Prod.snd k)
local notation "Angle₀" => (Fin (n/20) → ℝ)
local notation "K₀" => tangentFiber A M₀

private local instance closedLine : IsClosed (L₀ : Set E) := Submodule.closed_of_finiteDimensional _

theorem chartMark_line : L₀=Submodule.span ℝ {left₀} := lineMap_range _ (chartLeft_ne b j k.2)

def homogeneousTangent : K₀ ≃ₗ[ℝ] (Angle₀ × (E ⧸ L₀)) :=
  (LinearEquiv.refl ℝ Angle₀).prodCongr
    (lineEval (lineCoordinate L₀ left₀ (chartLeft_ne b j k.2) (chartMark_line A b j k)))

def chartTangent : ProjectorModel n h →ₗ[ℝ] K₀ :=
  (homogeneousTangent A b j k).symm.toLinearMap.comp ((modLine (U := Angle₀) L₀).comp
    (fderiv ℝ (normalizedMarkLift (n := n) b j) k).toLinearMap)

theorem chartTangent_injective : Injective (chartTangent A b j k) := by
  let H := (modLine (U := Angle₀) L₀).toContinuousLinearMap
  have ker : H.ker=Submodule.span ℝ {((0:Angle₀),left₀)} := modLine_ker L₀ left₀ (chartMark_line A b j k)
  have inject := normalizedMarkLift_radial b j k H ker
  exact (homogeneousTangent A b j k).symm.injective.comp inject

def chartTangentEquiv : ProjectorModel n h ≃ₗ[ℝ] K₀ :=
  LinearMap.linearEquivOfInjective (chartTangent A b j k) (chartTangent_injective A b j k)
    ((projector_model_dimension n h).trans (tangent_dimension A b M₀).symm)

theorem chartTangent_coordinates (v : ProjectorModel n h) :
    homogeneousTangent A b j k (chartTangentEquiv A b j k v)=
      modLine L₀ (fderiv ℝ (normalizedMarkLift (n := n) b j) k v) :=
  (homogeneousTangent A b j k).apply_symm_apply _

variable (K : AngularPolynomial.Torus (n/20) → Submodule ℝ V) (frame : Basis (Fin w) ℝ (K (chartMark A b j k).val.1))

def chartEquationEquiv : equationFiber A K M₀ ≃ₗ[ℝ] (Fin w → ℝ) :=
  equationCoordinates L₀ left₀ (chartLeft_ne b j k.2) (chartMark_line A b j k) frame

theorem chartEquation_value (F : equationFiber A K M₀) (i : Fin w) :
    chartEquationEquiv A b j k K frame F i=
      F ⟨left₀,by rw [chartMark_line]; exact Submodule.mem_span_singleton_self _⟩ (frame i) :=
  equationCoordinates_apply _ _ _ _ _ _ _

def chartDeterminant {ι κ : Type*} [Fintype ι] [Fintype κ] :
    markOrientation A K ι κ M₀ ≃+ RelativeLattice ι κ (ProjectorModel n h) (Fin w → ℝ) :=
  relativeTransport (ι := ι) (κ := κ) (U := tangentFiber A M₀) (V := equationFiber A K M₀)
    (chartTangentEquiv A b j k).symm (chartEquationEquiv A b j k K frame)

theorem chartDeterminant_frame {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : Basis ι ℝ (ProjectorModel n h)) (s : Basis (ι⊕κ) ℝ (Fin w → ℝ))
    (v : markOrientation A K ι κ M₀) :
    (chartDeterminant A b j k K frame v).val (t,s)=
      v.val (t.map (chartTangentEquiv A b j k),(s.map (chartEquationEquiv A b j k K frame).symm)) := rfl

#print axioms chartTangentEquiv
#print axioms chartEquation_value
#print axioms chartDeterminant_frame

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

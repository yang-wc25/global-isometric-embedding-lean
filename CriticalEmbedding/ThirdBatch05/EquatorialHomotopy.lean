module

public import CriticalEmbedding.ThirdBatch05.EquatorialRetraction
public import Mathlib.Topology.Homotopy.Basic

public section

/-!
# The nonpolar coefficient sphere retracts onto its equator

The radius is arbitrary. The deformation uses the original coefficient
and unit axis at every time. Its relative set is the height-zero locus
in that same nonpolar sphere.
-/

noncomputable section

open scoped InnerProductSpace

namespace CriticalEmbedding.ThirdBatch05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficients of radius `R` with nonzero perpendicular component. -/
abbrev NonpolarSphere (u : E) (R : ℝ) :=
  {a : E // ‖a‖ = R ∧ a - ⟪u, a⟫_ℝ • u ≠ 0}

/-- The relative set consists of the actual height-zero coefficients. -/
@[expose] def nonpolarEquator (u : E) (R : ℝ) : Set (NonpolarSphere u R) :=
  {a | ⟪u, a.val⟫_ℝ = 0}

private def sphereDeformation (u : E) (R : ℝ) (hu : ‖u‖ = 1) :
    C(unitInterval × NonpolarSphere u R, NonpolarSphere u R) where
  toFun q := ⟨equatorialRetraction q.1 u q.2.val,
    (equatorialRetraction_norm q.1 u q.2.val hu q.2.property.2 q.1.property).trans q.2.property.1,
    equatorialRetraction_nonpolar q.1 u q.2.val hu q.2.property.2 q.1.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro q
    let inputs (p : unitInterval × NonpolarSphere u R) : ℝ × E × E :=
      (p.1.val, u, p.2.val)
    have hinputs : Continuous inputs :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
    exact ContinuousAt.comp (f := inputs) (x := q)
      (continuousAt_equatorialRetraction q.1 u q.2.val q.2.property.2) hinputs.continuousAt

/-- Projection to the equator using the time-zero coefficient. -/
def equatorProjection (u : E) (R : ℝ) (hu : ‖u‖ = 1) :
    C(NonpolarSphere u R, nonpolarEquator u R) where
  toFun a := ⟨sphereDeformation u R hu (0, a), equatorialRetraction_zero_inner u a.val hu⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (sphereDeformation u R hu).continuous.comp (continuous_const.prodMk continuous_id)

theorem equatorProjection_comp_subtypeVal (u : E) (R : ℝ) (hu : ‖u‖ = 1) :
    (equatorProjection u R hu).comp (ContinuousMap.subtypeVal (nonpolarEquator u R)) =
      ContinuousMap.id (nonpolarEquator u R) := by
  apply ContinuousMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  exact equatorialRetraction_of_inner_eq_zero 0 u a.val.val a.property

/-- Relative homotopy from inclusion after projection to the identity. -/
def nonpolarEquatorialHomotopy (u : E) (R : ℝ) (hu : ‖u‖ = 1) :
    ContinuousMap.HomotopyRel
      ((ContinuousMap.subtypeVal (nonpolarEquator u R)).comp (equatorProjection u R hu))
      (ContinuousMap.id (NonpolarSphere u R)) (nonpolarEquator u R) where
  toHomotopy :=
    { toContinuousMap := sphereDeformation u R hu
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun a ↦ Subtype.ext (equatorialRetraction_one u a.val) }
  prop' := by
    intro t a ha
    apply Subtype.ext
    exact (equatorialRetraction_of_inner_eq_zero t u a.val ha).trans
      (equatorialRetraction_of_inner_eq_zero 0 u a.val ha).symm

theorem nonpolarEquatorialHomotopy_apply (u : E) (R : ℝ) (hu : ‖u‖ = 1)
    (t : unitInterval) (a : NonpolarSphere u R) :
    ((nonpolarEquatorialHomotopy u R hu (t, a) : NonpolarSphere u R) : E) =
      equatorialRetraction (t : ℝ) u (a : E) :=
  by rfl

end CriticalEmbedding.ThirdBatch05

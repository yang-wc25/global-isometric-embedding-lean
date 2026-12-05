module

public import CriticalEmbedding.NewBatch04.SphereRotations
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Antipodal pullback on L² of the normalized complex sphere. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

theorem sphereNeg_measurePreserving (hm : 0 < m) :
    MeasurePreserving (fun u : ComplexUnitSphere m => -u) (complexSphereProbability hm)
      (complexSphereProbability hm) := by
  let t : Fin m → Circle := fun _ => -1
  have h : ⇑(sphereRotation t) = fun u : ComplexUnitSphere m => -u := by
    funext u
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change ((-1 : Circle) : ℂ) * u.val i = -(u.val i)
    simp
  rw [← h]
  exact sphereRotation_measurePreserving hm t

/-- Complex-linear isometric pullback by the actual involution `u ↦ -u`. -/
def sphereAntipodalLp (hm : 0 < m) :
    Lp ℂ 2 (complexSphereProbability hm) →ₗᵢ[ℂ] Lp ℂ 2 (complexSphereProbability hm) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : ComplexUnitSphere m => -u) (sphereNeg_measurePreserving hm)

theorem sphereAntipodalLp_coeFn (hm : 0 < m) (x : Lp ℂ 2 (complexSphereProbability hm)) :
    ⇑(sphereAntipodalLp hm x) =ᵐ[complexSphereProbability hm] fun u => x (-u) :=
  Lp.coeFn_compMeasurePreserving x (sphereNeg_measurePreserving hm)

theorem sphereAntipodalLp_involutive (hm : 0 < m) : Function.Involutive (sphereAntipodalLp hm) := by
  intro x
  apply Lp.ext
  filter_upwards [sphereAntipodalLp_coeFn hm (sphereAntipodalLp hm x),
    (sphereNeg_measurePreserving hm).quasiMeasurePreserving.ae_eq_comp (sphereAntipodalLp_coeFn hm x)]
    with u h₂ h₁
  exact h₂.trans (h₁.trans (congrArg x (neg_neg u)))

end CriticalEmbedding.NewBatch04

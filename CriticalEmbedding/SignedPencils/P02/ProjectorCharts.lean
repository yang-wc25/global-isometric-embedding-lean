import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

namespace CriticalEmbedding.SignedPencils.P02

open Set Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {X : Type*} [TopologicalSpace X]

/-- If `P,Q` are nearby projections, this operator carries the range of
`P` to the range of `Q` and their kernels to one another. -/
private noncomputable def compareProjectors (P Q : E →L[𝕜] E) : E →L[𝕜] E :=
  Q * P + (1 - Q) * (1 - P)

omit [CompleteSpace E] in
private theorem compareProjectors_self (P : E →L[𝕜] E) (hP : P * P = P) :
    compareProjectors P P = 1 := by
  simp [compareProjectors, sub_mul, mul_sub, hP]

omit [CompleteSpace E] in
private theorem compareProjectors_intertwines (P Q : E →L[𝕜] E)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    compareProjectors P Q * P = Q * compareProjectors P Q := by
  have h₁ : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h₂ : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  simp only [compareProjectors, add_mul, mul_add, mul_assoc _ _ P, h₁, hP, mul_zero, add_zero,
    ← mul_assoc Q, hQ, h₂, zero_mul]

/-- A local trivialization is given by a continuous family of mutually inverse
ambient linear operators carrying one fixed image to each varying image.
Restricting these two maps to the images gives the fiberwise chart and its
inverse, with joint continuity on the total spaces. -/
theorem projector_local_chart (P : X → E →L[𝕜] E) (hP : Continuous P)
    (hid : ∀ x, P x * P x = P x) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ L M : U → (E →L[𝕜] E), Continuous L ∧ Continuous M ∧
        (∀ y, L y * M y = 1 ∧ M y * L y = 1) ∧
        (∀ y, L y * P x₀ = P y.val * L y ∧ M y * P y.val = P x₀ * M y) ∧
        (∀ y, (P x₀).toLinearMap.range.map (L y).toLinearMap = (P y.val).toLinearMap.range) := by
  let A (x : X) := compareProjectors (P x₀) (P x)
  have hA : Continuous A :=
    (hP.mul continuous_const).add ((continuous_const.sub hP).mul continuous_const)
  let U := {x | IsUnit (A x)}
  have hU : IsOpen U := Units.isOpen.preimage hA
  have hx₀ : x₀ ∈ U := by
    change IsUnit (compareProjectors (P x₀) (P x₀))
    rw [compareProjectors_self _ (hid _)]
    exact isUnit_one
  let L (y : U) := A y.val
  let M (y : U) := Ring.inverse (L y)
  have hL : Continuous L := hA.comp continuous_subtype_val
  have hM : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨u, hu⟩ := y.property
    have hu' := NormedRing.inverse_continuousAt u
    rw [hu] at hu'
    exact hu'.comp (f := L) hL.continuousAt
  have hLM (y : U) : L y * M y = 1 := Ring.mul_inverse_cancel _ y.property
  have hML (y : U) : M y * L y = 1 := Ring.inverse_mul_cancel _ y.property
  have hinter (y : U) : L y * P x₀ = P y.val * L y :=
    compareProjectors_intertwines _ _ (hid _) (hid _)
  have hinv (y : U) : M y * P y.val = P x₀ * M y := by
    calc
      M y * P y.val = M y * (P y.val * L y) * M y := by
        rw [mul_assoc, mul_assoc, hLM, mul_one]
      _ = _ := by rw [← hinter, ← mul_assoc, hML, one_mul]
  refine ⟨U, hU, hx₀, L, M, hL, hM, fun y => ⟨hLM y, hML y⟩,
    fun y => ⟨hinter y, hinv y⟩, ?_⟩
  intro y
  apply le_antisymm
  · rintro w ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨L y v, (congrArg (fun g : E →L[𝕜] E => g v) (hinter y)).symm⟩
  · rintro w ⟨v, rfl⟩
    refine ⟨P x₀ (M y v), ⟨_, rfl⟩, ?_⟩
    change (L y * P x₀ * M y) v = P y.val v
    rw [hinter, mul_assoc, hLM, mul_one]

#print axioms projector_local_chart

end CriticalEmbedding.SignedPencils.P02

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Phase 1 candidate for the fiber formulas in TeX lines 1481–1494 and 1561.
The coefficient sections depend on the slow variable. The held and masked rows
can depend on the complete mark. -/

noncomputable section

namespace CriticalEmbedding.Stress.Phase1

variable {Y Z ι : Type*} {q : ℕ} {V E : Y → Type*}
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]

variable (slow : Z → Y)
  (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin q → ℝ))
  (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)

/-- A mask acts on the full stress fiber before restriction to the actual held kernel. -/
def restrictedRow (z : Z) (i : ι) : (held z).ker →ₗ[ℝ] ℝ :=
  (row z i).domRestrict (held z).ker

@[simp] theorem restrictedRow_apply (z : Z) (i : ι) (Q : (held z).ker) :
    restrictedRow slow held row z i Q = row z i (Q : V (slow z)) := rfl

variable (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E y)

/-- Squared Frobenius norm in the four orthonormal energy coordinates. -/
def energySq (y : Y) (i : ι) : ℝ :=
  ∑ a : Fin 4, ‖A y i (EuclideanSpace.single a (1 : ℝ))‖ ^ 2

/-- Pointwise rank condition on a slow coefficient. -/
def rankAtLeastThree (y : Y) (i : ι) : Prop :=
  3 ≤ Module.finrank ℝ (A y i).range

variable [Fintype ι] (angle : Z → ι → Real.Angle)
  (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))

/-- The four-harmonic compression on the kernel at the complete mark. -/
def compression (z : Z) : (held z).ker →ₗ[ℝ] E (slow z) :=
  ∑ i : ι, (restrictedRow slow held row z i).smulRight (A (slow z) i (r i (angle z i)))

theorem compression_apply (z : Z) (Q : (held z).ker) :
    compression slow held row A angle r z Q =
      ∑ i : ι, row z i (Q : V (slow z)) • A (slow z) i (r i (angle z i)) := by
  simp only [compression, LinearMap.sum_apply, LinearMap.smulRight_apply, restrictedRow_apply]

/-- Residual kernel within the held kernel, for the same slow coefficients. -/
def signedKernel (z : Z) : Submodule ℝ (held z).ker :=
  (compression slow held row A angle r z).ker

theorem mem_signedKernel_iff (z : Z) (Q : (held z).ker) :
    Q ∈ signedKernel slow held row A angle r z ↔
      compression slow held row A angle r z Q = 0 := Iff.rfl

#print axioms restrictedRow_apply
#print axioms compression_apply
#print axioms mem_signedKernel_iff

end CriticalEmbedding.Stress.Phase1

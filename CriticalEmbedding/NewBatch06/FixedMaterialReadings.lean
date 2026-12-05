import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Matrix.Normed

/-! Regularity of the two position and two covector matrices at a fixed material mark. -/

noncomputable section

open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

/-- The position and covector readings are smooth wherever the lifted frames and the
angular covector are smooth. Identifying the fixed operator `Dshape` with a material
derivative and matching the central frame require the corresponding geometric data. -/
theorem eventually_contDiffAt_fixed_material_readings
    {P V S N ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (ξ : P → StrongDual ℝ V) (r : P → Fin 2 → StrongDual ℝ V)
    (left : P → Fin 2 → StrongDual ℝ Bhat.ker) (p₀ : P)
    (hjoint : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ξ p ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) p) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) p) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (p : P) (h : Fin 2) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm (left p h) : Bhat.ker)
    let X (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (e.coord i) (A (r p ν) (Q p h))
    let F (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => metricRowCoefficient Hmetric Bhat (mixedStressCovector j (ξ p) (r p ν))
        (Dshape (e i) (Q p h))
    ∀ᶠ p in 𝓝 p₀, ∀ ν : Fin 2, ContDiffAt ℝ ∞ (fun y => X y ν) p ∧
      ContDiffAt ℝ ∞ (fun y => F y ν) p := by
  let A := contractionKernelCovectorOperator j.toLinearMap
  let lift : StrongDual ℝ Bhat.ker →L[ℝ] S := Bhat.ker.subtypeL.comp
    (InnerProductSpace.toDual ℝ Bhat.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R := metricRowRightInverse Hmetric Bhat
  filter_upwards [hjoint] with p hp
  obtain ⟨hξ, hr, hleft⟩ := hp
  intro ν
  have hA : ContDiffAt ℝ ∞ (fun y => A (r y ν)) p :=
    A.contDiff.contDiffAt.comp p (hr ν)
  have hlift : ContDiff ℝ ∞ lift :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := StrongDual ℝ Bhat.ker) (F := S) lift
  have hQ (h : Fin 2) : ContDiffAt ℝ ∞ (fun y => lift (left y h)) p :=
    hlift.contDiffAt.comp (f := fun y : P => left y h) p (hleft h)
  constructor
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro h
    exact (e.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p (hA.clm_apply (hQ h))
  · have hmixed : ContDiffAt ℝ ∞ (fun y => (ξ y).comp (A (r y ν))) p := hξ.clm_comp hA
    have hcoeff : ContDiffAt ℝ ∞ (fun y => ((ξ y).comp (A (r y ν))).comp R) p :=
      hmixed.clm_comp contDiffAt_const
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro h
    exact hcoeff.clm_apply ((Dshape (e i)).contDiff.contDiffAt.comp p (hQ h))

end CriticalEmbedding.NewBatch06

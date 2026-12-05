import CriticalEmbedding.NewBatch01.RadialHosts.GramNormalization
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Joint regularity of the actual mixed-stress Gram normalization. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D Z V S W E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smoothness of the actual Gram coefficients and affine chart produces the
jointly smooth normalized covector, with its original pencil and quadratic readings.
The domain need not be open, and positivity is required only on that domain. -/
theorem mixedStress_gram_family_contDiffOn
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → E) {O : Set (D × Z)}
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun w : D × Z =>
      quadraticCoefficientFunctional ((G w.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O)
    (hG : ∀ w ∈ O, (G w.1).PosDef) :
    let ξ := fun w : D × Z => e (1, σ w)
    let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
    ContDiffOn ℝ ∞ ν O ∧
      ∀ w ∈ O, 0 < G w.1 (ξ w) ∧ G w.1 (ν w) = 1 ∧
        (mixedStressPencil j C (ν w)).ker = (mixedStressPencil j C (ξ w)).ker ∧
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
          Q (ν w) = (G w.1 (ξ w))⁻¹ * Q (ξ w) := by
  let ξ := fun w : D × Z => e (1, σ w)
  let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
  let L := e.symm.trans (homogeneousCoordinateEquiv E)
  let b := fun w : D × Z => quadraticCoefficientFunctional ((G w.1).comp L.symm.toLinearMap)
  let feature := fun (w : D × Z) (ij : Fin (Module.finrank ℝ (ℝ × E)) ×
      Fin (Module.finrank ℝ (ℝ × E))) => L (ξ w) ij.1 * L (ξ w) ij.2
  have hξ : ContDiffOn ℝ ∞ ξ O :=
    e.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hσ)
  have hLξ : ContDiffOn ℝ ∞ (fun w => L (ξ w)) O :=
    L.contDiff.comp_contDiffOn hξ
  have hfeature : ContDiffOn ℝ ∞ feature O := by
    intro w hw
    apply contDiffWithinAt_pi.mpr
    intro ij
    exact (((ContinuousLinearMap.proj (R := ℝ) ij.1).contDiff).comp_contDiffOn hLξ w hw).mul
      (((ContinuousLinearMap.proj (R := ℝ) ij.2).contDiff).comp_contDiffOn hLξ w hw)
  have hread (w : D × Z) : b w (feature w) = G w.1 (ξ w) := by
    change quadraticCoefficientFunctional ((G w.1).comp L.symm.toLinearMap)
      (fun ij => L (ξ w) ij.1 * L (ξ w) ij.2) = _
    rw [quadraticCoefficientFunctional_apply_outer]
    exact congrArg (G w.1) (L.symm_apply_apply (ξ w))
  have hb : ContDiffOn ℝ ∞ b O := hcoeff
  have hg : ContDiffOn ℝ ∞ (fun w => G w.1 (ξ w)) O := by
    simpa only [hread] using hb.clm_apply hfeature
  have hvalues (w : D × Z) (hw : w ∈ O) :=
    mixedStress_gram_unit_readings j C e (G w.1) (hG w hw) (σ w)
  have hpositive (w : D × Z) (hw : w ∈ O) : 0 < G w.1 (ξ w) := (hvalues w hw).1
  have hsqrt : ContDiffOn ℝ ∞ (fun w => Real.sqrt (G w.1 (ξ w))) O :=
    hg.sqrt fun w hw => (hpositive w hw).ne'
  refine ⟨?_, fun w hw => hvalues w hw⟩
  exact (hsqrt.inv (fun w hw => (Real.sqrt_pos.mpr (hpositive w hw)).ne')).smul hξ

end CriticalEmbedding.NewBatch01

import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.Foundations.Phase1.KernelUniform
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Matrix.Normed

/-! Smooth actual position and covector readings in one moving material chart.
The material derivative is taken with the parameter fixed. -/

noncomputable section
open Filter Module Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

/-- Joint primitive shape regularity and the same canonical metric right inverse
produce the four physical readings. The frame's geometric kernel identities are
separate from this regularity statement. -/
theorem contDiffOn_moving_material_readings
    {P V S N ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (e : Basis ι ℝ V)
    (O : Set P) (hO : IsOpen O) (m : P → V)
    (B : P × V → S →L[ℝ] N) (Hmetric : P → S ≃L[ℝ] StrongDual ℝ S)
    (ξ : P → StrongDual ℝ V) (r : P → Fin 2 → StrongDual ℝ V)
    (Q : P → Fin 2 → S)
    (hm : ContDiffOn ℝ ∞ m O)
    (hB : ∀ p ∈ O, ContDiffAt ℝ ∞ B (p, m p))
    (hH : ContDiffOn ℝ ∞ (fun p => (Hmetric p).toContinuousLinearMap) O)
    (hpos : ∀ p ∈ O, ∀ v : S, v ≠ 0 → 0 < Hmetric p v v)
    (hsurj : ∀ p ∈ O, Function.Surjective (B (p, m p)))
    (hξ : ContDiffOn ℝ ∞ ξ O)
    (hr : ∀ ν, ContDiffOn ℝ ∞ (fun p => r p ν) O)
    (hQ : ∀ h, ContDiffOn ℝ ∞ (fun p => Q p h) O) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let B₀ (p : P) := B (p, m p)
    let Dmaterial (p : P) := fderiv ℝ (fun x : V => B (p, x)) (m p)
    let X (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (e.coord i) (A (r p ν) (Q p h))
    let F (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (metricRowCoefficient (Hmetric p) (B₀ p)
        (mixedStressCovector j (ξ p) (r p ν))) (Dmaterial p (e i) (Q p h))
    ∀ ν : Fin 2, ContDiffOn ℝ ∞ (fun p => X p ν) O ∧
      ContDiffOn ℝ ∞ (fun p => F p ν) O := by
  dsimp only
  let A := contractionKernelCovectorOperator j.toLinearMap
  have hB₀ : ContDiffOn ℝ ∞ (fun p => B (p, m p)) O := by
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (hB p hp).comp p
      (contDiffAt_id.prodMk (hm.contDiffAt (hO.mem_nhds hp)))
  have hD : ContDiffOn ℝ ∞
      (fun p => fderiv ℝ (fun x : V => B (p, x)) (m p)) O := by
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (hB p hp).fderiv (f := fun p x => B (p, x))
      (hm.contDiffAt (hO.mem_nhds hp)) (by simp)
  have hI : ContDiffOn ℝ ∞
      (fun p => metricRowRightInverse (Hmetric p) (B (p, m p))) O :=
    (contMDiffOn_metricRowRightInverse (I := 𝓘(ℝ, P)) Hmetric
      (fun p => B (p, m p)) hH.contMDiffOn hB₀.contMDiffOn hpos hsurj).contDiffOn
  intro ν
  constructor
  · apply hO.contDiffOn_iff.mpr
    intro p hp
    have hA : ContDiffAt ℝ ∞ (fun y => A (r y ν)) p :=
      A.contDiff.contDiffAt.comp p ((hr ν).contDiffAt (hO.mem_nhds hp))
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro h
    exact (e.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p
      (hA.clm_apply ((hQ h).contDiffAt (hO.mem_nhds hp)))
  · apply hO.contDiffOn_iff.mpr
    intro p hp
    have hA : ContDiffAt ℝ ∞ (fun y => A (r y ν)) p :=
      A.contDiff.contDiffAt.comp p ((hr ν).contDiffAt (hO.mem_nhds hp))
    have hmix : ContDiffAt ℝ ∞ (fun y => (ξ y).comp (A (r y ν))) p :=
      (hξ.contDiffAt (hO.mem_nhds hp)).clm_comp hA
    have hcoeff : ContDiffAt ℝ ∞ (fun y =>
        ((ξ y).comp (A (r y ν))).comp
          (metricRowRightInverse (Hmetric y) (B (y, m y)))) p :=
      hmix.clm_comp (hI.contDiffAt (hO.mem_nhds hp))
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro h
    exact hcoeff.clm_apply
      (((hD.contDiffAt (hO.mem_nhds hp)).clm_apply
        (contDiffAt_const (c := e i))).clm_apply
          ((hQ h).contDiffAt (hO.mem_nhds hp)))

end CriticalEmbedding.NewBatch06

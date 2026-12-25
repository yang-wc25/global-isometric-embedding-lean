import CriticalEmbedding.Feedback.Neon2MainCbkAggregate
import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainDrivenStages
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix Pointwise
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Geometry, Dimension Cap & `cbk` Ratio/Transport Aggregation -/

section GeometryAndAggregation

/-- Uniform ambient dimension ceiling for `radialMomentAmbient arity` whenever `k ≤ sheets`
and `∀ j, arity j ≤ arityCap`. -/
theorem radialMomentAmbient_finrank_le {k sheets arityCap : ℕ} (arity : Fin k → ℕ)
    (hk : k ≤ sheets) (ha : ∀ j, arity j ≤ arityCap) :
    Module.finrank ℝ (radialMomentAmbient arity) ≤
      sheets * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
  have hdim (d : ℕ) : Module.finrank ℝ (NativeMarkSource 96 d) =
      Module.finrank ℝ (RectPivotData (96 - 2) 2 2) + d := by
    unfold NativeMarkSource
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hmono (j : Fin k) :
      Module.finrank ℝ (NativeMarkSource 96 (arity j + 1)) ≤
        Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
    rw [hdim, hdim]; have := ha j; omega
  calc
    Module.finrank ℝ (radialMomentAmbient arity)
        = ∑ j : Fin k, Module.finrank ℝ (NativeMarkSource 96 (arity j + 1)) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ _j : Fin k, Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) :=
          Finset.sum_le_sum fun j _ => hmono j
    _ = k * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ sheets * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1)) :=
          Nat.mul_le_mul_right _ hk

/-- Exact Hilbert–Schmidt norm identity `‖vecOfMat2 U‖ = √((twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re)`. -/
theorem norm_vecOfMat2_eq_sqrt_trace {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℂ) :
    ‖vecOfMat2 U‖ = Real.sqrt ((twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re) := by
  have hdiag (j : Fin 2) : (twoColumnGram U j j).re = ∑ i : Fin n, ‖U i j‖ ^ 2 := by
    rw [twoColumnGram, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hsq : ‖vecOfMat2 U‖ ^ 2 = (twoColumnGram U 0 0).re + (twoColumnGram U 1 1).re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fin.sum_univ_two, hdiag 0, hdiag 1]
    simp only [vecOfMat2, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end GeometryAndAggregation
end CriticalEmbedding.Feedback.Neon2MainTransportSubBall

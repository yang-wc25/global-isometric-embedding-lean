import CriticalEmbedding.Convergence.PhysicalTerminalShapeRows
import NormalPolar.ConstructionPolarAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace CriticalEmbedding.Convergence
open GlobalEmbedding.NormalPolar
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget
open scoped Classical BigOperators

section FundedFramePrice

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- In finite dimensions, summability of the actual binomial series implies
summability of the series for its square. Outside its domain of summability
the totalized series is zero. -/
private theorem funded_binomial_alternative (A : V →L[ℝ] V) :
    actualInvSqrt A = 0 ∨ actualInvSqrt A * actualInvSqrt A * (1 - A) = 1 := by
  let f := fun j : ℕ ↦ Ring.choose (-1 / 2 : ℝ) j • (-A) ^ j
  by_cases good : Summable f
  · right
    have conv (j : ℕ) : (∑ ij ∈ Finset.antidiagonal j, f ij.1 * f ij.2) = A ^ j := by
      calc
        _ = (∑ ij ∈ Finset.antidiagonal j,
            Ring.choose (-1 / 2 : ℝ) ij.1 * Ring.choose (-1 / 2 : ℝ) ij.2) • (-A) ^ j := by
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro ij hij
          dsimp only [f]
          rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij]
        _ = (-1 : ℝ) ^ j • (-A) ^ j := by rw [minus_half_choose_convolution]
        _ = A ^ j := by
          rw [← neg_one_smul ℝ A, smul_pow, smul_smul, ← mul_pow]
          norm_num
    have hg : Summable (fun j : ℕ ↦ A ^ j) := by
      simpa only [conv] using
        summable_sum_mul_antidiagonal_of_summable_norm' good.norm good good.norm good
    rw [actualInvSqrt_eq_tsum]
    change (∑' j, f j) * (∑' j, f j) * (1 - A) = 1
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm good.norm good.norm,
      tsum_congr conv]
    exact hg.tsum_pow_mul_one_sub
  · left
    rw [actualInvSqrt_eq_tsum]
    exact tsum_eq_zero_of_not_summable good

/-- The total ambient polar is either zero or an isometry before restriction
to the initial normal space. -/
private theorem funded_ambient_polar_bound (P R : V →L[ℝ] V)
    (hP : IsStarProjection P) (hR : IsStarProjection R) (v : V) :
    ‖actualAmbientPolar P R v‖ ≤ ‖v‖ := by
  rcases funded_binomial_alternative (projectionDefect P R) with off | hS
  · simp only [actualAmbientPolar, off, zero_mul, ContinuousLinearMap.zero_apply, norm_zero]
    exact norm_nonneg v
  have unit : star (actualAmbientPolar P R) * actualAmbientPolar P R = 1 := by
    have hcomm : Commute (actualInvSqrt (projectionDefect P R)) (projectionComparison R P) := by
      simpa only [projectionDefect_swap] using
        actualInvSqrt_projectionComparison_commute R P hR.isIdempotentElem hP.isIdempotentElem
    rw [star_actualAmbientPolar P R hP.isSelfAdjoint hR.isSelfAdjoint, actualAmbientPolar]
    calc
      _ = (actualInvSqrt (projectionDefect P R) * actualInvSqrt (projectionDefect P R)) *
          (projectionComparison R P * projectionComparison P R) := by
        rw [hcomm.symm.eq, mul_assoc, ← mul_assoc (projectionComparison R P), hcomm.symm.eq]
        simp only [mul_assoc]
      _ = (actualInvSqrt (projectionDefect P R) * actualInvSqrt (projectionDefect P R)) *
          (1 - projectionDefect P R) := by
        rw [projectionComparison_swap_mul P R hP.isIdempotentElem hR.isIdempotentElem]
      _ = 1 := hS
  change (actualAmbientPolar P R).adjoint.comp (actualAmbientPolar P R) =
    ContinuousLinearMap.id ℝ V at unit
  exact ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr unit v).le

theorem funded_polar_contraction (K L : Submodule ℝ V) (v : V) :
    ‖actualPolarOperator K.starProjection L.starProjection v‖ ≤ ‖v‖ := by
  rw [← actualAmbientPolar_mul_new _ _ L.isIdempotentElem_starProjection]
  exact (funded_ambient_polar_bound _ _ (isStarProjection_starProjection (U := K))
    (isStarProjection_starProjection (U := L)) (L.starProjection v)).trans
      (L.norm_starProjection_apply_le v)

variable {n p q d : ℕ}
local notation "Eu" i:arg => EuclideanSpace ℝ (Fin i)

/-- Ordinary gains lie in the unit interval. Both remaining gains equal one. -/
private theorem funded_held_strength_bound (fr : OldFrame n p q) {C : ℝ} (hC : 1 ≤ C)
    (x : Eu n) (cut : ∀ i, fr.kind i = .ordinary → 0 ≤ fr.cutoff i x ∧ fr.cutoff i x ≤ 1)
    (v : Eu q) : ‖terminalHeldStrength fr C x v‖ ≤ ‖v‖ := by
  have upper (i : Fin q) : |fr.gain C i x| ≤ 1 := by
    have pos := (inv_pos.mpr (zero_lt_one.trans_le hC)).trans_le
      (OldFrame.gain_lower fr C hC x i (cut i))
    rw [abs_of_pos pos]
    cases tag : fr.kind i with
    | ordinary =>
      have h := div_le_self (cut i tag).1 hC
      simp only [OldFrame.gain, tag]
      linarith only [h]
    | pulse => simp [OldFrame.gain, tag]
    | spare => simp [OldFrame.gain, tag]
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let b : Eu q := WithLp.toLp 2 (fun i ↦ v i * fr.gain C i x)
  have diag : terminalHeldStrength fr C x v = b := by
    rw [← e.sum_repr v, map_sum]
    simp only [map_smul, e, EuclideanSpace.basisFun_repr, terminalHeldStrength_basis, smul_smul]
    exact e.sum_repr b
  rw [diag, ← sq_le_sq₀ (norm_nonneg b) (norm_nonneg v),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  apply sq_le_sq.mpr
  change |v i * fr.gain C i x| ≤ |v i|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (upper i)

/-- Both polar transports act on the same measured frame. The estimate is
uniform even in the updated map, the smoothing width and the room. -/
theorem funded_terminal_frame_norm
    {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy]
    {w : Window Reg Label Donor Copy n d p} {fr : OldFrame n p q} {C : ℝ}
    {f₀ fbar : Eu n → Eu p} {frame : Eu n → Eu q →L[ℝ] Eu p}
    (same : frame = fun x ↦
      (carrierTransportedFrame f₀ fbar (terminalCarrierFrame w fr) x).comp (terminalHeldStrength fr C x))
    (hC : 1 ≤ C) (x : Eu n)
    (cut : ∀ i, fr.kind i = .ordinary → 0 ≤ fr.cutoff i x ∧ fr.cutoff i x ≤ 1) :
    ‖frame x‖ ≤ 1 := by
  rw [same]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  let u := terminalHeldStrength fr C x v
  let N := fun g : Eu n → Eu p ↦ firstJetNormal (fderiv ℝ g x)
  exact (funded_polar_contraction (N fbar) (N f₀) (terminalCarrierFrame w fr x u)).trans
    ((funded_polar_contraction (N (w.old + w.Z)) (N w.old) (fr.frame x u)).trans
      (((fr.frame x).norm_map u).le.trans (funded_held_strength_bound fr hC x cut v)))

#print axioms funded_polar_contraction
#print axioms funded_terminal_frame_norm

end FundedFramePrice
end CriticalEmbedding.Convergence

end

import CriticalEmbedding.Feedback.PurchasedDraw
import CriticalEmbedding.Feedback.RefinementGate

/-! Uniform comparison at the original lattice radii, including the
outermost cutoff and all intermediate Gaussian widths. -/
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]



open CriticalEmbedding.Feedback
variable {stage : ℕ}

theorem draw_room_entry (par : PhysicalFeedbackParameters n stage) (R : ℝ) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
    let e := blockExponent stage
    let v := 33*h^(e/2-e/640)/128
    let γ := h^(e/1024)
    h ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (h^e) →
      (registeredPrimaryWidth w:ℝ) ≤ 1 ∧ (w:ℝ) ≤ γ ∧
      ∀ a : ℝ, a ≤ (w:ℝ)*(R/h^par.β) → a/v ≤ γ ∧ a ≤ γ := by
  let e := blockExponent stage
  let δ := e/640-e/1024-par.β
  have ep : 0 < e := blockExponent_pos _
  have wp : 0 < e/2-e/640 := by linarith
  have positive : 0 < δ := by
    have fine : 2*par.β ≤ e/4096 := par.fine_width
    unfold δ
    linarith only [ep,fine]
  have tends (p : ℝ) (pp : 0 < p) :
      Tendsto (fun h : ℝ => h^p) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow pp.ne'] using
      (Real.continuous_rpow_const pp.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have scaled : Tendsto (fun h : ℝ => |R| * h^δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tends δ positive).const_mul |R|
  have room := scaled.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<33/128))
  have short := (tends e ep).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨c,hc,ready⟩ := Metric.mem_nhdsWithin_iff.mp (room.and short)
  refine ⟨⟨min 1 (c/2),lt_min one_pos (half_pos hc)⟩,?_⟩
  intro h hp small _ v γ
  have unit : h ≤ 1 := small.trans (min_le_left ..)
  have hit : h ∈ Metric.ball (0:ℝ) c ∩ Ioi 0 := by
    refine ⟨?_,hp⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (small.trans (min_le_right ..)).trans_lt (half_lt_self hc)
  obtain ⟨radius,tiny⟩ := ready hit
  have vp : 0 < v := by unfold v; positivity
  have vs : v ≤ 1 := by
    have p := Real.rpow_le_one hp.le unit wp.le
    change 33*h^(e/2-e/640)/128 ≤ 1
    linarith only [p]
  have gp : 0 < γ := Real.rpow_pos_of_pos hp _
  refine ⟨unit,vp,vs,gp,Real.rpow_le_one hp.le unit (by positivity),?_⟩
  intro w width
  have weak : (w:ℝ)^2 ≤ h^e := (pow_le_pow_left₀ w.property.le width 2).trans_eq
    (Real.sq_sqrt (Real.rpow_nonneg hp.le _))
  have clock := registeredPrimaryWidth_sq w
  have cutoff : (registeredPrimaryWidth w:ℝ) ≤ 1 := by
    nlinarith only [clock,weak,tiny]
  have half : Real.sqrt (h^e) = h^(e/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show e*(1/2:ℝ) = e/2 by ring]
  have close : (w:ℝ) ≤ γ := width.trans (half.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [ep])))
  refine ⟨cutoff,close,?_⟩
  intro a bound
  have total : a ≤ γ*v := by
    calc
      _ ≤ (w:ℝ)*(|R|/h^par.β) := bound.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_abs_self R) (Real.rpow_nonneg hp.le _)) w.property.le)
      _ ≤ h^(e/2)*(|R|/h^par.β) :=
        mul_le_mul_of_nonneg_right (width.trans_eq half) (by positivity)
      _ = |R| * h^δ * (h^(e/1024)*h^(e/2-e/640)) := by
        rw [div_eq_mul_inv |R|,← Real.rpow_neg hp.le par.β,
          mul_left_comm,← Real.rpow_add hp,← Real.rpow_add hp,mul_assoc,← Real.rpow_add hp]
        unfold δ
        congr 2
        ring
      _ ≤ 33/128 * (h^(e/1024)*h^(e/2-e/640)) := mul_le_mul_of_nonneg_right radius (by positivity)
      _ = _ := by unfold γ v e;ring
  exact ⟨(div_le_iff₀ vp).mpr total,total.trans (mul_le_of_le_one_right gp.le vs)⟩

#print axioms draw_room_entry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

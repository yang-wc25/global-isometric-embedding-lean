import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-! The physical owner ball need not fit inside a base wavelength. The
outer affine room was bought at the admissible end exponent E−E/256;
its derivatives pay on the entire 256u owner ball by an extra E/2560. -/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
open MeasureTheory GlobalEmbedding.Offline
open scoped MeasureTheory

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

local notation "Posₐ" => {v : ℝ // 0 < v}

private theorem registered_owner_motion
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} (order : 1 ≤ J) {y : X} {t u : Posₐ} {M ρ : ℝ}
    (ut : (u:ℝ) ≤ (t:ℝ)) (paid : (u:ℝ)*M ≤ ρ*(t:ℝ))
    (f : X → Y) (data : WeightedJetBound J t (Metric.closedBall y t) f M)
    (diff : ∀ z ∈ Metric.closedBall y t, DifferentiableAt ℝ f z) :
    ∀ z ∈ Metric.closedBall y u, dist (f z) (f y) ≤ ρ := by
  have sub : Metric.closedBall y (u:ℝ) ⊆ Metric.closedBall y (t:ℝ) :=
    Metric.closedBall_subset_closedBall ut
  intro z hz
  have derivative (x : X) (hx : x ∈ Metric.closedBall y (t:ℝ)) : ‖fderiv ℝ f x‖ ≤ M/(t:ℝ) := by
    apply (le_div_iff₀ t.2).mpr
    simpa only [mul_comm, pow_one, norm_iteratedFDeriv_one] using data.2 1 order x hx
  have bound := (convex_closedBall y (t:ℝ)).norm_image_sub_le_of_norm_fderiv_le diff derivative
    (Metric.mem_closedBall_self t.2.le) (sub hz)
  have displacement : ‖z-y‖ ≤ (u:ℝ) := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
  rw [dist_eq_norm]
  calc
    ‖f z - f y‖ ≤ (M/(t:ℝ))*‖z-y‖ := bound
    _ ≤ (M/(t:ℝ))*(u:ℝ) := mul_le_mul_of_nonneg_left displacement (div_nonneg data.1 t.2.le)
    _ = ((u:ℝ)*M)/(t:ℝ) := by ring
    _ ≤ ρ := (div_le_iff₀ t.2).mpr paid

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {qFrame : ℕ} {Idx : Type*} [Fintype Idx]
  {atlas : BufferedScalarAtlas Idx n M}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Pnt" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Output" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,Pnt)

/-- Cap chosen before the installation, centre or actual row. Both raw
sheets are evaluated on the same fibre, on the whole owner ball. -/
theorem registered_owner_plateau (r J : ℕ) (order : 1 ≤ J)
    (fee ρ : ℝ) (nonneg : 0 ≤ fee) (live : 0 < ρ) :
    ∃ cap > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ cap →
    let t := 66*Real.sqrt (a^(blockExponent r-blockExponent r/256))
    let u := 66*Real.sqrt (a^(blockExponent r-blockExponent r/320))
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Pnt} {σ : ℝ}
      (N : NormalMeanChart Fibre qFrame F e σ) (y : Pnt) (ht : 0<t),
    let V := Metric.closedBall y t
    let W := Metric.closedBall y u
    V ⊆ N.domain →
    WeightedJetBound J ⟨t,ht⟩ V N.row fee →
    WeightedJetBound J ⟨t,ht⟩ V (fderiv ℝ N.row) fee →
    u ≤ t/2 ∧ ∀ z∈W, dist (N.row z,fderiv ℝ N.row z) (N.row y,fderiv ℝ N.row y) ≤ ρ := by
  have mp : 0 ≤ 2*(1+fee) := by positivity
  have hp : 0 < blockExponent r/2560 := by have := blockExponent_pos r; positivity
  obtain ⟨positive,_,pay⟩ := fixedSourceThreshold_spec mp hp (lt_min zero_lt_one live)
  refine ⟨fixedSourceThreshold (2*(1+fee)) (blockExponent r/2560) (min 1 ρ),positive,?_⟩
  intro a ha entered t u F e σ N y ht V W inside low high
  let q₀ := a^(blockExponent r/2560)
  have qh : 0 < q₀ := Real.rpow_pos_of_pos ha _
  have bound : q₀*(2*(1+fee)) ≤ min 1 ρ := by
    simpa only [one_mul,mul_one,pow_one] using
      pay a 1 ha entered zero_lt_one le_rfl 1 le_rfl (2*(1+fee)) mp le_rfl
  have small₀ : 2*q₀ ≤ 1 := by
    linarith only [bound.trans (min_le_left _ _),mul_nonneg qh.le nonneg]
  have small₁ : q₀*fee ≤ ρ := by
    linarith only [bound.trans (min_le_right _ _),qh,mul_nonneg qh.le nonneg]
  have equal : u = q₀*t := by
    dsimp only [u,q₀,t]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ha.le,←Real.rpow_mul ha.le,
      mul_left_comm (a^(blockExponent r/2560)) (66:ℝ),←Real.rpow_add ha]
    congr 2 <;> ring
  have hu : 0 < u := by rw [equal]; exact mul_pos qh ht
  have half : u ≤ t/2 := by
    rw [equal]
    linarith only [mul_le_mul_of_nonneg_right small₀ ht.le]
  have paid : u*fee ≤ ρ*t := by
    rw [equal,mul_right_comm]
    exact mul_le_mul_of_nonneg_right small₁ ht.le
  have ut := half.trans (half_le_self ht.le)
  refine ⟨half, ?_⟩
  intro z hz
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · exact registered_owner_motion (t:=⟨t,ht⟩) (u:=⟨u,hu⟩)
      order ut paid N.row low (fun x hx =>
        (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (inside hx))).differentiableAt (by simp)) z hz
  · exact registered_owner_motion (t:=⟨t,ht⟩) (u:=⟨u,hu⟩)
      order ut paid (fderiv ℝ N.row) high (fun x hx =>
        ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
          (N.openDomain.mem_nhds (inside hx))).differentiableAt (by simp)) z hz

#print axioms registered_owner_plateau
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

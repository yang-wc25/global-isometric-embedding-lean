import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-! The common outer affine chart has one fixed aperture, but the selected
material tube needs a stage-dependent aperture on the fresh subball.
The extra power E/640 pays this on the same row and the same derivative. -/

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
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

local notation "Posₐ" => {v : ℝ // 0 < v}

private theorem registered_plateau_price (r : ℕ) (M ρ : ℝ) (mh : 0 ≤ M) (ph : 0 < ρ) :
    ∃ cap > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ cap →
    let t := 33*Real.sqrt (a^(blockExponent r - blockExponent r/320))
    let u := 2*Real.sqrt (a^blockExponent r)
    0 < t ∧ 0 < u ∧ u ≤ t/2 ∧ u*M ≤ ρ*t := by
  have mp : 0 ≤ 2*(1+M) := by positivity
  have hp : 0 < blockExponent r/640 := by have := blockExponent_pos r; positivity
  obtain ⟨positive,_,pay⟩ := fixedSourceThreshold_spec mp hp (lt_min zero_lt_one ph)
  refine ⟨fixedSourceThreshold (2*(1+M)) (blockExponent r/640) (min 1 ρ),positive,?_⟩
  intro a ha small t u
  have bound : a^(blockExponent r/640)*(2*(1+M)) ≤ min 1 ρ := by
    simpa only [one_mul,mul_one,pow_one] using
      pay a 1 ha small zero_lt_one le_rfl 1 le_rfl (2*(1+M)) mp le_rfl
  let d := Real.sqrt (a^(blockExponent r-blockExponent r/320))
  let q₀ := a^(blockExponent r/640)
  have qh : 0 < q₀ := Real.rpow_pos_of_pos ha _
  have dh : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have small₀ : 2*q₀ ≤ 1 := by
    change q₀*(2*(1+M)) ≤ min 1 ρ at bound
    linarith only [bound.trans (min_le_left _ _), mul_nonneg qh.le mh]
  have small₁ : 2*q₀*M ≤ ρ := by
    change q₀*(2*(1+M)) ≤ min 1 ρ at bound
    linarith only [bound.trans (min_le_right _ _), qh]
  have equal : u = 2*q₀*d := by
    dsimp only [u,q₀,d]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ha.le,←Real.rpow_mul ha.le,
      mul_assoc,←Real.rpow_add ha]
    congr 2 <;> ring
  refine ⟨mul_pos (by norm_num) dh, mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos ha _)),?_,?_⟩
  · rw [equal]
    exact (mul_le_mul_of_nonneg_right small₀ dh.le).trans
      (show 1*d ≤ 33*d/2 by linarith only [dh])
  · rw [equal]
    calc
      2*q₀*d*M = 2*q₀*M*d := by ring
      _ ≤ ρ*d := mul_le_mul_of_nonneg_right small₁ dh.le
      _ ≤ ρ*(33*d) := mul_le_mul_of_nonneg_left (by linarith only [dh]) ph.le

private theorem registered_plateau_restrict
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} (order : 1 ≤ J) {y : X} {t u : Posₐ} {M ρ : ℝ}
    (ut : (u:ℝ) ≤ (t:ℝ)) (paid : (u:ℝ)*M ≤ ρ*(t:ℝ))
    (f : X → Y) (data : WeightedJetBound J t (Metric.closedBall y t) f M)
    (diff : ∀ z ∈ Metric.closedBall y t, DifferentiableAt ℝ f z) :
    WeightedJetBound J u (Metric.closedBall y u) f M ∧
      ∀ z ∈ Metric.closedBall y u, ‖f z - f y‖ ≤ ρ := by
  have sub : Metric.closedBall y (u:ℝ) ⊆ Metric.closedBall y (t:ℝ) :=
    Metric.closedBall_subset_closedBall ut
  refine ⟨⟨data.1,fun k hk z hz => ?_⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.2.le ut k) (norm_nonneg _)).trans
      (data.2 k hk z (sub hz))
  intro z hz
  have derivative (x : X) (hx : x ∈ Metric.closedBall y (t:ℝ)) : ‖fderiv ℝ f x‖ ≤ M/(t:ℝ) := by
    apply (le_div_iff₀ t.2).mpr
    simpa only [mul_comm, pow_one, norm_iteratedFDeriv_one] using data.2 1 order x hx
  have bound := (convex_closedBall y (t:ℝ)).norm_image_sub_le_of_norm_fderiv_le diff derivative
    (Metric.mem_closedBall_self t.2.le) (sub hz)
  have displacement : ‖z-y‖ ≤ (u:ℝ) := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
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

/-- The actual moved row retains its order and right inverse on the fresh
ball. The aperture may vary with r, unlike the outer chart tolerance.
No second derivative tariff depending on the eventual frame is required. -/
theorem registered_affine_plateau (r J : ℕ) (order : 1 ≤ J)
    (fee ρ : ℝ) (nonneg : 0 ≤ fee) (live : 0 < ρ) :
    ∃ cap > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ cap →
    let t := 33*Real.sqrt (a^(blockExponent r-blockExponent r/320))
    let u := 2*Real.sqrt (a^blockExponent r)
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Pnt} {σ : ℝ}
      (N : NormalMeanChart Fibre qFrame F e σ) (y : Pnt) (ht : 0<t) (K : ℝ),
    let V := Metric.closedBall y t
    let W := Metric.closedBall y u
    V ⊆ N.domain →
    (∀ z∈V, ∃ R : Output →L[ℝ] Fibre, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) →
    WeightedJetBound J ⟨t,ht⟩ V N.row fee →
    WeightedJetBound J ⟨t,ht⟩ V (fderiv ℝ N.row) fee →
    ∃ hu : 0<u, u ≤ t/2 ∧ W ⊆ N.domain ∧
      (∀ z∈W, ∃ R : Output →L[ℝ] Fibre, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) ∧
      WeightedJetBound J ⟨u,hu⟩ W N.row fee ∧
      WeightedJetBound J ⟨u,hu⟩ W (fderiv ℝ N.row) fee ∧
      ∀ z∈W, dist (N.row z,fderiv ℝ N.row z) (N.row y,fderiv ℝ N.row y) ≤ ρ := by
  obtain ⟨cap,positive,small⟩ := registered_plateau_price r fee ρ nonneg live
  refine ⟨cap,positive,?_⟩
  intro a ha entered t u F e σ N y ht K V W inside right low high
  obtain ⟨_,hu,half,paid⟩ := small a ha entered
  have ut : u ≤ t := half.trans (half_le_self ht.le)
  have sub : W ⊆ V := Metric.closedBall_subset_closedBall ut
  have val := registered_plateau_restrict (t:=⟨t,ht⟩) (u:=⟨u,hu⟩)
    order ut paid N.row low (fun z hz =>
      (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (inside hz))).differentiableAt (by simp))
  have jet := registered_plateau_restrict (t:=⟨t,ht⟩) (u:=⟨u,hu⟩)
    order ut paid (fderiv ℝ N.row) high (fun z hz =>
      ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
         (N.openDomain.mem_nhds (inside hz))).differentiableAt (by simp))
  refine ⟨hu,half,sub.trans inside,fun z hz => right z (sub hz),val.1,jet.1,?_⟩
  intro z hz
  rw [Prod.dist_eq]
  exact max_le (by simpa only [dist_eq_norm] using val.2 z hz)
    (by simpa only [dist_eq_norm] using jet.2 z hz)

#print axioms registered_affine_plateau
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

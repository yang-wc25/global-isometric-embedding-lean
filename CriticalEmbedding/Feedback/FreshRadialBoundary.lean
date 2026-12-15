import CriticalEmbedding.Feedback.FourthExitOrders
import CriticalEmbedding.Endpoint.MeanSamplingAssembly

noncomputable section
open Set Filter
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Discarding a centre whose entire narrow collar cannot be used is cheap:
all jets vanish at a nearby point outside the closed support.  There is no
normalization by the value of the bump at the centre. -/
theorem freshRadial_flat_edge {a : X → ℝ} {A r : ℝ} {w : Pos} {N : ℕ}
    (jets : ForcingJet N w univ univ a A) (nr : 0 ≤ r) {c z : X}
    (outside : z ∉ tsupport a) (hit : z ∈ Metric.closedBall c r) :
    |a c| ≤ (r/(w:ℝ))^N*A := by
  have wp : 0 < (w:ℝ) := w.property
  have ap : 0 ≤ A := jets.budget.2.1
  have off : a =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp outside
  have vanish (k : ℕ) : iteratedFDeriv ℝ k a z = 0 := by
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds]
    have emptyJet : ForcingJet k ⟨1,one_pos⟩ univ univ (0 : X → ℝ) 0 := ForcingJet.zero
    have hd := emptyJet.budget.2.2 k le_rfl z (mem_univ _)
    change (1:ℝ)^k * _ ≤ 0 at hd
    rw [one_pow,one_mul] at hd
    exact norm_eq_zero.mp (le_antisymm hd (norm_nonneg _))
  have back (j k : ℕ) (sum : k+j = N) :
      ∀ y ∈ Metric.closedBall z r,
        (w:ℝ)^k * ‖iteratedFDeriv ℝ k a y‖ ≤ (r/(w:ℝ))^j*A := by
    induction j generalizing k with
    | zero =>
      intro y _
      rw [pow_zero,one_mul]
      exact jets.budget.2.2 k (by omega) y (mem_univ _)
    | succ j ih =>
      let C := ((r/(w:ℝ))^j*A)/(w:ℝ)^(k+1)
      have cp : 0 ≤ C := by dsimp only [C]; positivity
      have diff (x : X) (_ : x ∈ Metric.closedBall z r) :
          DifferentiableAt ℝ (iteratedFDeriv ℝ k a) x := by
        exact (jets.smooth.contDiffAt (univ_mem : (univ : Set X) ∈ 𝓝 x)).differentiableAt_iteratedFDeriv
          (m := k) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
      have grad (x : X) (hx : x ∈ Metric.closedBall z r) :
          ‖fderiv ℝ (iteratedFDeriv ℝ k a) x‖ ≤ C := by
        rw [norm_fderiv_iteratedFDeriv]
        apply (le_div_iff₀ (pow_pos wp (k+1))).2
        rw [mul_comm]
        exact ih (k+1) (by omega) x hx
      intro y hy
      have mv := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
        diff grad (Metric.mem_closedBall_self nr) hy
      rw [vanish,sub_zero] at mv
      rw [Metric.mem_closedBall,dist_eq_norm] at hy
      calc
        _ ≤ (w:ℝ)^k * (C*r) := mul_le_mul_of_nonneg_left
          (mv.trans (mul_le_mul_of_nonneg_left hy cp)) (pow_nonneg wp.le _)
        _ = _ := by
          dsimp only [C]
          rw [pow_succ _ k,pow_succ _ j]
          field_simp [wp] <;> ring
  have done := back N 0 (Nat.zero_add N) c (by
    rw [Metric.mem_closedBall,dist_comm]
    exact Metric.mem_closedBall.mp hit)
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using done

/-- This is sampled as a scalar, never differentiated as a function of c. -/
def freshRadialCenter (a : X → ℝ) (c : X) (r : ℝ) : ℝ :=
  if Metric.closedBall c r ⊆ tsupport a then a c else 0

theorem freshRadialCenter_loss {a : X → ℝ} {A r : ℝ} {w : Pos} {N : ℕ}
    (jets : ForcingJet N w univ univ a A) (nr : 0 ≤ r) (c : X) :
    let α := freshRadialCenter a c r
    |α| ≤ |a c| ∧ 0 ≤ a c ^ 2 - α^2 ∧ a c ^ 2 - α^2 ≤ ((r/(w:ℝ))^N*A)^2 := by
  intro α
  by_cases ok : Metric.closedBall c r ⊆ tsupport a
  · have eq : α = a c := by simp only [α,freshRadialCenter,if_pos ok]
    rw [eq,sub_self]
    exact ⟨le_rfl,le_rfl,sq_nonneg _⟩
  · have eq : α = 0 := by simp only [α,freshRadialCenter,if_neg ok]
    obtain ⟨z,hit,outside⟩ := Set.not_subset.mp ok
    have small := freshRadial_flat_edge jets nr outside hit
    rw [eq,abs_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact ⟨abs_nonneg _,sq_nonneg _,(sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) small 2)⟩

/-- Packet-wise charge on any observer. Only the frozen coefficient is
replaced; the derivative cost of the full Gram packet is paid exactly once. -/
theorem freshRadialCenter_gram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : X → ℝ} {A radius : ℝ} {w : Pos} {N : ℕ}
    (jets : ForcingJet N w univ univ a A) (hr : 0 ≤ radius) (c : X)
    {m : ℕ} {ell : Pos} {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    {G : X → V} {p : ℝ} (gram : ForcingJet m ell O Z G p)
    (weight jac intensity : ℝ) :
    let α := freshRadialCenter a c radius
    ForcingJet m ell O Z
      ((weight * (jac * (a c ^ 2 * intensity))) • G -
       (weight * (jac * (α^2 * intensity))) • G)
      (|weight * (jac * intensity)| * ((radius/(w:ℝ))^N*A)^2 * p) := by
  intro α
  have gap := freshRadialCenter_loss jets hr c
  rw [← sub_smul,show weight * (jac * (a c ^ 2 * intensity)) -
       weight * (jac * (α^2 * intensity)) =
       weight * (jac * intensity) * (a c ^ 2 - α^2) by ring]
  apply (ForcingJet.scale op inside _ gram).increase
  apply mul_le_mul_of_nonneg_right _ gram.budget.2.1
  rw [abs_mul,abs_of_nonneg gap.2.1]
  exact mul_le_mul_of_nonneg_left gap.2.2 (abs_nonneg _)

/-- At the fourth exit, take the new aperture parameter to be twice the
square root of the old one. This wins a full power of the width ratio for
each order of the discarded square, with no order-dependent dyadic loss. -/
theorem freshRadialCenter_fourth_scale {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4) :
    let e := blockExponent stage
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let rad := a^P.β
    let ρ := 2*Real.sqrt rad
    2*rad < ρ ∧ ρ ≤ 1 ∧ (d*(2/ρ)/w)^2 ≤ d/w := by
  intro e w d rad ρ
  have rp : 0 < rad := Real.rpow_pos_of_pos ha _
  have root := Real.sqrt_pos.mpr rp
  have square := Real.sq_sqrt rp.le
  have bound : rad ≤ 1/4 := thin
  have half : Real.sqrt rad ≤ 1/2 := by nlinarith only [square,bound]
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have ratio : d/w = a^(fourthExitSlope stage) := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ha.le,← Real.rpow_mul ha.le,
      ← Real.rpow_sub ha]
    congr 1
    ring
  have scaled : d/w ≤ rad := by
    rw [ratio]
    apply Real.rpow_le_rpow_of_exponent_ge ha small
    unfold fourthExitSlope
    linarith only [P.fine_width]
  refine ⟨?_,?_,?_⟩
  · dsimp only [ρ]
    nlinarith only [square,root,half]
  · dsimp only [ρ]
    linarith only [half]
  · have same : d*(2/ρ)/w = d/w / Real.sqrt rad := by
      dsimp only [ρ]
      field_simp [wp,root] <;> ring
    rw [same,div_pow,square,div_le_iff₀ rp,pow_two]
    exact mul_le_mul_of_nonneg_left scaled (div_nonneg dp.le wp.le)

/-- Boundary discards are paid on the original square-amplitude scale.
Only the fixed scalar at each centre is frozen. The gram field is charged
on its own observer and may carry the full radial carrier and phase. -/
theorem freshRadialCenter_fourth_payment {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4)
    (mask : X → ℝ) (c : X) (A : ℝ) :
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^P.β)
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let α := freshRadialCenter mask c (d*(2/ρ))
    ForcingJet N w univ univ mask A →
      (α ≠ 0 → Metric.closedBall c (d*(2/ρ)) ⊆ tsupport mask) ∧
      |α| ≤ |mask c| ∧ 0 ≤ mask c ^ 2 - α^2 ∧
      gain * (mask c ^ 2 - α^2) ≤ a^(1/8+1/40:ℝ) * A^2 := by
  intro e w d ρ N gain α jets
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have rp : 0 < ρ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _))
  have gp : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg ap.le _) _)
    (Real.rpow_nonneg ap.le _)
  have loss := freshRadialCenter_loss jets
    (show 0 ≤ d*(2/ρ) from mul_nonneg dp.le (div_nonneg (by norm_num) rp.le)) c
  have cut : (d*(2/ρ)/(w:ℝ))^2 ≤ d/(w:ℝ) :=
    (freshRadialCenter_fourth_scale P ap small thin).2.2
  have paid : gain * (d/(w:ℝ))^N ≤ a^(1/8+1/40:ℝ) :=
    fourthExitSlope_zero_price n stage ap small
  refine ⟨?_,loss.1,loss.2.1,?_⟩
  · intro live
    by_contra miss
    apply live
    simp only [α,freshRadialCenter,if_neg miss]
  · calc
      _ ≤ gain * (((d*(2/ρ)/(w:ℝ))^N * A)^2) := mul_le_mul_of_nonneg_left loss.2.2 gp
      _ = gain * ((d*(2/ρ)/(w:ℝ))^2)^N * A^2 := by
        rw [mul_pow,← pow_mul, Nat.mul_comm N 2,pow_mul,← mul_assoc gain]
      _ ≤ gain * (d/(w:ℝ))^N * A^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) cut N) gp) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right paid (sq_nonneg _)

/-- The same normalized loss for all observer jets, including the
gain of the physical fourth row, with neither division by the centre
nor differentiation of a characteristic function. -/
theorem freshRadialCenter_fourth_response {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4)
    (mask : X → ℝ) (c : X) (A : ℝ)
    {m : ℕ} {ell : Pos} {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    {G : X → V} {p : ℝ} (gram : ForcingJet m ell O Z G p)
    (weight jac intensity : ℝ) :
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^P.β)
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let α := freshRadialCenter mask c (d*(2/ρ))
    ForcingJet N w univ univ mask A →
    ForcingJet m ell O Z
      (gain • ((weight * (jac * (mask c ^ 2 * intensity))) • G -
        (weight * (jac * (α^2 * intensity))) • G))
      (|weight * (jac * intensity)| * (a^(1/8+1/40:ℝ) * A^2) * p) := by
  intro e w d ρ N gain α jets
  obtain ⟨_,_,nonneg,paid⟩ := freshRadialCenter_fourth_payment P ap small thin mask c A jets
  have gp : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg ap.le _) _)
    (Real.rpow_nonneg ap.le _)
  have same :
      gain * (weight * (jac * (mask c ^ 2 * intensity)) - weight * (jac * (α^2 * intensity))) =
      weight * (jac * intensity) * (gain * (mask c ^ 2 - α^2)) := by ring
  rw [← sub_smul,smul_smul,same]
  apply (ForcingJet.scale op inside _ gram).increase
  apply mul_le_mul_of_nonneg_right _ gram.budget.2.1
  rw [abs_mul,abs_of_nonneg (mul_nonneg gp nonneg)]
  exact mul_le_mul_of_nonneg_left paid (abs_nonneg _)

section InstalledColumn

open Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Convergence.Smoothing Installation Correction.Phase1
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

set_option maxHeartbeats 2400000 in
/-- Charge the difference of the actual two reweighted global Hermitian
readings. The four velocity jets are taken on the same observer chart. -/
theorem freshRadialCenter_chart {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^P.β ≤ 1/4)
    (mask : X → ℝ) (c : X) (A : ℝ)
    {m : ℕ} {ell : Pos} {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    (G : GlobalSamplingPrimary Θ n M) (ob : OpenPartialHomeomorph M X) (θ : Θ) (u v : X)
    {p q t b : ℝ}
    (ru : ForcingJet m ell O Z (fun y => weightChartVelocity ob (G.realPosition θ) y u) p)
    (rv : ForcingJet m ell O Z (fun y => weightChartVelocity ob (G.realPosition θ) y v) q)
    (iu : ForcingJet m ell O Z (fun y => weightChartVelocity ob (G.imagPosition θ) y u) t)
    (iv : ForcingJet m ell O Z (fun y => weightChartVelocity ob (G.imagPosition θ) y v) b)
    {weight jac intensity : ℝ} (hw : 0 ≤ weight) (hj : 0 ≤ jac) (hn : 0 ≤ intensity) :
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^P.β)
    let N := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let α := freshRadialCenter mask c (d*(2/ρ))
    let price := |(1/2:ℝ)| * (2^m*p*q + 2^m*t*b)
    let place := fun x : ℝ => G.reweight (fun _ => weight * (jac * (x^2 * intensity)))
    ForcingJet N w univ univ mask A →
    ForcingJet m ell O Z
      (fun y => gain * ((place (mask c)).chartMean ob θ y u v - (place α).chartMean ob θ y u v))
      (|weight * (jac * intensity)| * (a^(1/8+1/40:ℝ) * A^2) * price) := by
  intro e w d ρ N gain α price place jets
  let dot : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖dot‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun g => norm_inner_le_norm f g)
  have raw : ForcingJet m ell O Z (fun y => G.chartMean ob θ y u v) price := by
    have pair := ForcingJet.add op inside (ForcingJet.bilinear op inside dot short ru rv)
      (ForcingJet.bilinear op inside dot short iu iv)
    exact ForcingJet.scale op inside (1/2:ℝ) pair
  have read (x : ℝ) (y : X) : (place x).chartMean ob θ y =
      (weight * (jac * (x^2 * intensity))) • G.chartMean ob θ y :=
    (G.select (fun _ : Set.Icc (0:ℝ) 1 => θ)).chartMean_reweight
      (fun _ => weight * (jac * (x^2 * intensity)))
      (fun _ => mul_nonneg hw (mul_nonneg hj (mul_nonneg (sq_nonneg _) hn))) ob
      ⟨0,le_rfl,zero_le_one⟩ y
  apply ForcingJet.congr op inside
    (freshRadialCenter_fourth_response P ap small thin mask c A op inside raw
      weight jac intensity jets)
  intro y _
  change gain * ((place (mask c)).chartMean ob θ y u v - (place α).chartMean ob θ y u v) = _
  rw [read (mask c) y,read α y] <;> rfl

end InstalledColumn

#print axioms freshRadialCenter_chart
#print axioms freshRadial_flat_edge
#print axioms freshRadialCenter_fourth_payment
#print axioms freshRadialCenter_fourth_response

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

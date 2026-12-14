import CriticalEmbedding.Feedback.InstalledColumn

/-! Use the very same carrier for both members of the original pair
and for its full Hermite return. This bounds each velocity difference,
before taking any inner product or sum over live labels. -/

noncomputable section
open Set Function Metric Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open Endpoint.GaussianPrimary CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n J stage : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_slow_regular {d : Pos} {z : X} {ξ : StrongDual ℝ X}
    {O : Set X} {U V : X → Y} {L : ℝ}
    (pair : SlowPair J d z ξ O U V L) (op : IsOpen O) {x : X} (hx : x ∈ O) :
    DifferentiableAt ℝ U x ∧ DifferentiableAt ℝ V x := by
  obtain ⟨A,B,a,b,same⟩ := pair
  have da := (a.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have db := (b.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨dr,ds⟩ := registered_fine_slow_clock z d ξ x
  have r := dr.differentiableAt
  have s := ds.differentiableAt
  constructor
  · apply ((r.smul da).add (s.neg.smul db)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hx] with y hy using (same y hy).1
  · apply ((s.smul da).add (r.smul db)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hx] with y hy using (same y hy).2

#print axioms owner_slow_regular

theorem owner_return_velocity (par : PhysicalFeedbackParameters n stage)
    (angle : par.η < blockExponent stage/400000)
    (c B base error : ℝ) (cp : 0 < c) (one : 1 ≤ B) (bn : 0 ≤ base) (en : 0 ≤ error)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (w : Pos) (width : (w:ℝ) ≤ Real.sqrt (h^blockExponent stage))
    (short : (registeredPrimaryWidth w:ℝ) ≤ 1)
    (z : X) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (damp : ∀ y : X, c*‖y‖^2 ≤ m.damping y y)
    (freq : ‖m.frequency‖ ≤ B) (forms : ‖m.damping‖+‖m.chirp‖ ≤ B)
    (size : ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B)
    (coord : Fin n → StrongDual ℝ X) (O : Set X) (op : IsOpen O)
    (oldRe oldIm newRe newIm : X → Y) (x : X) (hx : x ∈ O) (U₀ V₀ : Y) :
    let γ := h^(blockExponent stage/1024)
    let d := registeredPrimaryWidth w
    let shape := fun y => physicalGroundCutoff n (h^par.β • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    let nominal := nominalSlowPrice J (fixedMarkPrice n (J+1) c B B cp)
    let K := max nominal base
    let fee := matchedVelocityPrice J K (2*base+error) B
    EqOn oldRe re O → EqOn oldIm im O →
    SlowPair J d z m.frequency O newRe newIm (base*h^(-par.η)) →
    ‖newRe x-U₀‖ ≤ (d:ℝ)^2*(2*base*γ) → ‖newIm x-V₀‖ ≤ (d:ℝ)^2*(2*base*γ) →
    ‖U₀-re x‖ ≤ error*(w:ℝ)^2*γ → ‖V₀-im x‖ ≤ error*(w:ℝ)^2*γ →
    0 < fee ∧ ‖fderiv ℝ newRe x-fderiv ℝ oldRe x‖ ≤ fee*γ ∧
      ‖fderiv ℝ newIm x-fderiv ℝ oldIm x‖ ≤ fee*γ := by
  intro γ d shape amp re im nominal K fee real imag returned tailRe tailIm firstRe firstIm
  have tn := Real.rpow_nonneg hp.le (-par.η)
  have gn : 0 ≤ γ := Real.rpow_nonneg hp.le _
  have kn : 0 ≤ K := bn.trans (le_max_right ..)
  have pn : 0 ≤ 2*base+error := add_nonneg (mul_nonneg (by norm_num) bn) en
  have scale : h^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _, Real.rpow_le_one hp.le unit par.beta_pos.le⟩
  let weight := fun _ : X => (1:ℝ)
  have constant : ForcingJet (J+1) w univ univ weight B :=
    (ForcingJet.const (1:ℝ)).increase (by simpa using one)
  have profiles := nominal_profiles (J+1) m coord weight z w w le_rfl cp damp freq forms size
    scale constant
  have shapeEq : (fun y => weight (z+(w:ℝ) • y) * physicalGroundCutoff n (h^par.β • y)) =
      shape := by funext y; exact one_mul _
  dsimp only at profiles
  rw [shapeEq] at profiles
  have before : SlowPair J d z m.frequency O oldRe oldIm nominal :=
    nominal_pair J w z m.frequency (amp false) (amp true) oldRe oldIm O
      (profiles false) (profiles true) real imag
  have high : 1 ≤ h^(-par.η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp unit
    (neg_nonpos.mpr par.eta_pos.le)
  have earlier := before.increase ((show nominal ≤ K from le_max_left ..).trans
    (le_mul_of_one_le_right kn high))
  have later := returned.increase (mul_le_mul_of_nonneg_right
    (show base ≤ K from le_max_right ..) tn)
  have both := later.velocity_change earlier freq op hx (mul_nonneg pn gn)
    ⟨by rw [real hx]; exact match_revisit_gap w en gn tailRe firstRe,
     by rw [imag hx]; exact match_revisit_gap w en gn tailIm firstIm⟩
  obtain ⟨da,db⟩ := owner_slow_regular earlier op hx
  obtain ⟨du,dv⟩ := owner_slow_regular later op hx
  dsimp only at both
  rw [fderiv_sub du da,fderiv_sub dv db] at both
  have cost := matched_velocity_prices (J:=J) (E₀:=2*base+error) (freq:=B) d short kn tn gn
    (matched_width par angle hp unit w width)
  exact ⟨cost.1,both.1.trans cost.2.2.1,both.2.trans cost.2.2.1⟩

#print axioms owner_return_velocity
end CriticalEmbedding.Feedback.PhysicalBand

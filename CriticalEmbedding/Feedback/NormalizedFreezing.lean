import CriticalEmbedding.Feedback.AmplitudeFreezing
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! Normalized centre freezing on the two physical widths.
The order of the lattice rule is fixed before the amplitude. -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace CriticalEmbedding.Feedback
open Convergence Endpoint Installation
universe uFreeze
variable {n stage : ℕ}
local notation "X" => E n
local notation "Pos" => {v : ℝ // 0 < v}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000

/-- The observer loss uses exactly J powers of the ratio. The remaining
q+1 powers absorb the whole square of the smaller physical width. -/
theorem freezing_mesh_reserve (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β * ((q:ℝ)+1))
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1) :
    let v := Real.sqrt (a^(blockExponent stage))
    let d := Real.sqrt (a^(blockExponent stage + 2*par.β))
    let r := d * a^par.β
    0 < r ∧ r ≤ d ∧ d ≤ v ∧ v ≤ 1 ∧
      (max 1 (v/d))^J * (r/d)^(J+q+1) ≤ d^2 := by
  intro v d r
  let t := a^par.β
  have tp : 0 < t := Real.rpow_pos_of_pos ha _
  have unit : t ≤ 1 := Real.rpow_le_one ha.le small par.beta_pos.le
  have vp : 0 < v := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have root : d = v * t := by
    have square : a^(2*par.β) = t^2 := by
      rw [two_mul, Real.rpow_add ha, sq]
    unfold d v
    rw [Real.rpow_add ha, square, Real.sqrt_mul (Real.rpow_nonneg ha.le _),
      Real.sqrt_sq tp.le]
  have dv := root.trans_le (mul_le_of_le_one_right vp.le unit)
  have vs : v ≤ 1 := Real.sqrt_le_one.mpr
    (Real.rpow_le_one ha.le small (blockExponent_pos stage).le)
  refine ⟨mul_pos dp tp, mul_le_of_le_one_right dp.le unit, dv, vs, ?_⟩
  have rdiv : r/d = t := mul_div_cancel_left₀ _ dp.ne'
  have vdiv : v/d = t⁻¹ := by
    rw [root, div_mul_eq_div_div, div_self vp.ne', one_div]
  have powers : t^(q+1) ≤ d^2 := by
    have enough : blockExponent stage + 2*par.β ≤ par.β*((q:ℝ)+1) := by
      linarith only [high,par.fine_width,blockExponent_le stage]
    unfold d t
    rw [Real.sq_sqrt (Real.rpow_nonneg ha.le _), ← Real.rpow_mul_natCast ha.le,
      Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_ge ha small enough
  rw [max_eq_right ((one_le_div dp).mpr dv), vdiv, rdiv, Nat.add_assoc,
      pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ tp.ne', one_pow, one_mul]
  exact powers

def normalizedPacketPrice (n N : ℕ) (C : ℝ) (g : E n → ℝ) : ℝ :=
  C * ((N+n+1+1:ℕ):ℝ) * (∫ y, g y) + (1/2 : ℝ) * ∫ y, g y * ‖y‖^2

theorem packetPrice_normalized (J N : ℕ) {C r d v : ℝ} (hc : 0 < C)
    (small : v ≤ 1) (reserve : (max 1 (v/d))^J * (r/d)^N ≤ d^2)
    (g : X → ℝ) (ng : ∀ y, 0 ≤ g y) :
    packetPrice n N J C r d v g ≤ d^2 * normalizedPacketPrice n N C g := by
  have G : 0 ≤ ∫ y, g y := integral_nonneg ng
  have pr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right reserve hc.le)
      (Nat.cast_nonneg (α:=ℝ) (N+n+1+1))) G
  unfold packetPrice normalizedPacketPrice
  rw [max_eq_left small, one_pow, one_mul]
  linarith only [pr]

/-- The contracted error has a uniform price even after division by the
actual small width squared. The spatial and observer degrees come first.
The finite sample need not contain the reflection of any of its points. -/
theorem normalized_even_packet (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) :
    let N := J+q+1
    let m := J+N+n+2
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖^2) →
      ∀ P : ℝ,
      let fee := (2:ℝ)^J * P * normalizedPacketPrice n N C g +
        normalizedPacketPrice n N C (fun y => (2:ℝ)^m * P * g y)
      ∀ (a : ℝ), 0 < a → a ≤ 1 →
      ∀ (r d v : Pos),
        (r:ℝ) = (d:ℝ) * a^par.β →
        (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
        (v:ℝ) = Real.sqrt (a^(blockExponent stage)) →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uFreeze) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m ⟨1,one_pos⟩ univ A P →
        ForcingJet J v univ univ ((((d:ℝ)^2)⁻¹) • freezeDifference S r d A H) fee := by
  intro N m
  obtain ⟨C,hC,uniform⟩ := even_amplitude_freezing.{uFreeze} (n:=n) N
  refine ⟨C,hC,?_⟩
  intro g hg hmoment P fee a ha small r d v mesh fd fv K compact S V instN instS instC H sm off
    even bound A sa paid
  have limits : 0 < (r:ℝ) ∧ (r:ℝ) ≤ d ∧ (d:ℝ) ≤ v ∧ (v:ℝ) ≤ 1 ∧
      (max 1 ((v:ℝ)/d))^J * ((r:ℝ)/d)^N ≤ (d:ℝ)^2 := by
    rw [mesh, fd, fv]
    exact freezing_mesh_reserve par J q high ha small
  obtain ⟨_,rd,dv,vs,room⟩ := limits
  have raw := uniform K compact r V H sm off even J g hg hmoment bound A P sa paid
    d rd (dv.trans vs) v vs
  have nn (y : X) : 0 ≤ g y := (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le _))
  have pn : 0 ≤ P := paid.1
  have unscaled : ForcingJet J v univ univ (freezeDifference S r d A H) ((d:ℝ)^2 * fee) := by
    apply raw.increase
    have first := packetPrice_normalized J N hC vs room g nn
    have second := packetPrice_normalized J N hC vs room (fun y => (2:ℝ)^m * P * g y)
      (fun y => mul_nonneg (mul_nonneg (by positivity) pn) (nn y))
    apply (add_le_add (mul_le_mul_of_nonneg_left first (show 0 ≤ (2:ℝ)^J * P by positivity)) second).trans
    unfold fee
    exact le_of_eq (by ring)
  have scaled := ForcingJet.scale isOpen_univ (subset_univ _) (((d:ℝ)^2)⁻¹) unscaled
  rwa [abs_of_pos (inv_pos.mpr (sq_pos_of_pos d.property)), ← mul_assoc,
    inv_mul_cancel₀ (sq_pos_of_pos d.property).ne', one_mul] at scaled

#print axioms normalized_even_packet

#print axioms freezing_mesh_reserve
#print axioms packetPrice_normalized
end CriticalEmbedding.Feedback

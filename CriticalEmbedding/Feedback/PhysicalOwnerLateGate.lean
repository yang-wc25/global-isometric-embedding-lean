import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Convergence.PhysicalReturnWords

/-! A fixed threshold for both later channels of the quartic return.
The amplitude exponent is halved by taking the signed residual norm.
The full price of the later return remains on both sides. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "Key" => (ℕ⊕ℕ)
local notation "Reg" => (Key →₀ ℤ)
local notation "Table" => ((Reg →₀ ℝ) × (Reg →₀ ℝ))
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_mixed_gate (stage : ℕ) (extra : ℝ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) → ∀ rate : ℝ, 0 ≤ rate →
    let B := 2 * (Real.sqrt (h^(blockExponent stage/16384)) * rate)
    let paid := h^(blockExponent stage/65536) * rate
    8*B ≤ paid ∧ extra*(8*B) ≤ paid := by
  let e := blockExponent stage
  let fee := max 1 extra * 16
  have ep : 0 < e := blockExponent_pos _
  have down : Tendsto (fun h : ℝ => fee * h^(e/65536)) (𝓝[>] 0) (𝓝 0) := by
    have pos : 0 < e/65536 := by positivity
    have rise : Tendsto (fun h : ℝ => h^(e/65536)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,Real.zero_rpow pos.ne'] using
        (Real.continuous_rpow_const pos.le).continuousAt.continuousWithinAt
          (x:=(0:ℝ)) (s:=Ioi 0)
    simpa using rise.const_mul fee
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp (down.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨⟨g/2,half_pos pg⟩,?_⟩
  intro h hp room rate pos B paid
  have charge : fee*h^(e/65536) ≤ 1 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact room.trans_lt (half_lt_self pg)
  have root : Real.sqrt (h^(e/16384)) = h^(e/65536)*h^(e/65536) := by
    let a : ℝ := h^(e/65536)*h^(e/65536)
    have squared : a^2 = h^(e/16384) := by
      unfold a
      rw [sq,← Real.rpow_add hp,← Real.rpow_add hp]
      congr 1
      ring
    rw [← squared]
    exact Real.sqrt_sq (by unfold a; positivity)
  have bound : max 1 extra * (8*B) ≤ paid := by
    calc
      _ = fee*h^(e/65536)*paid := by
        change max 1 extra * (8*(2*(Real.sqrt (h^(e/16384))*rate))) =
          fee*h^(e/65536)*(h^(e/65536)*rate)
        rw [root]
        unfold fee
        ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold paid; positivity) charge
  have hn : 0 ≤ 8*B := by unfold B; positivity
  exact ⟨(le_mul_of_one_le_left hn (le_max_left ..)).trans bound,
    (mul_le_mul_of_nonneg_right (le_max_right ..) hn).trans bound⟩

#print axioms owner_mixed_gate
end CriticalEmbedding.Feedback.PhysicalBand

import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Convergence.PhysicalReturnWords

/-! Absolute variation after folding the two orientations of an
integer character. The final gate pays the ambient dimension and
any fixed operator price before the failed state is chosen. -/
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

theorem owner_folded_variation (F P : Table) (B : ℝ)
    (paid : ∀ S : Finset Reg, (∑ m ∈ S, |F.1 m-P.1 m|) ≤ 2*B ∧
      (∑ m ∈ S, |F.2 m-P.2 m|) ≤ 2*B) (S : Finset Reg) :
    (∑ m ∈ S, ‖foldedIntegerSource (-F) m-foldedIntegerSource (-P) m‖) ≤ 8*B := by
  let inv : Reg ↪ Reg := ⟨fun m => -m,neg_injective⟩
  let cost := fun m => |F.1 m-P.1 m| + |F.2 m-P.2 m|
  have price (T : Finset Reg) : (∑ m ∈ T, cost m) ≤ 4*B := by
    unfold cost
    rw [Finset.sum_add_distrib,show (4:ℝ)*B=2*B+2*B by ring]
    exact add_le_add (paid T).1 (paid T).2
  have sum : (∑ m ∈ S, (cost m+cost (-m))) ≤ 8*B := by
    have other := price (S.map inv)
    rw [Finset.sum_map] at other
    rw [Finset.sum_add_distrib,show (8:ℝ)*B=4*B+4*B by ring]
    exact add_le_add (price S) other
  refine le_trans (Finset.sum_le_sum ?_) sum
  intro m _
  let re := -(F.1 m-P.1 m) - (F.1 (-m)-P.1 (-m))
  let im := -(F.2 m-P.2 m) + (F.2 (-m)-P.2 (-m))
  have real : |re| ≤ |F.1 m-P.1 m| + |F.1 (-m)-P.1 (-m)| := by
    unfold re
    exact (abs_sub ..).trans_eq (by rw [abs_neg])
  have imag : |im| ≤ |F.2 m-P.2 m| + |F.2 (-m)-P.2 (-m)| := by
    unfold im
    exact (abs_add_le ..).trans_eq (by rw [abs_neg])
  have same : foldedIntegerSource (-F) m-foldedIntegerSource (-P) m =
      (re:ℂ) - Complex.I*(im:ℂ) := by
    simp [foldedIntegerSource,re,im] <;> ring
  rw [same]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (add_le_add real imag).trans_eq (by unfold cost; ring)

#print axioms owner_folded_variation

theorem owner_variation_gate (n stage : ℕ) (extra : ℝ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
    let B := (criticalDim n:ℝ)*h^(blockExponent stage/16384)
    8*B ≤ h^(blockExponent stage/32768) ∧
      extra*(8*B) ≤ h^(blockExponent stage/32768) := by
  let e := blockExponent stage
  let fee := max 1 extra * (8*(criticalDim n:ℝ))
  have ep : 0 < e := blockExponent_pos _
  have down : Tendsto (fun h : ℝ => fee * h^(e/32768)) (𝓝[>] 0) (𝓝 0) := by
    have pos : 0 < e/32768 := by positivity
    have rise : Tendsto (fun h : ℝ => h^(e/32768)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,Real.zero_rpow pos.ne'] using
        (Real.continuous_rpow_const pos.le).continuousAt.continuousWithinAt
          (x:=(0:ℝ)) (s:=Ioi 0)
    simpa using rise.const_mul fee
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp (down.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨⟨g/2,half_pos pg⟩,?_⟩
  intro h hp room B
  have charge : fee*h^(e/32768) ≤ 1 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact room.trans_lt (half_lt_self pg)
  have paid : max 1 extra * (8*B) ≤ h^(e/32768) := by
    calc
      _ = fee*h^(e/32768)*h^(e/32768) := by
        rw [mul_assoc fee,← Real.rpow_add hp,show e/32768+e/32768=e/16384 by ring]
        unfold fee B e
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) charge
  have hn : 0 ≤ 8*B := by unfold B; positivity
  exact ⟨(le_mul_of_one_le_left hn (le_max_left ..)).trans paid,
    (mul_le_mul_of_nonneg_right (le_max_right ..) hn).trans paid⟩

#print axioms owner_variation_gate
end CriticalEmbedding.Feedback.PhysicalBand

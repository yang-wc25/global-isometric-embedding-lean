import CriticalEmbedding.Feedback.MaterialExecutedWidth
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# Transport error on the attained smoothing buffer

Use the gain on the last actual edge, including a repeated edge.
Half its exponent pays a growing carrier frequency. The other half
pays any fixed numerical factor at the requested error tolerance.
The choice of amplitude does not depend on the eventual observation.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

local notation "Pos" => {a : ℝ // 0 < a}

/-- The scale chosen before the late packet and the observation. -/
def measuredTransportCap (r : ℕ) (cost : ℝ≥0) (target : Pos) : ℝ :=
  fixedSourceThreshold (256*(cost:ℝ)) (blockExponent r/1280) target

theorem measuredTransportCap_pos (r : ℕ) (cost : ℝ≥0) (target : Pos) :
    0 < measuredTransportCap r cost target :=
  (fixedSourceThreshold_spec (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) cost.property)
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1280)) target.property).1

private theorem transport_scalar_charge {a e b d w m K : ℝ}
    (pos : 0 < a) (small : a ≤ 1) (he : 0 < e) (hb : 0 < b)
    (buffer : d/128 ≤ a^(e/640)*b) (fit : w ≤ d)
    (nn : 0 ≤ K) (speed : |m| ≤ a^(-(e/1280))) :
    (w/b)*(1+|m|)*K ≤ a^(e/1280)*(256*K) := by
  let x := a^(e/1280)
  have hx := Real.rpow_pos_of_pos pos (e/1280)
  have unit : x ≤ 1 :=
    Real.rpow_le_one pos.le small (div_nonneg he.le (by norm_num))
  have price : (1+|m|)*x ≤ 2 := by
    rw [Real.rpow_neg pos.le] at speed
    have bound : |m| * x ≤ 1 := (mul_le_mul_of_nonneg_right speed hx.le).trans_eq
      (inv_mul_cancel₀ hx.ne')
    rw [add_mul,one_mul]
    exact (add_le_add unit bound).trans_eq (by norm_num)
  have split : a^(e/640) = x*x := by
    dsimp only [x]
    rw [← Real.rpow_add pos]
    exact congrArg (fun y : ℝ ↦ a^y) (by ring)
  have paid : w/b ≤ x*x*128 := by
    rw [split] at buffer
    apply (div_le_iff₀ hb).mpr
    exact fit.trans (((div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mp buffer).trans_eq
      (by ring))
  calc
    _ ≤ (x*x*128)*(1+|m|)*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paid (by positivity)) nn
    _ = (x*(128*K))*((1+|m|)*x) := by ring
    _ ≤ (x*(128*K))*2 := mul_le_mul_of_nonneg_left price
      (mul_nonneg hx.le (mul_nonneg (by norm_num) nn))
    _ = x*(256*K) := by ring

variable {n t r : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ guard : ℝ} {β cap : ℕ → ℝ}
  {prev p : PhysicalIterationState (n:=n) (M:=M)}

/-- Charge every subflight and every signed carrier in the purchased
band on the real step. The width in the denominator is the actual
smoothing buffer of its successor. -/
theorem PhysicalFiniteStep.measured_transport_decay
    (edge : PhysicalFiniteStep ag c s hs blocks g Fstar σ β cap guard t prev p)
    (index : r = t ∨ r = t+1) (fine : 2*β t ≤ blockExponent t/4096)
    (exp : (blocks r).ε = blockExponent r/2048)
    (cost : ℝ≥0) (target : Pos)
    (admitted : p.amplitude ≤ measuredTransportCap r cost target) :
    let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
    let b := p.width*p.amplitude^(blocks r).ε
    ∀ w : Pos, (w:ℝ) ≤ d → ∀ m : ℝ,
      |m| ≤ p.amplitude^(-(blockExponent r/1280)) →
      ((w:ℝ)/b)*(1+|m|)*(cost:ℝ) ≤ (target:ℝ) := by
  intro d b w fit m speed
  have actual := edge.executed_radial_width index fine exp
  have positive : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hc : 0 ≤ 256*(cost:ℝ) := mul_nonneg (by norm_num) cost.property
  have amount := fixedSourceThreshold_spec hc
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1280)) target.property
  refine (transport_scalar_charge p.positive p.small.le (blockExponent_pos r) positive
    actual.2.1 fit cost.property speed).trans ?_
  have paid := amount.2.2 p.amplitude 1 p.positive admitted zero_lt_one
    le_rfl 1 le_rfl (256*(cost:ℝ)) hc le_rfl
  rw [one_mul,pow_one] at paid
  exact paid

#print axioms measuredTransportCap_pos
#print axioms PhysicalFiniteStep.measured_transport_decay
end CriticalEmbedding.Convergence
end

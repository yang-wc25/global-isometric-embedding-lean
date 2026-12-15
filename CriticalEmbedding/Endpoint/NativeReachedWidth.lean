import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Incoming widths of reached positive blocks

A state at a positive block has a last physical edge. Its exponent comes
from that edge, whether it stayed at the current block or exited the
preceding one. This yields a width bound from the current amplitude alone.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v

variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

local notation "State" => PhysicalIterationState (n:=n) (M:=M)

variable {A : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1} {b : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
  {σ guard : ℝ} {β cap : ℕ → ℝ}
  {record : ℕ → PhysicalIterationState (n:=n) (M:=M) → PhysicalIterationState (n:=n) (M:=M) → Prop}
  {start p : PhysicalIterationState (n:=n) (M:=M)} {r : ℕ}

/-- The last operation fixes a lower bound on the incoming exponent.
Only the initial constructor is excluded by the positive block index. -/
theorem LocalCorrectionSystem.Reached.incoming_exponent_floor
    (path : (finiteExitSystem A c s hs b g F σ β cap guard).Reached record start r p)
    (nonneg : ∀ k, 0 ≤ β k) (positive : 0 < r) :
    blockExponent r / (65/32:ℝ) ≤ p.incomingExponent := by
  have last (k : ℕ) (x y : State)
      (edge : PhysicalFiniteStep A c s hs b g F σ β cap guard k x y) :
      blockExponent k / (65/32:ℝ) ≤ y.incomingExponent ∧
      blockExponent (k+1) / (65/32:ℝ) ≤ y.incomingExponent := by
    rw [edge.exponent,blockExponent_succ]
    constructor <;> linarith only [blockExponent_pos k,nonneg k]
  cases path with
  | initial => exact (Nat.lt_irrefl _ positive).elim
  | step _ raw _ => exact (last _ _ _ raw).1
  | exit _ raw _ _ _ => exact (last _ _ _ raw).2

/-- Use the smallness of this same state's amplitude. -/
theorem LocalCorrectionSystem.Reached.width_le_power
    (path : (finiteExitSystem A c s hs b g F σ β cap guard).Reached record start r p)
    (nonneg : ∀ k, 0 ≤ β k) (positive : 0 < r) :
    p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    (path.incoming_exponent_floor nonneg positive)

/-- A width chosen for this block before seeing its failing state can
be charged to its analytic allowance. Both the incoming width and the
actual smoothing radius of the physical pair then fit. -/
theorem LocalCorrectionSystem.Reached.width_le_of_budget
    (path : (finiteExitSystem A c s hs b g F σ β cap guard).Reached record start r p)
    (nonneg : ∀ k, 0 ≤ β k) (positive : 0 < r)
    {limit : ℝ} (paid : 0 < limit)
    (small : p.amplitude ≤ limit ^ ((blockExponent r / (65/32:ℝ))⁻¹)) :
    p.width ≤ limit ∧ p.width * p.amplitude ^ (b r).ε ≤ limit := by
  have power : 0 < blockExponent r / (65/32:ℝ) := div_pos (blockExponent_pos r) (by norm_num)
  have inside := (path.width_le_power nonneg positive).trans
    (Real.rpow_le_rpow p.positive.le small power.le)
  rw [Real.rpow_inv_rpow paid.le power.ne'] at inside
  exact ⟨inside,(mul_le_of_le_one_right p.width_pos.le
    (Real.rpow_le_one p.positive.le p.small.le (b r).ε_pos.le)).trans inside⟩

#print axioms LocalCorrectionSystem.Reached.incoming_exponent_floor
#print axioms LocalCorrectionSystem.Reached.width_le_power
#print axioms LocalCorrectionSystem.Reached.width_le_of_budget

end CriticalEmbedding.Endpoint
end

import CriticalEmbedding.Feedback.PhysicalOwnerGeometric
import CriticalEmbedding.Feedback.PhysicalOwnerSeparation

/-! In the actual total, include all cross terms between different
bands as well as between different locations within a band. Neither
the gate nor the bound depends on the layer cardinalities. -/
noncomputable section
open Set Function Metric Filter Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical InnerProductSpace Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_total_cross (stage : ℕ) :
    ∃ gate : Pos, ∀ {levels : ℕ} (family : Fin levels → PhysicalBand n M) (h : ℝ),
    0 < h → h ≤ (gate:ℝ) →
    ∀ (ob : OpenPartialHomeomorph M X) (z : X) (K : Submodule ℝ Y) (limit : ℝ),
    let vel := fun (e : X) (f : M → Y) => fderiv ℝ (f ∘ (ob.symm : X → M)) z e
    (∀ e : X, ‖e‖ ≤ 1 → ∀ t, ∀ a b : Fin (family t).count → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      let v := fun j => a j • vel e ((family t).primary.realPosition j) +
        b j • vel e ((family t).primary.imagPosition j)
      |∑ i, ∑ j, (inner ℝ (v i) (v j) -
        inner ℝ (K.starProjection (v i)) (K.starProjection (v j)))| ≤ h^(blockExponent stage/8192)) →
    let s := fun t : Fin levels => (h^(blockExponent stage/4096))^t.val
    let U := total family s
    ∀ (e e' : X), ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 →
    ∀ a b a' b' : Fin U.weight.count → ℝ,
      (∀ j, |a j| ≤ limit) → (∀ j, |b j| ≤ limit) →
      (∀ j, |a' j| ≤ limit) → (∀ j, |b' j| ≤ limit) →
    let term := fun (dx : X) (p q : Fin U.weight.count → ℝ) j =>
      p j • vel dx (U.weight.realField j) + q j • vel dx (U.weight.imagField j)
    let v := term e a b
    let w := term e' a' b'
    let loss := fun i j => inner ℝ (v i) (w j)-inner ℝ (K.starProjection (v i)) (K.starProjection (w j))
    let bound := h^(blockExponent stage/16384)
    |∑ i, ∑ j, loss i j| ≤ bound ∧
    (∑ i, |loss i i|) ≤ bound ∧ |∑ i, ∑ j ∈ Finset.univ.erase i, loss i j| ≤ bound := by
  have ep : 0 < blockExponent stage := blockExponent_pos _
  have pos : 0 < blockExponent stage/16384 := by positivity
  have rise : Tendsto (fun h : ℝ => h^(blockExponent stage/16384)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow pos.ne'] using
      (Real.continuous_rpow_const pos.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp
    (rise.eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))
  refine ⟨⟨g/2,half_pos pg⟩,?_⟩
  intro levels family h hp room ob z K limit vel paid s U e e' he he' a b a' b' ha hb
    ha' hb' term v w loss bound
  have gn : 0 ≤ bound := Real.rpow_nonneg hp.le _
  have enough : bound ≤ 1/8 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact room.trans_lt (half_lt_self pg)
  have sq : bound^2 = h^(blockExponent stage/8192) := by
    unfold bound
    rw [pow_two,← Real.rpow_add hp,show blockExponent stage/16384+
      blockExponent stage/16384=blockExponent stage/8192 by ring]
  have small : h^(blockExponent stage/8192) ≤ 1/2 := by
    rw [← sq]
    nlinarith only [mul_le_mul_of_nonneg_right enough gn,enough]
  have left := owner_geometric_direction (stage:=stage) family ob z e K hp limit (paid e he)
    small a b ha hb
  have right := owner_geometric_direction (stage:=stage) family ob z e' K hp limit (paid e' he')
    small a' b' ha' hb'
  have both := owner_cross_separation K v w (2*bound) left right
  have double : 2*(2*bound)^2 ≤ bound := by
    nlinarith only [mul_le_mul_of_nonneg_right enough gn]
  have one : (2*bound)^2 ≤ bound := by linarith only [double,gn]
  have full : |∑ i, ∑ j, loss i j| ≤ (2*bound)^2 := both.1
  have diag : (∑ i, |loss i i|) ≤ (2*bound)^2 := both.2.1
  refine ⟨full.trans one,diag.trans one,le_trans ?_ double⟩
  have split : (∑ i, ∑ j ∈ Finset.univ.erase i, loss i j) =
      (∑ i, ∑ j, loss i j) - ∑ i, loss i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ (loss i) (Finset.mem_univ i))
  rw [split,two_mul]
  exact (abs_sub ..).trans (add_le_add full ((Finset.abs_sum_le_sum_abs ..).trans diag))

#print axioms owner_total_cross
end CriticalEmbedding.Feedback.PhysicalBand

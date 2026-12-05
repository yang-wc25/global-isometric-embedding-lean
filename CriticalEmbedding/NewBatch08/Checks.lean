import CriticalEmbedding.NewBatch08.PacketWeights
import CriticalEmbedding.NewBatch08.PacketShellSum
import CriticalEmbedding.NewBatch08.PacketShellPairSum
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.NewBatch08.NativePacketFamily
import CriticalEmbedding.NewBatch08.SchwartzPacketJets
import CriticalEmbedding.NewBatch08.ComplexNeutralPair
import CriticalEmbedding.NewBatch08.NeutralPacketJets
import CriticalEmbedding.NewBatch08.FiniteSchwartzOverlap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.NormNum

/-! Independent consumers of the equal-width packet inequalities. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate

namespace CriticalEmbedding.NewBatch08

section Star
variable {E : Type*} [NormedAddCommGroup E]

-- Two edges meet the same center. Evaluate the actual finite-graph estimate.
example {d : ℝ} (hd : 0 < d) (x c : E) (leaf : Bool → E) :
    packetWeight d c (leaf true) * packetWeight d c (leaf false) ≤
      packetWeight d x c ^ 2 * (packetWeight d x (leaf true) * packetWeight d x (leaf false)) := by
  let center : Option Bool → E := fun v => v.elim c leaf
  have h := packetWeight_graph_reserve hd x center Finset.univ
    (fun _ : Bool => (none : Option Bool)) some (fun _ => 0) (fun _ => 1)
  have htrue : (Finset.filter (fun b : Bool => b = true) ({true, false} : Finset Bool)).card = 1 := by decide
  have hfalse : (Finset.filter (fun b : Bool => b = false) ({true, false} : Finset Bool)).card = 1 := by decide
  simpa [Fintype.prod_option, Fintype.prod_bool, Fintype.univ_bool, packetEndpointLoad, center, htrue, hfalse] using h

-- With only one center reserve this very graph would give the false inequality 9 ≤ 3.
example :
    packetWeight 1 (0 : ℝ) 2 * packetWeight 1 (0 : ℝ) 0 * packetWeight 1 (0 : ℝ) 0 <
      packetWeight 1 (2 : ℝ) 0 * packetWeight 1 (2 : ℝ) 0 := by
  norm_num [packetWeight, Real.norm_eq_abs]

end Star

section SchwartzFamilies
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- Consume W2, W3 and W4 with actual Schwartz inputs, independent centers
-- and arbitrary finite families. All interaction prices are computed from
-- the profiles, including interactions between different packet labels.
example {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {d : ℝ} (hd : 0 < d) (p : ι → E) (q : κ → E) (f : ι → 𝓢(E, V)) (g : κ → 𝓢(E, V))
    (x : E) (K L k : ℕ) :
    d^k * ‖iteratedFDeriv ℝ k (fun y =>
      ⟪∑ i ∈ S, centeredProfile d (p i) (f i) y,
       ∑ j ∈ T, centeredProfile d (q j) (g j) y⟫) x‖ ≤
      (2:ℝ)^k * ∑ i ∈ S, ∑ j ∈ T,
        (schwartzPacketPrice (K+L) k (f i) * schwartzPacketPrice L k (g j)) /
        (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) := by
  have h := separated_inner_sums_jet_le S T uniqueDiffOn_univ (Set.mem_univ x)
    (fun i => centeredProfile d (p i) (f i)) (fun j => centeredProfile d (q j) (g j))
    (fun i _ => (centeredProfile_contDiff d (p i) (f i) k).contDiffOn)
    (fun j _ => (centeredProfile_contDiff d (q j) (g j) k).contDiffOn)
    hd hd.le p q K L
    (fun i => schwartzPacketPrice (K+L) k (f i)) (fun j => schwartzPacketPrice L k (g j))
    (fun i _ r hr => by simpa only [iteratedFDerivWithin_univ] using
      centeredProfile_jet_le hd (p i) x (f i) (K+L) k r hr)
    (fun j _ r hr => by simpa only [iteratedFDerivWithin_univ] using
      centeredProfile_jet_le hd (q j) x (g j) L k r hr)
  simpa only [iteratedFDerivWithin_univ] using h

end SchwartzFamilies

section NeutralConsumer
variable {ι : Type*} [Fintype ι]

-- The carrier jumps at the evaluation point. Exact cancellation on the
-- entire buffer recovers the smooth neutral component even in this case.
example {d : ℝ} (hd : 0 < d) (p q : ℝ)
    (f g : 𝓢(ℝ, EuclideanSpace ℂ ι)) (K L k : ℕ) :
    (packetWeight d p q ^ L * packetWeight d 0 p ^ K) *
      (d^k * ‖iteratedFDeriv ℝ k (fun y =>
        carrierPairWithoutDouble (if y = 0 then 1 else Complex.I)
          (centeredProfile d p f y) (centeredProfile d q g y)) 0‖) ≤
      (2^k * (schwartzPacketPrice (K+L) k f * schwartzPacketPrice L k g)) / 2 := by
  have hunit (y : ℝ) (_ : y ∈ (Set.univ : Set ℝ)) :
      ‖(if y = 0 then (1 : ℂ) else Complex.I)‖ = 1 := by
    split <;> simp
  simpa only [iteratedFDerivWithin_univ] using
    separated_neutral_packet_jet_le hd isOpen_univ (Set.mem_univ (0 : ℝ)) p q
      (fun y => if y = 0 then 1 else Complex.I) hunit f g K L k

end NeutralConsumer

-- At carrier i and unit amplitudes the neutral contribution is positive
-- even though the real velocity vanishes. The doubled contribution cancels it.
example :
    (Complex.I * (1 : ℂ)).re = 0 ∧
    (conj (1 : ℂ) * 1).re / 2 = 1 / 2 ∧
    (Complex.I^2 * (1 * 1 : ℂ)).re / 2 = -(1 / 2 : ℝ) := by
  norm_num

#print axioms one_le_packetWeight
#print axioms packetWeight_pos
#print axioms packetWeight_comm
#print axioms packetWeight_self
#print axioms packetWeight_triangle
#print axioms packetWeight_reserve
#print axioms packetWeight_graph_reserve
#print axioms packetWeight_shell_sum_le
#print axioms packetWeight_shell_sum_le_twice
#print axioms packetWeight_shell_pair_sum_le
#print axioms separated_inner_jet_le
#print axioms separated_nativeMetricPairOn_jet_le
#print axioms separated_nativeMetricCrossOn_jet_le
#print axioms weighted_finset_sum_jet_le
#print axioms inner_finset_sums_eq
#print axioms separated_pair_family_jet_le
#print axioms separated_inner_sums_jet_le
#print axioms nativeVelocityOn_finset_sum
#print axioms nativeMetricPairOn_finset_sums
#print axioms separated_nativeMetric_sums_jet_le
#print axioms schwartz_metric_sums_jet_le_of_shell_counts
#print axioms centeredProfile_contDiff
#print axioms centeredProfile_weighted_jet_eq
#print axioms centeredProfile_jet_le
#print axioms separated_schwartz_inner_jet_le
#print axioms centeredPosition_velocity_jet_le
#print axioms separated_schwartz_metric_pair_jet_le
#print axioms separated_schwartz_metric_cross_jet_le
#print axioms realCarrier_pair_component
#print axioms realCarrier_inner_split
#print axioms realCarrier_inner_jet_split
#print axioms hermitianReal_eq_inner
#print axioms carrierPairWithoutDouble_eq_half
#print axioms separated_hermitian_packet_jet_le
#print axioms separated_neutral_packet_jet_le

-- Data constructors are queried separately from the proved statements.
#print axioms packetWeight
#print axioms packetEndpointLoad
#print axioms schwartzPacketPrice
#print axioms centeredProfile
#print axioms centeredPosition
#print axioms realCarrierSlots
#print axioms hermitianReal
#print axioms carrierPairWithoutDouble

end CriticalEmbedding.NewBatch08

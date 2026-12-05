import CriticalEmbedding.NewBatch08.NativePacketFamily
import CriticalEmbedding.NewBatch08.SchwartzPacketJets
import CriticalEmbedding.NewBatch08.PacketShellPairSum

/-! # Uniform complete metric estimates from actual Schwartz positions

The finite families below are literal positions. Their complete metric is
differentiated, including every ordered cross term. Normalized cardinal
counts in shells give a bound independent of the largest occupied shell.
No packet solver or geometric center-counting producer is assumed to have
been proved by this theorem.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ContDiff SchwartzMap RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Explicit finite seminorm ceilings and actual shell counts control the
complete native metric of the same two finite position sums at every fixed
derivative grade. The two nonnegative normalization masses remain visible. -/
theorem schwartz_metric_sums_jet_le_of_shell_counts {d : ℝ} (hd : 0 < d)
    (x u v : E) (p : ι → E) (q : κ → E) (S : Finset ι) (T : Finset κ)
    (f : ι → 𝓢(E, V)) (g : κ → 𝓢(E, V))
    (shellA : ι → ℕ) (shellB : ι → κ → ℕ)
    (n K L k : ℕ) (hnK : n < K) (hnL : n < L)
    {α β M_A M_B A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hM_A : 0 ≤ M_A) (hM_B : 0 ≤ M_B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpriceA : ∀ i ∈ S, schwartzPacketPrice (K+L) (k+1) (f i) ≤ A)
    (hpriceB : ∀ j ∈ T, schwartzPacketPrice L (k+1) (g j) ≤ B)
    (hwA : ∀ i ∈ S, (2 : ℝ)^shellA i ≤ packetWeight d x (p i))
    (hcA : ∀ j : ℕ, α * ((S.filter (fun i => shellA i = j)).card : ℝ) ≤ M_A * ((2 : ℝ)^n)^j)
    (hwB : ∀ i ∈ S, ∀ j ∈ T, (2 : ℝ)^shellB i j ≤ packetWeight d (p i) (q j))
    (hcB : ∀ i ∈ S, ∀ j : ℕ,
      β * ((T.filter (fun a => shellB i a = j)).card : ℝ) ≤ M_B * ((2 : ℝ)^n)^j) :
    (α * β) * (d^k * ‖iteratedFDeriv ℝ k
      (nativeMetricPairOn Set.univ
        (fun y => ∑ i ∈ S, centeredPosition d (p i) (f i) y)
        (fun y => ∑ j ∈ T, centeredPosition d (q j) (g j) y) u v) x‖) ≤
      4 * (2:ℝ)^k * (A*B) * (‖u‖*‖v‖) * M_A * M_B := by
  have hsmooth (z : E) (φ : 𝓢(E, V)) :
      ContDiffOn ℝ ((k : ℕ∞ω)+1) (centeredPosition d z φ) Set.univ := by
    change ContDiffOn ℝ ((k : ℕ∞ω)+1) (fun y => d • centeredProfile d z φ y) Set.univ
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((centeredProfile_contDiff d z φ (k+1)).const_smul d).contDiffOn (s := Set.univ)
  have hraw := separated_nativeMetric_sums_jet_le S T isOpen_univ (Set.mem_univ x)
    (fun i => centeredPosition d (p i) (f i)) (fun j => centeredPosition d (q j) (g j))
    (fun i _ => hsmooth (p i) (f i)) (fun j _ => hsmooth (q j) (g j))
    u v hd hd.le p q K L (fun _ => A) (fun _ => B)
    (fun i hi r hr => by
      simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
        (centeredPosition_velocity_jet_le hd (p i) x (f i) (K+L) k r hr).trans (hpriceA i hi))
    (fun j hj r hr => by
      simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
        (centeredPosition_velocity_jet_le hd (q j) x (g j) L k r hr).trans (hpriceB j hj))
  let C := (2:ℝ)^k * (A*B) * (‖u‖*‖v‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : (∑ i ∈ S, ∑ j ∈ T,
      C / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K)) =
      C * ∑ i ∈ S, ∑ j ∈ T,
        1 / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) := by
    simp only [div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  change _ ≤ ∑ i ∈ S, ∑ j ∈ T,
    C / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) at hraw
  rw [hsum] at hraw
  have htotal := mul_le_mul_of_nonneg_left hraw (mul_nonneg hα hβ)
  have hcounts := packetWeight_shell_pair_sum_le hd x p q S T shellA shellB
    n K L hnK hnL hα hβ hM_A hM_B hwA hcA hwB hcB
  calc
    _ ≤ (α*β) * (C * ∑ i ∈ S, ∑ j ∈ T,
        1 / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K)) := by
      simpa only [iteratedFDerivWithin_univ] using htotal
    _ = C * ((α*β) * ∑ i ∈ S, ∑ j ∈ T,
        1 / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K)) := by ring
    _ ≤ C * (4*M_A*M_B) := mul_le_mul_of_nonneg_left hcounts hC
    _ = _ := by dsimp [C]; ring

#print axioms schwartz_metric_sums_jet_le_of_shell_counts

end CriticalEmbedding.NewBatch08

import CriticalEmbedding.NewBatch08.ObservationMultiplierJets
import CriticalEmbedding.NewBatch08.NativePacketFamily
import CriticalEmbedding.NewBatch08.PacketShellPairSum

/-! # Complete finite metrics of observation-dependent packet multipliers

The native metric belongs to the two actual finite position sums. Every
ordered interaction is retained, and each scalar derivative is paid by the
existing observation-multiplier velocity estimate. The shell corollary keeps
both independent normalization masses.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ContDiff SchwartzMap RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem observationPosition_contDiffOn {O : Set E} {k : ℕ}
    (d : ℝ) (p : E) (a : E → ℝ) (f : 𝓢(E, V))
    (ha : ContDiffOn ℝ (k+1 : ℕ) a O) :
    ContDiffOn ℝ ((k : ℕ∞ω)+1) (observationPosition d p a f) O := by
  change ContDiffOn ℝ ((k : ℕ∞ω)+1)
    (fun y ↦ a y • (d • centeredProfile d p f y)) O
  simpa only [Nat.cast_add, Nat.cast_one] using
    ha.fun_smul (((centeredProfile_contDiff d p f (k+1)).const_smul d).contDiffOn (s := O))

/-- The complete native metric derivative of the two literal finite
position sums, with the actual profile price at each selected label. -/
theorem observation_metric_sums_jet_le (S : Finset ι) (T : Finset κ)
    {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (p : ι → E) (q : κ → E) (a : ι → E → ℝ) (b : κ → E → ℝ)
    (f : ι → 𝓢(E, V)) (g : κ → 𝓢(E, V))
    (K L k : ℕ) (A : ι → ℝ) (B : κ → ℝ) (u v : E)
    (ha : ∀ i ∈ S, ContDiffOn ℝ (k+1 : ℕ) (a i) O)
    (hb : ∀ j ∈ T, ContDiffOn ℝ (k+1 : ℕ) (b j) O)
    (hA : ∀ i ∈ S, ∀ r ≤ k+1, ell^r * ‖iteratedFDeriv ℝ r (a i) x‖ ≤ A i)
    (hB : ∀ j ∈ T, ∀ r ≤ k+1, ell^r * ‖iteratedFDeriv ℝ r (b j) x‖ ≤ B j) :
    d^k * ‖iteratedFDerivWithin ℝ k
      (nativeMetricPairOn O
        (fun y ↦ ∑ i ∈ S, observationPosition d (p i) (a i) (f i) y)
        (fun y ↦ ∑ j ∈ T, observationPosition d (q j) (b j) (g j) y) u v) O x‖ ≤
      ∑ i ∈ S, ∑ j ∈ T,
        ((2 : ℝ)^k *
          ((2^(k+1) * A i * schwartzPacketPrice (K+L) (k+1) (f i)) *
           (2^(k+1) * B j * schwartzPacketPrice L (k+1) (g j))) * (‖u‖*‖v‖)) /
          (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) := by
  exact separated_nativeMetric_sums_jet_le S T hO hx
    (fun i ↦ observationPosition d (p i) (a i) (f i))
    (fun j ↦ observationPosition d (q j) (b j) (g j))
    (fun i hi ↦ observationPosition_contDiffOn d (p i) (a i) (f i) (ha i hi))
    (fun j hj ↦ observationPosition_contDiffOn d (q j) (b j) (g j) (hb j hj))
    u v hd hd.le p q K L
    (fun i ↦ 2^(k+1) * A i * schwartzPacketPrice (K+L) (k+1) (f i))
    (fun j ↦ 2^(k+1) * B j * schwartzPacketPrice L (k+1) (g j))
    (fun i hi r hr ↦ observationMultiplier_velocityWithin_jet_le hO hx hd hdell
      (p i) (a i) (f i) (K+L) k (ha i hi) (hA i hi) r hr)
    (fun j hj r hr ↦ observationMultiplier_velocityWithin_jet_le hO hx hd hdell
      (q j) (b j) (g j) L k (hb j hj) (hB j hj) r hr)

/-- Uniform scalar/profile tables and two actual normalized shell counts
bound the complete finite metric on the same open observation buffer. -/
theorem observation_metric_sums_jet_le_of_shell_counts (S : Finset ι) (T : Finset κ)
    {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (p : ι → E) (q : κ → E) (a : ι → E → ℝ) (b : κ → E → ℝ)
    (f : ι → 𝓢(E, V)) (g : κ → 𝓢(E, V)) (u v : E)
    (shellA : ι → ℕ) (shellB : ι → κ → ℕ)
    (n K L k : ℕ) (hnK : n < K) (hnL : n < L)
    {α β M_A M_B A B P Q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hM_A : 0 ≤ M_A) (hM_B : 0 ≤ M_B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ha : ∀ i ∈ S, ContDiffOn ℝ (k+1 : ℕ) (a i) O)
    (hb : ∀ j ∈ T, ContDiffOn ℝ (k+1 : ℕ) (b j) O)
    (hslowA : ∀ i ∈ S, ∀ r ≤ k+1, ell^r * ‖iteratedFDeriv ℝ r (a i) x‖ ≤ A)
    (hslowB : ∀ j ∈ T, ∀ r ≤ k+1, ell^r * ‖iteratedFDeriv ℝ r (b j) x‖ ≤ B)
    (hpriceA : ∀ i ∈ S, schwartzPacketPrice (K+L) (k+1) (f i) ≤ P)
    (hpriceB : ∀ j ∈ T, schwartzPacketPrice L (k+1) (g j) ≤ Q)
    (hwA : ∀ i ∈ S, (2 : ℝ)^shellA i ≤ packetWeight d x (p i))
    (hcA : ∀ j : ℕ,
      α * ((S.filter (fun i ↦ shellA i = j)).card : ℝ) ≤ M_A * ((2 : ℝ)^n)^j)
    (hwB : ∀ i ∈ S, ∀ j ∈ T, (2 : ℝ)^shellB i j ≤ packetWeight d (p i) (q j))
    (hcB : ∀ i ∈ S, ∀ j : ℕ,
      β * ((T.filter (fun a ↦ shellB i a = j)).card : ℝ) ≤ M_B * ((2 : ℝ)^n)^j) :
    (α*β) * (d^k * ‖iteratedFDerivWithin ℝ k
      (nativeMetricPairOn O
        (fun y ↦ ∑ i ∈ S, observationPosition d (p i) (a i) (f i) y)
        (fun y ↦ ∑ j ∈ T, observationPosition d (q j) (b j) (g j) y) u v) O x‖) ≤
      4 * (2 : ℝ)^k * ((2^(k+1)*A*P) * (2^(k+1)*B*Q)) * (‖u‖*‖v‖) * M_A * M_B := by
  have hraw := separated_nativeMetric_sums_jet_le S T hO hx
    (fun i ↦ observationPosition d (p i) (a i) (f i))
    (fun j ↦ observationPosition d (q j) (b j) (g j))
    (fun i hi ↦ observationPosition_contDiffOn d (p i) (a i) (f i) (ha i hi))
    (fun j hj ↦ observationPosition_contDiffOn d (q j) (b j) (g j) (hb j hj))
    u v hd hd.le p q K L (fun _ ↦ 2^(k+1)*A*P) (fun _ ↦ 2^(k+1)*B*Q)
    (fun i hi r hr ↦
      (observationMultiplier_velocityWithin_jet_le hO hx hd hdell
        (p i) (a i) (f i) (K+L) k (ha i hi) (hslowA i hi) r hr).trans
          (mul_le_mul_of_nonneg_left (hpriceA i hi) (by positivity)))
    (fun j hj r hr ↦
      (observationMultiplier_velocityWithin_jet_le hO hx hd hdell
        (q j) (b j) (g j) L k (hb j hj) (hslowB j hj) r hr).trans
          (mul_le_mul_of_nonneg_left (hpriceB j hj) (by positivity)))
  let C := (2 : ℝ)^k * ((2^(k+1)*A*P) * (2^(k+1)*B*Q)) * (‖u‖*‖v‖)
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
        1 / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K)) := htotal
    _ = C * ((α*β) * ∑ i ∈ S, ∑ j ∈ T,
        1 / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K)) := by ring
    _ ≤ C * (4*M_A*M_B) := mul_le_mul_of_nonneg_left hcounts hC
    _ = _ := by dsimp [C]; ring

#print axioms observation_metric_sums_jet_le
#print axioms observation_metric_sums_jet_le_of_shell_counts

end CriticalEmbedding.NewBatch08

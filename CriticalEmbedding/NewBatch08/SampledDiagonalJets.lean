import CriticalEmbedding.NewBatch08.SampledPacketPrices
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.NewBatch08.PacketShellSum

/-!
# The self-pair diagonal of a finite sampled packet family

The spatial mass from the square of the fixed coefficient at TeX 2982–2985
multiplies one sum over packet labels. The entries on this diagonal are the
real native pairings of the displayed positions at the observation point.
-/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single population estimate pays for the differentiated sum of sampled
self-pairs. Each summand is evaluated at its own fixed intensity and angular
weight. The shell population counts all labels in S, including distinct
angular strata at the same center. Both profile prices are taken through
position order k+1. -/
theorem sampled_metric_diagonal_jet_le_of_shell_counts {d : ℝ} (hd : 0 < d)
    (x u v : E) (p : ι → E) (S : Finset ι) (f : ι → 𝓢(E, V))
    (t angularWeight : ι → ℝ) (shell : ι → ℕ) (n K k : ℕ) (hnK : n < K)
    {mass M T W A B : ℝ} (hm : 0 ≤ mass) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ T) (hω : ∀ i ∈ S, 0 ≤ angularWeight i ∧ angularWeight i ≤ W)
    (hpriceK : ∀ i ∈ S, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ S, schwartzPacketPrice 0 (k+1) (f i) ≤ B)
    (hweight : ∀ i ∈ S, (2 : ℝ)^shell i ≤ packetWeight d x (p i))
    (hcount : ∀ j : ℕ, mass * ((S.filter (fun i ↦ shell i = j)).card : ℝ) ≤ M * ((2 : ℝ)^n)^j) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ S, nativeMetricPairOn Set.univ
        (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p i) (f i))
        (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p i) (f i)) u v y) x‖ ≤
      (2*M) * 2^k * (T*W) * (A*B) * (‖u‖*‖v‖) := by
  let P (i : ι) := sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p i) (f i)
  let H (i : ι) := nativeMetricPairOn Set.univ (P i) (P i) u v
  let C := (2:ℝ)^k * ((T*W)*(A*B)) * (‖u‖*‖v‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont (i : ι) : ContDiffWithinAt ℝ k (H i) Set.univ x := by
    have hP : ContDiffOn ℝ ((k : ℕ∞ω)+1) (P i) Set.univ := by
      let c := sampledPacketCoefficient mass (t i) (angularWeight i)
      change ContDiffOn ℝ _ (c • centeredPosition d (p i) (f i)) _
      rw [← centeredPosition_smul]
      change ContDiffOn ℝ _ (fun y ↦ d • centeredProfile d (p i) (c • f i) y) _
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((centeredProfile_contDiff d (p i) (c • f i) (k+1)).const_smul d).contDiffOn
          (s := Set.univ)
    have hDP : ContDiffOn ℝ k (fderivWithin ℝ (P i) Set.univ) Set.univ :=
      hP.fderivWithin uniqueDiffOn_univ le_rfl
    exact ((hDP.clm_apply (contDiffOn_const (c := u))).inner ℝ
      (hDP.clm_apply (contDiffOn_const (c := v)))) x (Set.mem_univ x)
  have hterm (i : ι) (hi : i ∈ S) :
      d^k * ‖iteratedFDeriv ℝ k (H i) x‖ ≤ (mass*C) / packetWeight d x (p i)^K := by
    let c := sampledPacketCoefficient mass (t i) (angularWeight i)
    let a := schwartzPacketPrice K (k+1) (f i)
    let b := schwartzPacketPrice 0 (k+1) (f i)
    have ha : 0 ≤ a := mul_nonneg (by positivity) (apply_nonneg _ _)
    have hb : 0 ≤ b := mul_nonneg (by positivity) (apply_nonneg _ _)
    have hboth : a*b ≤ A*B := mul_le_mul (hpriceK i hi) (hprice0 i hi) hb hA
    have hsample : t i * angularWeight i ≤ T*W := mul_le_mul (ht i hi).2 (hω i hi).2 (hω i hi).1 hT
    have h := separated_schwartz_metric_pair_jet_le hd (p i) (p i) x u v
      (c • f i) (c • f i) K 0 k
    have hraw : packetWeight d x (p i)^K * (d^k * ‖iteratedFDeriv ℝ k (H i) x‖) ≤
        (2:ℝ)^k * ((c*a)*(c*b)) * (‖u‖*‖v‖) := by
      simpa only [c, H, P, a, b, Nat.add_zero, pow_zero, one_mul, centeredPosition_smul,
        schwartzPacketPrice_sampled] using h
    have hc : c^2 = mass * t i * angularWeight i := sampledPacketCoefficient_sq hm (ht i hi).1 (hω i hi).1
    apply (le_div_iff₀ (pow_pos (packetWeight_pos hd x (p i)) K)).mpr
    rw [mul_comm]
    calc
      _ ≤ (2:ℝ)^k * ((c*a)*(c*b)) * (‖u‖*‖v‖) := hraw
      _ = mass * ((2:ℝ)^k * ((t i * angularWeight i)*(a*b)) * (‖u‖*‖v‖)) := by
        linear_combination (2:ℝ)^k * a * b * (‖u‖*‖v‖) * hc
      _ ≤ mass * C := by
        apply mul_le_mul_of_nonneg_left _ hm
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hsample hboth (mul_nonneg ha hb) (mul_nonneg hT hW)) (by positivity)
  have hsum := weighted_finset_sum_jet_le S uniqueDiffOn_univ (Set.mem_univ x) H
    (fun i _ ↦ hcont i) hd.le (fun i ↦ (mass*C) / packetWeight d x (p i)^K)
    (fun i hi ↦ by simpa only [iteratedFDerivWithin_univ] using hterm i hi)
  have hpop := packetWeight_shell_sum_le_twice hd x p S shell n K hnK hm hM hweight hcount
  calc
    _ ≤ ∑ i ∈ S, (mass*C) / packetWeight d x (p i)^K := by
      simpa only [iteratedFDerivWithin_univ, H, P] using hsum
    _ = C * (mass * ∑ i ∈ S, 1 / packetWeight d x (p i)^K) := by
      simp only [div_eq_mul_inv, one_mul, ← Finset.mul_sum]
      ring
    _ ≤ C * (2*M) := mul_le_mul_of_nonneg_left hpop hC
    _ = _ := by dsimp [C]; ring

#print axioms sampled_metric_diagonal_jet_le_of_shell_counts

end CriticalEmbedding.NewBatch08

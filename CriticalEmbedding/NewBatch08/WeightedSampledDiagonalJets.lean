import CriticalEmbedding.NewBatch08.SampledDiagonalJets

/-!
# Angular masses within a spatial bucket

TeX 2801–2826 distinguishes the spatial site of a chart and window from
its selected angular strata. A separate profile is allowed at every label.
We first differentiate the actual finite self-pair diagonal and then group
its scalar bounds using the angular weight assigned to each stratum.
-/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V ι κ : Type*} [NormedAddCommGroup E] [DecidableEq κ]

/-- The spatial count is performed once per bucket. The angular population
of a bucket is arbitrary under its total weight bound. Different buckets
can have equal physical centers. -/
theorem packetWeight_shell_sum_le_of_bucket_weights {d : ℝ} (hd : 0 < d)
    (x : E) (p : κ → E) (I : Finset ι) (J : Finset κ) (bucket : ι → κ)
    (hmap : ∀ i ∈ I, bucket i ∈ J) (angularWeight : ι → ℝ)
    (_hweight₀ : ∀ i ∈ I, 0 ≤ angularWeight i)
    (hfiber : ∀ b ∈ J, ∑ i ∈ I.filter (fun i ↦ bucket i = b), angularWeight i ≤ 1)
    (shell : κ → ℕ) (n K : ℕ) (hnK : n < K) {mass M : ℝ}
    (hm : 0 ≤ mass) (hM : 0 ≤ M)
    (hweight : ∀ b ∈ J, (2:ℝ)^shell b ≤ packetWeight d x (p b))
    (hcount : ∀ j : ℕ, mass * ((J.filter (fun b ↦ shell b = j)).card : ℝ) ≤ M * ((2:ℝ)^n)^j) :
    mass * (∑ i ∈ I, angularWeight i / packetWeight d x (p (bucket i))^K) ≤ 2*M := by
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := I) (t := J) (g := bucket) hmap
    (fun i ↦ angularWeight i / packetWeight d x (p (bucket i))^K)
  have hgroup : (∑ i ∈ I, angularWeight i / packetWeight d x (p (bucket i))^K) ≤
      ∑ b ∈ J, 1 / packetWeight d x (p b)^K := by
    rw [← hsplit]
    apply Finset.sum_le_sum
    intro b hb
    calc
      _ = (∑ i ∈ I.filter (fun i ↦ bucket i = b), angularWeight i) / packetWeight d x (p b)^K := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2])
      _ ≤ _ := div_le_div_of_nonneg_right (hfiber b hb) (pow_nonneg (packetWeight_pos hd x (p b)).le K)
  exact (mul_le_mul_of_nonneg_left hgroup hm).trans
    (packetWeight_shell_sum_le_twice hd x p J shell n K hnK hm hM hweight hcount)

variable [NormedSpace ℝ E]

/-- At each label the physical self-pair carries the actual fixed intensity
and angular weight. Summing the differentiated diagonal uses the total angular
weight in a bucket and one spatial shell count. -/
theorem sampled_metric_diagonal_jet_le_of_bucket_counts
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℝ} (hd : 0 < d)
    (x u v : E) (p : κ → E) (I : Finset ι) (J : Finset κ) (bucket : ι → κ)
    (hmap : ∀ i ∈ I, bucket i ∈ J) (f : ι → 𝓢(E, V)) (t angularWeight : ι → ℝ)
    (hweight₀ : ∀ i ∈ I, 0 ≤ angularWeight i)
    (hfiber : ∀ b ∈ J, ∑ i ∈ I.filter (fun i ↦ bucket i = b), angularWeight i ≤ 1)
    (shell : κ → ℕ) (n K k : ℕ) (hnK : n < K) {mass M T A B : ℝ}
    (hm : 0 ≤ mass) (hM : 0 ≤ M) (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ i ∈ I, 0 ≤ t i ∧ t i ≤ T)
    (hpriceK : ∀ i ∈ I, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ I, schwartzPacketPrice 0 (k+1) (f i) ≤ B)
    (hweight : ∀ b ∈ J, (2:ℝ)^shell b ≤ packetWeight d x (p b))
    (hcount : ∀ j : ℕ, mass * ((J.filter (fun b ↦ shell b = j)).card : ℝ) ≤ M * ((2:ℝ)^n)^j) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ I, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p (bucket i)) (f i))
      (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p (bucket i)) (f i))
      u v y) x‖ ≤ (2*M) * 2^k * T * (A*B) * (‖u‖*‖v‖) := by
  let G (i : ι) := nativeMetricPairOn Set.univ
    (centeredPosition d (p (bucket i)) (f i)) (centeredPosition d (p (bucket i)) (f i)) u v
  let F (i : ι) := (mass * t i * angularWeight i) • G i
  let C := (2:ℝ)^k * (A*B) * (‖u‖*‖v‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg (i : ι) : ContDiffOn ℝ k (G i) Set.univ := by
    have hP : ContDiffOn ℝ ((k : ℕ∞ω)+1) (centeredPosition d (p (bucket i)) (f i)) Set.univ := by
      change ContDiffOn ℝ _ (fun y ↦ d • centeredProfile d (p (bucket i)) (f i) y) _
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((centeredProfile_contDiff d (p (bucket i)) (f i) (k+1)).const_smul d).contDiffOn (s := Set.univ)
    have hD : ContDiffOn ℝ k (fderivWithin ℝ (centeredPosition d (p (bucket i)) (f i)) Set.univ)
        Set.univ := hP.fderivWithin uniqueDiffOn_univ le_rfl
    exact (hD.clm_apply (contDiffOn_const (c := u))).inner ℝ (hD.clm_apply (contDiffOn_const (c := v)))
  have hterm (i : ι) (hi : i ∈ I) :
      d^k * ‖iteratedFDeriv ℝ k (F i) x‖ ≤
        (T*C) * (mass * (angularWeight i / packetWeight d x (p (bucket i))^K)) := by
    let W := packetWeight d x (p (bucket i))^K
    have hW : 0 < W := pow_pos (packetWeight_pos hd x (p (bucket i))) _
    have hraw := separated_schwartz_metric_pair_jet_le hd (p (bucket i)) (p (bucket i)) x u v
      (f i) (f i) K 0 k
    have hb : 0 ≤ schwartzPacketPrice 0 (k+1) (f i) := mul_nonneg (by positivity) (apply_nonneg _ _)
    have hpair : d^k * ‖iteratedFDeriv ℝ k (G i) x‖ ≤ C / W := by
      apply (le_div_iff₀ hW).mpr
      rw [mul_comm]
      calc
        _ ≤ (2:ℝ)^k * (schwartzPacketPrice K (k+1) (f i) * schwartzPacketPrice 0 (k+1) (f i)) *
            (‖u‖*‖v‖) := by simpa only [G, W, Nat.add_zero, pow_zero, one_mul] using hraw
        _ ≤ C := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul (hpriceK i hi) (hprice0 i hi) hb hA) (by positivity))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hscalar : 0 ≤ mass * t i * angularWeight i := mul_nonneg (mul_nonneg hm (ht i hi).1) (hweight₀ i hi)
    have hscalar' : mass * t i * angularWeight i ≤ mass * T * angularWeight i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht i hi).2 hm) (hweight₀ i hi)
    calc
      _ = (mass * t i * angularWeight i) * (d^k * ‖iteratedFDeriv ℝ k (G i) x‖) := by
        change d^k * ‖iteratedFDeriv ℝ k ((mass*t i*angularWeight i) • G i) x‖ = _
        rw [iteratedFDeriv_const_smul_apply ((hg i).contDiffAt (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
        ring
      _ ≤ (mass*T*angularWeight i) * (C/W) :=
        (mul_le_mul_of_nonneg_left hpair hscalar).trans
          (mul_le_mul_of_nonneg_right hscalar' (div_nonneg hC hW.le))
      _ = _ := by dsimp [W]; ring
  have hF (i : ι) : ContDiffWithinAt ℝ k (F i) Set.univ x := by
    change ContDiffWithinAt ℝ k (fun y ↦ (mass*t i*angularWeight i) • G i y) Set.univ x
    exact (hg i x (Set.mem_univ x)).const_smul _
  have hsum := weighted_finset_sum_jet_le I uniqueDiffOn_univ (Set.mem_univ x) F
    (fun i _ ↦ hF i)
    hd.le (fun i ↦ (T*C) * (mass * (angularWeight i / packetWeight d x (p (bucket i))^K)))
    (fun i hi ↦ by simpa only [iteratedFDerivWithin_univ] using hterm i hi)
  have hpop := packetWeight_shell_sum_le_of_bucket_weights hd x p I J bucket hmap angularWeight
    hweight₀ hfiber shell n K hnK hm hM hweight hcount
  have heq : (fun y ↦ ∑ i ∈ I, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p (bucket i)) (f i))
      (sampledPacketCoefficient mass (t i) (angularWeight i) • centeredPosition d (p (bucket i)) (f i))
      u v y) = fun y ↦ ∑ i ∈ I, F i y := by
    funext y
    exact Finset.sum_congr rfl (fun i hi ↦ congrFun
      (sampled_metric_self_eq hm (ht i hi).1 (hweight₀ i hi) d (p (bucket i)) (f i) u v) y)
  rw [heq]
  calc
    _ ≤ ∑ i ∈ I, (T*C) * (mass * (angularWeight i / packetWeight d x (p (bucket i))^K)) := by
      simpa only [iteratedFDerivWithin_univ] using hsum
    _ = (T*C) * (mass * ∑ i ∈ I, angularWeight i / packetWeight d x (p (bucket i))^K) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (T*C) * (2*M) := mul_le_mul_of_nonneg_left hpop (mul_nonneg hT hC)
    _ = _ := by dsimp [C]; ring

#print axioms packetWeight_shell_sum_le_of_bucket_weights
#print axioms sampled_metric_diagonal_jet_le_of_bucket_counts

end CriticalEmbedding.NewBatch08

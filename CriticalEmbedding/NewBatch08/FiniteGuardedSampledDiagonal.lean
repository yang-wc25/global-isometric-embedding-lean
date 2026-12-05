import CriticalEmbedding.NewBatch08.FiniteGuardedIntensityBounds
import CriticalEmbedding.NewBatch08.WeightedSampledDiagonalJets

/-!
# The finite guarded intensity in the actual sampled diagonal

The same finite scalar from TeX 3049–3075 is evaluated at its selected
window's fixed site before differentiating the sampled position in the
observation variable. Each chart/window/site bucket keeps its own fields.
Only its angular scalar weights are grouped after the true self-pair
derivative has been estimated.
-/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

/-- Raw values of the actual finite correction produce the sampled
intensity bound used by the one-mass diagonal estimate. Different buckets
may have the same center and different guards or corrections. A bucket
with no selected label need not have its center in its pricing set. -/
theorem finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts
    {E V ι κ β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq β]
    {d ell m Z Aq B0 : ℝ} (hd : 0 < d) (hell : 0 < ell)
    (hsmall : d / ell ≤ 1) (hm : 0 < m)
    (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
    (x u v : E) (p : β → E) (L : Finset κ) (J : Finset β) (bucket : κ → β)
    (hmap : ∀ i ∈ L, bucket i ∈ J) (f : κ → 𝓢(E, V))
    (I : Finset ι) (degree : ι → ℕ) (S : β → Set E)
    (ζ Q e0 : β → E → ℝ) (r : β → ι → E → ℝ) (C : ι → ℝ)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hsite : ∀ i ∈ L, p (bucket i) ∈ S (bucket i))
    (hplateau0 : ∀ b ∈ J, ∀ y ∈ S b, e0 b y ≠ 0 → ζ b y = 1)
    (hplateauR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b, r b a y ≠ 0 → ζ b y = 1)
    (hbase : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), m ≤ Q b y + e0 b y)
    (hpriceR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b ∩ tsupport (ζ b),
      ell^degree a * |r b a y| ≤ C a)
    (hbudget : (d/ell) * ∑ a ∈ I, C a ≤ m/2)
    (hζ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |ζ b y| ≤ Z)
    (hQ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |Q b y| ≤ Aq)
    (h0 : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |e0 b y| ≤ B0)
    (angularWeight : κ → ℝ) (hweight₀ : ∀ i ∈ L, 0 ≤ angularWeight i)
    (hfiber : ∀ b ∈ J, ∑ i ∈ L.filter (fun i ↦ bucket i = b), angularWeight i ≤ 1)
    (shell : β → ℕ) (n K k : ℕ) (hnK : n < K) {mass M A B : ℝ}
    (hmass : 0 ≤ mass) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpriceK : ∀ i ∈ L, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ L, schwartzPacketPrice 0 (k+1) (f i) ≤ B)
    (hweight : ∀ b ∈ J, (2:ℝ)^shell b ≤ packetWeight d x (p b))
    (hcount : ∀ j : ℕ,
      mass * ((J.filter (fun b ↦ shell b = j)).card : ℝ) ≤ M * ((2:ℝ)^n)^j) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ L, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient mass
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (p (bucket i))) (angularWeight i) •
        centeredPosition d (p (bucket i)) (f i))
      (sampledPacketCoefficient mass
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (p (bucket i))) (angularWeight i) •
        centeredPosition d (p (bucket i)) (f i))
      u v y) x‖ ≤ (2*M) * 2^k * (Z^2*Aq + B0 + m/2) * (A*B) * (‖u‖*‖v‖) := by
  let t : κ → ℝ := fun i ↦ guardedIntensity (ζ (bucket i)) (Q (bucket i))
    (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i))) (p (bucket i))
  have ht : ∀ i ∈ L, 0 ≤ t i ∧ t i ≤ Z^2*Aq + B0 + m/2 := by
    intro i hi
    have hb := hmap i hi
    exact finite_guarded_intensity_mem_Icc I degree (ζ (bucket i)) (Q (bucket i))
      (e0 (bucket i)) (r (bucket i)) C hell hd.le hsmall hm hZ hAq hB0 hdegree
      (hplateau0 _ hb) (hplateauR _ hb) (hbase _ hb) (hpriceR _ hb) hbudget
      (hζ _ hb) (hQ _ hb) (h0 _ hb) _ (hsite i hi)
  have hT : 0 ≤ Z^2*Aq + B0 + m/2 := by positivity
  exact sampled_metric_diagonal_jet_le_of_bucket_counts hd x u v p L J bucket hmap f t
    angularWeight hweight₀ hfiber shell n K k hnK hmass hM hT hA hB ht
    hpriceK hprice0 hweight hcount

#print axioms finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts

end CriticalEmbedding.NewBatch08

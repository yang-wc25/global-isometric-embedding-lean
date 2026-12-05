import CriticalEmbedding.NewBatch08.NativeGridCounting
import CriticalEmbedding.NewBatch08.FiniteGuardedSampledDiagonal

/-!
# The finite guarded sampled diagonal on the actual translated grid

The previous finite-intensity diagonal now uses the produced grid shells
and spatial mass. The original raw signed corrections and angular fibers
are preserved. No population estimate is supplied as an extra premise.
-/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Convergence.Smoothing

/-- The one-mass self-diagonal on distinct indices of one actual grid,
with the literal finite guarded intensities sampled at the same centers. -/
theorem finite_guarded_nativeGrid_metric_diagonal_jet_le
    {n : ℕ} {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d ell m Z Aq B0 : ℝ} (hd : 0 < d) (hell : 0 < ell)
    (hsmall : d / ell ≤ 1) (hm : 0 < m)
    (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
    (o x u v : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s}) (had : (a:ℝ) ≤ d)
    (L : Finset κ) (J : Finset (Fin n → ℤ)) (bucket : κ → Fin n → ℤ)
    (hmap : ∀ i ∈ L, bucket i ∈ J) (f : κ → 𝓢(EuclideanSpace ℝ (Fin n), V))
    (I : Finset ι) (degree : ι → ℕ) (S : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)))
    (ζ Q e0 : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : (Fin n → ℤ) → ι → EuclideanSpace ℝ (Fin n) → ℝ) (C : ι → ℝ)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hsite : ∀ i ∈ L, nativeGridCenter o a (bucket i) ∈ S (bucket i))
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
    (K k : ℕ) (hnK : n < K) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpriceK : ∀ i ∈ L, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ L, schwartzPacketPrice 0 (k+1) (f i) ≤ B) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ L, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (nativeGridCenter o a (bucket i))) (angularWeight i) •
        centeredPosition d (nativeGridCenter o a (bucket i)) (f i))
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (nativeGridCenter o a (bucket i))) (angularWeight i) •
        centeredPosition d (nativeGridCenter o a (bucket i)) (f i))
      u v y) x‖ ≤ (2*(5:ℝ)^n) * 2^k * (Z^2*Aq + B0 + m/2) * (A*B) * (‖u‖*‖v‖) := by
  obtain ⟨shell, hs, hcount⟩ := nativeGrid_packet_shell_count o x a hd had J
  exact finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts
    hd hell hsmall hm hZ hAq hB0 x u v (nativeGridCenter o a) L J bucket hmap f
    I degree S ζ Q e0 r C hdegree hsite hplateau0 hplateauR hbase hpriceR hbudget hζ hQ h0
    angularWeight hweight₀ hfiber shell n K k hnK
    (pow_nonneg (div_nonneg a.property.le hd.le) n) (by positivity) hA hB
    hpriceK hprice0 (fun b _ ↦ (hs b).1) hcount

#print axioms finite_guarded_nativeGrid_metric_diagonal_jet_le

end CriticalEmbedding.NewBatch08

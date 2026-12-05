import CriticalEmbedding.NewBatch08.PacketPairJets
import CriticalEmbedding.Correction.Phase1.AffineMaterialJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Equal-width Schwartz envelopes in physical coordinates

For the local multiplication at TeX 3132–3147, both input tables are
obtained from finite Schwartz seminorms. Translation and positive dilation
take place inside the functions before their physical jets are computed.
-/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Place an envelope at its center with the stated physical width. -/
def centeredProfile (d : ℝ) (p : E) (f : 𝓢(E, V)) (x : E) : V :=
  f (d⁻¹ • (x - p))

/-- The finite Schwartz seminorm table through order `k` and decay power `K`. -/
def schwartzPacketPrice (K k : ℕ) (f : 𝓢(E, V)) : ℝ :=
  2^K * (Finset.Iic (K,k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f

theorem centeredProfile_contDiff (d : ℝ) (p : E) (f : 𝓢(E, V)) (k : ℕ) :
    ContDiff ℝ k (centeredProfile d p f) :=
  (f.smooth k).comp ((contDiff_id.sub contDiff_const).const_smul d⁻¹)

/-- Physical differentiation at the scaled width exactly recovers the
unscaled jet norm at the centered profile coordinate, also at order zero. -/
theorem centeredProfile_weighted_jet_eq {d : ℝ} (hd : 0 < d) (p x : E)
    (f : 𝓢(E, V)) (i : ℕ) :
    d^i * ‖iteratedFDeriv ℝ i (centeredProfile d p f) x‖ =
      ‖iteratedFDeriv ℝ i f (d⁻¹ • (x-p))‖ := by
  have h := weighted_physical_increment_jet (O := Set.univ) isOpen_univ i
    (f.smooth i).contDiffOn p d d⁻¹ 1 hd.ne' x (Set.mem_univ _)
  change d^i * ‖iteratedFDeriv ℝ i (fun z => f (d⁻¹ • (z-p))) x‖ = _
  simpa only [abs_of_pos hd, mul_one, mul_inv_cancel₀ hd.ne',
    one_smul, abs_one, one_pow, one_mul] using h

/-- A concrete uniform price for each physical derivative up to the requested
grade. The two powers in the seminorm table depend only on the requested
localization and grade. -/
theorem centeredProfile_jet_le {d : ℝ} (hd : 0 < d) (p x : E)
    (f : 𝓢(E, V)) (K k i : ℕ) (hi : i ≤ k) :
    packetWeight d x p ^ K * (d^i * ‖iteratedFDeriv ℝ i (centeredProfile d p f) x‖) ≤
      schwartzPacketPrice K k f := by
  rw [centeredProfile_weighted_jet_eq hd]
  have hw : packetWeight d x p = 1 + ‖d⁻¹ • (x-p)‖ := by
    simp only [packetWeight, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd,
      div_eq_mul_inv, mul_comm]
  rw [hw]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K,k)) le_rfl hi f _

/-- Position with amplitude equal to its width, so its first physical
derivative has the amplitude of the reference envelope derivative. -/
def centeredPosition (d : ℝ) (p : E) (f : 𝓢(E, V)) : E → V :=
  d • centeredProfile d p f

private theorem centeredPosition_smooth (d : ℝ) (p : E) (f : 𝓢(E, V)) (k : ℕ) :
    ContDiffOn ℝ ((k : ℕ∞ω) + 1) (centeredPosition d p f) Set.univ := by
  change ContDiffOn ℝ ((k : ℕ∞ω) + 1) (fun y => d • centeredProfile d p f y) Set.univ
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((centeredProfile_contDiff d p f (k+1)).const_smul d).contDiffOn (s := Set.univ)

/-- Every weighted velocity grade is priced by the reference position
through one additional derivative. The position is differentiated before
taking the operator norm. -/
theorem centeredPosition_velocity_jet_le {d : ℝ} (hd : 0 < d) (p x : E)
    (f : 𝓢(E, V)) (K k i : ℕ) (hi : i ≤ k) :
    packetWeight d x p ^ K * (d^i *
      ‖iteratedFDeriv ℝ i (fderiv ℝ (centeredPosition d p f)) x‖) ≤
      schwartzPacketPrice K (k+1) f := by
  rw [norm_iteratedFDeriv_fderiv, centeredPosition, iteratedFDeriv_const_smul_apply
    (centeredProfile_contDiff d p f (i+1)).contDiffAt, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  simpa only [pow_succ, mul_assoc] using
    centeredProfile_jet_le hd p x f K (k+1) (i+1) (Nat.succ_le_succ hi)

end CriticalEmbedding.NewBatch08

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniformly in both centers, the separation and localization powers of the
physical inner-product jet are paid by explicit seminorms of the two given
Schwartz envelopes. -/
theorem separated_schwartz_inner_jet_le {d : ℝ} (hd : 0 < d) (p q x : E)
    (f g : 𝓢(E, V)) (K L k : ℕ) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (d^k * ‖iteratedFDeriv ℝ k
        (fun y => ⟪centeredProfile d p f y, centeredProfile d q g y⟫) x‖) ≤
      2^k * (schwartzPacketPrice (K+L) k f * schwartzPacketPrice L k g) := by
  have h := separated_inner_jet_le
    (s := Set.univ) (centeredProfile_contDiff d p f k).contDiffOn
    (centeredProfile_contDiff d q g k).contDiffOn uniqueDiffOn_univ (Set.mem_univ x)
    hd hd.le p q K L
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using centeredProfile_jet_le hd p x f (K+L) k i hi)
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using centeredProfile_jet_le hd q x g L k i hi)
  simpa only [iteratedFDerivWithin_univ] using h

/-- A true metric pairing of two physical scale-`d` positions has a
uniform jet price in terms of the original two Schwartz envelopes. -/
theorem separated_schwartz_metric_pair_jet_le {d : ℝ} (hd : 0 < d) (p q x u v : E)
    (f g : 𝓢(E, V)) (K L k : ℕ) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (d^k * ‖iteratedFDeriv ℝ k
        (nativeMetricPairOn Set.univ (centeredPosition d p f) (centeredPosition d q g) u v) x‖) ≤
      2^k * (schwartzPacketPrice (K+L) (k+1) f * schwartzPacketPrice L (k+1) g) * (‖u‖*‖v‖) := by
  have h := separated_nativeMetricPairOn_jet_le isOpen_univ (Set.mem_univ x)
    (centeredPosition_smooth d p f k) (centeredPosition_smooth d q g k) u v hd hd.le p q K L
    (fun i hi => by simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
      centeredPosition_velocity_jet_le hd p x f (K+L) k i hi)
    (fun i hi => by simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
      centeredPosition_velocity_jet_le hd q x g L k i hi)
  simpa only [iteratedFDerivWithin_univ] using h

/-- Both orders of the physical derivative pairing are included, using the
same actual positions, the same width, and the same two tangent directions. -/
theorem separated_schwartz_metric_cross_jet_le {d : ℝ} (hd : 0 < d) (p q x u v : E)
    (f g : 𝓢(E, V)) (K L k : ℕ) :
    let F := centeredPosition d p f
    let G := centeredPosition d q g
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (d^k * ‖iteratedFDeriv ℝ k
        (nativeMetricPairOn Set.univ F G u v + nativeMetricPairOn Set.univ G F u v) x‖) ≤
      2 * 2^k * (schwartzPacketPrice (K+L) (k+1) f * schwartzPacketPrice L (k+1) g) *
        (‖u‖*‖v‖) := by
  have h := separated_nativeMetricCrossOn_jet_le isOpen_univ (Set.mem_univ x)
    (centeredPosition_smooth d p f k) (centeredPosition_smooth d q g k) u v hd hd.le p q K L
    (fun i hi => by simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
      centeredPosition_velocity_jet_le hd p x f (K+L) k i hi)
    (fun i hi => by simpa only [iteratedFDerivWithin_univ, fderivWithin_univ] using
      centeredPosition_velocity_jet_le hd q x g L k i hi)
  simpa only [iteratedFDerivWithin_univ] using h

#print axioms centeredPosition_velocity_jet_le
#print axioms separated_schwartz_metric_pair_jet_le
#print axioms separated_schwartz_metric_cross_jet_le
#print axioms centeredProfile_contDiff
#print axioms centeredProfile_weighted_jet_eq
#print axioms centeredProfile_jet_le
#print axioms separated_schwartz_inner_jet_le

end CriticalEmbedding.NewBatch08

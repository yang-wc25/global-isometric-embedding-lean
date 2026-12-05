import CriticalEmbedding.NewBatch08.ObservationMultiplierFamily
import CriticalEmbedding.NewBatch08.ObservationCutoffTail
import CriticalEmbedding.NewBatch08.WeightedSampledDiagonalJets
import CriticalEmbedding.NewBatch08.FiniteGuardedSampledDiagonal

/-! Independent checks for the finite packet metric and the sampled angular diagonal. -/

noncomputable section
set_option autoImplicit false
open scoped SchwartzMap

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

-- The two chart buckets use the same center, profile and baseline 3.
-- A degree-one tail of opposite sign gives intensities 2 and 4.
-- Both corrections meet the common budget with m=2, d=ell=1, C=1.
example (p u v x : ℝ) (f : 𝓢(ℝ, ℝ)) :
    let t := fun b : Bool ↦ guardedIntensity (fun _ : ℝ ↦ 1)
      (fun _ ↦ 3)
      (finiteInnerCorrection ({()} : Finset Unit) (fun _ ↦ 1) 1
        (fun _ ↦ 0) (fun _ _ ↦ if b then 1 else -1)) p
    let G := fun b : Bool ↦ sampledPacketCoefficient 1 (t b) 1 • centeredPosition 1 p f
    t false ≠ t true ∧
      nativeMetricPairOn Set.univ (G false) (G false) u v x +
        nativeMetricPairOn Set.univ (G true) (G true) u v x =
          6 * nativeMetricPairOn Set.univ (centeredPosition 1 p f)
            (centeredPosition 1 p f) u v x := by
  intro t G
  have h₂ : t false = 2 := by norm_num [t, guardedIntensity, finiteInnerCorrection]
  have h₄ : t true = 4 := by norm_num [t, guardedIntensity, finiteInnerCorrection]
  have hpair (b : Bool) (hb : 0 ≤ t b) :
      nativeMetricPairOn Set.univ (G b) (G b) u v x =
        (1 * t b * 1) * nativeMetricPairOn Set.univ (centeredPosition 1 p f)
          (centeredPosition 1 p f) u v x :=
    congrFun (sampled_metric_self_eq (mass := 1) (t := t b) («ω» := 1)
      zero_le_one hb zero_le_one 1 p f u v) x
  constructor
  · rw [h₂, h₄]
    norm_num
  · rw [hpair false (by rw [h₂]; norm_num), hpair true (by rw [h₄]; norm_num), h₂, h₄]
    ring

#check @observation_metric_sums_jet_le
#check @observation_metric_sums_jet_le_of_shell_counts
#check @observationPosition_sub_one
#check @observationCutoff_velocity_tail_le
#check @packetWeight_shell_sum_le_of_bucket_weights
#check @sampled_metric_diagonal_jet_le_of_bucket_counts
#check @finite_guarded_intensity_mem_Icc
#check @finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts

#print axioms observation_metric_sums_jet_le
#print axioms observation_metric_sums_jet_le_of_shell_counts
#print axioms observationPosition_sub_one
#print axioms observationCutoff_velocity_tail_le
#print axioms packetWeight_shell_sum_le_of_bucket_weights
#print axioms sampled_metric_diagonal_jet_le_of_bucket_counts
#print axioms finite_guarded_intensity_mem_Icc
#print axioms finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts

end CriticalEmbedding.NewBatch08

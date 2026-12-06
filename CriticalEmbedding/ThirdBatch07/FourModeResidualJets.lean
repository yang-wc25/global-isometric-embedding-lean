import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.PeriodicNativeJets
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # Native jets of the residual four-mode primitive

The physical coefficient tuple contains the two cosine and two sine
acceleration vectors. The terminal angular reading uses their actual
second primitive.
-/

noncomputable section

open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.ThirdBatch07.FourModeResidualJets

variable {n d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

/-- A single finite-grade budget for the genuine residual primitive,
uniform in the native center, the admissible widths and the angle offset. -/
theorem exists_fourModePrimitive_native_jetBudget
    (J : ℕ) (R : ℝ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (c : D) (s r : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (r : ℝ) →
      ∀ (O S : Set D) (u : D → (Fin 2 → F) × (Fin 2 → F)),
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      ContDiffOn ℝ ∞ u Ω →
      WeightedJetBound (J + 1) r ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ angle : ℝ, JetBudget (J + 1) nativeScale O S
        (fun y =>
          let v := u (c + (s : ℝ) • y)
          harmonicPrimitive (Finset.univ : Finset (Fin 2))
            (fun i : Fin 2 => (i.val : ℤ) + 1) v.1 v.2
            (angle + nativePhase φ c s y)) H := by
  let profile (q : Coeff × ℝ) : F :=
    harmonicPrimitive (Finset.univ : Finset (Fin 2)) (fun i : Fin 2 => (i.val : ℤ) + 1)
      q.1.1 q.1.2 q.2
  have smoothProfile : ContDiff ℝ ∞ profile := by
    dsimp only [profile, harmonicPrimitive, trigWave]
    apply ContDiff.sum
    intro i _
    fun_prop
  have periodicProfile (u : Coeff) :
      Function.Periodic (fun θ => profile (u, θ)) (2 * Real.pi) :=
    (fourModePrimitive_debit u.1 u.2).1
  obtain ⟨H, hH, ceiling⟩ := PeriodicNativeJets.exists_native_field_ceiling
    profile smoothProfile (2 * Real.pi) (by positivity) periodicProfile
    (Metric.closedBall (0 : Coeff) R) (isCompact_closedBall _ _) φ hK hΩ hKΩ hφ (J + 1) R
  refine ⟨H, hH, ?_⟩
  intro c s r hs hr O S u hO hS hu bu angle
  let point (y : D) := c + (s : ℝ) • y
  have hp : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hraw : ContDiffOn ℝ ∞ (fun y => u (point y)) O := hu.comp hp.contDiffOn hO
  have hθ : ContDiffOn ℝ ∞ (fun y => angle + nativePhase φ c s y) O :=
    contDiffOn_const.add ((hφ.comp hp.contDiffOn hO).const_smul (s : ℝ)⁻¹)
  have smooth := smoothProfile.comp_contDiffOn (hraw.prodMk hθ)
  have hobs (y : D) (hy : y ∈ S) :
      point y ∈ K ∧ u (point y) ∈ Metric.closedBall (0 : Coeff) R := by
    refine ⟨hS hy, Metric.mem_closedBall.mpr ?_⟩
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, dist_zero_right] using
      bu.2 0 (Nat.zero_le _) (point y) ⟨y, hy, rfl⟩
  have h := ceiling c s r hs hr S u hu hobs
    (fun i hi y hy => bu.2 i hi _ ⟨y, hy, rfl⟩) angle
  refine ⟨smooth.of_le (by simp), hH.le, ?_⟩
  intro j hj y hy
  simpa [nativeScale] using h y hy j hj

end CriticalEmbedding.ThirdBatch07.FourModeResidualJets

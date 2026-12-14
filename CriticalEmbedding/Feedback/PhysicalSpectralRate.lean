import CriticalEmbedding.Feedback.PhysicalOriginalAngles
import CriticalEmbedding.Endpoint.FixedMomentSampling

/-! Normalize the ordinary ratio charge only for the positive draw.
The estimate on the original law is taken before the node is chosen.
Outer measure suffices throughout, including for ratios defined only
on the material window. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false

theorem probability_charge {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (live : 0 < μ.real univ) (bad : Set Θ) (budget : ℝ)
    (paid : μ.real bad ≤ μ.real univ * budget) :
    samplingProbability μ bad ≤ ENNReal.ofReal budget := by
  have nonzero : μ univ ≠ 0 := by
    intro zero
    exact live.ne' (by rw [measureReal_def,zero,ENNReal.toReal_zero])
  have b := ENNReal.ofReal_le_ofReal paid
  rw [ENNReal.ofReal_mul live.le, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ bad),ENNReal.ofReal_toReal (measure_ne_top μ univ)] at b
  change (μ univ)⁻¹ * μ bad ≤ _
  exact (mul_le_mul_right b (μ univ)⁻¹).trans_eq (by
    rw [← mul_assoc,ENNReal.inv_mul_cancel nonzero (measure_ne_top μ _),one_mul])

#print axioms probability_charge

/-- The same entry works for every sheet and lattice centre. In particular
no factor counting sites appears for the one-letter test. -/
theorem ordinary_moment_threshold {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (K : Set V) (compact : IsCompact K)
    (convex : Convex ℝ K) (interiorZero : (0:V) ∈ interior K)
    {β η budget : ℝ} (gap : β < η) (reserve : 0 < budget) (cost : ℝ) :
    let law := compactMaterialHaar K μ
    ∃ entry > (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ entry → ∀ Φ : K → ℝ,
      law.real (spectralFailure Φ (h^η)) ≤ cost * h^(η-β) →
      samplingProbability law (spectralFailure Φ (h^η)) ≤ ENNReal.ofReal budget := by
  intro law
  letI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  have live : 0 < law.real univ := (original_law μ K compact convex interiorZero).1
  have cap : 0 < |cost|+1 := by positivity
  have amount := mul_pos live reserve
  have slope := sub_pos.mpr gap
  refine ⟨((law.real univ * budget)/(|cost|+1))^((η-β)⁻¹),
    Real.rpow_pos_of_pos (div_pos amount cap) _,?_⟩
  intro h hp hs Φ charge
  have small := Real.rpow_le_rpow hp.le hs slope.le
  rw [Real.rpow_inv_rpow (div_pos amount cap).le slope.ne'] at small
  apply probability_charge law live
  have paid := (le_div_iff₀ cap).mp small
  rw [mul_comm] at paid
  exact charge.trans ((mul_le_mul_of_nonneg_right
    ((le_abs_self cost).trans (le_add_of_nonneg_right zero_le_one))
    (Real.rpow_nonneg hp.le (η-β))).trans paid)

#print axioms ordinary_moment_threshold
end CriticalEmbedding.Endpoint.PhysicalAngles

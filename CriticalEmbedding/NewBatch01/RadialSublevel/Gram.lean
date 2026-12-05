import CriticalEmbedding.NewBatch01.RadialMeasure.Gram
import CriticalEmbedding.NewBatch01.HostJetFloor
import CriticalEmbedding.NewBatch07.Sublevel.Persistence
import CriticalEmbedding.NewBatch07.Sublevel.CoordinateMeasure

/-! Fixed-material sublevel estimates on the full positive-radius Gram chart. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology Module MeasureTheory Measure
open CriticalEmbedding.NewBatch07.Sublevel
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Extend an angular quadratic sublevel estimate to the full positive-radius
chart and its model-dimensional Hausdorff image. -/
theorem mixedStress_gram_radial_model_and_image_sublevel_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z)
    {I : Set ℝ} {K : Set Z} (hI : IsCompact I) (hpos : I ⊆ Ioi 0)
    (hK : IsCompact K)
    (hσ : ∀ z ∈ K, ContDiffAt ℝ ∞ σ z)
    (hΨ : ∀ z ∈ K, ContDiffAt ℝ ∞ Ψ (σ z))
    (hleft : ∀ z ∈ K, Ψ ∘ σ =ᶠ[𝓝 z] id) :
    let ξ := fun z => e (1, σ z)
    let ν := fun z => (Real.sqrt (G (ξ z)))⁻¹ • ξ z
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let T := I ×ˢ K
    let M := (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
      Measure (StrongDual ℝ V)).restrict (χ '' T)
    ∀ μ : Measure Z, IsAddHaarMeasure μ →
      ∀ (B ε : ℝ) (A : ℕ), 0 < B → 0 < ε → 0 < A →
        let β := (A : ℝ)⁻¹
        (∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
          homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ t : ℝ, 0 < t → t < ε →
              μ {z ∈ K | |Q (ν z)| ≤ t} ≤ ENNReal.ofReal (B * t ^ β)) →
        ∃ m : ℝ, 0 < m ∧ (∀ r ∈ I, m ≤ r ^ 2) ∧ 0 < m * ε ∧
          ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
            ∃ (C₀ : ℝ) (b : ℝ≥0), 0 < C₀ ∧ 0 < b ∧
              M ≤ (b : ℝ≥0∞) • (η.restrict T).map χ ∧
              ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < m * ε →
                    η {w ∈ T | |Q (χ w)| ≤ t} ≤ ENNReal.ofReal (C₀ * t ^ β) ∧
                    M {ζ | |Q ζ| ≤ t} ≤ ENNReal.ofReal (((b : ℝ) * C₀) * t ^ β) := by
  intro ξ ν χ T M μ hμ B ε A _ hε _ β hbound
  let : IsAddHaarMeasure μ := hμ
  obtain ⟨m, hm, hmI, hscaled⟩ := compact_radial_sublevel_subset hI
    (ρ := fun r : ℝ => r ^ 2) (continuousOn_id.pow 2) (fun r hr => sq_pos_of_pos (hpos hr))
  refine ⟨m, hm, hmI, mul_pos hm hε, ?_⟩
  intro η hη
  let : IsAddHaarMeasure η := hη
  obtain ⟨κ, _, hκ⟩ := exists_coordinate_measure_factor η ((volume : Measure ℝ).prod μ)
    (ContinuousLinearEquiv.refl ℝ (ℝ × Z))
  obtain ⟨_, _, _, _, hcomparison⟩ :=
    mixedStress_gram_radial_hausdorff_bounds j C e G hG σ Ψ hI hpos hK hσ hΨ hleft
  obtain ⟨_, b, _, hb, _, harea⟩ := hcomparison η hη
  let c := (κ : ℝ) * (volume I).toReal * (B * m ^ (-β))
  let C₀ := max 1 c
  have hfin : volume I ≠ ⊤ := hI.measure_lt_top.ne
  have hχ : ContinuousOn χ T := by
    intro w hw
    exact (mixedStress_gram_radial_immersion_at j C e G hG σ Ψ w.2 w.1 (hpos hw.1)
      (hσ w.2 hw.2) (hΨ w.2 hw.2) (hleft w.2 hw.2)).2.1.continuousAt.continuousWithinAt
  refine ⟨C₀, b, zero_lt_one.trans_le (le_max_left _ _), hb, harea, ?_⟩
  intro Q hQ t ht htε
  let Sₜ := {w ∈ T | |Q (χ w)| ≤ t}
  let Kₜ := {z ∈ K | |Q (ν z)| ≤ t / m}
  have hrectangle : Sₜ ⊆ I ×ˢ Kₜ := by
    rintro ⟨r, z⟩ ⟨⟨hr, hz⟩, hqr⟩
    have hread : Q (χ (r, z)) = r ^ 2 * Q (ν z) := by
      change Q (r • ν z) = _
      rw [Q.map_smul, smul_eq_mul, pow_two]
    have hsmall := hscaled (fun _ : ℝ => Q (ν z)) t
      (show r ∈ {u ∈ I | |u ^ 2 * Q (ν z)| ≤ t} from ⟨hr, hread ▸ hqr⟩)
    exact ⟨hr, hz, hsmall.2⟩
  have hangular : μ Kₜ ≤ ENNReal.ofReal (B * (t / m) ^ β) :=
    hbound Q hQ (t / m) (div_pos ht hm) ((div_lt_iff₀ hm).mpr (by simpa [mul_comm] using htε))
  have hpow : (t / m) ^ β = m ^ (-β) * t ^ β := by
    rw [Real.div_rpow ht.le hm.le, Real.rpow_neg hm.le, div_eq_mul_inv, mul_comm]
  have hmodel : η Sₜ ≤ ENNReal.ofReal (C₀ * t ^ β) := by
    calc
      η Sₜ = (κ : ℝ≥0∞) * ((volume : Measure ℝ).prod μ) Sₜ := hκ Sₜ
      _ ≤ (κ : ℝ≥0∞) * ((volume : Measure ℝ).prod μ) (I ×ˢ Kₜ) :=
        mul_le_mul_of_nonneg_left (measure_mono hrectangle) zero_le
      _ = (κ : ℝ≥0∞) * (volume I * μ Kₜ) := by rw [Measure.prod_prod]
      _ ≤ (κ : ℝ≥0∞) * (volume I * ENNReal.ofReal (B * (t / m) ^ β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hangular zero_le) zero_le
      _ = ENNReal.ofReal (c * t ^ β) := by
        rw [hpow]
        simp only [c, mul_assoc, ENNReal.ofReal_mul κ.coe_nonneg,
          ENNReal.ofReal_mul (show 0 ≤ (volume I).toReal from ENNReal.toReal_nonneg),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (C₀ * t ^ β) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.rpow_nonneg ht.le _))
  refine ⟨hmodel, ?_⟩
  let Qₜ : Set (StrongDual ℝ V) := {ζ | |Q ζ| ≤ t}
  have hQcon : Continuous (fun ζ => Q ζ) :=
    continuous_iff_continuousAt.mpr fun ζ => (analyticAt_quadratic_of_finiteDimensional Q ζ).continuousAt
  have hQₜ : MeasurableSet Qₜ := (isClosed_le hQcon.abs continuous_const).measurableSet
  have hT : MeasurableSet T := hI.measurableSet.prod hK.measurableSet
  have hpre : (χ ⁻¹' Qₜ) ∩ T = Sₜ := Set.ext fun _ => and_comm
  have hmap : (η.restrict T).map χ Qₜ = η Sₜ := by
    rw [Measure.map_apply_of_aemeasurable (hχ.aemeasurable hT) hQₜ, Measure.restrict_apply' hT, hpre]
  calc
    M Qₜ ≤ ((b : ℝ≥0∞) • (η.restrict T).map χ) Qₜ := harea Qₜ
    _ = (b : ℝ≥0∞) * η Sₜ := by rw [Measure.smul_apply, smul_eq_mul, hmap]
    _ ≤ (b : ℝ≥0∞) * ENNReal.ofReal (C₀ * t ^ β) := mul_le_mul_of_nonneg_left hmodel zero_le
    _ = ENNReal.ofReal (((b : ℝ) * C₀) * t ^ β) := by
      rw [mul_assoc, ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end CriticalEmbedding.NewBatch01

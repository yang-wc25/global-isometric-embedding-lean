import CriticalEmbedding.NewBatch01.GramFamily.Smooth
import CriticalEmbedding.NewBatch07.Sublevel.CoordinateMeasure
import CriticalEmbedding.NewBatch07.Sublevel.HausdorffEmbedding
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {D Z V S Y P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem mixedStress_gram_family_radial_model_and_image_sublevel_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : D → QuadraticForm ℝ (StrongDual ℝ V)) (σ : D × Z → P)
    {T : Set D} {K : Set Z} {O : Set (D × Z)}
    (hT : IsCompact T) (hK : IsCompact K) (hguard : T ×ˢ K ⊆ interior O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (hcoeff : ContDiffOn ℝ ∞ (fun w : D × Z =>
      quadraticCoefficientFunctional ((G w.1).comp
        (e.symm.trans (homogeneousCoordinateEquiv P)).symm.toLinearMap)) O)
    (hG : ∀ w ∈ O, (G w.1).PosDef) :
    let ξ := fun w : D × Z => e (1, σ w)
    let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
    let χ := fun p : D => fun w : ℝ × Z => w.1 • ν (p, w.2)
    (∀ p ∈ T, ∀ z ∈ K, G p (ν (p, z)) = 1 ∧
      (mixedStressPencil j C (ν (p, z))).ker =
        (mixedStressPencil j C (ξ (p, z))).ker) ∧
    ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
      let J := I ×ˢ K
      let M := fun p : D =>
        (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
          Measure (StrongDual ℝ V)).restrict (χ p '' J)
      ∃ m : ℝ, 0 < m ∧ (∀ r ∈ I, m ≤ r ^ 2) ∧
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
          ∀ (B ε : ℝ) (A : ℕ), 0 < B → 0 < ε → 0 < A →
            let β := (A : ℝ)⁻¹
            (∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
              homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                    ENNReal.ofReal (B * t ^ β)) →
            0 < m * ε ∧
              ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
                ∃ (B₁ : ℝ) (b : ℝ≥0), 0 < B₁ ∧ 0 < b ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                      ∀ t : ℝ, 0 < t → t < m * ε →
                        η {w ∈ J | |Q (χ p w)| ≤ t} ≤
                            ENNReal.ofReal (B₁ * t ^ β) ∧
                          M p {ζ | |Q ζ| ≤ t} ≤
                            ENNReal.ofReal (((b : ℝ) * B₁) * t ^ β) := by
  intro ξ ν χ
  obtain ⟨hν, hphysical⟩ := mixedStress_gram_family_contDiffOn j C e G σ hσ hcoeff hG
  have hsmooth {p : D} (hp : p ∈ T) {z : Z} (hz : z ∈ K) : ContDiffAt ℝ ∞ ν (p, z) :=
    hν.contDiffAt (mem_interior_iff_mem_nhds.mp (hguard ⟨hp, hz⟩))
  constructor
  · intro p hp z hz
    have h := hphysical (p, z) (interior_subset (hguard ⟨hp, hz⟩))
    exact ⟨h.2.1, h.2.2.1⟩
  intro I hI hpos J M
  obtain ⟨m, hm, hmI, hscaled⟩ := NewBatch07.Sublevel.compact_radial_sublevel_subset hI
    (ρ := fun r : ℝ => r ^ 2) (continuousOn_id.pow 2) (fun r hr => sq_pos_of_pos (hpos hr))
  refine ⟨m, hm, hmI, ?_⟩
  let χjoint := fun w : D × (ℝ × Z) => χ w.1 w.2
  have hlocal : LocallyLipschitzOn (T ×ˢ J) χjoint := by
    rintro ⟨p, r, z⟩ ⟨hp, hr, hz⟩
    have hpr : ContDiffAt ℝ ∞ (fun w : D × (ℝ × Z) => w.2.1) (p, r, z) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have hpz : ContDiffAt ℝ ∞ (fun w : D × (ℝ × Z) => (w.1, w.2.2)) (p, r, z) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd)
    have hν' : ContDiffAt ℝ ∞ (fun w : D × (ℝ × Z) => ν (w.1, w.2.2)) (p, r, z) :=
      (hsmooth hp hz).comp (f := fun w : D × (ℝ × Z) => (w.1, w.2.2)) (p, r, z) hpz
    have hχ : ContDiffAt ℝ 1 χjoint (p, r, z) := (hpr.smul hν').of_le (by simp)
    obtain ⟨L, N, hN, hLip⟩ := hχ.exists_lipschitzOnWith
    exact ⟨L, N, mem_nhdsWithin_of_mem_nhds hN, hLip⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hT.prod (hI.prod hK)) hlocal
  have hslice (p : D) (hp : p ∈ T) : LipschitzOnWith L (χ p) J := by
    intro a ha b hb
    simpa [χjoint, Prod.edist_eq] using hL (show (p, a) ∈ T ×ˢ J from ⟨hp, ha⟩)
      (show (p, b) ∈ T ×ˢ J from ⟨hp, hb⟩)
  intro μ hμ B ε A _ hε _ β hang
  refine ⟨mul_pos hm hε, ?_⟩
  intro η hη
  let : IsAddHaarMeasure μ := hμ
  let : IsAddHaarMeasure η := hη
  obtain ⟨κ, _, hκ⟩ := NewBatch07.Sublevel.exists_coordinate_measure_factor η
    ((volume : Measure ℝ).prod μ) (ContinuousLinearEquiv.refl ℝ (ℝ × Z))
  obtain ⟨κH, _, hH⟩ := NewBatch07.Sublevel.exists_hausdorff_image_factor_of_haar
    (F := StrongDual ℝ V) η
  let c := (κ : ℝ) * (volume I).toReal * (B * m ^ (-β))
  let B₁ := max 1 c
  let d := finrank ℝ (ℝ × Z)
  let b : ℝ≥0 := 1 + κH * L ^ d
  refine ⟨B₁, b, zero_lt_one.trans_le (le_max_left _ _), by dsimp [b]; positivity, ?_⟩
  intro p hp Q hQ t ht htε
  let Aₜ := {ζ : StrongDual ℝ V | |Q ζ| ≤ t}
  let Sₜ := {w ∈ J | |Q (χ p w)| ≤ t}
  let Kₜ := {z ∈ K | |Q (ν (p, z))| ≤ t / m}
  have hrectangle : Sₜ ⊆ I ×ˢ Kₜ := by
    rintro ⟨r, z⟩ ⟨⟨hr, hz⟩, hqr⟩
    have hread : Q (χ p (r, z)) = r ^ 2 * Q (ν (p, z)) := by
      change Q (r • ν (p, z)) = _
      rw [Q.map_smul, smul_eq_mul, pow_two]
    have htest := hscaled (fun _ : ℝ => Q (ν (p, z))) t
      (show r ∈ {u ∈ I | |u ^ 2 * Q (ν (p, z))| ≤ t} from ⟨hr, hread ▸ hqr⟩)
    exact ⟨hr, hz, htest.2⟩
  have hangular : μ Kₜ ≤ ENNReal.ofReal (B * (t / m) ^ β) :=
    hang p hp Q hQ (t / m) (div_pos ht hm) ((div_lt_iff₀ hm).mpr (by simpa [mul_comm] using htε))
  have hpow : (t / m) ^ β = m ^ (-β) * t ^ β := by
    rw [Real.div_rpow ht.le hm.le, Real.rpow_neg hm.le, div_eq_mul_inv, mul_comm]
  have hmodel : η Sₜ ≤ ENNReal.ofReal (B₁ * t ^ β) := by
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
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hI.measure_lt_top.ne]
      _ ≤ ENNReal.ofReal (B₁ * t ^ β) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.rpow_nonneg ht.le _))
  refine ⟨hmodel, ?_⟩
  have hcon : Continuous (fun ζ => Q ζ) := continuous_iff_continuousAt.mpr
    fun ζ => (analyticAt_quadratic_of_finiteDimensional Q ζ).continuousAt
  have hAₜ : MeasurableSet Aₜ := (isClosed_le hcon.abs continuous_const).measurableSet
  have hpre : (χ p ⁻¹' Aₜ) ∩ J = Sₜ := Set.ext fun _ => and_comm
  let H := (Measure.hausdorffMeasure (d : ℝ) : Measure (StrongDual ℝ V))
  have himage : M p Aₜ = H (χ p '' Sₜ) := by
    change H.restrict (χ p '' J) Aₜ = _
    rw [Measure.restrict_apply hAₜ, ← image_preimage_inter, hpre]
  have hb : (κH : ℝ≥0∞) * (L : ℝ≥0∞) ^ d ≤ (b : ℝ≥0∞) := by
    simp only [b, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one]
    exact le_add_of_nonneg_left zero_le
  calc
    M p Aₜ = H (χ p '' Sₜ) := himage
    _ ≤ (κH : ℝ≥0∞) * (L : ℝ≥0∞) ^ d * η Sₜ := hH L (χ p) Sₜ ((hslice p hp).mono fun _ hw => hw.1)
    _ ≤ (b : ℝ≥0∞) * η Sₜ := mul_le_mul_of_nonneg_right hb zero_le
    _ ≤ (b : ℝ≥0∞) * ENNReal.ofReal (B₁ * t ^ β) := mul_le_mul_of_nonneg_left hmodel zero_le
    _ = ENNReal.ofReal (((b : ℝ) * B₁) * t ^ β) := by
      rw [mul_assoc, ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end CriticalEmbedding.NewBatch01

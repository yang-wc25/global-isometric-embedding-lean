import CriticalEmbedding.ThirdBatch08.DiophantineBadSet
import CriticalEmbedding.ThirdBatch10.BufferedSubmersion
import CriticalEmbedding.ThirdBatch10.Checks
import CriticalEmbedding.ThirdBatch10.SpectralRatioMeasureCheck
import CriticalEmbedding.ThirdBatch10.SpectralRatioColumnJetCheck
import CriticalEmbedding.ThirdBatch10.SpectralRatioLawCheck

/-! Core entry point for the existing spectral sampling estimates used by Q02.
The callers supply the same actual ratio, source measure and physical column data.
The source theorems retain all their original hypotheses. -/

namespace CriticalEmbedding.Correction.SpectralSampling

export CriticalEmbedding.ThirdBatch10
  (map_restrict_prod_Icc_le_of_abs_deriv_ge
   map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer
   map_affine_restrict_prod_withDensity_le
   map_spectralRatio_restrict_prod_Icc_le
   hasDerivAt_physical_spectralRatio_of_column_jets
   map_physical_spectralRatio_restrict_prod_Icc_le)

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem map_restrict_prod_Icc_le_of_affine_abs_deriv_ge {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    {lo hi a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Y → P) (s₀ : Y → ℝ)
    (hp : Measurable p) (hs₀ : Measurable s₀) (r : P × ℝ → ℝ)
    (hreg : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ContDiffAt ℝ 1 r (p y, s₀ y + a * t))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (s₀ y + a * t)|) :
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Φ := fun z : Y × ℝ => r (p z.1, s₀ z.1 + a * z.2)
    AEMeasurable Φ σ ∧ σ.map Φ ≤ (μ B * (ENNReal.ofReal (a * c))⁻¹) • volume := by
  intro σ Φ
  let Ψ : Y × ℝ → P × ℝ := fun z => (p z.1, s₀ z.1 + a * z.2)
  have htimes : Measurable (fun z : Y × ℝ => (s₀ z.1, z.2)) :=
    (hs₀.comp measurable_fst).prodMk measurable_snd
  have hsum : Continuous (fun z : ℝ × ℝ => z.1 + a * z.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have htime : Measurable (fun z : Y × ℝ => s₀ z.1 + a * z.2) :=
    hsum.measurable.comp htimes
  have hΨ : Measurable Ψ := (hp.comp measurable_fst).prodMk htime

  let O : Set (P × ℝ) := interior {q : P × ℝ | ContDiffAt ℝ 1 r q}
  have hO : IsOpen O := isOpen_interior
  have hhit (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) : Ψ (y, t) ∈ O :=
    mem_interior_iff_mem_nhds.2 ((hreg y hy t ht).eventually (Ne.symm (ne_of_beq_false rfl)))
  have hr : ContinuousOn r O := by
    intro q hq
    have hqreg : ContDiffAt ℝ 1 r q := interior_subset hq
    exact hqreg.continuousAt.continuousWithinAt

  let W : Set (Y × ℝ) := Ψ ⁻¹' O
  have hW : MeasurableSet W := hΨ hO.measurableSet
  have hres : Measurable (fun z : W => Φ (z : Y × ℝ)) := by
    have hto : Measurable (fun z : W => (⟨Ψ (z : Y × ℝ), z.property⟩ : O)) :=
      (hΨ.comp measurable_subtype_coe).subtype_mk
    exact hr.domRestrict.measurable.comp hto
  have hbuffer (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      ∀ᶠ u : ℝ in 𝓝 t, (y, u) ∈ W := by
    have hcurve : Continuous (fun u : ℝ => Ψ (y, u)) := by
      change Continuous (fun u : ℝ => (p y, s₀ y + a * u))
      exact (continuous_const : Continuous (fun _ : ℝ => p y)).prodMk
        (hsum.comp ((continuous_const : Continuous (fun _ : ℝ => s₀ y)).prodMk continuous_id))
    have hopen : IsOpen ((fun u : ℝ => Ψ (y, u)) ⁻¹' O) := hO.preimage hcurve
    exact hopen.mem_nhds (hhit y hy t ht)

  have hscaled (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      a * c ≤ |deriv (fun u : ℝ => Φ (y, u)) t| := by
    let g (s : ℝ) := r (p y, s)
    have hgc : c ≤ |deriv g (s₀ y + a * t)| := hfloor y hy t ht
    have hg : DifferentiableAt ℝ g (s₀ y + a * t) :=
      differentiableAt_of_deriv_ne_zero (abs_pos.mp (lt_of_lt_of_le hc hgc))
    have hd : HasDerivAt (fun u : ℝ => s₀ y + a * u) a t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul a).const_add (s₀ y))
    change a * c ≤ |deriv (g ∘ fun u : ℝ => s₀ y + a * u) t|
    rw [(hg.hasDerivAt.comp t hd).deriv, abs_mul, abs_of_pos ha, mul_comm a c]
    exact mul_le_mul_of_nonneg_right hgc ha.le

  exact map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer
    μ hB (mul_pos ha hc) W hW Φ hres hbuffer hscaled

/-- Bounds the mass of small-divisor failures for a dominated draw on the affine window. -/
theorem measure_diophantine_failure_le_of_affine_window
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    {lo hi a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Y → P) (s₀ : Y → ℝ)
    (hp : Measurable p) (hs₀ : Measurable s₀) (r : P × ℝ → ℝ)
    (hreg : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ContDiffAt ℝ 1 r (p y, s₀ y + a * t))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (s₀ y + a * t)|)
    (Q : Measure (Y × ℝ)) (D : ℝ≥0∞) (R : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let ν := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Φ := fun z : Y × ℝ => r (p z.1, s₀ z.1 + a * z.2)
    Q ≤ D • ν → (∀ᵐ z ∂Q, Φ z ∈ Icc (-(R : ℝ)) (R : ℝ)) →
      Q {z | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * Φ z - (i : ℝ)| < ε / (j : ℝ) ^ 2} ≤
        D * (μ B * (ENNReal.ofReal (a * c))⁻¹) * ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε) := by
  intro ν Φ hdom hrange
  let C := μ B * (ENNReal.ofReal (a * c))⁻¹
  have hwindow : AEMeasurable Φ ν ∧ ν.map Φ ≤ C • volume :=
    map_restrict_prod_Icc_le_of_affine_abs_deriv_ge μ hB ha hc p s₀ hp hs₀ r hreg hfloor
  let bad := CriticalEmbedding.ThirdBatch08.boundedRatioBadSet R ε
  let failure : Set (Y × ℝ) :=
    {z | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * Φ z - (i : ℝ)| < ε / (j : ℝ) ^ 2}
  have hevent : failure =ᵐ[Q] Φ ⁻¹' bad := by
    filter_upwards [hrange] with z hz
    exact propext ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  have hpre : ν (Φ ⁻¹' bad) ≤ C * volume bad := calc
    ν (Φ ⁻¹' bad) = ν.map Φ bad :=
      (Measure.map_apply_of_aemeasurable hwindow.1
        (CriticalEmbedding.ThirdBatch08.measurableSet_boundedRatioBadSet R ε)).symm
    _ ≤ (C • (volume : Measure ℝ)) bad := hwindow.2 bad
    _ = _ := by rw [Measure.smul_apply, smul_eq_mul]
  calc
    Q failure = Q (Φ ⁻¹' bad) := measure_congr hevent
    _ ≤ (D • ν) (Φ ⁻¹' bad) := hdom _
    _ = D * ν (Φ ⁻¹' bad) := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ D * (C * volume bad) := mul_le_mul_right hpre D
    _ = D * C * volume bad := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_right (CriticalEmbedding.ThirdBatch08.volume_boundedRatioBadSet_le
      R hε₀ hε₁) _

/-- Uses a center that is continuous on the material host, with the original
spectral reading and draw on the restricted window. -/
theorem measure_diophantine_failure_le_of_local_center
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    {lo hi a c : ℝ} (ha : 0 < a) (hc : 0 < c) {U : Set P} (hU : IsOpen U)
    (p : Y → P) (hp : Measurable p) (hpU : MapsTo p B U) (τ : P → ℝ) (hτ : ContinuousOn τ U)
    (r : P × ℝ → ℝ)
    (hreg : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ContDiffAt ℝ 1 r (p y, τ (p y) + a * t))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (τ (p y) + a * t)|)
    (Q : Measure (Y × ℝ)) (D : ℝ≥0∞) (R : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let ν := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Φ := fun z : Y × ℝ => r (p z.1, τ (p z.1) + a * z.2)
    let C := μ B * (ENNReal.ofReal (a * c))⁻¹
    AEMeasurable Φ ν ∧ ν.map Φ ≤ C • volume ∧
      (Q ≤ D • ν → (∀ᵐ z ∂Q, Φ z ∈ Icc (-(R : ℝ)) (R : ℝ)) →
        Q {z | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * Φ z - (i : ℝ)| < ε / (j : ℝ) ^ 2} ≤
          D * C * ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε)) := by
  intro ν Φ C
  obtain ⟨g, hg, hgU⟩ :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).exists_measurable_extend
      hτ.domRestrict.measurable (fun _ => ⟨(0 : ℝ)⟩)
  have hcenter (y : Y) (hy : y ∈ B) : g (p y) = τ (p y) :=
    congrFun hgU ⟨p y, hpU hy⟩
  let s₀ : Y → ℝ := g ∘ p
  let Ψ := fun z : Y × ℝ => r (p z.1, s₀ z.1 + a * z.2)
  have hs₀ : Measurable s₀ := hg.comp hp
  have hreg' (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      ContDiffAt ℝ 1 r (p y, s₀ y + a * t) := by
    simpa only [s₀, Function.comp_apply, hcenter y hy] using hreg y hy t ht
  have hfloor' (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (s₀ y + a * t)| := by
    simpa only [s₀, Function.comp_apply, hcenter y hy] using hfloor y hy t ht
  have hbox : (B ×ˢ Icc lo hi).EqOn Φ Ψ := by
    intro z hz
    change r (p z.1, τ (p z.1) + a * z.2) = r (p z.1, g (p z.1) + a * z.2)
    rw [hcenter z.1 hz.1]
  have heq : Φ =ᵐ[ν] Ψ := hbox.aeEq_restrict (hB.prod measurableSet_Icc)
  have hΨ : AEMeasurable Ψ ν ∧ ν.map Ψ ≤ C • volume :=
    map_restrict_prod_Icc_le_of_affine_abs_deriv_ge μ hB ha hc p s₀ hp hs₀ r hreg' hfloor'
  refine ⟨hΨ.1.congr heq.symm, (Measure.map_congr heq).le.trans hΨ.2, ?_⟩
  intro hdom hrange
  have heqQ : Φ =ᵐ[Q] Ψ := (Measure.absolutelyContinuous_of_le_smul hdom).ae_eq heq
  have hrange' : ∀ᵐ z ∂Q, Ψ z ∈ Icc (-(R : ℝ)) (R : ℝ) := by
    filter_upwards [heqQ, hrange] with z hz hzR
    rwa [← hz]
  let bad := {x : ℝ | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * x - (i : ℝ)| < ε / (j : ℝ) ^ 2}
  have hevent : Φ ⁻¹' bad =ᵐ[Q] Ψ ⁻¹' bad := by
    filter_upwards [heqQ] with z hz
    exact congrArg (fun x => x ∈ bad) hz
  change Q (Φ ⁻¹' bad) ≤ _
  rw [measure_congr hevent]
  exact measure_diophantine_failure_le_of_affine_window
    μ hB ha hc p s₀ hp hs₀ r hreg' hfloor' Q D R hε₀ hε₁ hdom hrange'

end CriticalEmbedding.Correction.SpectralSampling

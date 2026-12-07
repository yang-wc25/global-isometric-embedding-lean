import CriticalEmbedding.NewBatch06.FixedMaterialDivisorReserve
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

open Module GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

/-- A fixed physical crossing supplies one common affine sampling window before the
draw is chosen. The actual signed spectral reserve bounds the entire observed ratio. -/
theorem exists_fixedMaterial_physical_sampling_window
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (target : Basis κ ℝ T) (red : Bhat.ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V)
    (a c₀ c₁ : κ → ℝ) (p₀ : P) (δ : ℝ) (hδ : 0 < δ)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (left : P × ℝ → Fin 2 → StrongDual ℝ Bhat.ker)
    (hjoint : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), ContDiffAt ℝ ∞ ξ z ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z)
    (hcentral :
      let row (v : κ → ℝ) : StrongDual ℝ Bhat.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 (0 : ℝ), ξ (p₀, s) = ξ₀ ∧ r (p₀, s) = r₀ ∧
        left (p₀, s) = ![row a, row (c₀ + s • c₁)]) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (u : StrongDual ℝ Bhat.ker) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm u : Bhat.ker)
    let pos (β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      (e.coord i) (A β (Q u))
    let cov (angle β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      metricRowCoefficient Hmetric Bhat (mixedStressCovector j angle β)
        (Dshape (e i) (Q u))
    let rowRef (k : κ) : StrongDual ℝ Bhat.ker :=
      (target.coord k).toContinuousLinearMap.comp red
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (rowRef k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov ξ₀ (r₀ ν) (rowRef k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (left z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov (ξ z) (r z ν) (left z h) i
    let X (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (0 < physicalRealForm X₀ F₀ a a ∧
      0 < physicalRealForm X₀ F₀ c₀ c₀ ∧ physicalRealForm X₀ F₀ a c₀ = 0 ∧
      ∀ s : ℝ, physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s) →
    ∃ q : ℚ, ∃ l t₀ r μ : ℝ,
      0 < l ∧ l < t₀ ∧ t₀ < r ∧ r < δ ∧ 0 < μ ∧
      ∃ g : P × ℝ → ℂ, ∃ H : P × ℝ → Matrix ι ι ℂ, g (p₀, t₀) = 0 ∧
        (∀ᶠ w : (P × ℝ) × ℂ in 𝓝 ((p₀, t₀), 0), physicalCompatibilityCurve
          (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
            g w.1 = w.2) ∧
        let U := fun y => rightChartColumns (physicalRightColumns (X y) b) (g y)
        let V := fun y => rightChartColumns (physicalRightColumns (F y) b) (g y)
        let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
        let actual := fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))
        let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
        (fun s => actual (p₀, s)) =ᶠ[𝓝 t₀] plane ∧ actual (p₀, t₀) = quadraticSurd q ∧
        ∃ L R η c C ρ ε : ℝ, ∃ τ : P → ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
          0 < c ∧ c < C ∧ 0 < ρ ∧ 0 < ε ∧
          (∀ j : ℕ, 0 < j → ∀ i : ℤ,
            ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|) ∧
          τ p₀ = t₀ ∧ (∀ p : P, dist p p₀ ≤ ρ →
            ContDiffAt ℝ ∞ τ p ∧ actual (p, L) + η < quadraticSurd q ∧
            quadraticSurd q + η < actual (p, R) ∧
            (∀ s ∈ Icc L R,
              let y := (p, s)
              let T := phaseRowGram (U y) (V y)
              let pos := spectralPlus (gramCross (Z y)) (gramDet (Z y))
              let neg := spectralMinus (gramCross (Z y)) (gramDet (Z y))
              (μ / 2 < deriv (fun u => actual (p, u)) s ∧ ContDiffAt ℝ ∞ actual y ∧
                ContDiffAt ℝ ∞ g y ∧ ‖g y‖ < 1 ∧ ContDiffAt ℝ ∞ U y ∧ ContDiffAt ℝ ∞ V y ∧
                phaseCompatibilityMatrix (U y) (V y) = 0 ∧ ContDiffAt ℝ ∞ H y ∧
                (H y).transpose = H y ∧ H y * U y = V y ∧ (phaseImaginaryWeight (H y)).PosDef ∧
                LinearIndependent ℂ (U y).col ∧ T.PosDef ∧ twoColumnGram (Z y) = T ∧
                0 < T.det.re ∧ 0 < pos ∧ neg < 0 ∧
                (pos : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
                (neg : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
                pos / |neg| = spectralRatio (T 0 1).im T.det.re ∧ 0 < pos / |neg|) ∧
                c < pos ∧ pos < C ∧ c < |neg| ∧ |neg| < C) ∧
            τ p ∈ Ioo L R ∧ actual (p, τ p) = quadraticSurd q ∧
              (∀ s ∈ Icc L R, actual (p, s) = quadraticSurd q ↔ s = τ p) ∧
              (∀ s ∈ Icc L R, |s - τ p| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2)) ∧
              let pos := spectralPlus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
              let neg := spectralMinus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
              ∀ u v : ℕ,
                c * ε / ((u : ℝ) + 1) ^ 2 ≤
                  |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg| ∧
                0 < |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg|) ∧
          ∃ O : Set P, ∃ width : ℝ, ∃ Ncap : ℕ, C / c < (Ncap : ℝ) ∧ IsOpen O ∧ p₀ ∈ O ∧ O ⊆ Metric.ball p₀ ρ ∧
            0 < width ∧ (∀ p ∈ O, ∀ t ∈ Icc (-1 : ℝ) 1, τ p + width * t ∈ Icc L R) ∧
            ∀ {Y : Type*} [MeasurableSpace Y] (σ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
              (param : Y → P) (hp : Measurable param) (hpO : MapsTo param B O)
              (Qdraw : Measure (Y × ℝ)) (D : ℝ≥0∞)
              {εbad : ℝ} (hbad₀ : 0 ≤ εbad) (hbad₁ : εbad ≤ 1),
              let ν := (σ.prod volume).restrict (B ×ˢ Icc (-1 : ℝ) 1)
              let Φ := fun z : Y × ℝ => actual (param z.1, τ (param z.1) + width * z.2)
              let Cden := σ B * (ENNReal.ofReal (width * (μ / 2)))⁻¹
              AEMeasurable Φ ν ∧ ν.map Φ ≤ Cden • volume ∧
                (Qdraw ≤ D • ν →
                  Qdraw {z | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
                    |(j : ℝ) * Φ z - (i : ℝ)| < εbad / (j : ℝ) ^ 2} ≤
                    D * Cden * ENNReal.ofReal (4 * (2 * (Ncap : ℝ) + 3) * εbad)) := by
  classical
  intro A Q pos cov rowRef Xref Fref X₀ F₀ Xraw Fraw X F b hcertificate
  obtain ⟨q, l, t₀, tmax, μ, hl, hlt, htr, htδ, hμ, g, H, hg, hcompat, hreserve⟩ :=
    exists_fixedMaterial_physical_shifted_divisor_reserve j Hmetric Bhat Dshape e target red
      ξ₀ r₀ a c₀ c₁ p₀ δ hδ ξ r left hjoint hcentral hcertificate
  refine ⟨q, l, t₀, tmax, μ, hl, hlt, htr, htδ, hμ, g, H, hg, hcompat, ?_⟩
  intro U Vcols Z actual plane
  obtain ⟨hplane, hroot, L, R, η, c, C, ρ, ε, τ, hlL, hLt, htR, hRr, hη, hc, hcC,
    hρ, hε, hdiv, hτ₀, hP⟩ := hreserve
  refine ⟨hplane, hroot, L, R, η, c, C, ρ, ε, τ, hlL, hLt, htR, hRr, hη, hc, hcC,
    hρ, hε, hdiv, hτ₀, hP, ?_⟩
  let width : ℝ := min (t₀ - L) (R - t₀) / 4
  have hw : 0 < width := div_pos (lt_min (sub_pos.mpr hLt) (sub_pos.mpr htR)) (by norm_num)
  have hwL : 4 * width ≤ t₀ - L := by
    dsimp only [width]
    linarith only [min_le_left (t₀ - L) (R - t₀)]
  have hwR : 4 * width ≤ R - t₀ := by
    dsimp only [width]
    linarith only [min_le_right (t₀ - L) (R - t₀)]
  let O := Metric.ball p₀ ρ ∩ interior (τ ⁻¹' Ioo (t₀ - width) (t₀ + width))
  have hO : IsOpen O := Metric.isOpen_ball.inter isOpen_interior
  have hτbase : ContinuousAt τ p₀ :=
    (hP p₀ (by simpa only [dist_self] using hρ.le)).1.continuousAt
  have htimeNh : Ioo (t₀ - width) (t₀ + width) ∈ 𝓝 (τ p₀) := by
    rw [hτ₀]
    exact Ioo_mem_nhds (sub_lt_self _ hw) (lt_add_of_pos_right _ hw)
  have hp₀ : p₀ ∈ O := ⟨Metric.mem_ball_self hρ,
    mem_interior_iff_mem_nhds.mpr (hτbase.preimage_mem_nhds htimeNh)⟩
  have hinc (p : P) (hp : p ∈ O) : dist p p₀ ≤ ρ := (Metric.mem_ball.mp hp.1).le
  have hτ : ContinuousOn τ O := fun p hp => (hP p (hinc p hp)).1.continuousAt.continuousWithinAt
  have htime (p : P) (hp : p ∈ O) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      τ p + width * t ∈ Icc L R := by
    have hpre : p ∈ τ ⁻¹' Ioo (t₀ - width) (t₀ + width) := interior_subset hp.2
    have hband : τ p ∈ Ioo (t₀ - width) (t₀ + width) := hpre
    have hlow : -width ≤ width * t := by
      simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left ht.1 hw.le
    have hhigh : width * t ≤ width := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hw.le
    exact ⟨by linarith only [hband.1, hlow, hwL, hw], by linarith only [hband.2, hhigh, hwR, hw]⟩
  obtain ⟨Ncap, hcap⟩ := exists_nat_gt (C / c)
  refine ⟨O, width, Ncap, hcap, hO, hp₀, fun _ h => h.1, hw, htime, ?_⟩
  intro Y _ σ B hB param hp hpO Qdraw D εbad hbad₀ hbad₁ ν Φ Cden
  have hreg (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ContDiffAt ℝ 1 actual (param y, τ (param y) + width * t) := by
    have hphys := (hP (param y) (hinc _ (hpO hy))).2.2.2.1 _ (htime _ (hpO hy) t ht)
    exact contDiffAt_infty.mp hphys.1.2.1 1
  have hfloor (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      μ / 2 ≤ |deriv (fun s : ℝ => actual (param y, s)) (τ (param y) + width * t)| := by
    have hphys := (hP (param y) (hinc _ (hpO hy))).2.2.2.1 _ (htime _ (hpO hy) t ht)
    exact hphys.1.1.le.trans (le_abs_self _)
  have hwindow := measure_diophantine_failure_le_of_local_center
    (lo := (-1 : ℝ)) (hi := 1) σ hB hw (half_pos hμ) hO param hp hpO τ hτ
    actual hreg hfloor Qdraw D Ncap hbad₀ hbad₁
  refine ⟨hwindow.1, hwindow.2.1, ?_⟩
  intro hdom
  have hboxν : ∀ᵐ z ∂ν, z ∈ B ×ˢ Icc (-1 : ℝ) 1 :=
    ae_restrict_mem (hB.prod measurableSet_Icc)
  have hrangeν : ∀ᵐ z ∂ν, Φ z ∈ Icc (-(Ncap : ℝ)) (Ncap : ℝ) := by
    filter_upwards [hboxν] with z hz
    have hpz := hpO hz.1
    let mark := (param z.1, τ (param z.1) + width * z.2)
    let positive := spectralPlus (gramCross (Z mark)) (gramDet (Z mark))
    let negative := spectralMinus (gramCross (Z mark)) (gramDet (Z mark))
    have hphys := (hP (param z.1) (hinc _ hpz)).2.2.2.1 _ (htime _ hpz z.2 hz.2)
    have hpLo : c < positive := hphys.2.1
    have hpHi : positive < C := hphys.2.2.1
    have hnLo : c < |negative| := hphys.2.2.2.1
    have hnpos := hc.trans hnLo
    have hpositive : 0 < positive / |negative| := div_pos (hc.trans hpLo) hnpos
    have hupper : positive / |negative| < C / c :=
      (div_lt_div_of_pos_right hpHi hnpos).trans (div_lt_div_of_pos_left (hc.trans hcC) hc hnLo)
    change -(Ncap : ℝ) ≤ positive / |negative| ∧ positive / |negative| ≤ (Ncap : ℝ)
    exact ⟨(neg_nonpos.mpr (Nat.cast_nonneg Ncap)).trans hpositive.le, (hupper.trans hcap).le⟩
  exact hwindow.2.2 hdom ((Measure.absolutelyContinuous_of_le_smul hdom).ae_le hrangeν)

end CriticalEmbedding.Correction.SpectralSampling

import CriticalEmbedding.NewBatch07.Sublevel.DirectionCoordinates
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

/-- One regularity neighborhood controls the full translated and contracted
source for every parameter, center and positive scale in the stated ranges. -/
private theorem local_haar_sampling_buffer
    {P : Type*} {E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : P × E → ℝ) (p₀ : P) (x₀ d : E) {U : Set (P × E)}
    (hU : IsOpen U) (hbase : (p₀, x₀) ∈ U)
    (hreg : ContDiffAt ℝ 1 R (p₀, x₀))
    (hdir : 0 < fderiv ℝ R (p₀, x₀) (0, d)) (L : ℝ) (hL : 0 ≤ L) :
    ∃ (Op : Set P) (W : Set E) (a₀ c : ℝ) (N : ℕ),
      IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ x₀ ∈ W ∧ 0 < a₀ ∧ 0 < c ∧
      ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ v : E, ‖v‖ ≤ L →
        (p, b + a • v) ∈ U ∧ ContDiffAt ℝ 1 R (p, b + a • v) ∧
        c ≤ fderiv ℝ R (p, b + a • v) (0, d) ∧ |R (p, b + a • v)| ≤ (N : ℝ) := by
  let slope := fun z : P × E => fderiv ℝ R z (0, d)
  let c := slope (p₀, x₀) / 2
  have hcs : c < slope (p₀, x₀) := half_lt_self hdir
  have hslope : ContinuousAt slope (p₀, x₀) :=
    (hreg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  obtain ⟨N, hN⟩ := exists_nat_gt |R (p₀, x₀)|
  let good : Set (P × E) := {z | z ∈ U ∧ ContDiffAt ℝ 1 R z ∧
    c ≤ slope z ∧ |R z| ≤ (N : ℝ)}
  have hnear : good ∈ 𝓝 (p₀, x₀) := by
    filter_upwards [hU.mem_nhds hbase, hreg.eventually (Ne.symm (ne_of_beq_false rfl)),
      hslope.tendsto.eventually_const_lt hcs, hreg.continuousAt.abs.tendsto.eventually_lt_const hN]
      with z hzU hzreg hzs hzR
    exact ⟨hzU, hzreg, hzs.le, hzR.le⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hquarter : 0 < η / 4 := by linarith only [hη]
  have hden : 0 < L + 1 := by linarith only [hL]
  refine ⟨Metric.ball p₀ (η / 4), Metric.ball x₀ (η / 4), (η / 4) / (L + 1), c, N,
    Metric.isOpen_ball, Metric.mem_ball_self hquarter, Metric.isOpen_ball,
    Metric.mem_ball_self hquarter, div_pos hquarter hden, half_pos hdir, ?_⟩
  intro p hp b hb a ha haa v hv
  have hfstep : ‖a • v‖ ≤ η / 4 := calc
    ‖a • v‖ = a * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    _ ≤ a * (L + 1) := mul_le_mul_of_nonneg_left (by linarith only [hv]) ha.le
    _ ≤ η / 4 := (le_div_iff₀ hden).mp haa
  have hshift : dist (b + a • v) b = ‖a • v‖ := by
    have hsub : b + a • v - b = a • v := by abel
    rw [dist_eq_norm, hsub]
  have hxb : dist (b + a • v) x₀ < η := by
    have ht := dist_triangle (b + a • v) b x₀
    rw [hshift] at ht
    linarith only [ht, hfstep, Metric.mem_ball.mp hb, hη]
  have hin : (p, b + a • v) ∈ Metric.ball (p₀, x₀) η := by
    apply Metric.mem_ball.mpr
    change max (dist p p₀) (dist (b + a • v) x₀) < η
    exact max_lt (by linarith only [Metric.mem_ball.mp hp, hη]) hxb
  exact hball hin

open scoped NNReal in
/-- A finite transverse box and its Haar factor fix the numerator of the
sampling bound before the scale and density are chosen. -/
private theorem local_haar_sampling_finite_price (κ : ℝ≥0) (V : ℝ≥0∞)
    (hV : V ≠ (∞ : ℝ≥0∞)) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ D : ℝ≥0,
      ((D : ℝ≥0∞) * (κ : ℝ≥0∞)) * (V * (ENNReal.ofReal (a * c))⁻¹) ≤
        (D : ℝ≥0∞) * ENNReal.ofReal (C / a) := by
  let K := (κ : ℝ) * V.toReal / c
  have hK : 0 ≤ K := div_nonneg (mul_nonneg κ.coe_nonneg ENNReal.toReal_nonneg) hc.le
  refine ⟨1 + K, add_pos_of_pos_of_nonneg zero_lt_one hK, ?_⟩
  intro a ha D
  have hscale : K / a = (κ : ℝ) * (V.toReal * (a * c)⁻¹) := by
    simp only [K, div_eq_mul_inv, mul_inv_rev]
    ring
  have heq : ENNReal.ofReal (K / a) = (κ : ℝ≥0∞) * (V * (ENNReal.ofReal (a * c))⁻¹) := by
    rw [hscale, ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hV, ENNReal.ofReal_inv_of_pos (mul_pos ha hc)]
  calc
    ((D : ℝ≥0∞) * (κ : ℝ≥0∞)) * (V * (ENNReal.ofReal (a * c))⁻¹) =
        (D : ℝ≥0∞) * ENNReal.ofReal (K / a) := by rw [heq, mul_assoc]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith : K ≤ 1 + K) ha.le)) _

open scoped NNReal in
private theorem local_haar_sampling_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure] {d : E} (hd : d ≠ 0)
    {K₀ : Set E} (hK₀ : IsCompact K₀) :
    ∃ (Y : Submodule ℝ E) (e : E ≃L[ℝ] (Y × ℝ)) (κ : ℝ≥0) (T : ℝ),
      0 < κ ∧ 1 ≤ T ∧
      (∀ (y : Y) (t : ℝ), e.symm (y, t) = (y : E) + t • d) ∧
      MapsTo e K₀ (Metric.closedBall (0 : Y) T ×ˢ Icc (-T) T) ∧
      ∀ K : Set E, MeasurableSet K → K ⊆ K₀ →
      ∀ (w : E → ℝ≥0∞) (D : ℝ≥0), (w ≤ᵐ[m.restrict K] fun _ => (D : ℝ≥0∞)) →
        ((m.restrict K).withDensity w).map e ≤
          ((D : ℝ≥0∞) * (κ : ℝ≥0∞)) •
            (((Measure.addHaar : Measure Y).prod volume).restrict
              (Metric.closedBall (0 : Y) T ×ˢ Icc (-T) T)) := by
  obtain ⟨Y, e, _, hline⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_direction_coordinates hd
  let ν : Measure Y := Measure.addHaar
  obtain ⟨κ, hκ, hfactor⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_coordinate_measure_factor m (ν.prod volume) e
  obtain ⟨T, hT, hcover⟩ :=
    (hK₀.image e.continuous).isBounded.subset_closedBall_lt 1 (0 : Y × ℝ)
  let box := Metric.closedBall (0 : Y) T ×ˢ Icc (-T) T
  have hbox : MapsTo e K₀ box := by
    intro v hv
    have hv' : ‖e v‖ ≤ T := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hcover (mem_image_of_mem e hv)
    have hy := (norm_fst_le (e v)).trans hv'
    have ht : |(e v).2| ≤ T := (norm_snd_le (e v)).trans hv'
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hy, abs_le.mp ht⟩
  refine ⟨Y, e, κ, T, hκ, hT.le, hline, hbox, ?_⟩
  intro K hK hKK₀ w D hw
  have hsource : (m.restrict K).withDensity w ≤ (D : ℝ≥0∞) • m.restrict K := by
    simpa only [withDensity_const] using withDensity_mono hw
  apply Measure.le_iff.2
  intro S hS
  change ((m.restrict K).withDensity w).map e S ≤
    (((D : ℝ≥0∞) * (κ : ℝ≥0∞)) • ((ν.prod volume).restrict box)) S
  rw [Measure.map_apply e.continuous.measurable hS]
  calc
    (m.restrict K).withDensity w (e ⁻¹' S) ≤
        ((D : ℝ≥0∞) • m.restrict K) (e ⁻¹' S) := hsource _
    _ = (D : ℝ≥0∞) * m ((e ⁻¹' S) ∩ K) := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hK]
    _ ≤ (D : ℝ≥0∞) * m (e ⁻¹' (S ∩ box)) := by
      have hsub : (e ⁻¹' S) ∩ K ⊆ e ⁻¹' (S ∩ box) := by
        intro v hv
        exact ⟨hv.1, hbox (hKK₀ hv.2)⟩
      exact mul_le_mul_right (measure_mono (μ := m) hsub) _
    _ = _ := by
      rw [hfactor (S ∩ box), Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hS, mul_assoc]

/-- The scalar law and the Diophantine event of the actual draw on the original
angle space. The coordinate change is made only to apply the affine slice estimate. -/
private theorem local_haar_sampling_event
    {P : Type*} {E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (R : P × E → ℝ) (p : P) (b d : E) (Y : Submodule ℝ E) (e : E ≃L[ℝ] (Y × ℝ))
    (hline : ∀ (y : Y) (t : ℝ), e.symm (y, t) = (y : E) + t • d)
    (ν : Measure Y) {B : Set Y} (hB : MeasurableSet B) (T : ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (N : ℕ)
    (hbox : ∀ y ∈ B, ∀ t ∈ Icc (-T) T,
      let u := (p, b + a • e.symm (y, t))
      ContDiffAt ℝ 1 R u ∧ c ≤ fderiv ℝ R u (0, d) ∧ |R u| ≤ (N : ℝ))
    (Q : Measure E) (Dκ : ℝ≥0∞)
    (hdom : Q.map e ≤ Dκ • ((ν.prod volume).restrict (B ×ˢ Icc (-T) T)))
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let Φ := fun θ : E => R (p, b + a • θ)
    let price := Dκ * (ν B * (ENNReal.ofReal (a * c))⁻¹)
    AEMeasurable Φ Q ∧ Q.map Φ ≤ price • volume ∧
      Q {θ | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * Φ θ - (i : ℝ)| < ε / (j : ℝ) ^ 2} ≤
        price * ENNReal.ofReal (4 * (2 * (N : ℝ) + 3) * ε) := by
  intro Φ price
  let σ := (ν.prod volume).restrict (B ×ˢ Icc (-T) T)
  let C := ν B * (ENNReal.ofReal (a * c))⁻¹
  let param (y : Y) : E := a • (y : E)
  let pointMap (q : E × ℝ) : P × E := (p, b + q.1) + q.2 • ((0 : P), d)
  let r := R ∘ pointMap
  let Ψ := fun z : Y × ℝ => r (param z.1, (0 : ℝ) + a * z.2)
  have hparam : Measurable param :=
    (continuous_const.smul continuous_subtype_val).measurable
  have hlift : ContDiff ℝ 1 pointMap :=
    (contDiff_const.prodMk (contDiff_const.add contDiff_fst)).add
      (contDiff_snd.smul contDiff_const)
  have hpoint (y : Y) (t : ℝ) : pointMap (param y, (0 : ℝ) + a * t) =
      (p, b + a • e.symm (y, t)) := by
    rw [hline]
    apply Prod.ext
    · change p + (0 + a * t) • (0 : P) = p
      simp
    · change b + a • (y : E) + (0 + a * t) • d = b + a • ((y : E) + t • d)
      simp only [zero_add, smul_add, smul_smul, add_assoc]
  have hreg (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ContDiffAt ℝ 1 R (pointMap (param y, 0 + a * t)) := by
    rw [hpoint]
    exact (hbox y hy t ht).1
  have hslope (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      c ≤ |deriv (fun s : ℝ => r (param y, s)) (0 + a * t)| := by
    have hpath : HasDerivAt (fun s : ℝ => pointMap (param y, s)) ((0 : P), d) (0 + a * t) := by
      simpa only [pointMap, one_smul] using
        (((hasDerivAt_id' (0 + a * t)).smul_const ((0 : P), d)).const_add (p, b + param y))
    have hder : HasDerivAt (fun s : ℝ => r (param y, s))
        (fderiv ℝ R (pointMap (param y, 0 + a * t)) (0, d)) (0 + a * t) :=
      ((hreg y hy t ht).differentiableAt_one.hasFDerivAt).comp_hasDerivAt _ hpath
    rw [hder.deriv, hpoint]
    exact (hbox y hy t ht).2.1.trans (le_abs_self _)
  have hwindow : AEMeasurable Ψ σ ∧ σ.map Ψ ≤ C • volume :=
    map_restrict_prod_Icc_le_of_affine_abs_deriv_ge (lo := -T) (hi := T)
      ν hB ha hc param (fun _ => 0) hparam measurable_const r
      (fun y hy t ht => (hreg y hy t ht).comp _ hlift.contDiffAt) hslope
  have he : Measurable (e : E → Y × ℝ) :=
    (continuous_fst.comp e.continuous).measurable.prodMk
      (continuous_snd.comp e.continuous).measurable
  have heq (z : Y × ℝ) : Ψ z = R (p, b + a • e.symm z) :=
    congrArg R (hpoint z.1 z.2)
  have hback : Ψ ∘ e = Φ := by
    funext θ
    change Ψ (e θ) = R (p, b + a • θ)
    rw [heq, e.symm_apply_apply]
  have hΨ : AEMeasurable Ψ (Q.map e) :=
    hwindow.1.mono_ac (Measure.absolutelyContinuous_of_le_smul hdom)
  have hΦ : AEMeasurable Φ Q := by
    rw [← hback]
    exact hΨ.comp_measurable he
  have hmap : (Q.map e).map Ψ = Q.map Φ := by
    rw [hΨ.map_map_of_aemeasurable he.aemeasurable, hback]
  have hdens : Q.map Φ ≤ price • volume := by
    rw [← hmap]
    apply Measure.le_iff.2
    intro s hs
    calc
      (Q.map e).map Ψ s = Q.map e (Ψ ⁻¹' s) := Measure.map_apply_of_aemeasurable hΨ hs
      _ ≤ (Dκ • σ) (Ψ ⁻¹' s) := hdom _
      _ = Dκ * σ.map Ψ s := by rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hwindow.1 hs]
      _ ≤ Dκ * (C • (volume : Measure ℝ)) s := mul_le_mul_right (hwindow.2 s) Dκ
      _ = (price • (volume : Measure ℝ)) s := by
        simp only [Measure.smul_apply, smul_eq_mul, price, C, mul_assoc]
  refine ⟨hΦ, hdens, ?_⟩
  have hboxσ : ∀ᵐ z ∂σ, z ∈ B ×ˢ Icc (-T) T := ae_restrict_mem (hB.prod measurableSet_Icc)
  have hrangeσ : ∀ᵐ z ∂σ, Ψ z ∈ Icc (-(N : ℝ)) (N : ℝ) := by
    filter_upwards [hboxσ] with z hz
    rw [heq]
    exact abs_le.mp (hbox z.1 hz.1 z.2 hz.2).2.2
  have hrangeQ : ∀ᵐ θ ∂Q, Φ θ ∈ Icc (-(N : ℝ)) (N : ℝ) := by
    rw [← hback]
    exact ae_of_ae_map he.aemeasurable ((Measure.absolutelyContinuous_of_le_smul hdom).ae_le hrangeσ)
  let bad := CriticalEmbedding.ThirdBatch08.boundedRatioBadSet N ε
  let failure := {θ : E | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
    |(j : ℝ) * Φ θ - (i : ℝ)| < ε / (j : ℝ) ^ 2}
  have hevent : failure =ᵐ[Q] Φ ⁻¹' bad := by
    filter_upwards [hrangeQ] with θ hθ
    exact propext ⟨fun h => ⟨hθ, h⟩, fun h => h.2⟩
  calc
    Q failure = Q (Φ ⁻¹' bad) := measure_congr hevent
    _ = Q.map Φ bad := (Measure.map_apply_of_aemeasurable hΦ
      (CriticalEmbedding.ThirdBatch08.measurableSet_boundedRatioBadSet N ε)).symm
    _ ≤ (price • (volume : Measure ℝ)) bad := hdens bad
    _ = price * volume bad := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ _ := mul_le_mul_right
      (CriticalEmbedding.ThirdBatch08.volume_boundedRatioBadSet_le N hε₀ hε₁) price

open scoped NNReal in
/-- A joint regularity germ and a genuine nonzero raw direction give a common
sampling window for the original Haar source. The compact source is fixed before
the material, center, scale, measurable subsource and density are chosen. -/
theorem exists_local_haar_sampling_window
    {P : Type*} {E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]
    (R : P × E → ℝ) (p₀ : P) (x₀ d : E) {U : Set (P × E)}
    (hU : IsOpen U) (hbase : (p₀, x₀) ∈ U)
    (hreg : ContDiffAt ℝ 1 R (p₀, x₀))
    (hdir : 0 < fderiv ℝ R (p₀, x₀) (0, d))
    {K₀ : Set E} (hK₀ : IsCompact K₀) :
    ∃ (Op : Set P) (W : Set E) (a₀ C : ℝ) (N : ℕ),
      IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ x₀ ∈ W ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        MapsTo (fun v : E => (p, b + a • v)) K₀ U ∧
        ∀ K : Set E, MeasurableSet K → K ⊆ K₀ →
        ∀ (w : E → ℝ≥0∞) (D : ℝ≥0), (w ≤ᵐ[m.restrict K] fun _ => (D : ℝ≥0∞)) →
          let Q := (m.restrict K).withDensity w
          let Φ := fun v : E => R (p, b + a • v)
          AEMeasurable Φ Q ∧
            Q.map Φ ≤ ((D : ℝ≥0∞) * ENNReal.ofReal (C / a)) • volume ∧
            ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
              Q {v | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
                |(j : ℝ) * Φ v - (i : ℝ)| < ε / (j : ℝ) ^ 2} ≤
                (D : ℝ≥0∞) * ENNReal.ofReal (C / a) *
                  ENNReal.ofReal (4 * (2 * (N : ℝ) + 3) * ε) := by
  have hd : d ≠ 0 := by
    intro hz
    have h0 : ((0 : P), d) = (0 : P × E) :=
      congrArg (fun v : E => ((0 : P), v)) hz
    exact (lt_irrefl (0 : ℝ)) (by simpa only [h0, map_zero] using hdir)
  obtain ⟨Y, e, κ, T, hκ, hT, hline, hcover, hdom⟩ :=
    local_haar_sampling_source m hd hK₀
  let ν : Measure Y := Measure.addHaar
  let B : Set Y := Metric.closedBall (0 : Y) T
  let L := T * (1 + ‖d‖)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hL : 0 ≤ L := mul_nonneg hT₀ (by positivity)
  have hnorm (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖e.symm (y, t)‖ ≤ L := by
    have hy' : ‖(y : E)‖ ≤ T := by
      rw [Submodule.norm_coe y]
      simpa only [B, Metric.mem_closedBall, dist_zero_right] using hy
    have ht' : |t| ≤ T := abs_le.mpr ht
    rw [hline]
    calc
      ‖(y : E) + t • d‖ ≤ ‖(y : E)‖ + |t| * ‖d‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (y : E) (t • d)
      _ ≤ T + T * ‖d‖ := add_le_add hy' (mul_le_mul_of_nonneg_right ht' (norm_nonneg d))
      _ = L := by dsimp only [L]; ring
  obtain ⟨Op, W, a₀, c, N, hOp, hp₀, hW, hx₀, ha₀, hc, hbuffer⟩ :=
    local_haar_sampling_buffer R p₀ x₀ d hU hbase hreg hdir L hL
  have hV : ν B < (∞ : ℝ≥0∞) := by
    exact (isCompact_closedBall (0 : Y) T).measure_lt_top
  obtain ⟨C, hC, hprice⟩ := local_haar_sampling_finite_price κ (ν B) hV.ne c hc
  refine ⟨Op, W, a₀, C, N, hOp, hp₀, hW, hx₀, ha₀, hC, ?_⟩
  intro p hp b hb a ha haa
  have hbox (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ContDiffAt ℝ 1 R (p, b + a • e.symm (y, t)) ∧
        c ≤ fderiv ℝ R (p, b + a • e.symm (y, t)) (0, d) ∧
        |R (p, b + a • e.symm (y, t))| ≤ (N : ℝ) :=
    (hbuffer p hp b hb a ha haa (e.symm (y, t)) (hnorm y hy t ht)).2
  refine ⟨?_, ?_⟩
  · intro v hv
    have hvbox := hcover hv
    have hvnorm : ‖v‖ ≤ L := by
      have h := hnorm (e v).1 hvbox.1 (e v).2 hvbox.2
      change ‖e.symm (e v)‖ ≤ L at h
      simpa only [e.symm_apply_apply] using h
    exact (hbuffer p hp b hb a ha haa v hvnorm).1
  · intro K hK hKK₀ w D hw Q Φ
    have hlaw := hdom K hK hKK₀ w D hw
    have hzero := local_haar_sampling_event R p b d Y e hline ν
      (B := B) measurableSet_closedBall T ha hc N hbox Q
      ((D : ℝ≥0∞) * (κ : ℝ≥0∞)) hlaw (ε := 0) le_rfl zero_le_one
    have hcost := hprice a ha D
    refine ⟨hzero.1, ?_, ?_⟩
    · apply Measure.le_iff.2
      intro A hA
      calc
        Q.map Φ A ≤
            ((((D : ℝ≥0∞) * (κ : ℝ≥0∞)) *
              (ν B * (ENNReal.ofReal (a * c))⁻¹)) • (volume : Measure ℝ)) A :=
          hzero.2.1 A
        _ = (((D : ℝ≥0∞) * (κ : ℝ≥0∞)) *
              (ν B * (ENNReal.ofReal (a * c))⁻¹)) * volume A := by
          rw [Measure.smul_apply, smul_eq_mul]
        _ ≤ ((D : ℝ≥0∞) * ENNReal.ofReal (C / a)) * volume A := by
          simpa only [mul_comm] using mul_le_mul_right hcost (volume A)
        _ = (((D : ℝ≥0∞) * ENNReal.ofReal (C / a)) • (volume : Measure ℝ)) A := by
          rw [Measure.smul_apply, smul_eq_mul]
    · intro ε hε₀ hε₁
      have hevent := local_haar_sampling_event R p b d Y e hline ν
        (B := B) measurableSet_closedBall T ha hc N hbox Q
        ((D : ℝ≥0∞) * (κ : ℝ≥0∞)) hlaw hε₀ hε₁
      exact hevent.2.2.trans (by
        simpa only [mul_comm] using mul_le_mul_right hcost
          (ENNReal.ofReal (4 * (2 * (N : ℝ) + 3) * ε)))

end CriticalEmbedding.Correction.SpectralSampling


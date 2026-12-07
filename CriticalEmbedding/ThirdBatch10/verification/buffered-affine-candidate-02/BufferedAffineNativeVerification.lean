import CriticalEmbedding.ThirdBatch10.BufferedSubmersion

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace CriticalEmbedding.ThirdBatch10

private theorem bufferedAffineReplay {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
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

universe uBufferedAffine vBufferedAffine

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check (@bufferedAffineReplay.{uBufferedAffine, vBufferedAffine} :
  ∀ {P : Type uBufferedAffine} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {Y : Type vBufferedAffine} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    {lo hi a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Y → P) (s₀ : Y → ℝ)
    (hp : Measurable p) (hs₀ : Measurable s₀) (r : P × ℝ → ℝ)
    (hreg : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ContDiffAt ℝ 1 r (p y, s₀ y + a * t))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (s₀ y + a * t)|),
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Φ := fun z : Y × ℝ => r (p z.1, s₀ z.1 + a * z.2)
    AEMeasurable Φ σ ∧ σ.map Φ ≤ (μ B * (ENNReal.ofReal (a * c))⁻¹) • volume)

set_option pp.proofs false in
#print bufferedAffineReplay

example {P : Type uBufferedAffine} [gP : NormedAddCommGroup P] [nP : NormedSpace ℝ P]
    [mP : MeasurableSpace P] [bP : BorelSpace P]
    {Y : Type vBufferedAffine} [mY : MeasurableSpace Y] (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    {lo hi a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : Y → P) (s₀ : Y → ℝ)
    (hp : Measurable p) (hs₀ : Measurable s₀) (r : P × ℝ → ℝ)
    (hreg : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ContDiffAt ℝ 1 r (p y, s₀ y + a * t))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => r (p y, s)) (s₀ y + a * t)|) :
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Φ := fun z : Y × ℝ => r (p z.1, s₀ z.1 + a * z.2)
    AEMeasurable Φ σ ∧ σ.map Φ ≤ (μ B * (ENNReal.ofReal (a * c))⁻¹) • volume :=
  @bufferedAffineReplay.{uBufferedAffine, vBufferedAffine}
    P gP nP mP bP Y mY μ B hB lo hi a c ha hc p s₀ hp hs₀ r hreg hfloor

#print axioms bufferedAffineReplay
#print axioms map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer
#print axioms map_restrict_prod_Icc_le_of_abs_deriv_ge

end CriticalEmbedding.ThirdBatch10

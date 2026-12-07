import CriticalEmbedding.ThirdBatch10.SubmersionSlicing

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace CriticalEmbedding.ThirdBatch10

theorem map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    (W : Set (Y × ℝ)) (hW : MeasurableSet W) (f : Y × ℝ → ℝ)
    (hf : Measurable (fun z : W => f (z : Y × ℝ)))
    (hbuffer : ∀ y ∈ B, ∀ t ∈ Icc lo hi, ∀ᶠ s : ℝ in 𝓝 t, (y, s) ∈ W)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun s : ℝ => f (y, s)) t|) :
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    AEMeasurable f σ ∧ σ.map f ≤ (μ B * (ENNReal.ofReal c)⁻¹) • volume := by
  intro σ
  obtain ⟨g, hg, hrestrict⟩ :=
    (MeasurableEmbedding.subtype_coe hW).exists_measurable_extend hf (fun _ => ⟨(0 : ℝ)⟩)
  have heqW (z : Y × ℝ) (hz : z ∈ W) : g z = f z :=
    congrFun hrestrict ⟨z, hz⟩
  have hgfloor (y : Y) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      c ≤ |deriv (fun s : ℝ => g (y, s)) t| := by
    have heq : (fun s : ℝ => g (y, s)) =ᶠ[𝓝 t] (fun s : ℝ => f (y, s)) :=
      (hbuffer y hy t ht).mono fun s hs => heqW (y, s) hs
    rw [heq.deriv_eq]
    exact hfloor y hy t ht
  have hbound : σ.map g ≤ (μ B * (ENNReal.ofReal c)⁻¹) • volume :=
    map_restrict_prod_Icc_le_of_abs_deriv_ge μ hB hc hg hgfloor
  have hbox : (B ×ˢ Icc lo hi).EqOn f g := by
    intro z hz
    exact (heqW z (hbuffer z.1 hz.1 z.2 hz.2).self_of_nhds).symm
  have hae : f =ᵐ[σ] g := hbox.aeEq_restrict (hB.prod measurableSet_Icc)
  exact ⟨hg.aemeasurable.congr hae.symm, (Measure.map_congr hae).le.trans hbound⟩

end CriticalEmbedding.ThirdBatch10

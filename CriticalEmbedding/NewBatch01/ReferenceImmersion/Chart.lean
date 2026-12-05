import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Restrict an already selected smooth family to the same smooth readout. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

/-- A reference analytic readout remains smooth on a common smaller image
neighborhood of the original family, and splits each actual slice derivative. -/
theorem exists_smooth_family_readout_restriction
    {P E Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (σ : P × Z → E) (Ψ : E → Z) (p₀ : P) (z₀ : Z)
    {U : Set P} {W : Set Z} {X : Set E}
    (hU : IsOpen U) (hp : p₀ ∈ U)
    (hW : IsOpen W) (hz : z₀ ∈ W)
    (hX : IsOpen X) (hx : σ (p₀, z₀) ∈ X)
    (hσ : ContDiffOn ℝ ∞ σ (U ×ˢ W))
    (hleft : ∀ p ∈ U, ∀ z ∈ W, Ψ (σ (p, z)) = z)
    (hΨ : AnalyticAt ℝ Ψ (σ (p₀, z₀))) :
    ∃ (U' : Set P) (W' : Set Z) (X' : Set E),
      IsOpen U' ∧ p₀ ∈ U' ∧ U' ⊆ U ∧
      IsOpen W' ∧ z₀ ∈ W' ∧ W' ⊆ W ∧
      IsOpen X' ∧ σ (p₀, z₀) ∈ X' ∧ X' ⊆ X ∧
      AnalyticOnNhd ℝ Ψ X' ∧ MapsTo σ (U' ×ˢ W') X' ∧
      ContDiffOn ℝ ∞ σ (U' ×ˢ W') ∧
      ∀ p ∈ U', ∀ z ∈ W',
        ContDiffAt ℝ ∞ (fun y => σ (p, y)) z ∧
        ContDiffAt ℝ ∞ Ψ (σ (p, z)) ∧
        Ψ ∘ (fun y => σ (p, y)) =ᶠ[𝓝 z] id ∧
        (fderiv ℝ Ψ (σ (p, z))).comp
          (fderiv ℝ (fun y => σ (p, y)) z) = ContinuousLinearMap.id ℝ Z ∧
        Function.Injective (fderiv ℝ (fun y => σ (p, y)) z) := by
  obtain ⟨B, hB, hBopen, hbaseB⟩ := mem_nhds_iff.mp hΨ.eventually_analyticAt
  let X' := X ∩ B
  have hX' : IsOpen X' := hX.inter hBopen
  have hx' : σ (p₀, z₀) ∈ X' := ⟨hx, hbaseB⟩
  have han : AnalyticOnNhd ℝ Ψ X' := fun _ hy => hB hy.2
  have hbaseSmooth : ContDiffAt ℝ ∞ σ (p₀, z₀) :=
    hσ.contDiffAt ((hU.prod hW).mem_nhds ⟨hp, hz⟩)
  have himage : ∀ᶠ q in 𝓝 (p₀, z₀), σ q ∈ X' :=
    hbaseSmooth.continuousAt.tendsto.eventually (hX'.mem_nhds hx')
  obtain ⟨U₁, W₁, hU₁, hp₁, hW₁, hz₁, hUW⟩ := mem_nhds_prod_iff'.mp himage
  let U' := U ∩ U₁
  let W' := W ∩ W₁
  have hU' : IsOpen U' := hU.inter hU₁
  have hW' : IsOpen W' := hW.inter hW₁
  have hmap : MapsTo σ (U' ×ˢ W') X' := fun _ hq => hUW ⟨hq.1.2, hq.2.2⟩
  have hsmooth : ContDiffOn ℝ ∞ σ (U' ×ˢ W') :=
    hσ.mono (Set.prod_mono inter_subset_left inter_subset_left)
  refine ⟨U', W', X', hU', ⟨hp, hp₁⟩, inter_subset_left,
    hW', ⟨hz, hz₁⟩, inter_subset_left, hX', hx', inter_subset_left,
    han, hmap, hsmooth, ?_⟩
  intro p hp' z hz'
  have hs : ContDiffAt ℝ ∞ (fun y => σ (p, y)) z :=
    (hsmooth.contDiffAt ((hU'.prod hW').mem_nhds ⟨hp', hz'⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hr : ContDiffAt ℝ ∞ Ψ (σ (p, z)) :=
    (han _ (hmap ⟨hp', hz'⟩)).contDiffAt
  have hl : Ψ ∘ (fun y => σ (p, y)) =ᶠ[𝓝 z] id := by
    filter_upwards [hW'.mem_nhds hz'] with y hy
    exact hleft p hp'.1 y hy.1
  have hd : (fderiv ℝ Ψ (σ (p, z))).comp
      (fderiv ℝ (fun y => σ (p, y)) z) = ContinuousLinearMap.id ℝ Z :=
    ((hr.differentiableAt (by simp)).hasFDerivAt.comp z
      (hs.differentiableAt (by simp)).hasFDerivAt).fderiv.symm.trans
        ((hl.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  have hlinv : Function.LeftInverse (fderiv ℝ Ψ (σ (p, z)))
      (fderiv ℝ (fun y => σ (p, y)) z) := fun v =>
    congrArg (fun L : Z →L[ℝ] Z => L v) hd
  exact ⟨hs, hr, hl, hd, hlinv.injective⟩

end CriticalEmbedding.NewBatch01

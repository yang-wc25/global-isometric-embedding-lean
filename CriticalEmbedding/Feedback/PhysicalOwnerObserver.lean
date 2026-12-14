import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Convergence.PhysicalMixedChartSources
import CriticalEmbedding.Convergence.PhysicalIntegerPacket

/-! Transport directions to the original room, using the transition
price already fixed by the observation atlas and its closed windows.
The tests on the two components may have independent coefficients. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M idx κ I : Type*} [Fintype idx] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

theorem owner_velocity_transition (site : MixedPhysicalSite κ idx n M)
    (o i : idx) (z e : X) (seen : z ∈ site.obs o)
    (hit : (site.chart o).symm z ∈ (site.chart i).source)
    (f : M → Y) (hf : ContMDiff IM IY ∞ f) :
    let d := site.chart o
    let b := site.chart i
    let R := (b : M → X) ∘ (d.symm : X → M)
    fderiv ℝ (f ∘ (d.symm : X → M)) z e =
      fderiv ℝ (f ∘ (b.symm : X → M)) (R z) (fderiv ℝ R z e) := by
  intro d b R
  have hd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hb := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have hz : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  rw [fderiv_chart_repr_apply f d hd hz (hf.contMDiffAt.mdifferentiableAt (by simp)),
      fderiv_chart_repr_apply f b hb (show R z ∈ b.target from b.map_source hit) (hf.contMDiffAt.mdifferentiableAt (by simp))]
  exact weightChartVelocity_chart_transition b d hb hd f z e hz hit

#print axioms owner_velocity_transition

theorem owner_observed_direction (site : MixedPhysicalSite κ idx n M)
    (o i : idx) (z e : X) (seen : z ∈ site.obs o)
    (hit : (site.chart o).symm z ∈ site.window i) (unit : ‖e‖ ≤ 1) :
    let d := site.chart o
    let b := site.chart i
    let T := site.transition 0
    1 ≤ T ∧ ∃ v : X, ‖v‖ ≤ 1 ∧ ∀ f : M → Y, ContMDiff IM IY ∞ f →
      fderiv ℝ (f ∘ (d.symm : X → M)) z e =
        T • fderiv ℝ (f ∘ (b.symm : X → M)) (b (d.symm z)) v := by
  intro d b T
  let R := (b : M → X) ∘ (d.symm : X → M)
  obtain ⟨one,paid⟩ := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside 0
  have pos : 0 < T := zero_lt_one.trans_le one
  have price : ‖fderiv ℝ R z‖ ≤ T := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using
      paid site.center site.scale site.smallScale i o z seen hit 1 le_rfl (by omega)
  let w := fderiv ℝ R z e
  have held : ‖w‖ ≤ T := ((fderiv ℝ R z).le_opNorm e).trans
    ((mul_le_of_le_one_right (norm_nonneg _) unit).trans price)
  refine ⟨one,T⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,← div_eq_inv_mul]
    exact (div_le_one pos).mpr held
  · intro f hf
    have active : d.symm z ∈ b.source := site.inside i hit
    rw [owner_velocity_transition site o i z e seen active f hf,map_smul,
      smul_inv_smul₀ pos.ne'] <;> rfl

#print axioms owner_observed_direction

theorem owner_observed_rows (site : MixedPhysicalSite κ idx n M)
    (o i : idx) (z e : X) (seen : z ∈ site.obs o)
    (hit : (site.chart o).symm z ∈ site.window i) (unit : ‖e‖ ≤ 1)
    (layer : PhysicalBand n M) (place : I → Fin layer.count) (K : Submodule ℝ Y)
    (limit B : ℝ) (a b : I → ℝ) (ha : ∀ j, |a j| ≤ limit) (hb : ∀ j, |b j| ≤ limit) :
    let x := (site.chart o).symm z
    let real := fun j => layer.primary.realPosition (place j)
    let imag := fun j => layer.primary.imagPosition (place j)
    let vel := fun (r : idx) (y w : X) (f : M → Y) => fderiv ℝ (f ∘ ((site.chart r).symm : X → M)) y w
    (∀ v : X, ‖v‖ ≤ 1 → ∀ u t : I → ℝ, (∀ j, |u j| ≤ limit) → (∀ j, |t j| ≤ limit) →
      let read := vel i (site.chart i x) v
      let out := ∑ j, (u j • read (real j) + t j • read (imag j))
      ‖out-K.starProjection out‖ ≤ B) →
    ∀ s : I → ℝ, (∀ j, |s j| ≤ 1) →
      let read := vel o z e
      let out := ∑ j, s j • (a j • read (real j) + b j • read (imag j))
      ‖out-K.starProjection out‖ ≤ site.transition 0*B := by
  intro x real imag vel paid s hs read out
  obtain ⟨one,v,small,same⟩ := owner_observed_direction site o i z e seen hit unit
  let T := site.transition 0
  let own := vel i (site.chart i x) v
  let row := ∑ j, ((s j*a j) • own (real j) + (s j*b j) • own (imag j))
  have scaled (w : I → ℝ) (hw : ∀ j, |w j| ≤ limit) (j : I) : |s j*w j| ≤ limit := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs j)).trans (hw j)
  have localBound : ‖row-K.starProjection row‖ ≤ B :=
    paid v small _ _ (scaled a ha) (scaled b hb)
  have align : out = T • row := by
    unfold out row
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have re : read (real j) = T • own (real j) := same _ (layer.primary.realSmooth (place j))
    have im : read (imag j) = T • own (imag j) := same _ (layer.primary.imagSmooth (place j))
    rw [re,im,smul_add,smul_add]
    simp only [smul_smul]
    congr 2 <;> ring
  rw [align,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans one)]
  exact mul_le_mul_of_nonneg_left localBound (zero_le_one.trans one)

#print axioms owner_observed_rows
end CriticalEmbedding.Feedback.PhysicalBand

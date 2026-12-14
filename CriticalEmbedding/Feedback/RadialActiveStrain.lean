import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

/-! Read the linear strain of the complete reweighted Gaussian field at
the chosen observer. Derivatives of the change of coordinates, including
both transported directions, act before the signed sum is priced. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

section ActualRead

/-- The phase belongs to the original slot. Both test vectors pass
through the derivative of the actual change of coordinates before
the cosine and sine quadratures are combined. -/
def radialSlotRead {site : Site} (B : FixedGaussianMaterial site) (o : L) (u v y : X) : ℝ :=
  let back := (B.chart : M → X) ∘ ((site.chart o).symm : X → M)
  B.spatialSite.sourceProjection site.reference site.σ
    (fderiv ℝ back y u) (fderiv ℝ back y v) (back y)

private theorem radial_slot_derivative {site : Site} (B : FixedGaussianMaterial site)
    (o : L) (u v z : X) (hz : z ∈ (site.chart o).target) (k : ℕ) :
    let f := fun y => chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ
      site.reference (B.onManifold B.nativeReal)) y u v
    iteratedFDeriv ℝ k f z =
      if (site.chart o).symm z ∈ B.chart.symm '' B.body
      then iteratedFDeriv ℝ k (radialSlotRead B o u v) z else 0 := by
  intro f
  let e := site.chart o
  let Q := B.onManifold B.nativeReal
  by_cases hit : e.symm z ∈ B.chart.symm '' B.body
  · rw [if_pos hit]
    have he : e ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have home : e.symm z ∈ B.chart.source := by
      obtain ⟨x,hx,atPoint⟩ := hit
      rw [← atPoint]
      exact B.chart.map_target (B.target hx)
    have localRead : f =ᶠ[𝓝 z] radialSlotRead B o u v := by
      filter_upwards [(e.isOpen_inter_preimage_symm B.chart.open_source).mem_nhds
        (show z ∈ e.target ∩ (e.symm : X → M) ⁻¹' B.chart.source from ⟨hz,home⟩)] with y hy
      let back := (B.chart : M → X) ∘ (e.symm : X → M)
      have move (P : M → Y) (w : X) :
          weightChartVelocity e P y w =
            weightChartVelocity B.chart P (back y) (fderiv ℝ back y w) :=
        weightChartVelocity_chart_transition B.chart e B.spatialSite.maximal he P y w hy.1 hy.2
      change site.σ⁻¹ * (inner ℝ (weightChartVelocity e site.reference y u)
        (weightChartVelocity e Q y v) + inner ℝ (weightChartVelocity e Q y u)
        (weightChartVelocity e site.reference y v)) = _
      rw [move site.reference u,move Q v,move Q u,move site.reference v]
      exact B.spatialSite.sourceProjection_eqOn site.reference site.σ
        (fderiv ℝ back y u) (fderiv ℝ back y v) (B.chart.map_source hy.2)
    exact (localRead.iteratedFDeriv ℝ k).eq_of_nhds
  rw [if_neg hit]
  have away : e.symm z ∉ tsupport Q := fun mem => hit (B.real_spec.2.1 mem)
  have zero : f =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    have outside : IsOpen (e.target ∩ (e.symm : X → M) ⁻¹' (tsupport Q)ᶜ) :=
      e.isOpen_inter_preimage_symm (isClosed_tsupport Q).isOpen_compl
    filter_upwards [outside.mem_nhds (show z ∈ e.target ∩
      (e.symm : X → M) ⁻¹' (tsupport Q)ᶜ from ⟨hz,away⟩)] with y hy
    have gone := quarticMetricPath_off_support site.reference Q (e.symm y) hy.2
      (inverseChartTangent e y u) (inverseChartTangent e y v)
    rw [deriv_actual_metric_path site.reference Q site.smooth B.real_spec.1] at gone
    change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference Q (e.symm y)
      (inverseChartTangent e y u) (inverseChartTangent e y v) = 0
    rw [gone,mul_zero]
  simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply] using (zero.iteratedFDeriv ℝ k).eq_of_nhds

private theorem radial_real_read_smooth (site : Site) (o : L) (Q : M → Y)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Q) (u v : X) :
    let e := site.chart o
    ContDiffOn ℝ ∞ (fun y => chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference Q) y u v) e.target := by
  intro e
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffOn ℝ ∞ (chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference Q)) e.target := by
    change ContDiffOn ℝ ∞ (chartTensorField e
      (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference Q)) e.target
    rw [chartTensorField_smul]
    exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul site.σ⁻¹
  exact (reg.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))

/-- At an observer, take the norm only after adding the signed derivatives
of all active physical slots. The scalar attached to each slot is
constant in space. The active set is evaluated after differentiation,
including its boundary. -/
theorem radial_active_projection_jet (site : Site) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (ρ : Fin W.weight.count → ℝ) (zero : W.weight.mean = 0)
    (re : ∀ i, W.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal)
    (o : L) (u v z : X) (hz : z ∈ site.obs o) (m : ℕ) {cap : ℝ} (nn : 0 ≤ cap) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let e := site.chart o
    let live := activeIntegerPacketModes site.chart (fun i => (src i).source)
      (fun i => (src i).body) o z
    let f := fun y => chartTensorField e (linearStrain (I:=IM) site.σ site.reference
      W.weight.field) y u v
    ForcingJet m δ e.target {z} f cap ↔
      ∀ k ≤ m, site.δ^k * ‖∑ i ∈ live, ρ i •
        iteratedFDeriv ℝ k (radialSlotRead (src i) o u v) z‖ ≤ cap := by
  intro δ e live f
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  let Q := fun i => (src i).onManifold (src i).nativeReal
  let g := fun i y => chartTensorField e
    (linearStrain (I:=IM) site.σ site.reference (Q i)) y u v
  let part := fun i y => ρ i • g i y
  have sg (i) : ContDiffOn ℝ ∞ (g i) e.target :=
    radial_real_read_smooth site o (Q i) (src i).real_spec.1 u v
  have sp (i) : ContDiffOn ℝ ∞ (part i) e.target := (sg i).const_smul _
  let P : Fin W.weight.count → QuarticMeanField n M :=
    fun i => ⟨W.weight.realField i,W.weight.realSmooth i⟩
  have field : W.weight.field = ∑ i, (P i).field := by
    rw [QuarticWeight.field,zero,zero_add]
  have eq : f = fun y => ∑ i, part i y := by
    funext y
    dsimp only [f]
    rw [field]
    refine Eq.trans ((finite_normal_mean_strain Finset.univ P site.reference site.σ).2
      (e.symm y) (inverseChartTangent e y u) (inverseChartTangent e y v)) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    change chartTensorField e (linearStrain (I:=IM) site.σ site.reference
      (W.weight.realField i)) y u v = _
    rw [re i]
    exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference (Q i)
      (src i).real_spec.1 site.σ (ρ i) e u v y
  have smooth : ContDiffOn ℝ ∞ f e.target := by
    rw [eq]
    exact ContDiffOn.sum (s:=Finset.univ) fun i _ => sp i
  have exactRead (k : ℕ) :
      iteratedFDeriv ℝ k f z = ∑ i ∈ live, ρ i •
        iteratedFDeriv ℝ k (radialSlotRead (src i) o u v) z := by
    have reg (i) (_ : i ∈ (Finset.univ : Finset (Fin W.weight.count))) :
        ContDiffAt ℝ k (part i) z := ((sp i).contDiffAt (e.open_target.mem_nhds hit)).of_le (by simp)
    rw [eq,iteratedFDeriv_fun_sum_apply (f:=part) reg]
    dsimp only [live,activeIntegerPacketModes]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [part]
    have gi : ContDiffAt ℝ k (g i) z :=
      ((sg i).contDiffAt (e.open_target.mem_nhds hit)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' (a:=ρ i) gi]
    have slot : iteratedFDeriv ℝ k (g i) z =
        if e.symm z ∈ (src i).chart.symm '' (src i).body
        then iteratedFDeriv ℝ k (radialSlotRead (src i) o u v) z else 0 :=
      radial_slot_derivative (src i) o u v z hit k
    rw [slot,smul_ite,smul_zero]
    <;> rfl
  constructor
  · intro jet k hk
    rw [← exactRead]
    exact jet.budget.2.2 k hk z (mem_singleton z)
  intro finite
  refine ⟨smooth,smooth.of_le (by simp),nn,?_⟩
  intro k hk y hy
  rw [mem_singleton_iff.mp hy,exactRead]
  exact finite k hk

#print axioms radialSlotRead
#print axioms radial_active_projection_jet
end ActualRead

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

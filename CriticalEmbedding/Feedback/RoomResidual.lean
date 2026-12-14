import CriticalEmbedding.Feedback.NormalFamily

/-! Turn the original chart approximation by one Gaussian sum into
a bound on the tensor on the manifold. Outside the support all three
terms vanish, including the derivative of the normal field. -/

noncomputable section
noncomputable section
noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


open IsManifold CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Raw" => TensorSection (I:=IM) (M:=M)
variable [T2Space M] [CompactSpace M]


variable {site : MixedPhysicalSite (ℕ⊕ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {J cnt : ℕ} {v d : {s:ℝ//0<s}}


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace



theorem installed_G_smooth (s : Site) : ContMDiff IM 𝓘(ℝ,Y) ∞ s.G :=
  (show ContDiff ℝ ∞ (fun u:Y => (s.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp
    s.smooth

theorem installed_strain_smooth (s : Site) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField e (linearStrain (I:=IM) s.slope s.G P.field)) e.target := by
  have sm := installed_G_smooth s
  have f := (sm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have p := (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have df := f.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have dp := p.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  apply (((nativeGramPair_contDiffOn df dp).add (nativeGramPair_contDiffOn dp df)).const_smul s.slope⁻¹).congr
  intro z hz
  ext u t
  exact congrArg (fun c : ℝ => s.slope⁻¹*c)
    (metricCrossTerm_chart_eqOn e he s.G P.field sm P.smooth u t hz)

theorem installed_strain_off (s : Site) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M X) (x : X) (away : e.symm x ∉ tsupport P.field) :
    chartTensorField e (linearStrain (I:=IM) s.slope s.G P.field) x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro t
  have curve := quarticMetricPath_off_support s.G P.field (e.symm x) away
    (inverseChartTangent e x u) (inverseChartTangent e x t)
  rw [deriv_actual_metric_path s.G P.field (installed_G_smooth s) P.smooth] at curve
  change s.slope⁻¹ * metricCrossTerm (I:=IM) s.G P.field (e.symm x)
    (inverseChartTangent e x u) (inverseChartTangent e x t) = 0
  rw [curve,mul_zero]

#print axioms installed_strain_smooth
#print axioms installed_strain_off

namespace NormalPlan
variable (P : NormalPlan S site T J v d) (W : QuarticMeanField n M) (G : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M))

def residual : Raw :=
  (fun x => P.mask x • T.val x) - linearStrain (I:=IM) site.slope site.G W.field - G.val

theorem read_residual (e : OpenPartialHomeomorph M X) :
    chartTensorField e (P.residual W G) =
      (fun z => P.mask (e.symm z) • chartTensorField e T.val z) -
        chartTensorField e (linearStrain (I:=IM) site.slope site.G W.field) -
        chartTensorField e G.val := by
  unfold residual
  rw [chartTensorField_sub,chartTensorField_sub]
  congr 2

theorem residual_smooth (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (target : ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target)
    (gram : ContDiffOn ℝ ∞ (chartTensorField e G.val) e.target) :
    ContDiffOn ℝ ∞ (chartTensorField e (P.residual W G)) e.target := by
  rw [read_residual P W G]
  have m := (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  exact ((m.smul target).sub (installed_strain_smooth site W e he)).sub gram

theorem residual_off (e : OpenPartialHomeomorph M X)
    (data : RoomRead P W)
    (gram : ∀ y ∈ e.target, e.symm y ∉ P.region → chartTensorField e G.val y = 0)
    (z : X) (hz : z ∈ e.target) (off : e.symm z ∉ P.region) :
    chartTensorField e (P.residual W G) =ᶠ[𝓝 z] fun _ => 0 := by
  have inactive : ∀ᶠ y in 𝓝 z, e.symm y ∉ P.region :=
    (e.continuousAt_symm hz).eventually (P.region_closed.isOpen_compl.mem_nhds off)
  rw [read_residual P W G]
  filter_upwards [e.open_target.mem_nhds hz,inactive] with y hy miss
  have m := image_eq_zero_of_notMem_tsupport (fun hit => miss (P.supported hit))
  have f := installed_strain_off site W e y (fun hit => miss (data.1 hit))
  simp only [Pi.sub_apply,m,zero_smul,f,gram y hy miss,sub_zero]
  all_goals
    ext u w
    simp

#print axioms read_residual
#print axioms residual_smooth
#print axioms residual_off

theorem residual_owner {N : ℕ} {E₀ : ℝ}
    (data : RoomRead P W)
    (target : ContDiffOn ℝ ∞ (chartTensorField (site.chart P.owner) T.val) (site.chart P.owner).target)
    (gram : ContDiffOn ℝ ∞ (chartTensorField (site.chart P.owner) G.val) (site.chart P.owner).target)
    (approximation : ForcingJet N d P.chart.domain P.chart.support
      (P.nominal - chartTensorField (site.chart P.owner) G.val) E₀) :
    let e := site.chart P.owner
    ForcingJet N d e.target (e '' P.region) (chartTensorField e (P.residual W G)) E₀ := by
  intro e
  have maximal : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have smooth := P.residual_smooth W G e maximal target gram
  refine ⟨smooth,smooth.of_le (by simp),approximation.budget.2.1,?_⟩
  intro k hk x hx
  have hx' : x ∈ P.chart.support := by
    obtain ⟨a,⟨y,hy,rfl⟩,rfl⟩ := hx
    change e (e.symm y) ∈ P.chart.support
    rw [e.right_inv (P.chart.inside (P.chart.buffered hy))]
    exact hy
  have agree : chartTensorField e (P.residual W G) =ᶠ[𝓝 x]
      P.nominal - chartTensorField e G.val := by
    rw [read_residual P W G]
    filter_upwards [P.chart.openDomain.mem_nhds (P.chart.buffered hx')] with y hy
    simp only [Pi.sub_apply]
    rw [← show _ = P.mask (e.symm y) • chartTensorField e T.val y from data.2 y hy]
    abel
  rw [(agree.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  exact approximation.budget.2.2 k hk x hx'

#print axioms residual_owner

end NormalPlan
end PhysicalBand
end CriticalEmbedding.Feedback

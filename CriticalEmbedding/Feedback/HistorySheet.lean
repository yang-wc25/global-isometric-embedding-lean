import CriticalEmbedding.Feedback.PacketPresentation

/-! Recover the native angular measure and the original spatial
volume from the same unnormalized sheet used for sampling. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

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




variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)



variable {τ : Type*} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Wide" => (Ang × X) × X


def historySheet (a : I) (d : Pos) (z : X) : ChartForm X :=
  let ν : Measure X := ENNReal.ofReal (((d:ℝ)^n)⁻¹) • volume
  ∫ x : X, ∫ θ : Kθ,
    (((G.plan a).family (d:ℝ) x).reweight (G.historyWeight pol T C degree a d x)).chartMean
      (site.chart i) θ z ∂((G.mother pol a).siteLaw x) ∂ν

theorem history_sum_sheets (d : Pos) :
    G.historyMean pol T C degree d = ∑ a, G.historySheet pol T C degree a d := by
  funext z
  rw [Finset.sum_apply]
  rfl

#print axioms history_sum_sheets

namespace PacketPresentation
variable {G pol T C degree} {a : I} {d : {s:ℝ//0<s}}
  {key : Kθ → EuclideanSpace ℝ τ} {χ : CriticalEmbedding.E n → ℝ}
  (p : G.PacketPresentation pol T C degree a d key χ)


theorem packet_angular_identity (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (z : X) (hz : z ∈ «D».support) (x : X) :
    χ x • angularIntegral G.law₀ key p.packet (x,siteOffset d z x) =
      ∫ θ : Kθ,
        (((G.plan a).family (d:ℝ) x).reweight (G.historyWeight pol T C degree a d x)).chartMean
          (site.chart i) θ z ∂((G.mother pol a).siteLaw x) := by
  by_cases hx : x ∈ «D».domain
  · have law := G.mother_law pol a ⟨x,hx⟩
    dsimp only at law
    unfold angularIntegral
    rw [law,integral_withDensity_eq_integral_smul (G.weightsContinuous a x).measurable,← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun θ => p.cut_packet_at_node hd nn x hx θ z hz)
  · have miss : (G.mother pol a).site x = none := by
      change spatialMaterialName G.labels a x = none
      exact dif_neg hx
    have law : (G.mother pol a).siteLaw x = 0 := by
      unfold MaterialPrimarySource.siteLaw
      rw [miss]
    have cut := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from fun h => hx (p.inside h))
    rw [cut,zero_smul,law,integral_zero_measure]

#print axioms packet_angular_identity

theorem packet_continuum (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) :
    EqOn (angularSiteContinuum G.law₀ key χ p.packet d)
      (G.historySheet pol T C degree a d) «D».support := by
  intro z hz
  unfold angularSiteContinuum historySheet
  dsimp only
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg d.property.le n))]
  apply congrArg (((d:ℝ)^n)⁻¹ • ·)
  exact integral_congr_ae (ae_of_all _ (p.packet_angular_identity hd nn z hz))

#print axioms packet_continuum

theorem packet_probability_continuum (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) :
    EqOn (G.law₀.real univ • angularSiteContinuum (samplingProbability G.law₀) key χ p.packet d)
      (G.historySheet pol T C degree a d) «D».support := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  have h := p.packet_continuum hd nn
  rw [angularSiteContinuum_original_mass] at h
  exact h

#print axioms packet_probability_continuum

end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint

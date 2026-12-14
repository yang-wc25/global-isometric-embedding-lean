import CriticalEmbedding.Feedback.HistoryIntensity

/-! Identify the continuum of the reweighted physical fields with
the signed history integral on every point of the material window.
The nonnegative density is used before applying square roots. -/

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


def historyWeight (a : I) (d : Pos) (x : X) (θ : Kθ) : ℝ :=
  let L := G.mother pol a
  (L.siteIntensity (G.historyIntensity pol T C degree d) x * L.centerJacobian x) *
    L.scalar d x 0 θ

theorem history_weight_nonnegative (d : Pos)
    (intense : ∀ (z : «D».domain) b l, 0 ≤ G.historyIntensity pol T C degree d z b l)
    (gain : ∀ a : I, ∀ x ∈ «D».domain, ∀ θ : Kθ,
      0 ≤ G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight) :
    ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ := by
  intro a x θ
  let t := G.historyIntensity pol T C degree d
  let L := G.mother pol a
  change 0 ≤ (L.siteIntensity t x * L.centerJacobian x)*L.scalar d x 0 θ
  by_cases hx : x ∈ «D».domain
  · have base : 0 ≤ L.siteIntensity t x := by
      have e := G.mother_intensity pol a ⟨x,hx⟩ t
      exact e.symm ▸ intense ⟨x,hx⟩ (G.labels ⟨x,hx⟩ a).1 (G.labels ⟨x,hx⟩ a).2
    rw [mul_assoc]
    apply mul_nonneg base
    change 0 ≤ G.jacobian a x * (if x ∈ (G.plan a).tube.centerWindow then
      ((G.menu a).mark θ ((d:ℝ),x)).weight else 0)
    split
    · exact gain a x hx θ
    · rw [mul_zero]
  · have miss : L.site x = none := by
      change spatialMaterialName G.labels a x = none
      exact dif_neg hx
    simp only [MaterialPrimarySource.siteIntensity,miss,zero_mul,le_refl]

#print axioms history_weight_nonnegative

def historyMean (d : Pos) (z : X) : ChartForm X :=
  let ν : Measure X := ENNReal.ofReal (((d:ℝ)^n)⁻¹) • volume
  ∑ a : I, ∫ x : X, ∫ θ : Kθ,
    (((G.plan a).family (d:ℝ) x).reweight (G.historyWeight pol T C degree a d x)).chartMean
      (site.chart i) θ z ∂((G.mother pol a).siteLaw x) ∂ν

theorem history_mean_identity (d : Pos) (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) :
    EqOn (G.historyMean pol T C degree d)
      (fun x => normalMeanStressReader «D».stress (G.historyIntegral pol T C degree d x))
      «D».domain := by
  intro z hz
  unfold historyMean historyIntegral
  dsimp only
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply G.mother_centerIntegral_eqOn_native_physicalAmplitude_of_cutoff_sign pol a
    (G.historyIntensity pol T C degree d) d (cap a) «D».domain «D».inside _ hz
  intro y hy
  exact ae_of_all _ fun x => ae_of_all _ fun θ _ => nn a x θ

#print axioms history_mean_identity


theorem physical_history_estimate
    (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j)) :
    ∃ cap > (0:ℝ), ∃ flight > 0,
    ∀ J N : ℕ, ∃ fee ≥ (0:ℝ), ∀ d : Pos, (d:ℝ) ≤ cap → (d:ℝ) ≤ 1 →
      (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |(d:ℝ)/G.radius a d| ≤ flight) →
      (∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) →
      ∀ (cut : X → ℝ) (cost : ℝ),
        ForcingJet J d «D».domain «D».domain cut cost →
        (∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0) →
      let read := normalMeanStressReader «D».stress
      let w := polynomialNormalDifference «D» A table T C d degree
      let approx := fun x => cut x • read («D».readGlobalMeanTensor T x + w x)
      let actual := fun x => cut x • G.historyMean pol T C degree d x
      let tail := (d:ℝ)^(degree+1) + ∑ a, (G.radius a d)^N
      ForcingJet J d «D».domain «D».support (approx - actual) ((2:ℝ)^J*cost*(‖read‖*(fee*tail))) := by
  obtain ⟨cap,pos,plans,flight,fp,pay⟩ := G.windowed_continuum pol T C degree data
  refine ⟨cap,pos,flight,fp,?_⟩
  intro J N
  obtain ⟨fee,fn,every⟩ := pay J N
  refine ⟨fee,fn,?_⟩
  intro d hd small radii nn cut cost mask away read w approx actual tail
  have identity := G.history_mean_identity pol T C degree d (fun a => hd.trans (plans a)) nn
  apply ForcingJet.congr «D».openDomain «D».buffered (every d hd small radii cut cost mask away)
  intro x hx
  change approx x - cut x • G.historyMean pol T C degree d x = _
  rw [identity hx]
  rfl

#print axioms physical_history_estimate

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint

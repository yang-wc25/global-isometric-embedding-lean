import CriticalEmbedding.Feedback.PhysicalBandAtoms

/-! A positive position in the final field forces its own angular
density and signed history to be positive. In particular, the chart
entry and center window can be recovered from the charged sample,
without choosing a new representative of its angle. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)

theorem retained_history_gain (a : I) (r d : Pos) (χ : X → ℝ) (x : X) (θ : Kθ)
    (w : ℝ) (pw : 0 ≤ w) (mask : 0 ≤ χ x)
    (unit : G.jacobian a x = 1)
    (live : 0 < G.siteMass pol T C degree a r d χ x θ w) :
    0 < χ x ∧ 0 < (G.weights a x θ:ℝ) ∧ 0 < G.historyWeight pol T C degree a d x θ ∧
    x ∈ (G.plan a).tube.centerWindow ∧
    ∃ hx : x ∈ «D».domain,
      let z : «D».domain := ⟨x,hx⟩
      let slot := G.labels z a
      G.historyWeight pol T C degree a d x θ =
        G.historyIntensity pol T C degree d z slot.1 slot.2 *
          ((G.menu a).mark θ ((d:ℝ),x)).weight := by
  have density : 0 ≤ (G.weights a x θ:ℝ) := (G.weights a x θ).property
  have volume : 0 ≤ ((r:ℝ)/d)^n :=
    pow_nonneg (div_nonneg r.property.le d.property.le) _
  unfold siteMass siteFactor at live
  have term := pos_of_mul_pos_right (pos_of_mul_pos_right live volume) pw
  have gain := pos_of_mul_pos_right term
    (mul_nonneg (mul_nonneg measureReal_nonneg mask) density)
  have data := pos_of_mul_pos_left term gain.le
  have value := pos_of_mul_pos_left data density
  refine ⟨pos_of_mul_pos_right value measureReal_nonneg,
    pos_of_mul_pos_right data value.le,gain,?_⟩
  let t := G.historyIntensity pol T C degree d
  change 0 < ((G.mother pol a).siteIntensity t x * G.jacobian a x) *
    (if x ∈ (G.plan a).tube.centerWindow then ((G.menu a).mark θ ((d:ℝ),x)).weight else 0) at gain
  have active : x ∈ (G.plan a).tube.centerWindow := by
    by_contra off
    rw [if_neg off,mul_zero] at gain
    exact (lt_irrefl _) gain
  have hx : x ∈ «D».domain := by
    by_contra off
    have miss : (G.mother pol a).site x = none := by
      change spatialMaterialName G.labels a x = none
      exact dif_neg off
    simp only [MaterialPrimarySource.siteIntensity,miss,zero_mul,lt_self_iff_false] at gain
  refine ⟨active,hx,?_⟩
  simpa only [unit,one_mul] using G.history_multipliers pol T C degree a d x hx active θ

#print axioms retained_history_gain
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint

import CriticalEmbedding.Feedback.PhysicalBandRoomSum
import CriticalEmbedding.Feedback.HistoryNormalPlan

/-! Upgrade the occupied sample bounds to the actual plan. Only the
chart restriction of the mask matters, since every active centre is in
the chart target. The plan reads its nominal tensor on this same set. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
namespace SpatialGaussianFamily
variable {k : ℕ} {«ι» I P : Type*} {S : Type} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
  (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
  (family : I → PhysicalStencil (samplingProbability G.law₀) n r)

/-- The original lattice centre survives deletion of the zero masses. -/
theorem active_centers_in_chart (inside : ∀ a, tsupport (family a).cut ⊆ «D».domain) :
    let room := G.activeRoom pol T C degree r d W family
    ∀ p : room.Point, physicalLatticeSite (r:ℝ) (room.code p).2.2 ∈ (site.chart i).target := by
  intro room p
  let q : ↥(G.paidPoints pol T C degree r d W family) := p
  exact «D».inside (inside q.val.1 ((family q.val.1).centre_mem q.val.2))

#print axioms active_centers_in_chart
end SpatialGaussianFamily

namespace PhysicalSampleRoom
open Metric IsManifold CriticalEmbedding.Feedback.PhysicalBand
variable {idx : Type*} [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {J N stage : ℕ} {v d : {s:ℝ//0<s}}

/-- Promote the actual code, mass, support and local error to the
preselected room bounds. No estimate on the total number of lattice
points, or on the area of a later partition, enters this step. -/
theorem installed_rows (room : PhysicalSampleRoom n M)
    (plan : NormalPlan S site T J v d) (par : PhysicalFeedbackParameters n stage)
    (step u : {s:ℝ//0<s}) (center : X) (cut : X → ℝ)
    (inner : tsupport plan.mask ⊆ (site.chart plan.owner).source ∩
      (site.chart plan.owner) ⁻¹' ball center (4*(u:ℝ)))
    (outer : closedBall center (8*(u:ℝ)) ⊆ plan.chart.support)
    (agree : EqOn cut (plan.mask ∘ ((site.chart plan.owner).symm : X → M))
      (site.chart plan.owner).target)
    (narrow : (d:ℝ)*(2/site.amplitude^par.β) ≤ (u:ℝ))
    (placed : ∀ p : room.Point, physicalLatticeSite (step:ℝ) (room.code p).2.2 ∈
      (site.chart plan.owner).target)
    {s L sheets angles : ℕ} (hs : s ≤ sheets) (ha : L ≤ angles)
    {charge atom : ℝ} (upper : charge ≤ atom)
    (names : Injective room.code ∧ ∀ p : room.Point,
      (room.code p).1 < s ∧ (room.code p).2.1 < L)
    (rows : ∀ p : room.Point,
      let z := physicalLatticeSite (step:ℝ) (room.code p).2.2
      cut z ≠ 0 ∧ room.mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * charge) ∧
      IsClosed (room.body p) ∧ room.body p ⊆ site.window plan.owner ∧
      tsupport (room.positions.realPosition p) ⊆ room.body p ∧
      tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
      ∀ x ∈ room.body p, ‖site.chart plan.owner x - z‖ ≤ (d:ℝ)*(2/site.amplitude^par.β))
    (tensor : X → ChartForm X)
    (nominal : plan.nominal = fun z => plan.mask ((site.chart plan.owner).symm z) • tensor z)
    {price : ℝ} (approx : ForcingJet N d plan.chart.domain plan.chart.support
      ((fun z => cut z • tensor z) - room.reading (site.chart plan.owner)) price) :
    (Injective room.code ∧ ∀ p : room.Point, (room.code p).1 < sheets ∧ (room.code p).2.1 < angles) ∧
    (∀ p : room.Point,
      let z := physicalLatticeSite (step:ℝ) (room.code p).2.2
      room.mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
      IsClosed (room.body p) ∧ room.body p ⊆ plan.region ∧
      tsupport (room.positions.realPosition p) ⊆ room.body p ∧
      tsupport (room.positions.imagPosition p) ⊆ room.body p ∧
      ∀ x ∈ room.body p, ‖site.chart plan.owner x - z‖ ≤ (d:ℝ)*(2/site.amplitude^par.β)) ∧
    ForcingJet N d plan.chart.domain plan.chart.support
      (plan.nominal - room.reading (site.chart plan.owner)) price := by
  let e := site.chart plan.owner
  have localized : tsupport (e.target.indicator cut) ⊆ closedBall center (4*(u:ℝ)) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    have hit : z ∈ e.target := by
      by_contra miss
      exact hz (indicator_of_notMem miss cut)
    have live : plan.mask (e.symm z) ≠ 0 := by
      intro h
      apply hz
      exact (indicator_of_mem hit cut).trans ((agree hit).trans h)
    have nearby : e (e.symm z) ∈ ball center (4*(u:ℝ)) :=
      (inner (subset_tsupport plan.mask live)).2
    rw [e.right_inv hit] at nearby
    exact ball_subset_closedBall nearby
  refine ⟨⟨names.1,fun p => ⟨(names.2 p).1.trans_le hs,(names.2 p).2.trans_le ha⟩⟩,?_,?_⟩
  · intro p z
    obtain ⟨live,mass,closed,window,realPos,imagPos,distance⟩ := rows p
    have active : e.target.indicator cut z ≠ 0 := (indicator_of_mem (placed p) cut).trans_ne live
    have priceBound := mul_le_mul_of_nonneg_left upper (pow_nonneg (div_nonneg step.property.le d.property.le) n)
    exact ⟨⟨mass.1,mass.2.trans priceBound⟩,closed,plan.contains_sample center u outer
      (e.target.indicator cut) localized z active (room.body p) window
      (fun x hx => (distance x hx).trans narrow),realPos,imagPos,distance⟩
  · refine ForcingJet.congr plan.chart.openDomain plan.chart.buffered approx ?_
    intro z hz
    simp only [nominal,Pi.sub_apply,agree (plan.chart.inside hz),Function.comp_apply]

#print axioms installed_rows
end PhysicalSampleRoom
end CriticalEmbedding.Endpoint

import CriticalEmbedding.Feedback.PhysicalInstalledRows

/-! The physical bump has topological support in the closed four-width
ball. This is enough for the actual support and nominal error estimates,
including at the boundary of the bump. -/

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
theorem installed_closed_rows (room : PhysicalSampleRoom n M)
    (plan : NormalPlan S site T J v d) (par : PhysicalFeedbackParameters n stage)
    (step u : {s:ℝ//0<s}) (center : X) (cut : X → ℝ)
    (inner : tsupport plan.mask ⊆ (site.chart plan.owner).source ∩
      (site.chart plan.owner) ⁻¹' closedBall center (4*(u:ℝ)))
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
    have nearby : e (e.symm z) ∈ closedBall center (4*(u:ℝ)) :=
      (inner (subset_tsupport plan.mask live)).2
    rw [e.right_inv hit] at nearby
    exact nearby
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

#print axioms installed_closed_rows
end PhysicalSampleRoom
end CriticalEmbedding.Endpoint

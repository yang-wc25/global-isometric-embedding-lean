import CriticalEmbedding.Feedback.PhysicalRoomColumns

/-! Choose the two smooth Hermite positions once per occupied point
and use them at the same index as the nominal positions. The normal
field, its price, and the solved grid all concern this measured band. -/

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
local notation "Pos" => {s : ℝ // 0 < s}

namespace PhysicalSampleRoom
variable {cnt : ℕ} (rooms : Fin cnt → PhysicalSampleRoom n M)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

open CriticalEmbedding.Feedback.PhysicalBand
open IsManifold
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {idx : Type*} [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] {stage J : ℕ} {v d : {s:ℝ//0<s}}
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}

universe uVisit

/-- Preserve additional evidence about each pair at its exact global
address. In particular the fields in the recorded Hermite sums are the
positions in the measured array. -/
theorem realize_columns_with
    (P : Fin cnt → NormalPlan S site T J v d)
    (par : PhysicalFeedbackParameters n stage) (N order : ℕ)
    (radius C L α quote : ℝ)
    (size sheets angles : ℕ) (step : Pos) (K R atom H fee E₀ : ℝ)
    (names : ∀ i, Injective (rooms i).code ∧ ∀ p : (rooms i).Point,
      ((rooms i).code p).1 < sheets ∧ ((rooms i).code p).2.1 < angles)
    (rows : ∀ i, ∀ p : (rooms i).Point,
      let z := physicalLatticeSite (step:ℝ) ((rooms i).code p).2.2
      (rooms i).mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n*atom) ∧
      IsClosed ((rooms i).body p) ∧ (rooms i).body p ⊆ (P i).region ∧
      tsupport ((rooms i).positions.realPosition p) ⊆ (rooms i).body p ∧
      tsupport ((rooms i).positions.imagPosition p) ⊆ (rooms i).body p ∧
      ∀ x ∈ (rooms i).body p, ‖site.chart (P i).owner x - z‖ ≤ (d:ℝ)*(R/site.amplitude^par.β))
    (fine : (step:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (nr : 0 ≤ R) (na : 0 ≤ atom)
    (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ size)
    (keep : ∀ i, (rooms i).Point → (M → Y) → (M → Y) → Prop)
    (solve : ∀ (i : Fin cnt) (p : (rooms i).Point), ∃ u v' : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v' ∧
      tsupport u ⊆ (rooms i).body p ∧ tsupport v' ⊆ (rooms i).body p ∧ keep i p u v' ∧
      ∀ (W A : QuarticWeight n M) (j : Fin W.count) (l : Fin A.count),
        W.realField j = (rooms i).positions.realPosition p →
        W.imagField j = (rooms i).positions.imagPosition p →
        A.realField l = u → A.imagField l = v' →
        SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=A) S par N order radius C L α K
          site d (P i).owner j l ((rooms i).body p))
    (hn : 0 ≤ H) (en : 0 ≤ E₀)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ H)
    (reserve : (size:ℝ)*H ≤ fee * site.δ^(-1:ℝ))
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) :
    let r := site.amplitude^(3*blockExponent stage/8192)
    let E₁ := (size:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)
    gridCoefficient n N K size sheets angles R atom E₁ (site.transition N) ≤ quote →
    (∀ i, ForcingJet N d (P i).chart.domain (P i).chart.support
      ((P i).nominal - (rooms i).reading (site.chart (P i).owner)) (E₀*r)) →
    ∃ U : GlobalSamplingPrimary (Fin (Count rooms)) n M,
      (∀ p : Fin (Count rooms), keep (room rooms p) (slot rooms p) (U.realPosition p) (U.imagPosition p)) ∧
      ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
      let result := ((band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)).withNormals fields
      Nonempty (LocalNormals S site result J v fee) ∧
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α quote site T d result := by
  intro r E₁ budget localError
  choose realPos imagPos paid using solve
  let U : GlobalSamplingPrimary (Fin (Count rooms)) n M := {
    realPosition := fun p => realPos (room rooms p) (slot rooms p)
    imagPosition := fun p => imagPos (room rooms p) (slot rooms p)
    realSmooth := fun p => (paid (room rooms p) (slot rooms p)).1
    imagSmooth := fun p => (paid (room rooms p) (slot rooms p)).2.1 }
  have witness (p : Fin (Count rooms)) := paid (room rooms p) (slot rooms p)
  refine ⟨U,(fun p => (witness p).2.2.2.2.1),layer rooms P par N order radius C L α quote U size sheets angles step K R atom H fee E₀
    names rows ?_ fine small nr na partition overlap ?_ hn en cap reserve smooth budget localError⟩
  · intro p
    exact ⟨(witness p).2.2.1,(witness p).2.2.2.1⟩
  · intro p
    exact (witness p).2.2.2.2.2 (nominal rooms d) (weight rooms d U) p p rfl rfl rfl rfl

#print axioms realize_columns_with
end PhysicalSampleRoom
end CriticalEmbedding.Endpoint

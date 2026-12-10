import CriticalEmbedding.Coefficients.NativeRespondingMetricJets
import CriticalEmbedding.Convergence.PhysicalRawGraphEntry

/-! Use the actual cutoff supports of the buffered atlas. The single
H2 witness selected at the terminal accuracy supplies the analytic
entry's horizontal tables as well as the slow jets of the critical
graph. The common radius can be chosen below any subsequent cap. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
open scoped Classical ContDiff
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)

variable {g g₀ : Draft.Metric n M} {h₇ : 7≤n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
  {s cb db : ℝ} {dist : M → M → ℝ} {f P u : M → ReferenceAmbient n} {A charge η μ h : ℝ}
  {H : Phase1.CovariantTwoTensorField n M}
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db f P H A charge η u
local notation "blocks" atlas:arg => (fun i => tsupport (BufferedScalarAtlas.cutoff atlas i))

/-- Both the tensor and horizontal components use the actual support
stored by the atlas. The final component concerns the critical graph in
exactly the same charts, with the same center, scale and observation. -/
theorem OriginalGraphAt.buffered_tables (place : Placed) (atlas : BufferedScalarAtlas «ι» n M)
    (jets : OriginalMetricJets g H u atlas.chart (blocks atlas) μ (h/2) physical)
    (J : ℕ) (cap : ℝ) (hcap : 0<cap) :
    ∃ r : {a : ℝ // 0<a},(r:ℝ)≤cap ∧ (r:ℝ)≤1 ∧ RawHorizontalNativeTables atlas g₀ H u μ h J r ∧
      ∀ i (c : X) (w : {a : ℝ // 0<a}), (w:ℝ)≤r → ∀ y : X,
        c+(w:ℝ) • y∈tsupport (atlas.cutoff i) → ∀ k,2≤k → k≤J →
        ‖iteratedFDeriv ℝ k (nativePosition (physical ∘ ((atlas.chart i).symm : X → M)) c w) y‖/μ≤h/2 := by
  obtain ⟨R,hr,all⟩ := jets J
  let r : {a : ℝ // 0<a} := ⟨min R (min cap 1),lt_min hr (lt_min hcap zero_lt_one)⟩
  have old : (r:ℝ)≤R := min_le_left _ _
  have bound : (r:ℝ)≤min cap 1 := min_le_right _ _
  refine ⟨r,bound.trans (min_le_left _ _),bound.trans (min_le_right _ _),⟨?_,?_⟩,?_⟩
  · intro i c w hw y hy k hk
    have same : (fun z : X => (μ^2)⁻¹ • initialSlowDefectCoordinates g H physical (atlas.chart i) (c+(w:ℝ) • z)) =
        (fun z : X => (μ^2)⁻¹ • initialSlowDefectCoordinates g₀ H u (atlas.chart i) (c+(w:ℝ) • z)) :=
      funext fun z => congrArg (fun t => (μ^2)⁻¹ • t) (place.coordinates_eq (atlas.chart i) _)
    rw [←same]
    exact (all i w (hw.trans old) c y hy).2 k hk
  · intro i c w hw y hy k low high
    exact ((all i w (hw.trans old) c y hy).1 k low high).1
  · intro i c w hw y hy k low high
    exact ((all i w (hw.trans old) c y hy).1 k low high).2

/-- The chart price and the requested accuracy select one horizontal
map. Every later order and radius cap sees that same map. -/
theorem responding_graph_on_buffered_atlas (atlas : BufferedScalarAtlas «ι» n M)
    (debit : ℝ → Phase1.CovariantTwoTensorField n M)
    (smooth : Phase1.IsSmoothSymmetricTensor (debit A))
    (buy : ∀ η> (0:ℝ),metricJetResponse g₀ g h₇ height s dist cb db f P debit A η charge)
    (hμ : 0<μ) (hh : 0<h) :
    ∃ η> (0:ℝ),∃ u : M → Amb,OriginalGraphAt g₀ g h₇ height s dist cb db f P (debit A) A charge η u ∧
      ∀ (J : ℕ) (cap : ℝ),0<cap → ∃ r : {a : ℝ // 0<a},(r:ℝ)≤cap ∧ (r:ℝ)≤1 ∧
        RawHorizontalNativeTables atlas g₀ (debit A) u μ h J r := by
  obtain ⟨η,hη,u,place,jets⟩ := responding_graph_at_jet_accuracy (g₀ := g₀) (g := g)
    (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := f) (P := P) (A := A) (price := charge) (chart := atlas.chart) (maximal := atlas.smoothChart)
    (K := blocks atlas) (compact := atlas.compactCutoff) (within := atlas.supportCutoff)
    (μ := μ) (tol := h/2) smooth buy hμ (half_pos hh)
  refine ⟨η,hη,u,place,?_⟩
  intro J cap positive
  obtain ⟨r,rc,unit,raw,_⟩ := place.buffered_tables atlas jets J cap positive
  exact ⟨r,rc,unit,raw⟩

#print axioms OriginalGraphAt.buffered_tables
#print axioms responding_graph_on_buffered_atlas
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

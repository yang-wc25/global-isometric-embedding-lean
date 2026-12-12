import CriticalEmbedding.Coefficients.NativePricedFirstTables

/-! The separating Whitney immersion, the reserved metric, the horizontal
reference and the embedded initial correction state for one prescribed
metric. The coordinate readout of every initial critical graph is the
same specified height, independently of the horizontal response. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing
open Stress Installation Installation.FiniteInstallationFamily CriticalEmbedding.Phase1
attribute [local instance 2000] _root_.finiteInstallationRiemannianTangentNorm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- The height projection of the actual map in the first correction
block belongs to the same original metric as its measured Gram error.
The entire finite installation can be placed below an arbitrary
absolute radius. -/
theorem original_metric_first_tables
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∀ {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas),
            FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,choose⟩ :=
    elected_gaussian_graphs_for_original_metric hn g U hU Nmin
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let H := J ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ H := J.toContinuousLinearMap.contMDiff.comp hb
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f exactGram contract «ι» inst atlas blocks
  obtain ⟨P,a,ha,small,smooth,inj,«near»,diff,material⟩ := choose f exactGram contract
  exact GaussianGraphMaterialData.first_table_starts (F := P) (imm := inj)
    (g := g) (g₀ := g₀) (h₇ := h₇) (height := H) (s := s) (cb := cb) (db := db)
    (regions := U) (Nmin := Nmin) (lim := f) (hh := hh) (blocks := blocks) smooth material rfl

#print axioms original_metric_first_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

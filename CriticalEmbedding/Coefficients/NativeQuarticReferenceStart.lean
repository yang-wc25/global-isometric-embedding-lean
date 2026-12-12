import CriticalEmbedding.Coefficients.NativeReferencedMetricStart

/-! The original metric, its strict height reserve, the successful
physical graph and both low native reference derivatives for every
priced quartic block family on the given buffered atlas. -/

noncomputable section

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

set_option quotPrecheck false
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
set_option quotPrecheck true

/-- The height projection of the actual map in the first correction
block belongs to the same original metric as its measured Gram error.
The entire finite installation can be placed below an arbitrary
absolute radius. -/
theorem original_metric_quartic_reference_starts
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
          ∀ {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (comparison velocity : ℕ → ℝ≥0),
            (∀ blocks : PhysicalTransferBlocks atlas,QuarticBlockPrices blocks comparison velocity →
              ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db) ∧
            ∃ blocks : PhysicalTransferBlocks atlas,QuarticBlockPrices blocks comparison velocity ∧
              ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,choose⟩ :=
    elected_gaussian_graphs_for_original_metric hn g U hU Nmin
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f exactGram contract «ι» inst atlas comparison velocity
  obtain ⟨P,a,ha,small,smooth,inj,«near»,diff,material⟩ := choose f exactGram contract
  have each (blocks : PhysicalTransferBlocks atlas) (priced : QuarticBlockPrices blocks comparison velocity) :
      ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db :=
    GaussianGraphMaterialData.referenced_starts (F := P) (imm := inj)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height)
      (s:=s) (cb:=cb) (db:=db) (regions:=U) (Nmin:=Nmin) (lim:=f)
      (blocks:=blocks) (priced_block_two blocks priced)
      smooth material rfl
  obtain ⟨family,prices,observe⟩ := exists_physicalBlockFamily atlas comparison velocity
  let blocks := physicalTransferBlocksOfExitFamily atlas family (fun r => (prices r).1) observe
  have elected : QuarticBlockPrices blocks comparison velocity := prices
  exact ⟨each,blocks,elected,each blocks elected⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

import CriticalEmbedding.Feedback.PhysicalInstalledGrades
import CriticalEmbedding.Feedback.PhysicalScaledDemand

/-! Use the enlarged source on the original physical site. The extra
block changes only the three atlas prices. In particular the installed
standard uses the scaled slope throughout. The first target keeps the
price of the full correction order even when the demand is read at a
lower order in the history. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Correction.IntegerCarriers

variable {n stage levels : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

theorem installed_material_source
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) (N grid budget : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0 + 1 ≤ budget)
    (blocks aux : ℕ → TransferBlock) (ρ : ℝ) :
    let charges := fun k => { (blocks k) with
      overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
      transitionPrice := (aux k).transitionPrice }
    let Q := max (blocks (stage+1)).grade (max 1 budget+514)
    let first := max 0 (exitGainPrice (n:=n) (charges stage) Q ρ)
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    (blocks stage).ε = blockExponent stage/2048 →
    CorrectionSourceObservation atlas (charges stage) Q →
    0 ≤ first ∧
    (∀ t : Fin levels,
      let base := 8*(grade t.succ+1)+1
      let L := 2*nativeGridFeedbackDepth n stage+1
      let need := historyProfileOrder request (historyProfileMoments par) base (L+1+1)
      ∀ j ≤ need+1+514, CorrectionSourceObservation atlas (charges stage) j) ∧
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
      (μ L α : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers scale hs blocks g F ((scale:ℝ)*μ) stage p →
      PhysicalCorrectionOrderAt atlas centers scale charges g F μ L α ρ stage Q p →
      PhysicalIterationStandard atlas centers scale hs charges g F ((scale:ℝ)*μ) stage p ∧
      ∀ (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
        let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F smooth μ
          positive unit stage par.β par.beta_pos.le par.fine_width p phase tune
        let initial : Pos := ⟨bandWidth par levels site.amplitude 0,
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        physicalMixedSite atlas win centers scale hs (charges stage) g F smooth μ
          positive unit stage par.β par.beta_pos.le par.fine_width p phase tune = site ∧
        Priced site site.demand Q initial first ∧
        Priced site site.demand (grade 0) initial first := by
  intro charges Q first grade exp observed
  let later := (blocks (stage+1)).grade
  have ranks := installed_material_grades request par N grid budget later paid
  have available : grade 0 ≤ Q := ranks.2.1.trans ranks.2.2.1
  have read := installed_material_observation request par N grid budget later paid observed
  refine ⟨le_max_left _ _,fun t => (read t).1,?_⟩
  intro centers scale hs g F smooth μ L α positive unit p standard source
  have compatible : PhysicalIterationStandard atlas centers scale hs charges g F
      ((scale:ℝ)*μ) stage p :=
    ⟨⟨standard.1.tensor,standard.1.position⟩,standard.2⟩
  refine ⟨compatible,?_⟩
  intro phase tune site initial
  let root : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have same : initial = root := Subtype.ext (band_endpoints par pos).1
  have full : Priced site site.demand Q root first :=
    scaled_installed_demand atlas win centers scale hs charges g F smooth μ L α ρ
      positive unit p par phase tune Q source compatible exp
  rw [same]
  exact ⟨rfl,full,initial_layer_price full available⟩

#print axioms installed_material_source
end CriticalEmbedding.Feedback.PhysicalBand

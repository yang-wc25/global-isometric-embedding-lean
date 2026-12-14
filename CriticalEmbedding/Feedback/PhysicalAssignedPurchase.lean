import CriticalEmbedding.Feedback.PhysicalHaarSelection
import CriticalEmbedding.Feedback.PhysicalSignedExtension
import CriticalEmbedding.Feedback.PhysicalMaterialDepth

/-! Project the single original material receipt to all bands before
the family is chosen. Only the supplied enumeration of the original
columns enters the weighted template and the visibility test. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

noncomputable section

open Set Metric Filter Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Installation Convergence
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open _root_.CriticalEmbedding.Endpoint.PhysicalAngles

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]

local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
universe uHost uIdx
variable {«ι» : Type uIdx} [Fintype «ι»]

open _root_.CriticalEmbedding.Feedback
namespace MaterialHaarRoom


theorem original_slot_gap {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : Model}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ}
    (P : MaterialHaarRoom μ body N y) {m : ℕ} (slots : Fin m ≃ Fin P.count)
    (Z : Set Model) (δ : ℝ)
    (vis : ∀ z ∈ Z, ∀ a : Fin m, ∀ u : Model, ‖u‖ = 1 →
      let p := P.originalTemplate slots z a
      ∃ j, δ ≤ inner ℝ (p.2.1 (p.1 j)) u) :
    ∀ z ∈ Z, ∀ u : Model, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (P.originalVectors z j) u := by
  intro z hz u hu
  obtain ⟨j,hj⟩ := vis z hz (slots.symm ⟨0,P.positiveCount⟩) u hu
  exact ⟨slots j,hj⟩

#print axioms original_slot_gap

theorem assigned_band_prices {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (count q N₀ material : ℕ) (grade degree : Fin levels → ℕ)
    (rank : historyMaterialDepth n q N₀ grade degree ≤ material)
    (cap δ highSlow : ℝ) (hd : 0 < δ) :
    ∃ fee : Fin levels → ℝ, (∀ t, 0 ≤ fee t) ∧
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
      let e := blockExponent stage
      ∀ (w : Pos), (w:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ (t : Fin levels) (v d : Pos), (v:ℝ) = bandWidth par levels h t.val →
      (d:ℝ) = bandWidth par levels h (t.val+1) →
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
      (Fₙ F : M → CriticalEmbedding.E (criticalDim n)) (scaleₙ σ : ℝ)
      (N : NormalMeanChart Vg qFrame Fₙ (site.chart i) scaleₙ)
      (D₀ : NormalMeanChart Vg qFrame F (site.chart i) σ)
      (H : Type uHost) (μ : H → ∀ k, Measure (NativeMarkSource 96 k))
      (body : H → ∀ k, Set (NativeMarkSource 96 k))
      (y : Model) (P : MaterialHaarRoom μ body N y)
      (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
      (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
      (buffer : closure D₀.domain ⊆ P.window)
      [haar : ∀ j, (μ (P.sheet j) (P.arity j)).IsAddHaarMeasure]
      (compact : ∀ j, IsCompact (body (P.sheet j) (P.arity j)))
      (m : ℕ) (_ : m ≤ count) (slots : Fin m ≃ Fin P.count),
      let raw := P.originalTemplate slots
      ∀ (_ : ∀ z ∈ D₀.domain, ‖raw z‖ ≤ cap)
        (vis : ∀ z ∈ D₀.domain, ∀ a : Fin m, ∀ u : Model, ‖u‖ = 1 →
          let p := raw z a
          ∃ j, δ ≤ inner ℝ (p.2.1 (p.1 j)) u),
      WeightedJetBound material w D₀.domain raw highSlow →
      let sub := subset_closure.trans buffer
      let gap := P.original_slot_gap slots D₀.domain δ vis
      let sign := P.original_signed_of_gap D₀.domain δ hd gap
      let A := P.assignedCover D₀ stress frame row metric sub compact sign
      ∀ (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
        (named : G.labels = P.assignedLabels D₀ stress frame row metric sub compact sign),
      let order := max (grade t+q+n+1) (N₀+3) + degree t
      ∃ geo : ∀ j, G.SelectedLabelGeometry j,
        (∀ j, ForcingJet order v D₀.domain D₀.domain (geo j).offset (fee t) ∧
          ForcingJet order v D₀.domain D₀.domain (geo j).response (fee t)) ∧
        ∀ (z : D₀.domain) b l, ((A z).menu b).positiveWeight l ∈
          Icc (Real.exp (-((cap*cap)*((count:ℝ)/δ)))) (count:ℝ) := by
  let need := fun t => max (grade t+q+n+1) (N₀+3) + degree t
  choose fee nn buy using fun t =>
    assigned_reader_price.{uHost,uIdx} (n:=n) (M:=M) («ι»:=«ι») (Vg:=Vg) (qFrame:=qFrame)
      count (need t) cap δ (max 1 highSlow) hd (le_max_left _ _)
  obtain ⟨limit,run⟩ := history_material_purchase par
  refine ⟨fee,nn,limit,?_⟩
  intro h hp small low e w width t v d prior next site i Fₙ F scaleₙ σ N D₀ H μ body y P
    stress frame row metric buffer haar compact m size slots raw bounded vis paid sub gap sign A G named order
  obtain ⟨_,_,_,_,_,_,_,_,restrict⟩ :=
    run h hp small low w width levels pos q N₀ material grade degree rank t v d prior next
  have projected := restrict _ D₀.domain D₀.domain raw highSlow Subset.rfl paid
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  obtain ⟨U,op,warm,inside,positive,cut,smooth,live,one⟩ :=
    signed_window_extension P.window D₀.domain P.openWindow buffer
      P.originalVectors P.original_vectors_smooth δ hd gap
  have covers := subset_closure.trans warm
  have plateau := fun z (hz : z ∈ D₀.domain) => one z (subset_closure hz)
  let geo := P.assignedGeometry D₀ stress frame row metric sub compact sign G named
    U op covers inside positive cut smooth live plateau
  refine ⟨geo,?_⟩
  exact buy t v site i Fₙ F scaleₙ σ N D₀ H μ body y P stress frame row metric sub compact sign
    G named U op covers inside positive cut smooth live plateau m size slots bounded gap projected

#print axioms assigned_band_prices

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

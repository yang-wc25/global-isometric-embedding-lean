import CriticalEmbedding.Feedback.PhysicalHaarGeometry

/-! The quote precedes the room, the chosen family, the numbering of
its labels and even the reference map. It simultaneously pays the
actual positive offset and signed response of all original columns. -/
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

namespace MaterialHaarRoom

theorem assigned_reader_price (count J : ℕ) (cap δ slow : ℝ)
    (hd : 0 < δ) (large : 1 ≤ slow) :
    ∃ fee ≥ (0:ℝ), ∀ (v : Pos) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
      (Fₙ F : M → CriticalEmbedding.E (criticalDim n)) (scaleₙ σ : ℝ)
      (N : NormalMeanChart Vg qFrame Fₙ (site.chart i) scaleₙ)
      (D₀ : NormalMeanChart Vg qFrame F (site.chart i) σ)
      (H : Type uHost) (μ : H → ∀ k, Measure (NativeMarkSource 96 k))
      (body : H → ∀ k, Set (NativeMarkSource 96 k))
      (y : Model) (P : MaterialHaarRoom μ body N y)
      (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
      (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
      (sub : D₀.domain ⊆ P.window)
      [haar : ∀ j, (μ (P.sheet j) (P.arity j)).IsAddHaarMeasure]
      (compact : ∀ j, IsCompact (body (P.sheet j) (P.arity j)))
      (sign : ∀ z ∈ D₀.domain, ∀ u : Model, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u),
      let A := P.assignedCover D₀ stress frame row metric sub compact sign
      ∀ (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count))
        (named : G.labels = P.assignedLabels D₀ stress frame row metric sub compact sign)
        (U : Set Model) (op : IsOpen U) (covers : D₀.domain ⊆ U)
        (inside : U ⊆ P.window)
        (positive : ∀ z ∈ U, ∀ u : Model, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u)
        (gate : Model → ℝ) (smooth : ContDiff ℝ ∞ gate) (live : tsupport gate ⊆ U)
        (one : ∀ z ∈ D₀.domain, gate z = 1)
        (m : ℕ) (_ : m ≤ count) (slots : Fin m ≃ Fin P.count),
      let raw := P.originalTemplate slots
      let geo := P.assignedGeometry D₀ stress frame row metric sub compact sign G named
        U op covers inside positive gate smooth live one
      (∀ z ∈ D₀.domain, ‖raw z‖ ≤ cap) →
      (∀ z ∈ D₀.domain, ∀ u : Model, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (P.originalVectors z j) u) →
      WeightedJetBound J v D₀.domain raw slow →
      (∀ j, ForcingJet J v D₀.domain D₀.domain (geo j).offset fee ∧
        ForcingJet J v D₀.domain D₀.domain (geo j).response fee) ∧
      ∀ (z : D₀.domain) b l, ((A z).menu b).positiveWeight l ∈
        Icc (Real.exp (-((cap*cap)*((count:ℝ)/δ)))) (count:ℝ) := by
  obtain ⟨fee,nn,buy⟩ := selected_template_price.{uIdx,0,0} (n:=n) (M:=M) (S:=Vg)
    count J cap δ slow hd large
  refine ⟨fee,nn,?_⟩
  intro v site i Fₙ F scaleₙ σ N D₀ H μ body y P stress frame row metric sub haar compact sign A G named
    U op covers inside positive gate smooth live one m size slots raw geo bounded visible paid
  let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
  let K : Set Θ := univ.pi (fun j => body (P.sheet j) (P.arity j))
  exact buy m size v «ι» (Fin P.count) Θ K i qFrame site σ F D₀ A G geo raw slots
    (P.assignedCoordinates D₀ row sub) (fun _ _ => slots)
    (fun z a => P.assigned_label_index D₀ stress frame row metric sub compact sign G named z (slots a))
    (fun z _ j => (P.assigned_column D₀ stress frame row metric sub compact z (slots j)).symm)
    (fun z _ T => P.assigned_coordinates_read D₀ row metric sub z T)
    (fun _ _ => rfl) (fun _ _ => rfl) ((P.original_template_smooth slots).mono sub)
    (P.original_template_body slots D₀.domain cap δ bounded visible) paid

#print axioms assigned_reader_price

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

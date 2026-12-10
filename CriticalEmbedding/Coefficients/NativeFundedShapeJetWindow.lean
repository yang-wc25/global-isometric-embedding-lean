import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows

/-! The two tubes in this file are in the product operator norm of the
entire stress operator and its spatial derivative. All paid and spare
rows occur in each tube. The material frame is continued by projection
when the actual installed map is smoothed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open scoped Topology ContDiff BigOperators InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section Smooth

variable {n q : ℕ} {S M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Shape" => S →L[ℝ] Eu q
local notation "Table" => (Shape) × (X →L[ℝ] (Shape))

/-- The smoothing tolerance is chosen from the same radius before the
reached correction and the smoothing scale. The continued normal frame
and the spatial derivative are those of the actual smoothed immersion. -/
theorem exists_funded_smoothed_jet_room (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (R radius : ℝ) (hr : 0<radius) :
    ∃ cap>(0:ℝ), cap≤1 ∧ ∀ (c : «ι»→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ «D» : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W «D»
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : «ι») (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
    let chart := atlas.chart i
    let f := nativePosition (F ∘ (chart.symm : X→M)) (c i) s
    let fbar := nativePosition (current ∘ (chart.symm : X→M)) (c i) s
    (∀ y∈O, ‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
    ∀ (frame : X→Eu q→L[ℝ] Y) (strength : X→Eu q→L[ℝ] Eu q),
    let ν := physicalShapeColumns frame strength
    (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
      ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
    let actual := physicalMaterialShapeRow j μ f frame strength
    let smoothed := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
    ∀ y∈O, DifferentiableAt ℝ actual y → ∀ target : Table,
      dist (physicalShapeJetAt actual y) target ≤ 3*radius/4 →
      dist (physicalShapeJetAt smoothed y) target < radius := by
  obtain ⟨cap,hcap,unit,pay⟩ := ReachedShape.smoothed_material_shape_jet_window g atlas q j R
    (radius/4) (by positivity)
  refine ⟨cap,hcap,unit,?_⟩
  intro c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» pair current i O ho sub chart f fbar jets
    frame strength ν columns actual smoothed y hy differentiable target old
  have nearby := pay c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» i O ho sub
    jets frame strength columns y hy differentiable
  exact (dist_triangle (physicalShapeJetAt smoothed y) (physicalShapeJetAt actual y) target).trans_lt
    (by linarith only [nearby,old])

end Smooth

#print axioms exists_funded_smoothed_jet_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

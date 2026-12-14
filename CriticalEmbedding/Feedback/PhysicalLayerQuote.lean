import CriticalEmbedding.Feedback.RefinementGate
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-! Buy the atlas transport and the complete grid coefficient before
the physical state. The observation order and the local error fee are
prior numbers. The actual site only supplies the same atlas and buffers;
its centres, normalization, map, tensor and occupied node count do not
enter these prices.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]

def earlyNormalChartPrice (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (J : ℕ) : ℝ≥0 :=
  returnedVelocityChartPrice
    (atlas.returnedVelocityTransition win.window win.closed win.inside J) J

theorem early_normal_chart_price (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window) (J : ℕ) :
    normalMeanChartPrice site J = earlyNormalChartPrice atlas win J := by
  unfold normalMeanChartPrice earlyNormalChartPrice
  simp only [sameAtlas,sameWindow]

/-- The room overlap, rather than the number of occupied sites, pays
the sum of the local quadrature errors in each observation chart. -/
def earlyLayerError (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (J rooms : ℕ) (error : ℝ) : ℝ :=
  (rooms:ℝ) * (forcingTransitionPrice
    (atlas.integerPacketTransitionCost win.window win.closed win.inside J) J * max 0 error)

def earlyLayerQuote (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (J : ℕ) (K : ℝ)
    (rooms sheets angles : ℕ) (radius atom error : ℝ) : ℝ :=
  gridCoefficient n J K rooms sheets angles radius atom
    (earlyLayerError atlas win J rooms error)
    (atlas.integerPacketTransitionCost win.window win.closed win.inside J)

theorem early_layer_error_nonneg (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (J rooms : ℕ) (error : ℝ) :
    0 ≤ earlyLayerError atlas win J rooms error := by
  have ht : 0 ≤ atlas.integerPacketTransitionCost win.window win.closed win.inside J :=
    zero_le_one.trans (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside J).1
  have transport : 0 ≤ forcingTransitionPrice
      (atlas.integerPacketTransitionCost win.window win.closed win.inside J) J := by
    unfold forcingTransitionPrice
    apply Finset.sum_nonneg
    intro k _
    unfold packetTransportPrice
    positivity
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg transport (le_max_left _ _))

/-- The complete amount used by the real grid theorem is exactly the
prior quote. Closedness and inclusion proofs create no late dependence. -/
theorem early_layer_quote (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (J : ℕ) (K : ℝ) (rooms sheets angles : ℕ) (radius atom error : ℝ) :
    gridCoefficient n J K rooms sheets angles radius atom
      ((rooms:ℝ)*(forcingTransitionPrice (site.transition J) J * max 0 error))
      (site.transition J) = earlyLayerQuote atlas win J K rooms sheets angles radius atom error := by
  rw [mixedSite_transition_eq_early atlas win site sameAtlas sameWindow J]
  rfl

/-- Enlarge the actually proved local jet price to the fixed room
budget, without changing its field, support, chart or width. -/
theorem early_layer_local_error {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {d : {s:ℝ // 0<s}} {O Z : Set (CriticalEmbedding.E n)}
    {f : CriticalEmbedding.E n → Y} {price error factor : ℝ}
    (paid : ForcingJet J d O Z f (price*factor))
    (cap : price ≤ error) (nonneg : 0 ≤ factor) :
    ForcingJet J d O Z f (max 0 error*factor) :=
  paid.increase (mul_le_mul_of_nonneg_right (cap.trans (le_max_right _ _)) nonneg)

/-- All orders, local errors and old entries precede the common
amplitude. The same entry pays the actual site coefficient at every
layer, even when its rooms and retained angular slots vary with the
state. No minimum over those realized sets is taken. -/
theorem early_layer_refinement (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (stage depth : ℕ)
    (grade rooms sheets angles : Fin depth → ℕ)
    (K radius atom error : Fin depth → ℝ)
    (old : Fin depth → {s:ℝ // 0<s}) :
    let quote := fun i => earlyLayerQuote atlas win (grade i) (K i)
      (rooms i) (sheets i) (angles i) (radius i) (atom i) (error i)
    ∃ limit : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) →
      h ≤ 1 ∧ h^(blockExponent stage/4096) ≤ 1/2 ∧
      (∀ i, h ≤ (old i:ℝ) ∧
        quote i * h^(3*blockExponent stage/8192) ≤ h^(blockExponent stage/4096)) ∧
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M),
        site.atlas = atlas → site.window = win.window → site.amplitude = h →
      ∀ i, gridCoefficient n (grade i) (K i) (rooms i) (sheets i) (angles i)
        (radius i) (atom i)
        ((rooms i:ℝ)*(forcingTransitionPrice (site.transition (grade i)) (grade i) * max 0 (error i)))
        (site.transition (grade i)) * site.amplitude^(3*blockExponent stage/8192) ≤
          site.amplitude^(blockExponent stage/4096) := by
  intro quote
  obtain ⟨limit,enter⟩ := refinement_gate stage quote old
  refine ⟨limit,?_⟩
  intro h hp small
  obtain ⟨unit,ratio,each⟩ := enter h hp small
  refine ⟨unit,ratio,each,?_⟩
  intro site sameAtlas sameWindow sameAmplitude i
  rw [early_layer_quote atlas win site sameAtlas sameWindow, sameAmplitude]
  exact (each i).2

#print axioms early_normal_chart_price
#print axioms early_layer_error_nonneg
#print axioms early_layer_quote
#print axioms early_layer_local_error
#print axioms early_layer_refinement
end CriticalEmbedding.Feedback.PhysicalBand

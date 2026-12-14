import CriticalEmbedding.Feedback.PhysicalLayerQuote
import CriticalEmbedding.Feedback.HistoryNormalReserve
import CriticalEmbedding.Feedback.PhysicalHistoryWidth

/-! A common entry for the actual normal reserve, the signed history,
and the full transported sampling and Hermite error. Every array is
indexed by the prior finite band schedule. Its room count is an overlap
bound, never the number of centres found in the later physical state.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n stage depth : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]

/-- The normal coefficient may include the initial demand price, after
the original block family, order and observation radius are fixed. None
of these arrays is selected from a failed state or its active rooms. -/
theorem prepaid_layer_entry (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < depth) (angle : par.η < blockExponent stage/400000)
    (grade rooms sheets angles : Fin depth → ℕ)
    (K radius atom error normal : Fin depth → ℝ)
    (fee ratio : Fin depth → ℝ) (feePositive : ∀ i, 0 < fee i)
    (ratioPositive : ∀ i, 0 < ratio i)
    (old : Fin depth → {s:ℝ // 0<s}) :
    let quote := fun i => earlyLayerQuote atlas win (grade i) (K i)
      (rooms i) (sheets i) (angles i) (radius i) (atom i) (error i)
    ∃ limit : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) →
      h ≤ 1 ∧ h^(blockExponent stage/4096) ≤ 1/2 ∧
      ∀ i : Fin depth,
        h ≤ (old i:ℝ) ∧
        bandWidth par depth h (i.val+1) / bandWidth par depth h i.val ≤ ratio i ∧
        quote i * h^(3*blockExponent stage/8192) ≤ h^(blockExponent stage/4096) ∧
        let H := |normal i| * h^(-par.η)
        0 ≤ H ∧
        (rooms i:ℝ)*H ≤ fee i*(h^(blockExponent stage+2*par.β))^(-1:ℝ) ∧
        ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M),
          site.atlas = atlas → site.window = win.window → site.amplitude = h →
          site.exponent = blockExponent stage+2*par.β →
          (rooms i:ℝ)*H ≤ fee i*site.δ^(-1:ℝ) ∧
          gridCoefficient n (grade i) (K i) (rooms i) (sheets i) (angles i)
            (radius i) (atom i)
            ((rooms i:ℝ)*(forcingTransitionPrice (site.transition (grade i)) (grade i) *
              max 0 (error i))) (site.transition (grade i)) = quote i := by
  intro quote
  choose normalLimit normalPaid using fun i =>
    history_normal_gate par angle (rooms i) (normal i) (feePositive i)
  obtain ⟨widthLimit,widthPaid⟩ := common_history_band_entry par positive ratio ratioPositive
  let combined : Fin depth → {s:ℝ // 0<s} := fun i =>
    ⟨min (old i:ℝ) (min (normalLimit i:ℝ) (widthLimit:ℝ)),
      lt_min (old i).property (lt_min (normalLimit i).property widthLimit.property)⟩
  obtain ⟨limit,enter⟩ := early_layer_refinement atlas win stage depth
    grade rooms sheets angles K radius atom error combined
  refine ⟨limit,?_⟩
  intro h hp small
  obtain ⟨unit,half,each,_actual⟩ := enter h hp small
  refine ⟨unit,half,?_⟩
  intro i
  have prior : h ≤ (old i:ℝ) := (each i).1.trans (min_le_left _ _)
  have both : h ≤ min (normalLimit i:ℝ) (widthLimit:ℝ) :=
    (each i).1.trans (min_le_right _ _)
  have width := ((widthPaid h hp (both.trans (min_le_right _ _))).2 i).2
  obtain ⟨_small,hn,reserve⟩ := normalPaid i h hp (both.trans (min_le_left _ _))
  refine ⟨prior,width,(each i).2,hn,reserve,?_⟩
  intro site sameAtlas sameWindow sameAmplitude sameExponent
  constructor
  · simpa only [MixedPhysicalSite.δ,sameAmplitude,sameExponent] using reserve
  · exact early_layer_quote atlas win site sameAtlas sameWindow
      (grade i) (K i) (rooms i) (sheets i) (angles i) (radius i) (atom i) (error i)

/-- Use the actual local normal estimates with the reserve already
bought above. The price of the particular room is not used to choose
either the common coefficient or the amplitude entry. -/
theorem prepaid_room_normal {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
    {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
    {J cnt : ℕ} {v d : {s:ℝ // 0<s}}
    (P : Fin cnt → NormalPlan S site T J v d)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    {normal H factor : ℝ} (nonneg : 0 ≤ factor)
    (paid : ∀ i, (earlyNormalChartPrice atlas win J:ℝ)*(P i).price ≤ normal*factor)
    (reserve : |normal| * factor ≤ H) :
    ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ H := by
  intro i
  rw [early_normal_chart_price atlas win site sameAtlas sameWindow]
  exact (paid i).trans ((mul_le_mul_of_nonneg_right (le_abs_self normal) nonneg).trans reserve)

#print axioms prepaid_layer_entry
#print axioms prepaid_room_normal
end CriticalEmbedding.Feedback.PhysicalBand

import CriticalEmbedding.Feedback.ActualPrimaryQuadratic
import CriticalEmbedding.Feedback.BandClock

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators

variable {n : ℕ} {M L : Type*} [Fintype L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

/-- The two ordered tensors are read from the same complete velocity
pair. This identity is established before symmetric stress reading. -/
theorem registered_actual_double_forms (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i : Fin W.weight.count) (o : L) (z : X) :
    let tab := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
    let pair := fullIntegerVelocityOperators tab (T.chart o) z (some i)
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let ka := W.carriers (T.phase o) (T.wavelength o)
    let kb := V.carriers (T.phase o) (T.wavelength o)
    let kc := Z.carriers (T.phase o) (T.wavelength o)
    let pos := quarticIntegerBinary ka kb kc (T.chart o) z m 0
    let neg := quarticIntegerBinary ka kb kc (T.chart o) z (-m) 0
    pos.1+neg.1 = registeredClockForm pair (-pair.1,pair.2) ∧
      neg.2-pos.2 = registeredClockForm pair (pair.2,pair.1) := by
  intro tab pair m ka kb kc pos neg
  have values (u : X) : (pair.1 u,pair.2 u) =
      W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z u i :=
    fullIntegerVelocityOperators_apply tab (T.chart o) z u (some i)
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have positive := quarticIntegerBinary_apply ka kb kc (T.chart o) z u v m 0
    have negative := quarticIntegerBinary_apply ka kb kc (T.chart o) z u v (-m) 0
    have raw := registered_actual_double_raw T W V Z named i o z u v
    dsimp only [MixedPhysicalSite.forcing] at raw
    change pos.1 u v+neg.1 u v =
      (1/2:ℝ)*(inner ℝ (pair.1 u) (-(pair.1 v)) + inner ℝ (pair.2 u) (pair.2 v))
    rw [positive.1,negative.1,raw.1,raw.2.2.1,← values u,← values v]
    simp only [registeredActualDoubleCos,inner_neg_right]
    ring
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have positive := quarticIntegerBinary_apply ka kb kc (T.chart o) z u v m 0
    have negative := quarticIntegerBinary_apply ka kb kc (T.chart o) z u v (-m) 0
    have raw := registered_actual_double_raw T W V Z named i o z u v
    dsimp only [MixedPhysicalSite.forcing] at raw
    change neg.2 u v-pos.2 u v =
      (1/2:ℝ)*(inner ℝ (pair.1 u) (pair.2 v) + inner ℝ (pair.2 u) (pair.1 v))
    rw [negative.2,positive.2,raw.2.2.2,raw.2.1,← values u,← values v]
    simp only [registeredActualDoubleSin]
    ring

/-- The actual doubled source on its solving chart is the masked
stress read of these two velocity tensors. The chart derivative is
the identity on the chart target, proved from its inverse germ. -/
theorem registered_actual_double_rows {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (T : Site) (W V Z : Weight) (named : W.label = sampledPrimaryLabel)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin W.weight.count) (o : L)
    (mask : X → ℝ) (z : X) (hz : z ∈ (T.chart o).target) :
    let ka := W.carriers (T.phase o) (T.wavelength o)
    let kb := V.carriers (T.phase o) (T.wavelength o)
    let kc := Z.carriers (T.phase o) (T.wavelength o)
    let tab := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
    let pair := fullIntegerVelocityOperators tab (T.chart o) z (some i)
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows j ka kb kc (T.chart o) (T.chart o) m 0 mask
    rows.1 z = mask z • integerFeedbackStressRead j (registeredClockForm pair (-pair.1,pair.2)) ∧
      rows.2 z = mask z • integerFeedbackStressRead j (registeredClockForm pair (pair.2,pair.1)) := by
  intro ka kb kc tab pair m rows
  let H := fun t z => quarticIntegerBinary ka kb kc (T.chart o) z t 0
  let path := (T.chart o : M → X) ∘ ((T.chart o).symm : X → M)
  have eq : path =ᶠ[𝓝 z] id := by
    filter_upwards [(T.chart o).open_target.mem_nhds hz] with y hy
    exact (T.chart o).right_inv hy
  have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ X := eq.fderiv_eq.trans fderiv_id
  have same : rows.1 z = mask z • integerFeedbackStressRead j ((H m z).1+(H (-m) z).1) ∧
      rows.2 z = mask z • integerFeedbackStressRead j ((H (-m) z).2-(H m z).2) := by
    change mask z • integerFeedbackStressRead j (((H m (path z)).1+(H (-m) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      mask z • integerFeedbackStressRead j (((H (-m) (path z)).2-(H m (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]
    exact ⟨rfl,rfl⟩
  have forms := registered_actual_double_forms T W V Z named i o z
  dsimp only [H] at same
  rw [forms.1,forms.2] at same
  exact same

#print axioms registered_actual_double_forms
#print axioms registered_actual_double_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

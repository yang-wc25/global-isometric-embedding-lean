import CriticalEmbedding.Feedback.ActiveTaylorValue
import CriticalEmbedding.Convergence.PhysicalPacketTransitions

/-!
# The given Taylor direction in an active chart

The caller chooses the active index. Both slots use the derivative of
the actual coordinate change at the observed point. The atlas price is
fixed before the section, the map, the scale and the original direction.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] (ag : BufferedScalarAtlas idx n M)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}

/-- The point, the cost of transporting its direction and both slots of
every section are read in the same active chart. -/
theorem active_taylor_slots
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (j : idx) (active : (ag.nativeCharts c s i).symm z ∈ tsupport (ag.part j)) (v : X) :
    let d := ag.nativeCharts c s i
    let e := ag.nativeCharts c s j
    let x := d.symm z
    let J := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z
    e.symm (e x) = x ∧ ‖J v‖ ≤ ag.activeTaylorPrice * ‖v‖ ∧
      ∀ S : TensorSection (I := IM) (M := M),
        chartTensorField d S z v v = chartTensorField e S (e x) (J v) (J v) := by
  classical
  intro d e x J
  have hit := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have target : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hit
  have source : x ∈ e.source := ag.subordinate j active
  have cost : ‖J‖ ≤ ag.activeTaylorPrice := by
    have prices := (ag.exists_native_observation_prices 1).choose_spec.choose_spec.2.2
      c s hs i z hit j ((ag.part.mem_fintsupport_iff _ j).mpr active)
    simpa only [J,d,e,activeTaylorPrice,norm_iteratedFDeriv_one,pow_one] using
      prices.2 1 le_rfl le_rfl
  refine ⟨e.left_inv source,(J.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right cost (norm_nonneg v)),?_⟩
  intro S
  exact quarticPacketComponent_chart_transition e d
    (nativeChart_mem_maximalAtlas (ag.smoothChart j) (c j) s)
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
    S z v v target source

private theorem direction_cost {B T : ℝ} (nonneg : 0 ≤ B) (positive : 0 < T)
    (v w : X) (rate : ‖w‖ ≤ T * ‖v‖) (Q : ChartForm X)
    (heavy : B * ‖v‖^2 < |Q w w|) :
    w ≠ 0 ∧ B / T^2 * ‖w‖^2 < |Q w w| := by
  constructor
  · intro zero
    rw [zero,show Q 0 0 = 0 from map_zero (Q 0),abs_zero] at heavy
    exact (not_lt_of_ge (mul_nonneg nonneg (sq_nonneg _))) heavy
  calc
    _ ≤ B / T^2 * (T * ‖v‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) rate 2)
        (div_nonneg nonneg (sq_nonneg T))
    _ = B * ‖v‖^2 := by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 positive.ne')]
    _ < _ := heavy

/-- In particular a symmetric tensor retains the original diagonal
reading, with the squared transition price paid on its new direction. -/
theorem active_tensor_direction
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (j : idx) (active : (ag.nativeCharts c s i).symm z ∈ tsupport (ag.part j)) (v : X)
    (S : TensorSection (I := IM) (M := M)) {B : ℝ} (nonneg : 0 ≤ B)
    (heavy : B * ‖v‖^2 < |chartTensorField (ag.nativeCharts c s i) S z v v|) :
    let d := ag.nativeCharts c s i
    let e := ag.nativeCharts c s j
    let x := d.symm z
    let w := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z v
    e.symm (e x) = x ∧ w ≠ 0 ∧ ‖w‖ ≤ ag.activeTaylorPrice * ‖v‖ ∧
      chartTensorField d S z v v = chartTensorField e S (e x) w w ∧
      B / ag.activeTaylorPrice^2 * ‖w‖^2 < |chartTensorField e S (e x) w w| := by
  intro d e x w
  obtain ⟨point,rate,slots⟩ := ag.active_taylor_slots c s hs i z inside j active v
  obtain ⟨live,paid⟩ := direction_cost nonneg (zero_lt_one.trans_le ag.one_le_activeTaylorPrice)
    v w rate (chartTensorField e S (e x)) (heavy.trans_eq (congrArg abs (slots S)))
  exact ⟨point,live,rate,slots S,paid⟩

/-- The history comparison retains the prescribed metric, the whole
multiplier and the installed map at the original physical point. -/
theorem active_history_direction
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (j : idx) (active : (ag.nativeCharts c s i).symm z ∈ tsupport (ag.part j)) (v : X)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (σ : ℝ) (Fn : M → CriticalEmbedding.E (criticalDim n)) {B : ℝ} (nonneg : 0 ≤ B)
    (heavy : B * ‖v‖^2 < |chartHistoryTensor g σ Fn (ag.nativeCharts c s i) z v v|) :
    let d := ag.nativeCharts c s i
    let e := ag.nativeCharts c s j
    let x := d.symm z
    let w := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z v
    e.symm (e x) = x ∧ w ≠ 0 ∧ ‖w‖ ≤ ag.activeTaylorPrice * ‖v‖ ∧
      chartHistoryTensor g σ Fn d z v v = chartHistoryTensor g σ Fn e (e x) w w ∧
      B / ag.activeTaylorPrice^2 * ‖w‖^2 < |chartHistoryTensor g σ Fn e (e x) w w| := by
  intro d e x w
  obtain ⟨point,rate,slots⟩ := ag.active_taylor_slots c s hs i z inside j active v
  have same : chartHistoryTensor g σ Fn d z v v = chartHistoryTensor g σ Fn e (e x) w w :=
    congrArg (fun a : ℝ => (σ^2)⁻¹ * a) (slots (originalResidual g Fn))
  obtain ⟨live,paid⟩ := direction_cost nonneg (zero_lt_one.trans_le ag.one_le_activeTaylorPrice)
    v w rate (chartHistoryTensor g σ Fn e (e x)) (heavy.trans_eq (congrArg abs same))
  exact ⟨point,live,rate,same,paid⟩

#print axioms active_taylor_slots
#print axioms active_tensor_direction
#print axioms active_history_direction

end CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
end

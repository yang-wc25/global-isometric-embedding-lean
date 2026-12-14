import CriticalEmbedding.Feedback.ActiveTaylorDirection
import CriticalEmbedding.Feedback.SamePointTaylorSign

/-!
# The signed Taylor alternative on a transported direction

Choose the active chart before the first field. Its Jacobian carries
the original diagonal into both slots of the smoothed demand, the raw
demand, the prescribed metric error and every candidate Gram tensor.
The same alternative therefore holds after paying the atlas price.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

universe u w
variable {n : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

variable {g : Reference.Draft.Metric n M} {Fn : M → CriticalEmbedding.E (criticalDim n)}
  {σ h : ℝ}

/-- Both signs give a strict diagonal lower bound on the given vector. -/
theorem SamePointTaylorSign.heavy {T : SymTensor} {e : OpenPartialHomeomorph M X}
    {z v : X} {L : ℝ} (sign : SamePointTaylorSign g Fn σ h T e z v L) :
    L < |chartTensorField e T.val z v v| := by
  rcases sign.2.2 with short | long
  · exact short.1.trans_le (le_abs_self _)
  have opp := neg_lt_neg long.1
  rw [neg_neg] at opp
  exact opp.trans_le (neg_le_abs _)

private theorem chart_gram_value (A : QuarticWeight n M)
    (e : OpenPartialHomeomorph M X) (z v : X) :
    chartTensorField e (inducedMetric (I := IM) A.field) z v v =
      ‖mvfderiv IM A.field (e.symm z) (inverseChartTangent e z v)‖^2 :=
  real_inner_self_eq_norm_sq (mvfderiv IM A.field (e.symm z) (inverseChartTangent e z v))

private theorem chart_metric_value (g : Reference.Draft.Metric n M)
    (Fn : M → CriticalEmbedding.E (criticalDim n)) (e : OpenPartialHomeomorph M X) (z v : X) :
    let x := e.symm z
    let u := inverseChartTangent e z v
    chartTensorField e (originalResidual g Fn) z v v =
      g.inner x u u - ‖mvfderiv IM Fn x u‖^2 := by
  intro x u
  exact congrArg (fun a : ℝ ↦ g.inner x u u - a)
    (real_inner_self_eq_norm_sq (mvfderiv IM Fn x u))

private theorem sign_on_slots (T : SymTensor) (d e : OpenPartialHomeomorph M X)
    (z v y w : X) {L K : ℝ} (amp : 0 ≤ h) (pos : 0 < K) (rate : K ≤ L)
    (sign : SamePointTaylorSign g Fn σ h T d z v L)
    (slots : ∀ S : TensorSection (I := IM) (M := M),
      chartTensorField d S z v v = chartTensorField e S y w w) :
    SamePointTaylorSign g Fn σ h T e y w K := by
  have smooth := slots T.val
  have raw := slots (originalTransferDemand g Fn σ h).val
  have residual := (chart_metric_value g Fn d z v).symm.trans
    ((slots (originalResidual g Fn)).trans (chart_metric_value g Fn e y w))
  have gram (A : QuarticWeight n M) := (chart_gram_value A d z v).symm.trans
    ((slots (inducedMetric (I := IM) A.field)).trans (chart_gram_value A e y w))
  have second (A : QuarticWeight n M) :
      quarticPacketComponent d v v (quarticSecondForcing T A) z =
        quarticPacketComponent e w w (quarticSecondForcing T A) y :=
    slots (quarticSecondForcing T A)
  have half : K/2 ≤ L/2 := div_le_div_of_nonneg_right rate (by norm_num)
  have scale := mul_le_mul_of_nonneg_left half (mul_nonneg (sq_nonneg σ) amp)
  have tangent : inverseChartTangent e y w ≠ 0 := by
    intro zero
    have vanish : chartTensorField e T.val y w w = 0 := by
      change T.val (e.symm y) (inverseChartTangent e y w) (inverseChartTangent e y w) = 0
      rw [zero]
      exact map_zero (T.val (e.symm y) 0)
    have loud := sign.heavy.trans_eq (congrArg abs (smooth.trans vanish))
    rw [abs_zero] at loud
    exact (not_lt_of_ge (pos.le.trans rate)) loud
  refine ⟨pos,tangent,?_⟩
  rcases sign.2.2 with ⟨a,b,c,trial⟩ | ⟨a,b,c,trial⟩
  · refine Or.inl ⟨rate.trans_lt (a.trans_eq smooth),half.trans_lt (b.trans_eq raw),
      scale.trans_lt (c.trans_eq residual),?_⟩
    intro A
    rcases trial A with force | speed
    · exact Or.inl (half.trans_lt (force.trans_eq (congrArg abs (second A))))
    exact Or.inr (half.trans_lt (speed.trans_eq (gram A)))
  refine Or.inr ⟨smooth.symm.trans_lt (a.trans_le (neg_le_neg rate)),
    raw.symm.trans_lt (b.trans_le (neg_le_neg half)),
    residual.symm.trans_lt (c.trans_le (neg_le_neg scale)),?_⟩
  intro A
  exact (second A).symm.trans_lt ((trial A).trans_le (neg_le_neg rate))

/-- The active chart is arbitrary among those meeting the point.
The sign persists on the actual image of the prescribed direction,
with the same installed map, scale, amplitude and all first fields. -/
theorem Smoothing.BufferedScalarAtlas.active_taylor_sign [Fintype idx]
    (ag : BufferedScalarAtlas idx n M) (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (i : idx) (z v : X) (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (j : idx) (active : (ag.nativeCharts c s i).symm z ∈ tsupport (ag.part j))
    (T : SymTensor) {B : ℝ} (amp : 0 ≤ h)
    (sign : SamePointTaylorSign g Fn σ h T (ag.nativeCharts c s i) z v (B*‖v‖^2)) :
    let d := ag.nativeCharts c s i
    let e := ag.nativeCharts c s j
    let x := d.symm z
    let w := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z v
    e.symm (e x) = x ∧ w ≠ 0 ∧ ‖w‖ ≤ ag.activeTaylorPrice * ‖v‖ ∧
      SamePointTaylorSign g Fn σ h T e (e x) w (B/ag.activeTaylorPrice^2 * ‖w‖^2) := by
  intro d e x w
  have positive : 0 < B := pos_of_mul_pos_left sign.1 (sq_nonneg _)
  have price := zero_lt_one.trans_le ag.one_le_activeTaylorPrice
  obtain ⟨point,live,bound,_,_⟩ :=
    ag.active_tensor_direction c s hs i z inside j active v T.val positive.le sign.heavy
  have slots := (ag.active_taylor_slots c s hs i z inside j active v).2.2
  have pos : 0 < B/ag.activeTaylorPrice^2 * ‖w‖^2 :=
    mul_pos (div_pos positive (sq_pos_of_pos price)) (sq_pos_of_pos (norm_pos_iff.mpr live))
  have rate : B/ag.activeTaylorPrice^2 * ‖w‖^2 ≤ B * ‖v‖^2 := by
    calc
      _ ≤ B/ag.activeTaylorPrice^2 * (ag.activeTaylorPrice * ‖v‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) bound 2)
          (div_nonneg positive.le (sq_nonneg _))
      _ = B * ‖v‖^2 := by
        rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 price.ne')]
  exact ⟨point,live,bound,sign_on_slots T d e z v (e x) w amp pos rate sign slots⟩

#print axioms SamePointTaylorSign.heavy
#print axioms Smoothing.BufferedScalarAtlas.active_taylor_sign

end CriticalEmbedding.Convergence
end

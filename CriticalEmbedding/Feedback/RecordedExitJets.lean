import CriticalEmbedding.Feedback.RecordedInputScale
import CriticalEmbedding.Convergence.PhysicalRunResidualJets

/-!
# Exit observations in the original physical chart

The exit tests sample the full cutoff supports. On advancing into a
new block they bound the original residual for the installed map and
the derivatives of its displacement from the fixed reference. Both
bounds hold at the actual observation points of incoming signed charges.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence

open Endpoint Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) exitJetFormSeminorm {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] : SeminormedAddCommGroup (ChartForm U) :=
  inferInstanceAs (SeminormedAddCommGroup (U →L[ℝ] (U →L[ℝ] ℝ)))

local instance (priority := 2300) exitJetFormGroup (d : ℕ) : NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) exitJetFormSpace (d : ℕ) : NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

private theorem exitJet_norm_smul {U Z : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (a : ℝ) (L : U [×k]→L[ℝ] Z) :
    ‖a • L‖ = |a| * ‖L‖ := by
  rw [norm_smul,Real.norm_eq_abs]

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

variable {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {cap : ℕ → ℝ} {t m : ℕ}

/-- Spatial derivatives cost one power of the physical width each.
The two tensor slots cancel both factors of the installation scale.
Placement is tested starting at derivative four. -/
def OriginalExitRows (ag : BufferedScalarAtlas idx n M) (s : {v : ℝ // 0 < v})
    (g : Reference.Draft.Metric n M) (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (μ : ℝ) (m : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)) : Prop :=
  let H := installedPosition Fstar p.position ((s:ℝ)*μ)
  ∀ a, ∀ y ∈ tsupport (ag.cutoff a),
    (∀ k ≤ m, ((s:ℝ)*p.width)^k *
      ‖iteratedFDeriv ℝ k (chartTensorField (ag.chart a) (originalResidual g H)) y‖ ≤
        μ^2 * p.amplitude) ∧
    ∀ i, 1 ≤ i → i ≤ m →
      (s:ℝ)^3 * ((s:ℝ)*p.width)^i *
        ‖iteratedFDeriv ℝ (3+i) (p.position ∘ (ag.chart a).symm) y‖ ≤ 1 ∧
      (s:ℝ)^3 * ((s:ℝ)*p.width)^i *
        ‖iteratedFDeriv ℝ (3+i) ((H-Fstar) ∘ (ag.chart a).symm) y‖ ≤ (s:ℝ)*μ

/-- Pull both measured jet bounds back to the actual physical cutoffs.
The width and the prices may be smaller than their unfiltered exit
values. In particular the physical slope pays both tensor slots. -/
theorem original_rows_of_native_bounds
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar) (hμ : 0 < μ)
    (scale : (s:ℝ) ≤ 1) (width tensorPrice movePrice : ℝ) (lower : ℕ)
    (residual : ∀ a, ∀ z ∈ ag.observationSet c s a, ∀ k ≤ m,
      width^k * ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s a)
        (originalTransferDemand g (installedPosition Fstar p.position ((s:ℝ)*μ))
          ((s:ℝ)*μ) p.amplitude).val) z‖ ≤ tensorPrice)
    (placement : ∀ a, ∀ z ∈ ag.observationSet c s a, ∀ i, lower ≤ i → i ≤ m →
      width^i * ‖iteratedFDeriv ℝ (3+i) (p.position ∘ (ag.nativeCharts c s a).symm) z‖ ≤
        movePrice) :
  let H := installedPosition Fstar p.position ((s:ℝ)*μ)
  ∀ a, ∀ y ∈ tsupport (ag.cutoff a),
    (∀ k ≤ m, ((s:ℝ)*width)^k *
      ‖iteratedFDeriv ℝ k (chartTensorField (ag.chart a) (originalResidual g H)) y‖ ≤
        μ^2 * (tensorPrice * p.amplitude)) ∧
    ∀ i, lower ≤ i → i ≤ m →
      (s:ℝ)^3 * ((s:ℝ)*width)^i *
        ‖iteratedFDeriv ℝ (3+i) (p.position ∘ (ag.chart a).symm) y‖ ≤ movePrice ∧
      (s:ℝ)^3 * ((s:ℝ)*width)^i *
        ‖iteratedFDeriv ℝ (3+i) ((H-Fstar) ∘ (ag.chart a).symm) y‖ ≤
          ((s:ℝ)*μ)*movePrice := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s scale
  intro H a y hy
  have regular : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ H :=
    smooth.add (contMDiff_const_rescale p.position p.smooth ((s:ℝ)*μ))
  let z := nativeCoordinateHomeomorph (c a) s y
  have point : c a + (s:ℝ) • z = y := (nativeCoordinateHomeomorph (c a) s).symm_apply_apply y
  have seen : z ∈ ag.observationSet c s a := by
    change z ∈ tsupport (nativeOuterCutoff (ag.cutoff a) (c a) s)
    rw [nativeOuterCutoff_tsupport]
    change c a + (s:ℝ) • z ∈ tsupport (ag.cutoff a)
    rwa [point]
  have target : z ∈ (nativeChart (ag.chart a) (c a) s).target := (atlas.regular a).2.2 seen
  constructor
  · intro k hk
    have row := residual a z seen k hk
    change width^k * ‖iteratedFDeriv ℝ k (chartTensorField (atlas.chart a)
      (originalTransferDemand g H ((s:ℝ)*μ) p.amplitude).val) z‖ ≤ tensorPrice at row
    rw [normalizedTransferDemand_jet_eq g H ((s:ℝ)*μ) regular (atlas.chart a)
      (atlas.maximal a) z target k width p.positive] at row
    have paid : width^k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) H
        (nativeChart (ag.chart a) (c a) s)) z‖ ≤ tensorPrice * p.amplitude :=
      (div_le_iff₀ p.positive).mp row
    rw [physicalMultiplier_nativeHistory_gain g H μ (ag.chart a) (ag.smoothChart a)
      (c a) s target k,point,exitJet_norm_smul,
      abs_of_nonneg (pow_nonneg s.property.le k)] at paid
    rw [originalResidual_jet_norm_eq g H regular hμ.ne' (ag.chart a)
      (ag.smoothChart a) y (ag.supportCutoff a hy) k,mul_pow]
    calc
      _ = μ^2 * (width^k * ((s:ℝ)^k *
          ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ H (ag.chart a)) y‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left paid (sq_nonneg μ)
  · intro i hi hm
    let f := p.position ∘ (ag.chart a).symm
    have factor : iteratedFDeriv ℝ (3+i) (p.position ∘ (atlas.chart a).symm) z =
        (s:ℝ)^(3+i) • iteratedFDeriv ℝ (3+i) f (c a + (s:ℝ) • z) := by
      change iteratedFDeriv ℝ (3+i) (fun x ↦ f (c a + (s:ℝ) • x)) z = _
      simpa only [inv_inv] using GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
        f (c a) (inv_ne_zero s.property.ne') (3+i) z
    have row := placement a z seen i hi hm
    change width^i * ‖iteratedFDeriv ℝ (3+i) (p.position ∘ (atlas.chart a).symm) z‖ ≤ movePrice at row
    rw [factor,point,exitJet_norm_smul,abs_of_nonneg (pow_nonneg s.property.le _)] at row
    have paid : (s:ℝ)^3 * ((s:ℝ)*width)^i * ‖iteratedFDeriv ℝ (3+i) f y‖ ≤ movePrice := by
      calc
        _ = width^i * ((s:ℝ)^(3+i) * ‖iteratedFDeriv ℝ (3+i) f y‖) := by
          rw [mul_pow,pow_add]
          ring
        _ ≤ _ := row
    refine ⟨paid,?_⟩
    have reg : ContDiffAt ℝ (3+i : ℕ) f y :=
      (p.smooth.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas
        (ag.smoothChart a) (ag.supportCutoff a hy))).contDiffAt.of_le (by simp)
    have diff : (H-Fstar) ∘ (ag.chart a).symm = ((s:ℝ)*μ) • f := by
      have same : H-Fstar = ((s:ℝ)*μ) • p.position :=
        add_sub_cancel_left Fstar (((s:ℝ)*μ) • p.position)
      rw [same]
      rfl
    have slope := mul_pos s.property hμ
    rw [diff,iteratedFDeriv_const_smul_apply reg,exitJet_norm_smul,abs_of_pos slope]
    calc
      _ = ((s:ℝ)*μ) * ((s:ℝ)^3 * ((s:ℝ)*width)^i *
          ‖iteratedFDeriv ℝ (3+i) f y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left paid slope.le

/-- Undo the normalization at the points used by the actual exit tests.
The preceding charged step and the reached-chain proof can be chosen
independently, provided their successor and advancing block agree. -/
theorem PhysicalFiniteStep.original_exit_rows
    {prev p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar) (hμ : 0 < μ)
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar ((s:ℝ)*μ)
      (fun i ↦ (sampling i).β) cap guard t prev p)
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    {start : PhysicalIterationState (n:=n) (M:=M)}
    (reached : (finiteExitSystem ag c s hs blocks g Fstar ((s:ℝ)*μ)
      (fun i ↦ (sampling i).β) cap guard).Reached record start (t+1) p) :
    OriginalExitRows ag s g Fstar μ (blocks (t+1)).grade p := by
  have tests := PhysicalFiniteStep.exit_tests_of_reached sampling step
    (record:=record) (start:=start) reached
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  obtain ⟨residual,placement⟩ :=
    (physicalExitMeasurements_pass_iff atlas (ag.observationSet c s)
      (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
      (blocks (t+1)).grade g Fstar p.position smooth p.smooth ((s:ℝ)*μ)
      p.amplitude p.width p.positive).mp tests
  have converted := original_rows_of_native_bounds (ag:=ag) (c:=c) (g:=g) (p:=p)
    (s:=s) (m:=(blocks (t+1)).grade) smooth hμ hs p.width 1 1 1 residual placement
  simpa only [OriginalExitRows,one_mul,mul_one] using converted

/-- Order zero bounds the actual tangent pair in the selected chart.
There is no inverse width or inverse installation scale in this price. -/
theorem OriginalExitRows.tangent_pair {p : PhysicalIterationState (n:=n) (M:=M)}
    (rows : OriginalExitRows ag s g Fstar μ m p)
    (a : idx) (y : CriticalEmbedding.E n) (hy : y ∈ tsupport (ag.cutoff a))
    (u v : CriticalEmbedding.E n) :
    let H := installedPosition Fstar p.position ((s:ℝ)*μ)
    let J := inverseChartTangent (ag.chart a) y
    |originalResidual g H ((ag.chart a).symm y) (J u) (J v)| ≤
      μ^2 * p.amplitude * ‖u‖ * ‖v‖ := by
  intro H J
  let T := chartTensorField (ag.chart a) (originalResidual g H) y
  have paid : ‖T‖ ≤ μ^2 * p.amplitude := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (rows a y hy).1 0 (Nat.zero_le m)
  change |T u v| ≤ _
  rw [← Real.norm_eq_abs]
  exact ((T u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((T.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right paid (norm_nonneg u))) (norm_nonneg v))

/-- Any strictly violated signed test on a unit pair at an advancing
successor forces an upper bound on the product of its tariff and a
positive power of the current amplitude. -/
theorem OriginalExitRows.signed_charge_lt {p : PhysicalIterationState (n:=n) (M:=M)}
    (rows : OriginalExitRows ag s g Fstar μ m p)
    (a : idx) (y : CriticalEmbedding.E n) (hy : y ∈ tsupport (ag.cutoff a))
    (u v : CriticalEmbedding.E n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (sign : Bool) (price : ℝ) :
    let H := installedPosition Fstar p.position ((s:ℝ)*μ)
    let J := inverseChartTangent (ag.chart a) y
    let value := originalResidual g H ((ag.chart a).symm y) (J u) (J v)
    price * μ^2 * p.amplitude^(2+1/8:ℝ) < (if sign then value else -value) →
      price * p.amplitude^(9/8:ℝ) < 1 := by
  intro H J value large
  have upper : |value| ≤ μ^2 * p.amplitude := by
    simpa only [hu,hv,mul_one] using rows.tangent_pair a y hy u v
  have signed : (if sign then value else -value) ≤ |value| := by
    cases sign
    · exact neg_le_abs _
    · exact le_abs_self _
  have excess := large.trans_le (signed.trans upper)
  apply lt_of_not_ge
  intro high
  apply excess.not_ge
  calc
    _ ≤ (price * p.amplitude^(9/8:ℝ)) * (μ^2 * p.amplitude) :=
      le_mul_of_one_le_left (mul_nonneg (sq_nonneg μ) p.positive.le) high
    _ = _ := by
      rw [show (2+1/8:ℝ) = 9/8 + 1 by norm_num,Real.rpow_add p.positive,Real.rpow_one]
      ring

#print axioms OriginalExitRows
#print axioms original_rows_of_native_bounds
#print axioms PhysicalFiniteStep.original_exit_rows
#print axioms OriginalExitRows.tangent_pair
#print axioms OriginalExitRows.signed_charge_lt

end CriticalEmbedding.Convergence
end

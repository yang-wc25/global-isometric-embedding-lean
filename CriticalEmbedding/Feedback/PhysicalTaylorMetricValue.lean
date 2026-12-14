import CriticalEmbedding.Feedback.FailedOriginalTaylorValue

/-!
# A measured relative metric error at the failed Taylor direction

The two metric bounds are chosen on the fixed physical cutoff supports.
The native chart dilation cancels both factors of the chart scale in the
history tensor. The installed map itself still uses the full multiplier.
The lower and upper estimates concern the same point and tangent vector.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- The upper and lower comparison constants use only the atlas and the
prescribed metric. They work for all centers, scales and physical states. -/
def physicalTaylorMetricBounds (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) : Pos × Pos :=
  let quote := exists_finite_native_metric_bounds g ag.chart ag.smoothChart
    (fun i ↦ tsupport (ag.cutoff i)) ag.compactCutoff ag.supportCutoff
  (⟨quote.choose,quote.choose_spec.1⟩,
    ⟨quote.choose_spec.2.choose,quote.choose_spec.2.choose_spec.1⟩)

theorem physicalTaylorMetricBounds_spec (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (i : idx) (y : CriticalEmbedding.E n)
    (hy : y ∈ tsupport (ag.cutoff i)) (v : CriticalEmbedding.E n) :
    let P := physicalTaylorMetricBounds ag g
    let x := (ag.chart i).symm y
    let u := inverseChartTangent (ag.chart i) y v
    (P.2:ℝ)^2 * ‖v‖^2 ≤ g.inner x u u ∧ g.inner x u u ≤ (P.1:ℝ)^2 * ‖v‖^2 := by
  let quote := exists_finite_native_metric_bounds g ag.chart ag.smoothChart
    (fun a ↦ tsupport (ag.cutoff a)) ag.compactCutoff ag.supportCutoff
  exact quote.choose_spec.2.choose_spec.2 i y hy v

private theorem relative_metric_lower {μ A B G R errValue : ℝ}
    (slope : 0 < μ) (nonneg : 0 ≤ A) (price : 0 < B)
    (positive : 0 < G) (upper : G ≤ B^2*R) (heavy : A*R < |errValue/μ^2|) :
    μ^2*(A/B^2) < |errValue|/G := by
  have paid : A/B^2*G ≤ A*R := calc
    _ ≤ A/B^2*(B^2*R) :=
      mul_le_mul_of_nonneg_left upper (div_nonneg nonneg (sq_nonneg B))
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 price.ne')]
  rw [abs_div,abs_of_nonneg (sq_nonneg μ)] at heavy
  apply (lt_div_iff₀ positive).mpr
  calc
    _ = (A/B^2*G)*μ^2 := by ring
    _ ≤ (A*R)*μ^2 := mul_le_mul_of_nonneg_right paid (sq_nonneg μ)
    _ < _ := (lt_div_iff₀ (sq_pos_of_pos slope)).mp heavy

/-- The physical point is the inverse image of the very same Taylor point.
The nonzero tangent is obtained from its diagonal direction in the original
physical chart. The slope in this relative estimate is independent of the
native chart dilation. -/
theorem physical_taylor_metric_lower (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n))
    (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
    {μ A : ℝ} (hμ : 0 < μ) (nonneg : 0 ≤ A)
    (i : idx) (z v : CriticalEmbedding.E n)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (hv : v ≠ 0)
    (heavy : A*‖v‖^2 < |chartHistoryTensor g ((s:ℝ)*μ) F (ag.nativeCharts c s i) z v v|) :
    let P := physicalTaylorMetricBounds ag g
    let y := c i + (s:ℝ) • z
    let x := (ag.chart i).symm y
    let u := inverseChartTangent (ag.chart i) y v
    y ∈ tsupport (ag.cutoff i) ∧ (ag.nativeCharts c s i).symm z = x ∧
      u ≠ 0 ∧ 0 < g.inner x u u ∧
      μ^2*(A/(P.1:ℝ)^2) < |originalResidual g F x u u| / g.inner x u u := by
  intro P y x u
  have source := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have hy : y ∈ tsupport (ag.cutoff i) := by
    change z ∈ tsupport (nativeOuterCutoff (ag.cutoff i) (c i) s) at source
    rwa [nativeOuterCutoff_tsupport] at source
  have metric := physicalTaylorMetricBounds_spec ag g i y hy v
  have live : 0 < g.inner x u u :=
    (mul_pos (sq_pos_of_pos P.2.property) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le metric.1
  have hu : u ≠ 0 := by
    intro zero
    apply hv
    apply inverseChartDifferential_injective (ag.chart i) (ag.smoothChart i) y (ag.supportCutoff i hy)
    exact zero.trans (map_zero _).symm
  refine ⟨hy,rfl,hu,live,?_⟩
  have target := nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s source
  change A*‖v‖^2 < |chartHistoryTensor g ((s:ℝ)*μ) F (nativeChart (ag.chart i) (c i) s) z v v|
    at heavy
  rw [physicalMultiplier_nativeHistory g F μ (ag.chart i) (ag.smoothChart i) (c i) s target]
    at heavy
  change A*‖v‖^2 < |(μ^2)⁻¹ * originalResidual g F x u u| at heavy
  rw [← div_eq_inv_mul] at heavy
  exact relative_metric_lower hμ nonneg P.1.property live metric.2 heavy

variable [T2Space M] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

/-- Failure to solve the actual packet exhibits a relative metric error
between the two bounds. Both estimates use the installed position of the
failed state and the same prescribed metric. -/
theorem PhysicalIterationStandard.physical_metric_value_of_packet_failure
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (slot : (ε:ℝ) ≤ (fee r 1:ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p) :
    let P := physicalTaylorMetricBounds ag g
    let A := (originalDemandValueAllowance ag r ε:ℝ) * p.amplitude^(17/8:ℝ)
    let Fn := installedPosition Fstar p.position ((s:ℝ)*μ)
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      A*‖v‖^2 < |chartHistoryTensor g ((s:ℝ)*μ) Fn (ag.nativeCharts c s i) z v v| ∧
      let y := c i + (s:ℝ) • z
      let x := (ag.chart i).symm y
      let u := inverseChartTangent (ag.chart i) y v
      let error := |originalResidual g Fn x u u| / g.inner x u u
      y ∈ tsupport (ag.cutoff i) ∧ (ag.nativeCharts c s i).symm z = x ∧
        u ≠ 0 ∧ 0 < g.inner x u u ∧
        μ^2*(A/(P.1:ℝ)^2) < error ∧ error ≤ ((P.2:ℝ)^2)⁻¹*μ^2*p.amplitude := by
  intro P A Fn
  have unpriced : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p (K r) (fee r) W := by
    rintro ⟨W,paid⟩
    have speed : quarticBlockVelocityPrice (K r) ≤ (blocks.block r).velocityPrice :=
      (prices r).2.2.2.ge
    have compare : quarticBlockComparisonPrice (blocks.block (r+1)).grade (K r) (fee r) ≤
        (blocks.block r).comparisonPrice := by
      rw [(prices (r+1)).1]
      exact (prices r).2.2.1.ge
    exact missing ⟨QuarticPacketFamily.ofWeights W,
      PricedQuarticWeights.packet ag c s hs blocks.block g Fstar ((s:ℝ)*μ) (W:=W) paid speed compare⟩
  obtain ⟨i,z,v,inside,hv,heavy⟩ :=
    PhysicalIterationStandard.original_history_direction_of_unpriced_weights
      (budget:=budget) (hg:=hg) cut prices smooth hμ hμ₁ std entry β positive fine
      windows ε small (K r) (fee r) slot unpriced
  have nonneg : 0 ≤ A := mul_nonneg (originalDemandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  obtain ⟨hy,same,hu,live,lower⟩ :=
    physical_taylor_metric_lower ag g Fn c s hs hμ nonneg i z v inside hv heavy
  refine ⟨i,z,v,inside,hv,heavy,?_⟩
  intro y x u error
  refine ⟨hy,same,hu,live,lower,?_⟩
  have floor : PhysicalAtlasMetricFloor ag g (P.2:ℝ) :=
    fun a y ha w ↦ (physicalTaylorMetricBounds_spec ag g a y ha w).1
  exact (div_le_iff₀ live).mpr (StandardPhysicalClass.relative_original ag c s hs
    (blocks.block r) g Fstar p.position μ p.amplitude p.width hμ p.positive std.1
    (P.2:ℝ) P.2.property floor x u)

#print axioms physicalTaylorMetricBounds
#print axioms physicalTaylorMetricBounds_spec
#print axioms physical_taylor_metric_lower
#print axioms PhysicalIterationStandard.physical_metric_value_of_packet_failure

end CriticalEmbedding.Convergence
end

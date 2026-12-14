import CriticalEmbedding.Feedback.FailedPacketTaylorValue

/-!
# Return a failed demand value to the prescribed metric

The first convolution has a positive price fixed before the physical
state. Its zeroth-order bound transfers a heavy value of the smoothed
demand to a heavy value of the original normalized deficit, possibly at
a different point. Removing only the amplitude normalization gives the
history tensor of the same installed map and prescribed metric.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance originalValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance originalValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- Pay the original convolution before any state or Taylor point. -/
def originalDemandValueAllowance (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) 0
  ⟨(demandValueAllowance ag r ε:ℝ)/price.choose,
    div_pos (demandValueAllowance ag r ε).property price.choose_spec.1⟩

/-- A missing separately priced packet supplies a point of the original
normalized deficit. The input map, smoothing width and kernel are those
of the failed state; no predecessor or new installation is selected. -/
theorem PhysicalIterationStandard.original_taylor_value_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    let Din := originalTransferDemand g Fn σ p.amplitude
    ∃ i z, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      (originalDemandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ) <
        ‖chartTensorField (ag.nativeCharts c s i) Din.val z‖ := by
  classical
  intro σ Fn Din
  let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
    r β positive fine p windows.phase windows.wavelength
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.taylor_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot missing
  by_contra none
  let B := (originalDemandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ)
  have nonneg : 0 ≤ B := mul_nonneg (originalDemandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  have raw (a : idx) (y : CriticalEmbedding.E n)
      (hy : y ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) a ag.radius) :
      ‖chartTensorField (ag.nativeCharts c s a) Din.val y‖ ≤ B :=
    le_of_not_gt (fun value ↦ none ⟨a,y,hy,value⟩)
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let w := p.width*p.amplitude^(blocks.block r).ε
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have current : ContMDiff IM IY ∞ Fn :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  have regular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent r)) 0
  have gain := price.choose_spec.2 cut c s hs w width.1 width.2.1 width.2.2
    p.position p.smooth Din regular B nonneg raw ⟨w,width.1⟩ le_rfl i
  have zeroth := gain.budget.2.2 0 le_rfl z
    (ag.native_window_subset_cutoff c s hs i (subset_closure inside))
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at zeroth
  have same : site.demand = (smoothedCorrectionPair (Checks.outputGrade (blockExponent r))
      w atlas.part atlas.chart atlas.cutoff p.position Din).2 := by
    exact congrArg (fun m ↦ (smoothedCorrectionPair m w atlas.part atlas.chart atlas.cutoff
      p.position Din).2) (prices r).1
  have invoice : price.choose*B = (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ) := by
    change price.choose * (((demandValueAllowance ag r ε:ℝ)/price.choose) *
      p.amplitude^(9/8:ℝ)) = _
    calc
      _ = (((demandValueAllowance ag r ε:ℝ)/price.choose)*price.choose) *
          p.amplitude^(9/8:ℝ) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ price.choose_spec.1.ne']
  have bound : ‖chartTensorField (site.chart i) site.demand.val z‖ ≤
      (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ) := by
    change ‖chartTensorField (ag.nativeCharts c s i) site.demand.val z‖ ≤ _
    rw [same]
    exact zeroth.trans_eq invoice
  exact (not_lt_of_ge bound) heavy

/-- Removing the amplitude normalization at the returned original point
gives the history tensor of the same map. The exponent gains exactly one. -/
theorem PhysicalIterationStandard.original_history_value_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    ∃ i z, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      (originalDemandValueAllowance ag r ε:ℝ) * p.amplitude^(17/8:ℝ) <
        ‖chartHistoryTensor g σ Fn (ag.nativeCharts c s i) z‖ := by
  intro σ Fn
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.original_taylor_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) cut prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot missing
  refine ⟨i,z,inside,?_⟩
  have current : ContMDiff IM IY ∞ Fn :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  let B := (originalDemandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
  have value : B*p.amplitude < ‖chartHistoryTensor g σ Fn (ag.nativeCharts c s i) z‖ := by
    apply lt_of_not_ge
    intro quiet
    exact (not_lt_of_ge ((measured_initial_demand_iff (ag:=ag) (s:=s) (c:=c) (g:=g)
      current σ ⟨p.amplitude,p.positive⟩ B i z
      (ag.native_window_subset_cutoff c s hs i (subset_closure inside)) hs).mpr quiet)) heavy
  have exponent : B*p.amplitude =
      (originalDemandValueAllowance ag r ε:ℝ)*p.amplitude^(17/8:ℝ) := by
    change (_*p.amplitude^(9/8:ℝ))*p.amplitude = _
    rw [show (17/8:ℝ) = 9/8+1 by norm_num,Real.rpow_add p.positive,Real.rpow_one,mul_assoc]
  exact exponent.symm.trans_lt value

/-- Real polarization gives a genuine nonzero diagonal direction at the
same original point. The sign and other directions remain unrestricted. -/
theorem PhysicalIterationStandard.original_history_direction_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      (originalDemandValueAllowance ag r ε:ℝ) * p.amplitude^(17/8:ℝ) * ‖v‖^2 <
        |chartHistoryTensor g σ Fn (ag.nativeCharts c s i) z v v| := by
  classical
  intro σ Fn
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.original_history_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) cut prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot missing
  let e := ag.nativeCharts c s i
  let Q := chartHistoryTensor g σ Fn e z
  let A := (originalDemandValueAllowance ag r ε:ℝ)*p.amplitude^(17/8:ℝ)
  have nonneg : 0 ≤ A := mul_nonneg (originalDemandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  have symmetric (v w : CriticalEmbedding.E n) : Q v w = Q w v := by
    change (σ^2)⁻¹ * (g.inner (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w) -
      inner ℝ (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z v))
        (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z w))) =
      (σ^2)⁻¹ * (g.inner (e.symm z) (inverseChartTangent e z w) (inverseChartTangent e z v) -
      inner ℝ (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z w))
        (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z v)))
    rw [g.symm (e.symm z) (inverseChartTangent e z v) (inverseChartTangent e z w),
      real_inner_comm (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z v))
        (mvfderiv IM Fn (e.symm z) (inverseChartTangent e z w))]
  have existsDirection : ∃ v : CriticalEmbedding.E n, A*‖v‖^2 < |Q v v| := by
    by_contra none
    have quiet (v : CriticalEmbedding.E n) : |Q v v| ≤ A*‖v‖^2 :=
      le_of_not_gt (fun loud ↦ none ⟨v,loud⟩)
    exact (not_lt_of_ge (norm_symmetric_bilinear_le_of_diagonal Q symmetric nonneg quiet)) heavy
  obtain ⟨v,loud⟩ := existsDirection
  refine ⟨i,z,v,inside,?_,loud⟩
  intro zero
  subst v
  simpa only [map_zero,ContinuousLinearMap.zero_apply,norm_zero,
    show (0:ℝ)^2 = 0 by norm_num,mul_zero,abs_zero,lt_self_iff_false] using loud

#print axioms originalDemandValueAllowance
#print axioms PhysicalIterationStandard.original_taylor_value_of_unpriced_weights
#print axioms PhysicalIterationStandard.original_history_value_of_unpriced_weights
#print axioms PhysicalIterationStandard.original_history_direction_of_unpriced_weights

end CriticalEmbedding.Convergence
end

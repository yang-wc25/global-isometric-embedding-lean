import CriticalEmbedding.Convergence.PhysicalTensorJetRecovery
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Feedback.QuietComponentWeights

/-!
# Paying the actual demand from values on the Taylor windows

Use the prescribed smooth demand of a physical site. Its derivative of
the output order is already controlled at the square root of the feedback
width. A second convolution at the feedback width therefore resolves all
remaining rows from a bound on the values of this same tensor. This works
at the initial state as well as at repeated and advancing successors.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance demandValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance demandValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- A preassigned portion of the second fee pays the value term. -/
def demandValueAllowance (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  let N := Checks.outputGrade (blockExponent (r+1))
  let price := ag.exists_tensor_jet_recovery N
  ⟨(ε:ℝ)/(2*price.choose),div_pos ε.property (mul_pos (by norm_num) price.choose_spec.1)⟩

/-- The remaining portion pays the smoothing discrepancy. The kernel
grade, output order and two prices precede the transfer family. -/
def demandValueEntry (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  let N := Checks.outputGrade (blockExponent (r+1))
  let top := exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key)
    ag (Checks.outputGrade (blockExponent r)) N
  let value := demandValueAllowance ag r ε
  ⟨fixedSourceThreshold top.choose (1/8) (value:ℝ),
    (fixedSourceThreshold_spec top.choose_spec.1 (by norm_num : (0:ℝ)<1/8) value.property).1⟩

private theorem demand_value_ratio {h x : ℝ} (pos : 0 < h) (small : h ≤ 1)
    {N : ℕ} (grade : 5/2 ≤ x * (N:ℝ)) :
    (h^x / Real.sqrt (h^x))^N ≤ h^(5/4:ℝ) := by
  have hw := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos pos x)
  have same : h^x / Real.sqrt (h^x) = Real.sqrt (h^x) :=
    (div_eq_iff hw.ne').mpr (Real.mul_self_sqrt (Real.rpow_nonneg pos.le _)).symm
  rw [same,Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,← Real.rpow_mul_natCast pos.le]
  exact Real.rpow_le_rpow_of_exponent_ge pos small (by linarith only [grade])

private theorem demand_value_bill (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos)
    {h x : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (small : h ≤ (demandValueEntry ag r ε:ℝ))
    (grade : 5/2 ≤ x * (Checks.outputGrade (blockExponent (r+1)):ℝ)) :
    let N := Checks.outputGrade (blockExponent (r+1))
    let C := (ag.exists_tensor_jet_recovery N).choose
    let B := (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key)
      ag (Checks.outputGrade (blockExponent r)) N).choose
    C * ((demandValueAllowance ag r ε:ℝ) * h^(9/8:ℝ) +
      B * (h^x / Real.sqrt (h^x))^N) ≤ (ε:ℝ)*h^(9/8:ℝ) := by
  intro N C B
  let value := demandValueAllowance ag r ε
  have positive : 0 < C := (ag.exists_tensor_jet_recovery N).choose_spec.1
  have nonneg : 0 ≤ B := (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key)
    ag (Checks.outputGrade (blockExponent r)) N).choose_spec.1
  have paid : B*h^(1/8:ℝ) ≤ (value:ℝ) := by
    have gate := fixedSourceThreshold_spec nonneg (by norm_num : (0:ℝ)<1/8) value.property
    simpa only [one_mul,pow_one,mul_comm] using
      gate.2.2 h 1 hp small zero_lt_one le_rfl 1 le_rfl B nonneg le_rfl
  have discrepancy : B * (h^x / Real.sqrt (h^x))^N ≤ (value:ℝ) * h^(9/8:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (demand_value_ratio hp h1 grade) nonneg).trans ?_
    rw [show (5/4:ℝ) = 1/8+9/8 by norm_num,Real.rpow_add hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg hp.le _)
  have both : (value:ℝ) * (2*C) = (ε:ℝ) :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) positive).ne'
  calc
    _ ≤ C * ((value:ℝ)*h^(9/8:ℝ) + (value:ℝ)*h^(9/8:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl discrepancy) positive.le
    _ = (value:ℝ) * (2*C) * h^(9/8:ℝ) := by ring
    _ = _ := by rw [both]

private theorem demand_value_grade (prices : QuarticBlockPrices blocks comparison velocity)
    (r : ℕ) (β : ℝ) (positive : 0 ≤ β) :
    5/2 ≤ (blockExponent r+2*β) * (Checks.outputGrade (blockExponent (r+1)):ℝ) := by
  have paid := (blocks.block (r+1)).grade_slack
  rw [(prices (r+1)).1,(prices (r+1)).2.1,blockExponent_succ] at paid
  have margin : (129/130:ℝ)*blockExponent r/2048 ≤ blockExponent r + 2*β := by
    linarith only [blockExponent_pos r,positive]
  rw [blockExponent_succ]
  exact (le_trans (by norm_num : (5/2:ℝ) ≤ 4.88) paid).trans
    (mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg _))

private theorem reached_demand_regular
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r : ℕ) (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (p : PhysicalIterationState (n:=n) (M:=M)) (windows : FeedbackMaterialWindows ag Key) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    ContMDiff IM ((IM).prod 𝓘(ℝ,ChartForm (CriticalEmbedding.E n))) ∞
      (fun x ↦ TotalSpace.mk' (ChartForm (CriticalEmbedding.E n)) x
        (continuousTensorSection site.demand.val x)) := by
  intro site
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let σ := (s:ℝ)*μ
  let H := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g H σ p.amplitude
  let block := blocks.block r
  have current : ContMDiff IM IY ∞ H :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  have regular := incoming_tensor_total_contMDiff g H current p.positive.ne' Din
    (originalTransferDemand_spec g H σ p.amplitude p.positive)
  exact (smoothedCorrectionPair_spec block.grade (p.width*p.amplitude^block.ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff
    (fun i ↦ (atlas.regular i).1) (fun i ↦ (atlas.regular i).2.1)
    (fun i ↦ (atlas.regular i).2.2) p.position p.smooth Din regular).2.2.2

/-- A value estimate on the actual smoothed demand recovers all the
weighted tensor estimates on the full supports at the output grade.
The second convolution is removed before taking the conclusion. -/
theorem PhysicalIterationStandard.demand_jets_of_values
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ)) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    (∀ i, ∀ w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (site.chart i) site.demand.val w‖ ≤
        (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ)) →
    let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    ∀ a, ForcingJet (blocks.block (r+1)).grade d (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) site.demand.val) ((ε:ℝ)*p.amplitude^(9/8:ℝ)) := by
  intro site values d
  rw [(prices (r+1)).1]
  let N := Checks.outputGrade (blockExponent (r+1))
  let source := exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key)
    ag (Checks.outputGrade (blockExponent r)) N
  have buffer := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  let u : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr d.property⟩
  have window : (u:ℝ) ≤ p.width*p.amplitude^(blocks.block r).ε := by
    change Real.sqrt (p.amplitude^(blockExponent r + 2*β)) ≤
      p.amplitude^p.incomingExponent*p.amplitude^(blocks.block r).ε
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul p.positive.le,← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
      (by linarith only [positive,std.feedback_margin (prices r).2.1,physicalFeedbackMargin_pos r])
  have unit : (u:ℝ) ≤ 1 := window.trans buffer.2.1
  have order : (d:ℝ) ≤ (u:ℝ) := by
    have square : (u:ℝ)*(u:ℝ) = (d:ℝ) := Real.mul_self_sqrt d.property.le
    exact square.symm.le.trans (mul_le_of_le_one_right u.property.le unit)
  have enough : 2*(d:ℝ) ≤ ag.radius :=
    (mul_le_mul_of_nonneg_left (order.trans window) (by norm_num : (0:ℝ) ≤ 2)).trans buffer.2.2
  have tensors (a : idx) : ForcingJet N u (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) site.demand.val) source.choose :=
    source.choose_spec.2 windows.geometry c s hs (blocks.block r) (prices r).1
      g Fstar smooth μ hμ hμ₁ r β positive fine p
      windows.phase windows.wavelength std.1 buffer.2.2 u window a
  have top (i : idx) (w : CriticalEmbedding.E n)
      (hw : w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius) :
      (u:ℝ)^N * ‖iteratedFDeriv ℝ N (chartTensorField (site.chart i) site.demand.val) w‖ ≤
        source.choose :=
    (tensors i).budget.2.2 N le_rfl w (ag.native_window_subset_cutoff c s hs i (subset_closure hw))
  have reg := reached_demand_regular ag blocks c s hs g Fstar smooth μ hμ hμ₁ r β positive fine p windows
  have recovered := (ag.exists_tensor_jet_recovery N).choose_spec.2 c s hs d u
    d.property (order.trans unit) enough u.property site.demand.val reg
    ((demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)) source.choose
    (mul_nonneg (demandValueAllowance ag r ε).property.le (Real.rpow_nonneg p.positive.le _))
    source.choose_spec.1 values top
  have paid := demand_value_bill ag r ε p.positive p.small.le small (demand_value_grade prices r β positive)
  intro a
  refine ⟨(tensors a).smooth,(tensors a).smooth.of_le (by simp),
    mul_nonneg ε.property.le (Real.rpow_nonneg p.positive.le _),?_⟩
  intro k hk z hz
  exact (recovered a z hz k hk).trans paid

/-- Construct four weights at the full next grade, using only the
displayed value estimate and the portion of the second fee set aside
before installation. No assumption about an earlier step is used. -/
theorem PhysicalIterationStandard.components_of_demand_values
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (paid : (ε:ℝ) ≤ (fee 1:ℝ)) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    (∀ i, ∀ w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (site.chart i) site.demand.val w‖ ≤
        (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ)) →
    ∃ parts : FeedbackComponentWeights site (blocks.block (r+1)).grade K fee,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee parts.weights := by
  intro site values
  suffices found : Nonempty (FeedbackComponentWeights site (blocks.block (r+1)).grade K fee) by
    obtain ⟨parts⟩ := found
    refine ⟨parts,?_⟩
    intro i a z hz
    exact parts.prices i a z hz
  apply quiet_feedback_components
  intro i z hz k hk v w
  have tensor := PhysicalIterationStandard.demand_jets_of_values (budget:=budget) (hg:=hg)
    prices smooth hμ hμ₁ std entry β positive fine windows ε small values i
  have inside : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ hz
  let f := chartTensorField (site.chart i) site.demand.val
  have bound : site.δ^k * ‖iteratedFDeriv ℝ k f z‖ ≤ (fee 1:ℝ)*site.amplitude^(9/8:ℝ) :=
    (tensor.budget.2.2 k hk z hz).trans
      (mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg p.positive.le _))
  exact quadrature_bilinear_jet (f:=f) (site.chart i).open_target inside
    ((tensor.smooth z inside).of_le (by simp)) (Real.rpow_nonneg site.positive.le _) bound v w

#print axioms demandValueAllowance
#print axioms demandValueEntry
#print axioms PhysicalIterationStandard.demand_jets_of_values
#print axioms PhysicalIterationStandard.components_of_demand_values

end CriticalEmbedding.Convergence
end

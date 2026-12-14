import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Feedback.QuietComponentWeights
import CriticalEmbedding.Feedback.ExecutedDemandDecay

/-!
# Actual first packet purchased from installed accuracy

The normalized tensor bound concerns the actual terminal map at its own
installation scale. It can be requested before that map is chosen. The
single paid convolution supplies every required derivative. All four
fields can then be taken to be zero and the error is charged to slot one.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance firstPriceFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance firstPriceFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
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

/-- A single price suffices through order N at every width
up to the actual buffer. This price is fixed before installation. -/
def firstDemandPrice (ag : BufferedScalarAtlas idx n M) (N : ℕ) (ε h : Pos) : Pos :=
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent 0)) N
  ⟨((ε:ℝ)*(h:ℝ)^(9/8:ℝ))/price.choose,
    div_pos (mul_pos ε.2 (Real.rpow_pos_of_pos h.2 _)) price.choose_spec.1⟩

/-- The unnormalized error is divided by the outer amplitude only once.
Here the bound on the normalized input is precisely the one produced by
the fine installation. -/
theorem first_demand_through_buffer
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (entry : (h:ℝ) ≤ finiteExitCap ag blocks budget guard hg 0)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent 0/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (N : ℕ) (ε : Pos)
    (raw : ∀ i, ∀ z ∈ ag.observationSet c s i, ‖chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val z‖ ≤ (firstDemandPrice ag N ε h:ℝ)) :
    let p := PhysicalIterationState.first (n:=n) (M:=M) (h:ℝ) h.2 small
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block 0) g Fstar smooth μ hμ hμ₁
      0 β positive fine p windows.phase windows.wavelength
    ∀ d : Pos, (d:ℝ) ≤ p.width*p.amplitude^(blocks.block 0).ε →
    ∀ i, ForcingJet N d (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) ((ε:ℝ)*p.amplitude^(9/8:ℝ)) := by
  intro p site d fit i
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let σ := (s:ℝ)*μ
  let Fn := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g Fn σ p.amplitude
  let w := p.width*p.amplitude^(blocks.block 0).ε
  let B := firstDemandPrice ag N ε h
  have atFirst : Fn = Fstar := by
    change installedPosition Fstar (0 : M → CriticalEmbedding.E (criticalDim n)) σ = Fstar
    simp only [installedPosition,smul_zero,add_zero]
  have bounds (a : idx) (z : CriticalEmbedding.E n)
      (hz : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) a ag.radius) :
      ‖chartTensorField (ag.nativeCharts c s a) Din.val z‖ ≤ (B:ℝ) := by
    have hit := ag.native_window_subset_cutoff c s hs a (subset_closure hz)
    dsimp only [Din]
    rw [atFirst]
    exact raw a z hit
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg 0 p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg 0))
    p.width_pos p.width_le_one
  have current : ContMDiff IM IY ∞ Fn := atFirst.symm ▸ smooth
  have regular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  let price := ag.exists_pair_demand_price (Checks.outputGrade (blockExponent 0)) N
  have gain := price.choose_spec.2 cut c s hs w width.1 width.2.1 width.2.2 p.position p.smooth
    Din regular (B:ℝ) B.2.le bounds d fit i
  have same : site.demand = (smoothedCorrectionPair (Checks.outputGrade (blockExponent 0))
      w atlas.part atlas.chart atlas.cutoff p.position Din).2 := by
    exact congrArg (fun m ↦ (smoothedCorrectionPair m w atlas.part atlas.chart atlas.cutoff
      p.position Din).2) (prices 0).1
  rw [same]
  apply gain.increase
  change price.choose * (((ε:ℝ)*p.amplitude^(9/8:ℝ))/price.choose) ≤ _
  exact (mul_div_cancel₀ _ price.choose_spec.1.ne').le

/-- In particular the true mixed-site packet price is already paid
at the chosen first amplitude, including the highest comparison row. -/
theorem first_components_of_installed_demand
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (entry : (h:ℝ) ≤ finiteExitCap ag blocks budget guard hg 0)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent 0/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (N : ℕ) (grade : (blocks.block 1).grade ≤ N) (ε : Pos)
    (raw : ∀ i, ∀ z ∈ ag.observationSet c s i, ‖chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val z‖ ≤ (firstDemandPrice ag N ε h:ℝ))
    (K fee : Fin 4 → ℝ≥0) (paid : (ε:ℝ) ≤ (fee 1:ℝ)) :
    let p := PhysicalIterationState.first (n:=n) (M:=M) (h:ℝ) h.2 small
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block 0) g Fstar smooth μ hμ hμ₁
      0 β positive fine p windows.phase windows.wavelength
    ∃ parts : FeedbackComponentWeights site (blocks.block 1).grade K fee,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 β p K fee parts.weights := by
  intro p site
  suffices found : Nonempty (FeedbackComponentWeights site (blocks.block 1).grade K fee) by
    obtain ⟨parts⟩ := found
    refine ⟨parts,?_⟩
    intro i a z hz
    exact parts.prices i a z hz
  have fit : site.δ ≤ p.width*p.amplitude^(blocks.block 0).ε := by
    change (h:ℝ)^(blockExponent 0+2*β) ≤ (h:ℝ)^(0:ℝ)*(h:ℝ)^(blocks.block 0).ε
    rw [Real.rpow_zero,one_mul,(prices 0).2.1]
    exact Real.rpow_le_rpow_of_exponent_ge h.2 small.le
      (by linarith only [blockExponent_pos 0,positive])
  apply quiet_feedback_components
  intro i z hz k hk v w
  have tensor := first_demand_through_buffer (budget:=budget) (hg:=hg) (hs:=hs) (g:=g)
    cut prices smooth hμ hμ₁ h small entry β positive fine windows N ε raw
    ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ fit i
  have inside : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ hz
  let f := chartTensorField (site.chart i) site.demand.val
  have bound : site.δ^k * ‖iteratedFDeriv ℝ k f z‖ ≤ (fee 1:ℝ)*site.amplitude^(9/8:ℝ) :=
    (tensor.budget.2.2 k (hk.trans grade) z hz).trans
      (mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg p.positive.le _))
  exact quadrature_bilinear_jet (f:=f) (site.chart i).open_target inside
    ((tensor.smooth z inside).of_le (by simp)) (Real.rpow_nonneg site.positive.le _) bound v w

/-- All of the comparison budget may be spent on the second field.
The movement price remains unchanged. -/
theorem first_packet_of_installed_demand
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (entry : (h:ℝ) ≤ finiteExitCap ag blocks budget guard hg 0)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent 0/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (N : ℕ) (grade : (blocks.block 1).grade ≤ N) (ε : Pos)
    (raw : ∀ i, ∀ z ∈ ag.observationSet c s i, ‖chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fstar ((s:ℝ)*μ) (h:ℝ)).val z‖ ≤ (firstDemandPrice ag N ε h:ℝ))
    (paid : 4*(ε:ℝ) ≤ ((blocks.block 0).comparisonPrice:ℝ)) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) 0 β
      (PhysicalIterationState.first (h:ℝ) h.2 small) := by
  let K : Fin 4 → ℝ≥0 := fun _ => 0
  let budget₁ : ℝ≥0 := ⟨ε.val,ε.property.le⟩
  let fee : Fin 4 → ℝ≥0 := fun i => if i = 1 then budget₁ else 0
  have one : (ε:ℝ) ≤ (fee 1:ℝ) := by
    have same : fee 1 = budget₁ := if_pos rfl
    exact (congrArg (fun a : ℝ≥0 => (a:ℝ)) same).symm.le
  obtain ⟨parts,pricesAt⟩ :=
    first_components_of_installed_demand (budget:=budget) (hg:=hg) (hs:=hs) (g:=g)
      cut prices smooth hμ hμ₁ h small entry β positive fine windows N grade ε raw K fee one
  have empty : ∑ i, K i = 0 := by simp only [K,Finset.sum_const_zero]
  have movement : quarticBlockVelocityPrice K ≤ (blocks.block 0).velocityPrice := by
    have nn : 0 ≤ (blocks.block 0).velocityPrice := by positivity
    simpa only [quarticBlockVelocityPrice,empty,mul_zero] using nn
  have cost : quarticBlockComparisonPrice (blocks.block 1).grade K fee ≤
      (blocks.block 0).comparisonPrice := by
    have sum : ∑ i, fee i = budget₁ := by
      simp only [fee,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have bill : (4:ℝ)*(budget₁:ℝ) ≤ ((blocks.block 0).comparisonPrice:ℝ) := paid
    have within : 4*budget₁ ≤ (blocks.block 0).comparisonPrice := by exact_mod_cast bill
    simpa only [quarticBlockComparisonPrice,sum,empty,pow_two,mul_zero,add_zero] using within
  refine ⟨QuarticPacketFamily.ofWeights parts.weights,?_⟩
  exact PricedQuarticWeights.packet ag c s hs blocks.block g Fstar ((s:ℝ)*μ)
    (W:=parts.weights) pricesAt movement cost

end CriticalEmbedding.Convergence
end

import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Feedback.EmptyPrimaryPalette
import CriticalEmbedding.Feedback.FundedInstallation

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedDemandTest
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTestFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTestFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

/-- A single public ceiling buys all sufficiently high demand rows at
the actual second grade, independently of the quoted seed. -/
def fundedTestLimit (ag : BufferedScalarAtlas idx n M) (r m : ℕ) : {v : ℝ // 0 < v} :=
  let J := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let C := physicalDemandJetFee ag r J
  ⟨fixedSourceThreshold |C| (1/8) 1,
    (fixedSourceThreshold_spec (abs_nonneg C) (by norm_num : (0:ℝ) < 1/8) zero_lt_one).1⟩

private theorem funded_high_order {h x C a : ℝ} (pos : 0 < h) (small : h ≤ 1)
    (value : 0 ≤ a) (k : ℕ) (grade : 5/2 ≤ x * (k:ℝ))
    (paid : Real.sqrt (h^x)^k * a ≤ C) (thin : h^(1/8:ℝ)*|C| ≤ 1) :
    (h^x)^k * a ≤ h^(9/8:ℝ) := by
  let w := Real.sqrt (h^x)
  have eq : w^2 = h^x := Real.sq_sqrt (Real.rpow_nonneg pos.le _)
  have pw : w^k ≤ h^(5/4:ℝ) := by
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,← Real.rpow_mul_natCast pos.le]
    exact Real.rpow_le_rpow_of_exponent_ge pos small (by linarith only [grade])
  calc
    (h^x)^k * a = w^k * (w^k * a) := by rw [← eq,sq,mul_pow,mul_assoc]
    _ ≤ h^(5/4:ℝ)*|C| := mul_le_mul pw (paid.trans (le_abs_self _))
      (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) value) (Real.rpow_nonneg pos.le _)
    _ = h^(9/8:ℝ)*(h^(1/8:ℝ)*|C|) := by
      rw [← mul_assoc,← Real.rpow_add pos,show (9/8+1/8:ℝ)=5/4 by norm_num]
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg pos.le _) thin

/-- A genuine violation is a low order slot of the original tensor.
The estimate uses the tensor operator norm, without choosing directions. -/
def FundedDemandTest (site : MixedPhysicalSite Key idx n M) (r m : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  ∃ i z, z ∈ site.obs i ∧ ∃ k : ℕ, k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 ∧
    blockExponent r * (k:ℝ) < 5/2 ∧
    (cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ) <
      site.δ^k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart i) site.demand.val) z‖

theorem PhysicalIterationStandard.funded_test_or_quiet
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (m : ℕ) (cost : NativeGridSeedCosts) (unit : 1 ≤ (cost.meanError 0:ℝ))
    (small : p.amplitude ≤ (fundedTestLimit ag r m:ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
    FundedDemandTest site r m cost ∨ FundedQuietDemand site r m cost := by
  classical
  intro site
  by_cases seen : FundedDemandTest site r m cost
  · exact Or.inl seen
  right
  let J := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let C := physicalDemandJetFee ag r J
  let d : {v : ℝ // 0 < v} := ⟨Real.sqrt site.δ,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have fits := std.feedback_windows (ticket.prices r).2.1 P (C:=1) (Δ:=p.amplitude^P.detLoss)
    (x:=blockExponent r+2*P.β) zero_lt_one (by rw [one_mul]) (Or.inr rfl)
  have thin : p.amplitude^(1/8:ℝ)*|C| ≤ 1 := by
    have gate := fixedSourceThreshold_spec (abs_nonneg C) (by norm_num : (0:ℝ)<1/8) zero_lt_one
    simpa only [one_mul,pow_one,mul_comm] using gate.2.2 p.amplitude 1 p.positive small zero_lt_one
      le_rfl 1 le_rfl |C| (abs_nonneg C) le_rfl
  intro i z hz k hk u v
  have paid := (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key) ag
    (Checks.outputGrade (blockExponent r)) J).choose_spec.2 windows.geometry c s hs
    (blocks.block r) (ticket.prices r).1 g Fstar smooth μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width
    p windows.phase windows.wavelength std.1 width.2.2 d fits.2.2.1 i
  have inside : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ hz
  let f := chartTensorField (site.chart i) site.demand.val
  have bound : site.δ^k * ‖iteratedFDeriv ℝ k f z‖ ≤ (cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ) := by
    rcases lt_or_ge (blockExponent r*(k:ℝ)) (5/2) with low | high
    · exact le_of_not_gt (fun h ↦ seen ⟨i,z,hz,k,hk,low,h⟩)
    have order : 5/2 ≤ site.exponent * (k:ℝ) := by
      apply high.trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg k)
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
    exact (funded_high_order (a:=‖iteratedFDeriv ℝ k f z‖) (C:=C) site.positive site.small
      (norm_nonneg _) k order (paid.budget.2.2 k hk z hz) thin).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg site.positive.le _) unit)
  exact quadrature_bilinear_jet (f:=f) (site.chart i).open_target inside
    ((paid.smooth z inside).of_le (by simp)) (Real.rpow_nonneg site.positive.le _) bound u v

#print axioms PhysicalIterationStandard.funded_test_or_quiet
end FundedDemandTest

section FundedRawDemand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.NativeAccelerationJets
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedRawFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedRawFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

/-- The prescribed smoothing acts on the normalized input tensor.
A single unweighted value bound on the Taylor windows therefore pays
every prescribed derivative on the narrower observation bands. -/
theorem exists_funded_raw_chart_price
    {n : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (M₀ N : ℕ) :
    ∃ Cₜ : ℝ, 0 < Cₜ ∧
      ∀ (win : MixedPriceGeometry A) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
        (hs : (s : ℝ) ≤ 1) (block : TransferBlock), block.grade = M₀ →
      ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
        (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
        (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (fine : ℝ) (hfine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (p : PhysicalIterationState (n:=n) (M:=M))
        (phase : «ι» → κ → E n → ℝ) (wavelength : «ι» → κ → ℝ),
        2*(p.width*p.amplitude^block.ε) ≤ A.radius →
        let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
        let σ := (s:ℝ)*μ
        let Din := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
        ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ a z, z ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius →
          ‖chartTensorField (atlas.chart a) Din.val z‖ ≤ ρ) →
        let site := physicalMixedSite A win c s hs block g Fstar hF μ hμ hμ₁ r fine hfine
          smallFine p phase wavelength
        ∀ (v : {t : ℝ // 0 < t}), (v : ℝ) ≤ p.width*p.amplitude^block.ε → ∀ i : «ι»,
          ForcingJet N v (site.chart i).target (site.obs i)
            (chartTensorField (site.chart i) site.demand.val) (Cₜ * ρ) := by
  classical
  obtain ⟨P, T, hP, hT₁, obsPrice⟩ := A.exists_native_observation_prices (N+1)
  have hT : 0 ≤ T := zero_le_one.trans hT₁
  let K := smoothingKernel n M₀
  let cost (j : ℕ) := tensorAtlasGainCost j (Fintype.card «ι») P T (kernelJetBudget volume K j)
  have kernelNonneg (j : ℕ) : 0 ≤ kernelJetBudget volume K j :=
    Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
  have costNonneg (j : ℕ) : 0 ≤ cost j :=
    tensorAtlasGainCost_nonneg j (Fintype.card «ι») hP hT (kernelNonneg j)
  let Cₜ := ∑ j ∈ Finset.range (N+1), cost j
  have hCₜ : 0 ≤ Cₜ := Finset.sum_nonneg (fun j _ ↦ costNonneg j)
  refine ⟨Cₜ+1, add_pos_of_nonneg_of_pos hCₜ zero_lt_one, ?_⟩
  intro win c s hs block hgrade g Fstar hF μ hμ hμ₁ r fine hfine smallFine p phase wavelength
    buffer atlas σ Din ρ hρ raw site v fit i
  let w := p.width * p.amplitude ^ block.ε
  let Fn := installedPosition Fstar p.position σ
  let D₀ := continuousTensorSection Din.val
  let ob := atlas.chart i
  let Q := smoothedCorrectionPair block.grade w atlas.part atlas.chart atlas.cutoff p.position Din
  have hw : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hw₁ : w ≤ 1 := calc
    w ≤ p.width * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one p.positive.le p.small.le block.ε_pos.le) p.width_pos.le
    _ ≤ 1 := by simpa only [mul_one] using p.width_le_one
  have current : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fn :=
    hF.add (contMDiff_const_rescale p.position p.smooth σ)
  have inputRegular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  have outputRegular := (smoothedCorrectionPair_spec block.grade w atlas.part atlas.chart
    atlas.maximal atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
    p.position p.smooth Din inputRegular).2.2.2
  have whole := chartTensorField_contDiffOn ob (atlas.maximal i) Q.2.val outputRegular
  have same : chartTensorField ob Q.2.val =
      maximalTensorCoordinates ob (maximalChartTensorSmoothing volume (scaledMomentKernel w K)
        atlas.part atlas.chart atlas.cutoff D₀) := by
    refine (congrArg (fun m : ℕ ↦ chartTensorField ob
      (smoothedCorrectionPair m w atlas.part atlas.chart atlas.cutoff p.position Din).2.val)
      hgrade).trans ?_
    funext x
    ext a b
    rfl
  change 2*w ≤ atlas.radius at buffer
  change (v : ℝ) ≤ w at fit
  change ForcingJet N v ob.target (site.obs i) (chartTensorField ob Q.2.val) ((Cₜ+1) * ρ)
  refine ⟨whole, whole.of_le (by simp), mul_nonneg (add_nonneg hCₜ zero_le_one) hρ, ?_⟩
  intro j hj z hz
  change z ∈ tsupport (A.nativeCutoffs c s i) at hz
  have htarget : z ∈ ob.target := (atlas.regular i).2.2 hz
  have active := obsPrice c s hs i z hz
  have gainKernelFacts := smoothingKernel_spec n M₀
  obtain ⟨innerOpen, outerOpen, _, _, plateau, centerIn, _, segment⟩ :=
    atlasTaylorWindow_spec atlas.part atlas.chart atlas.cutoff atlas.radius_pos
      (fun a ↦ (atlas.regular a).2.2) atlas.plateau
  have hraw (a : «ι») (ha : a ∈ atlas.part.fintsupport (ob.symm z))
      (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k
        (nativeConvolution volume K w (maximalTensorInput (atlas.chart a) (atlas.cutoff a) D₀))
        (atlas.chart a (ob.symm z))‖ ≤ (ρ * (w⁻¹)^j) * kernelJetBudget volume K j := by
    have buffered (x : E n) (hx : x ∈ atlasTaylorWindow atlas.part atlas.chart a (atlas.radius / 2))
        (y : E n) (hy : y ∈ tsupport K) :
        x - w • y ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius := by
      simpa only [one_smul] using
        segment K gainKernelFacts.2.2.1 w hw buffer a x hx y hy (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    have sourceZero (x : E n) (hx : x ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius) :
        ‖iteratedFDeriv ℝ 0 (maximalTensorInput (atlas.chart a) (atlas.cutoff a) D₀) x‖ ≤ ρ := by
      have cutoff_eq : atlas.cutoff a x = 1 := plateau a hx
      rw [norm_iteratedFDeriv_zero, maximalTensorInput, cutoff_eq, one_smul]
      change ‖maximalTensorCoordinates (atlas.chart a) (continuousTensorSection Din.val) x‖ ≤ ρ
      rw [← chartTensorField_eq_maximalCoordinates (atlas.chart a) Din.val]
      exact raw a x hx
    have native := smoothingKernel_high_jet_bound n M₀ 0 k hw
      (innerOpen a) (outerOpen a)
      (maximalTensorInput_contDiff (atlas.maximal a) (atlas.regular a).1
        (atlas.regular a).2.2 («D» := D₀) inputRegular).contDiffOn
      buffered hρ sourceZero
      (centerIn a (ob.symm z) ((atlas.part.mem_fintsupport_iff _ a).mp ha))
    have below : (∫ y, ‖iteratedFDeriv ℝ k K y‖) ≤ kernelJetBudget volume K j :=
      Finset.single_le_sum (f := fun l ↦ ∫ y, ‖iteratedFDeriv ℝ l K y‖)
        (fun l _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    calc
      _ ≤ ρ * (w⁻¹)^k * (∫ y, ‖iteratedFDeriv ℝ k K y‖) := by
        simpa only [Nat.add_zero] using native
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ((one_le_inv₀ hw).2 hw₁) hk) hρ) below
        (integral_nonneg (fun _ ↦ norm_nonneg _)) (mul_nonneg hρ (pow_nonneg (inv_nonneg.mpr hw.le) _))
  have model := maximalChartTensorSmoothing_jet_le_of_model atlas.part atlas.chart atlas.maximal
    atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.2) ob (atlas.maximal i) htarget
    j (Fintype.card «ι») hP hT (Finset.card_le_univ _)
    (fun a ha k hk ↦ (active a ha).1 k (by omega))
    (fun a ha k hk hk' ↦ (active a ha).2 k hk (by omega))
    volume (smoothingKernel_spec n M₀).1 (smoothingKernel_spec n M₀).2.1 hw D₀ inputRegular
    (R := ρ * (w⁻¹)^j) (L := kernelJetBudget volume K j)
    (mul_nonneg hρ (pow_nonneg (inv_nonneg.mpr hw.le) j)) (kernelNonneg j) hraw
  have bound : ‖iteratedFDeriv ℝ j (chartTensorField ob Q.2.val) z‖ ≤ cost j * (ρ * (w⁻¹)^j) := by
    rw [same]
    exact model
  calc
    (v : ℝ)^j * ‖iteratedFDeriv ℝ j (chartTensorField ob Q.2.val) z‖
        ≤ w^j * (cost j * (ρ * (w⁻¹)^j)) :=
      mul_le_mul (pow_le_pow_left₀ v.property.le fit j) bound (norm_nonneg _) (pow_nonneg hw.le j)
    _ = cost j * ρ := by
      rw [← mul_assoc (cost j),mul_left_comm (w^j) (cost j * ρ),
        ← mul_pow,mul_inv_cancel₀ hw.ne',one_pow,mul_one]
    _ ≤ Cₜ * ρ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := cost) (fun k _ ↦ costNonneg k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hρ
    _ ≤ (Cₜ+1) * ρ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ

#print axioms exists_funded_raw_chart_price

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

def fundedRawDemandPrice (ag : BufferedScalarAtlas idx n M) (r m : ℕ) : ℝ :=
  (exists_funded_raw_chart_price (κ:=Key) ag (Checks.outputGrade (blockExponent r))
    (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)).choose

theorem fundedRawDemandPrice_pos (ag : BufferedScalarAtlas idx n M) (r m : ℕ) :
    0 < fundedRawDemandPrice ag r m :=
  (exists_funded_raw_chart_price (κ:=Key) ag (Checks.outputGrade (blockExponent r))
    (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)).choose_spec.1

/-- A failed zero-primary comparison detects a large value of the
unsmoothed tensor on a Taylor window of the actual installed map.
The order and all prices are fixed before the map is supplied. -/
theorem PhysicalIterationStandard.funded_raw_demand_witness
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (m : ℕ) (cost : NativeGridSeedCosts)
    (failure : ¬ FundedQuietDemand
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows) r m cost) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let σ := (s:ℝ)*μ
    let Din := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    ∃ a z, z ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius ∧
      ((cost.meanError 0:ℝ) * p.amplitude^(9/8:ℝ)) / fundedRawDemandPrice ag r m <
        ‖chartTensorField (atlas.chart a) Din.val z‖ := by
  intro atlas σ Din
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
  let bill := (cost.meanError 0:ℝ) * p.amplitude^(9/8:ℝ)
  let C := fundedRawDemandPrice ag r m
  have hc : 0 < C := fundedRawDemandPrice_pos ag r m
  have nn : 0 ≤ bill / C := div_nonneg
    (mul_nonneg (cost.meanError 0).2 (Real.rpow_nonneg p.positive.le _)) hc.le
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r))
    p.width_pos p.width_le_one
  have fit : site.δ ≤ p.width*p.amplitude^(blocks.block r).ε := by
    change p.amplitude^(blockExponent r + 2*P.β) ≤
      p.amplitude^p.incomingExponent*p.amplitude^(blocks.block r).ε
    rw [← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by
      linarith only [std.feedback_margin (ticket.prices r).2.1,
        physicalFeedbackMargin_pos r,blockExponent_pos r,P.beta_pos])
  by_contra missing
  apply failure
  have raw (a : idx) (z : X) (hz : z ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius) :
      ‖chartTensorField (atlas.chart a) Din.val z‖ ≤ bill / C :=
    le_of_not_gt (fun bad ↦ missing ⟨a,z,hz,bad⟩)
  let v : {t : ℝ // 0 < t} := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  intro a z hz k hk u w
  have tensor : ForcingJet N v (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) site.demand.val) (C * (bill / C)) :=
    (exists_funded_raw_chart_price (κ:=Key) ag (Checks.outputGrade (blockExponent r)) N).choose_spec.2
      windows.geometry c s hs (blocks.block r) (ticket.prices r).1 g Fstar smooth μ hμ hμ₁ r
      P.β P.beta_pos.le P.fine_width p windows.phase windows.wavelength width.2.2
      (bill / C) nn raw v fit a
  rw [mul_div_cancel₀ _ hc.ne'] at tensor
  have sub : site.obs a ⊆ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale
  have op := (site.chart a).open_target
  have component := ForcingJet.bilinear_component op sub tensor u w
  refine ⟨⟨_,op,sub hz,(component.smooth _ (sub hz)).of_le (by simp),?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op (sub hz)]
  exact component.budget.2.2 k hk z hz

#print axioms PhysicalIterationStandard.funded_raw_demand_witness
end FundedRawDemand

section FundedOriginalDemand
open Topology
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedOriginalDemandFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedOriginalDemandFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)


/-- The metric conversion price is fixed by the original atlas and metric. -/
def fundedOriginalMetricPrice (A : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M) : ℝ :=
  (exists_initial_physical_metric_price A g).choose

theorem fundedOriginalMetricPrice_pos (A : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) : 0 < fundedOriginalMetricPrice A g :=
  (exists_initial_physical_metric_price A g).choose_spec.1

/-- A large unsmoothed chart value forces a relative metric defect on
an actual tangent line. Both factors of the native radius cancel. -/
theorem funded_original_demand_violation (A : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (F : M → Y)
    (c : idx → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (μ h : ℝ) (hp : 0 < h) (hμ : 0 < μ) (K : ℝ) (hK : 0 ≤ K) (i : idx) (z : X)
    (hz : z ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius)
    (violation : K < ‖chartTensorField (A.nativeCharts c s i)
      (originalTransferDemand g F ((s:ℝ)*μ) h).val z‖) :
    ∃ x v, (K / (fundedOriginalMetricPrice A g)^2 * μ^2 * h) * g.inner x v v <
      |originalResidual g F x v v| := by
  let B := fundedOriginalMetricPrice A g
  have hB : 0 < B := fundedOriginalMetricPrice_pos A g
  have hcut := A.native_window_subset_cutoff c s hs i (subset_closure hz)
  have hit : c i + (s : ℝ) • z ∈ tsupport (A.cutoff i) := by
    simpa only [BufferedScalarAtlas.nativeCutoffs,nativeOuterCutoff_tsupport,mem_preimage] using hcut
  have target : z ∈ (nativeChart (A.chart i) (c i) s).target := A.supportCutoff i hit
  have eq : chartTensorField (A.nativeCharts c s i)
      (originalTransferDemand g F ((s : ℝ)*μ) h).val z =
      h⁻¹ • chartHistoryTensor g μ F (A.chart i) (c i + (s : ℝ) • z) := by
    change chartTensorField (A.nativeCharts c s i)
      (h⁻¹ • ((((s : ℝ)*μ)^2)⁻¹ • originalResidual g F)) z = _
    rw [chartTensorField_smul,chartTensorField_smul]
    change h⁻¹ • chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart (A.chart i) (c i) s) z = _
    rw [physicalMultiplier_nativeHistory g F μ (A.chart i) (A.smoothChart i) (c i) s target]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,
    lt_div_iff₀ hp] at violation
  by_contra noLine
  let η := K / B^2 * h
  have diag (x : M) (v : TangentSpace IM x) :
      |originalResidual g F x v v / μ^2| ≤ η * g.inner x v v := by
    have upper : |originalResidual g F x v v| ≤ (K / B^2 * μ^2 * h) * g.inner x v v :=
      le_of_not_gt (fun big ↦ noLine ⟨x,v,big⟩)
    rw [abs_div,abs_of_pos (sq_pos_of_pos hμ),div_le_iff₀ (sq_pos_of_pos hμ)]
    exact upper.trans_eq (by dsimp only [η]; ring)
  have paid : η * B^2 ≤ K*h := by
    dsimp only [η]
    exact le_of_eq (by rw [mul_right_comm,div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'])
  exact (not_le_of_gt violation)
    ((exists_initial_physical_metric_price A g).choose_spec.2 F μ η (K*h)
      (mul_nonneg (div_nonneg hK (sq_nonneg B)) hp.le) (mul_nonneg hK hp.le)
      paid diag i _ hit)

#print axioms fundedOriginalMetricPrice_pos
#print axioms funded_original_demand_violation
end FundedOriginalDemand

section FundedMetricViolation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.NativeAccelerationJets
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedWitnessFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedWitnessFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

/-- Failure of the quiet demand test forces a nonzero relative
defect if the prepaid mean error is positive. The witness is evaluated
at the actual installed map, before the comparison is smoothed. -/
theorem PhysicalIterationStandard.funded_original_metric_violation
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (m : ℕ) (cost : NativeGridSeedCosts)
    (failure : ¬ FundedQuietDemand
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows) r m cost) :
    let F := installedPosition Fstar p.position ((s:ℝ)*μ)
    let coefficient := (cost.meanError 0:ℝ) / fundedRawDemandPrice ag r m /
      (fundedOriginalMetricPrice ag g)^2
    ∃ x v, (coefficient * μ^2 * p.amplitude^(2+1/8:ℝ)) * g.inner x v v <
      |originalResidual g F x v v| := by
  intro F coefficient
  obtain ⟨a,z,hz,large⟩ := std.funded_raw_demand_witness ticket hs smooth hμ hμ₁ hg
    entry P windows m cost failure
  let K := ((cost.meanError 0:ℝ) * p.amplitude^(9/8:ℝ)) / fundedRawDemandPrice ag r m
  have nonneg : 0 ≤ K := div_nonneg
    (mul_nonneg (cost.meanError 0).2 (Real.rpow_nonneg p.positive.le _))
    (fundedRawDemandPrice_pos ag r m).le
  obtain ⟨x,v,bad⟩ := funded_original_demand_violation ag g F c s hs μ p.amplitude
    p.positive hμ K nonneg a z hz large
  refine ⟨x,v,?_⟩
  have same : coefficient * μ^2 * p.amplitude^(2+1/8:ℝ) =
      K / (fundedOriginalMetricPrice ag g)^2 * μ^2 * p.amplitude := by
    rw [show (2+1/8:ℝ) = 9/8+1 by norm_num,Real.rpow_add p.positive,Real.rpow_one]
    dsimp only [coefficient,K]
    ring
  rw [same]
  exact bad

#print axioms PhysicalIterationStandard.funded_original_metric_violation
end FundedMetricViolation

section FundedPhysicalTest
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedPhysicalFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedPhysicalFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

/-- A simultaneous comparison of the actual unscaled metric and
the mean budget. The lower threshold uses the second order error,
and the upper threshold uses the original physical class. -/
def FundedPhysicalDefect (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ h : ℝ) (r m : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  let conversion := (cost.meanError 0:ℝ) / fundedRawDemandPrice ag r m /
    (fundedOriginalMetricPrice ag g)^2
  let C := (exists_standard_physical_ellipticity ag g).choose
  ∃ (x : M) (v : TangentSpace IM x), v ≠ 0 ∧
    (∀ R : ℝ, R ≤ conversion →
      R * μ^2 * h^(2+1/8:ℝ) * g.inner x v v < |originalResidual g F x v v|) ∧
    |originalResidual g F x v v| ≤ C * μ^2 * h * g.inner x v v

theorem PhysicalIterationStandard.funded_physical_defect
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (m : ℕ) (cost : NativeGridSeedCosts)
    (failure : ¬ FundedQuietDemand
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows) r m cost) :
    FundedPhysicalDefect ag g (installedPosition Fstar p.position ((s:ℝ)*μ)) μ p.amplitude r m cost := by
  obtain ⟨x,v,big⟩ := PhysicalIterationStandard.funded_original_metric_violation
    (g:=g) (c:=c) (s:=s) (p:=p) (budget:=budget) ticket hs smooth hμ hμ₁ hg std entry P windows m cost failure
  have upper := (exists_standard_physical_ellipticity ag g).choose_spec.choose_spec.2.2.2
    c s hs (blocks.block r) Fstar p.position μ p.amplitude p.width hμ p.positive std.1
  have nonzero : v ≠ 0 := by
    intro hv
    have strict := big.trans_le (upper.1 x v)
    simp [hv] at strict
  refine ⟨x,v,nonzero,?_,upper.1 x v⟩
  intro R hr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (sq_nonneg μ)) (Real.rpow_nonneg p.positive.le _))
    (g.pos x v nonzero).le) big

#print axioms PhysicalIterationStandard.funded_physical_defect

/-- Increase only the comparison price of the second mean. It does not
enter the fixed sampling parameters or the common entry cap. -/
def fundedMetricReserve (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (r m : ℕ) (R : ℝ) (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  let funds := (R * (fundedOriginalMetricPrice ag g)^2 * fundedRawDemandPrice ag r m).toNNReal
  {cost with meanError := Fin.cases (max (cost.meanError 0) (max 1 funds)) (fun i ↦ cost.meanError i.succ)}

theorem fundedMetricReserve_spec (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (r m : ℕ) (R : ℝ) (cost : NativeGridSeedCosts) :
    let nextCost := fundedMetricReserve ag g r m R cost
    cost.meanError 0 ≤ nextCost.meanError 0 ∧ 1 ≤ (nextCost.meanError 0:ℝ) ∧
      R ≤ (nextCost.meanError 0:ℝ) / fundedRawDemandPrice ag r m / (fundedOriginalMetricPrice ag g)^2 := by
  intro nextCost
  let bill := R * (fundedOriginalMetricPrice ag g)^2 * fundedRawDemandPrice ag r m
  have paid : max 1 bill.toNNReal ≤ nextCost.meanError 0 := le_max_right _ _
  have unit : (1:ℝ≥0) ≤ nextCost.meanError 0 := (le_max_left _ _).trans paid
  refine ⟨le_max_left _ _,by exact_mod_cast unit,?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos (fundedOriginalMetricPrice_pos ag g)),
    le_div_iff₀ (fundedRawDemandPrice_pos ag r m)]
  have fee : bill.toNNReal ≤ nextCost.meanError 0 := (le_max_right _ _).trans paid
  exact (Real.le_coe_toNNReal _).trans fee

theorem fundedMetricReserve_geometry
    {S F J : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    (g : Reference.Draft.Metric n M) (r m : ℕ) (R : ℝ) (cost : NativeGridSeedCosts)
    (rates : Fin 3 → MixedInverseRates) (fraction : {v : ℝ // 0 < v}) :
    let nextCost := fundedMetricReserve ag g r m R cost
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r m rates nextCost =
      pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r m rates cost ∧
    pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r m rates nextCost fraction =
      pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r m rates cost fraction :=
  ⟨rfl,rfl⟩

/-- For any starting quote and any real target, choose the extra mean
allowance before the executing book, the budget and the state. The other
two mean allowances and all preceding prices are preserved. -/
theorem funded_blocked_metric (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    {bad : SpatialGridPriceBook → ℕ → Prop}
    (blocked : SpatialGridPriceBook.BlockedPrefix bad) :
    ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∀ offer : SpatialGridPriceBook, ∀ R : ℝ,
      let m := Checks.outputGrade (blockExponent (r+1))
      ∃ plan : SpatialGridPriceBook, (∀ k < r, plan.AgreesAt past k) ∧
        plan.primaryK r = offer.primaryK r ∧ plan.primaryFee r = offer.primaryFee r ∧
        plan.inverse r = offer.inverse r ∧ plan.kernel r = offer.kernel r ∧
        plan.seed r = fundedMetricReserve ag g r m R (offer.seed r) ∧
        1 ≤ ((plan.seed r).meanError 0:ℝ) ∧
        R ≤ ((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / (fundedOriginalMetricPrice ag g)^2 ∧
        bad plan r := by
  obtain ⟨r,past,offers⟩ := blocked
  refine ⟨r,past,?_⟩
  intro offer R m
  let quote : SpatialGridPriceBook :=
    {offer with seed := fun k ↦ fundedMetricReserve ag g k (Checks.outputGrade (blockExponent (k+1))) R (offer.seed k)}
  obtain ⟨plan,prior,agree,adverse⟩ := offers quote
  have seed : plan.seed r = fundedMetricReserve ag g r m R (offer.seed r) := agree.2.2.2.2
  have price := (fundedMetricReserve_spec ag g r m R (offer.seed r)).2
  refine ⟨plan,prior,agree.1,agree.2.1,agree.2.2.1,agree.2.2.2.1,seed,?_,?_,adverse⟩
  · rw [seed]
    exact price.1
  · rw [seed]
    exact price.2

#print axioms fundedMetricReserve_spec
#print axioms fundedMetricReserve_geometry
#print axioms funded_blocked_metric
end FundedPhysicalTest

section FundedSlots
open Topology
open CriticalEmbedding.Phase1
open Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedSlotsFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedSlotsFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

/-- Taking a positive denominator also covers the empty model. -/
def fundedSlotPrice (n : ℕ) : ℝ := ((n : ℝ) + 1)^2

theorem fundedSlotPrice_pos (n : ℕ) : 0 < fundedSlotPrice n := by
  unfold fundedSlotPrice
  positivity

private theorem funded_large_basis_vector {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E n →L[ℝ] V)
    {K : ℝ} (hK : 0 ≤ K) (large : K < ‖T‖) :
    ∃ i : Fin n, K / ((n : ℝ) + 1) < ‖T (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have pos : 0 < (n : ℝ) + 1 := by positivity
  by_contra bad
  have each (i : Fin n) : ‖T (b i)‖ ≤ K / ((n : ℝ) + 1) :=
    le_of_not_gt (fun big ↦ bad ⟨i, big⟩)
  apply not_le_of_gt large
  apply T.opNorm_le_bound hK
  intro x
  have expand : (∑ i : Fin n, x i • b i) = x := b.sum_repr x
  have eq : T x = ∑ i : Fin n, x i • T (b i) := by
    simpa only [map_sum, map_smul] using (congrArg T expand).symm
  calc
    ‖T x‖ = ‖∑ i : Fin n, x i • T (b i)‖ := by rw [eq]
    _ ≤ ∑ i : Fin n, ‖x i • T (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ * (K / ((n : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (each i) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * (‖x‖ * (K / ((n : ℝ) + 1))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (‖x‖ * (K / ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (norm_nonneg x) (div_nonneg hK pos.le))
    _ = K * ‖x‖ := by rw [mul_left_comm, mul_div_cancel₀ _ pos.ne', mul_comm]

/-- A large form has a large entry in the fixed Euclidean basis. -/
theorem funded_large_slot {n : ℕ} (T : ChartForm (E n)) {K : ℝ}
    (hK : 0 ≤ K) (large : K < ‖T‖) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ i j : Fin n, K / fundedSlotPrice n < |T (b i) (b j)| := by
  intro b
  obtain ⟨i, hi⟩ := funded_large_basis_vector (n := n) (V := StrongDual ℝ (E n)) T hK large
  obtain ⟨j, hj⟩ := funded_large_basis_vector (n := n) (V := ℝ) (T (b i))
    (div_nonneg hK (by positivity : 0 ≤ (n : ℝ) + 1)) hi
  refine ⟨i, j, ?_⟩
  rw [fundedSlotPrice, sq, ← div_div, ← Real.norm_eq_abs]
  exact hj

#print axioms fundedSlotPrice_pos
#print axioms funded_large_slot
end FundedSlots

section FundedSignedSlot
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedSignedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedSignedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

abbrev FundedSlot (idx : Type*) (n : ℕ) := idx × Fin n × Fin n × Bool

/-- Read one signed coordinate of the original unsmoothed metric defect
in the fixed physical atlas. The physical point can move with the state. -/
def FundedSlotViolation (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ h : ℝ) (r m : ℕ) (cost : NativeGridSeedCosts)
    (tag : FundedSlot idx n) : Prop :=
  let a := tag.1
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let level := (cost.meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n
  ∃ y ∈ tsupport (ag.cutoff a),
    let x := (ag.chart a).symm y
    let J := inverseChartTangent (ag.chart a) y
    let value := originalResidual g F x (J (b tag.2.1)) (J (b tag.2.2.1))
    level * μ^2 * h^(2+1/8:ℝ) < if tag.2.2.2 then value else -value

theorem funded_signed_slot (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (F : M → Y) (c : idx → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
    (μ h : ℝ) (hp : 0 < h) (hμ : 0 < μ) (r m : ℕ) (cost : NativeGridSeedCosts) (i : idx) (z : X)
    (hz : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    (violation : ((cost.meanError 0:ℝ)*h^(9/8:ℝ)) / fundedRawDemandPrice ag r m <
      ‖chartTensorField (ag.nativeCharts c s i) (originalTransferDemand g F ((s:ℝ)*μ) h).val z‖) :
    ∃ tag : FundedSlot idx n, FundedSlotViolation ag g F μ h r m cost tag := by
  let y := c i + (s:ℝ) • z
  let C := fundedRawDemandPrice ag r m
  let K := ((cost.meanError 0:ℝ)*h^(9/8:ℝ)) / C
  have nn : 0 ≤ K := div_nonneg (mul_nonneg (cost.meanError 0).2 (Real.rpow_nonneg hp.le _))
    (fundedRawDemandPrice_pos ag r m).le
  have hcut := ag.native_window_subset_cutoff c s hs i (subset_closure hz)
  have hit : y ∈ tsupport (ag.cutoff i) := by
    simpa only [y,BufferedScalarAtlas.nativeCutoffs,nativeOuterCutoff_tsupport,mem_preimage] using hcut
  have target : z ∈ (nativeChart (ag.chart i) (c i) s).target := ag.supportCutoff i hit
  have eq : chartTensorField (ag.nativeCharts c s i) (originalTransferDemand g F ((s:ℝ)*μ) h).val z =
      h⁻¹ • chartHistoryTensor g μ F (ag.chart i) y := by
    change chartTensorField (ag.nativeCharts c s i)
      (h⁻¹ • ((((s : ℝ)*μ)^2)⁻¹ • originalResidual g F)) z = _
    rw [chartTensorField_smul,chartTensorField_smul]
    change h⁻¹ • chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart (ag.chart i) (c i) s) z = _
    rw [physicalMultiplier_nativeHistory g F μ (ag.chart i) (ag.smoothChart i) (c i) s target]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,
    lt_div_iff₀ hp] at violation
  obtain ⟨a,b,large⟩ := funded_large_slot (chartHistoryTensor g μ F (ag.chart i) y)
    (mul_nonneg nn hp.le) violation
  let x := (ag.chart i).symm y
  let J := inverseChartTangent (ag.chart i) y
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let value := originalResidual g F x (J (e a)) (J (e b))
  let level := (cost.meanError 0:ℝ) / C / fundedSlotPrice n
  change K*h / fundedSlotPrice n < |(μ^2)⁻¹ * value| at large
  rw [← div_eq_inv_mul,abs_div,abs_of_pos (sq_pos_of_pos hμ),lt_div_iff₀ (sq_pos_of_pos hμ)] at large
  have strict : level * μ^2 * h^(2+1/8:ℝ) < |value| := by
    apply lt_of_eq_of_lt _ large
    rw [show (2+1/8:ℝ) = 9/8+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
    dsimp only [level,K]
    ring
  by_cases sign : 0 ≤ value
  · rw [abs_of_nonneg sign] at strict
    exact ⟨(i,a,b,true),y,hit,strict⟩
  · rw [abs_of_neg (lt_of_not_ge sign)] at strict
    exact ⟨(i,a,b,false),y,hit,strict⟩

#print axioms funded_signed_slot
theorem PhysicalIterationStandard.funded_signed_violation
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {budget : ℕ → ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag Key)
    (m : ℕ) (cost : NativeGridSeedCosts)
    (failure : ¬ FundedQuietDemand
      (reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows) r m cost) :
    ∃ tag : FundedSlot idx n, FundedSlotViolation ag g (installedPosition Fstar p.position ((s:ℝ)*μ))
      μ p.amplitude r m cost tag := by
  obtain ⟨i,z,hz,large⟩ := PhysicalIterationStandard.funded_raw_demand_witness
    (g:=g) (c:=c) (s:=s) (p:=p) (budget:=budget) ticket hs smooth hμ hμ₁ hg std entry P windows m cost failure
  exact funded_signed_slot ag g (installedPosition Fstar p.position ((s:ℝ)*μ)) c s hs μ p.amplitude
    p.positive hμ r m cost i z hz large

#print axioms PhysicalIterationStandard.funded_signed_violation
end FundedSignedSlot

section FundedColour
set_option maxHeartbeats 1800000

/-- One observation recurs at arbitrarily large indices. The argument
does not require any monotonicity of the underlying counterexamples. -/
theorem funded_frequent_colour {T : Type*} [Fintype T] (event : T → ℕ → Prop)
    (all : ∀ k : ℕ, ∃ tag, event tag k) :
    ∃ tag, ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ event tag k := by
  classical
  by_contra no
  have stop (tag : T) : ∃ j : ℕ, ¬ ∃ k : ℕ, j ≤ k ∧ event tag k :=
    not_forall.mp (fun yes ↦ no ⟨tag,yes⟩)
  choose cut invalid using stop
  let lastIndex : ℕ := ∑ tag, cut tag
  obtain ⟨tag,good⟩ := all lastIndex
  have le : cut tag ≤ lastIndex :=
    Finset.single_le_sum (f:=cut) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ tag)
  exact invalid tag ⟨lastIndex,le,good⟩

/-- Freeze the finite observation before the positive tolerance. Each
event retains its own smaller positive test, with no limit passage. -/
theorem funded_small_colour {T : Type*} [Fintype T]
    (event : T → {v : ℝ // 0 < v} → Prop)
    (all : ∀ t, ∃ tag, event tag t) :
    ∃ tag, ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ event tag t := by
  classical
  by_contra no
  have stop (tag : T) : ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ event tag t := by
    have absent : ¬ ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ event tag t :=
      fun yes ↦ no ⟨tag,yes⟩
    obtain ⟨ε,failAt⟩ := not_forall.mp absent
    have positive : 0 < ε := by
      by_contra hn
      exact failAt (fun h ↦ (hn h).elim)
    exact ⟨ε,positive,fun h ↦ failAt (fun _ ↦ h)⟩
  choose cut positive invalid using stop
  obtain ⟨someTag,_⟩ := all ⟨1,zero_lt_one⟩
  obtain ⟨first,_,below⟩ := Finset.exists_min_image Finset.univ cut ⟨someTag,Finset.mem_univ _⟩
  let t : {v : ℝ // 0 < v} := ⟨cut first,positive first⟩
  obtain ⟨tag,good⟩ := all t
  exact invalid tag ⟨t,below tag (Finset.mem_univ _),good⟩

end FundedColour

end CriticalEmbedding.Convergence
end

import CriticalEmbedding.Convergence.PhysicalFiniteContinuation
import CriticalEmbedding.Convergence.PhysicalClassPropagation
import CriticalEmbedding.Convergence.FullTensorTransfer

/-!
# Decay of the normalized original demand

Keep the comparison exponent 17/8 throughout the full tensor estimate.
At the next amplitude h^(65/32) the reserve 1/64 pays all moment and
comparison prices. The normalized demand retains exponent 1/26 in that
next amplitude on every observation and at every current order.
-/

noncomputable section
open Manifold Bundle Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) decayChartFormSeminorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

private theorem decaySlotBound {d : ℕ}
    {T : E n → E n →L[ℝ] E n →L[ℝ] ℝ} {x : E n} {a C : ℝ}
    (hT : ContDiffAt ℝ d T x) (ha : 0 ≤ a)
    (cost : a^d * ‖iteratedFDeriv ℝ d T x‖ ≤ C) (v w : E n) :
    a^d * ‖iteratedFDeriv ℝ d (fun y ↦ T y v w) x‖ ≤ C*‖v‖*‖w‖ := by
  calc
    _ ≤ a^d * (‖iteratedFDeriv ℝ d T x‖ * ‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (bilinear_coefficient_jet_norm_le hT v w) (pow_nonneg ha _)
    _ = (a^d * ‖iteratedFDeriv ℝ d T x‖) * ‖v‖ * ‖w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost (norm_nonneg _)) (norm_nonneg _)

/-- Retain the full scalar-slot estimate before any loss of exponent. -/
private theorem decayFullTensorBound
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F Fbar Werr V : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hFbar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fbar)
    (hWerr : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Werr)
    (hV : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ V)
    (h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (Din Dbar : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hDbar : ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection Dbar.val x)))
    (hdef : ∀ z ∈ e.target, (μ^2)⁻¹ • originalResidual g F (e.symm z) = h • Din.val (e.symm z))
    (x : E n) (hx : x ∈ e.target) (i : ℕ)
    {a C R A B : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hC0 : 0 ≤ C) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC : a^i * ‖iteratedFDeriv ℝ i (chartTensorField e (Din.val - Dbar.val)) x‖ ≤ C)
    (hR : a^i * ‖iteratedFDeriv ℝ i
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x‖ ≤ R)
    (hA : ∀ j ≤ i, a^j * ‖iteratedFDeriv ℝ (j+1) (Werr ∘ (e.symm : E n → M)) x‖ ≤ A)
    (hB : ∀ j ≤ i, a^j * ‖iteratedFDeriv ℝ (j+1) (V ∘ (e.symm : E n → M)) x‖ ≤ B) :
    a^i * ‖iteratedFDeriv ℝ i
      (chartTensorField e (fun p => (μ^2)⁻¹ • originalResidual g (F + μ • V) p)) x‖ ≤
      |h| * C + R + 2*(2:ℝ)^i*A*B := by
  have hnh := e.open_target.mem_nhds hx
  have hDin := incoming_tensor_contDiffOn e he g F hF hh.ne' Din hdef
  have hDsm := chartTensorField_contDiffOn e he Dbar.val hDbar
  have hcmp := chartTensorField_comparisonResidual_contDiffOn e he h μ Dbar hDsm Fbar V hFbar hV
  have hDpoint : ContDiffAt ℝ i (chartTensorField e Din.val) x :=
    (hDin.contDiffAt hnh).of_le (by simp)
  have hDbarpoint : ContDiffAt ℝ i (chartTensorField e Dbar.val) x :=
    (hDsm.contDiffAt hnh).of_le (by simp)
  have hdiscrepancy : ContDiffAt ℝ i (chartTensorField e (Din.val-Dbar.val)) x := by
    rw [chartTensorField_sub]
    exact hDpoint.sub hDbarpoint
  have hcomparison : ContDiffAt ℝ i
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x :=
    (hcmp.contDiffAt hnh).of_le (by simp)
  have hscaled : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (μ • V) :=
    (show ContDiff ℝ ∞ (fun v : E (criticalDim n) => μ • v) from
      contDiff_id.const_smul μ).contMDiff.comp hV
  have hnew := chartTensorField_originalResidual_contDiffOn e he g (F+μ•V)
    (hF.add hscaled)
  have hout : ContDiffAt ℝ i
      (chartTensorField e (fun p => (μ^2)⁻¹ • originalResidual g (F+μ•V) p)) x := by
    change ContDiffAt ℝ i (chartTensorField e ((μ^2)⁻¹ • originalResidual g (F+μ•V))) x
    rw [chartTensorField_smul]
    exact ((hnew.const_smul (μ^2)⁻¹).contDiffAt hnh).of_le (by simp)
  apply weighted_bilinear_jet_norm_le hout ha (by positivity)
  intro v w
  have hDv : ContDiffAt ℝ i (chartBilinCoefficient e Din.val v w) x :=
    (hDpoint.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hDbarv : ContDiffAt ℝ i (chartBilinCoefficient e Dbar.val v w) x :=
    (hDbarpoint.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hc := decaySlotBound hdiscrepancy ha.le hC v w
  have hr := decaySlotBound hcomparison ha.le hR v w
  have ht := actual_transfer_chart_weighted_jet_le e he g F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff Din Dbar hdef x v w hx i hDv hDbarv ha.le hc hr hA hB
  exact ht.trans_eq (by ring)

private theorem decayMomentCharge {h u v C ε : ℝ} {m j : ℕ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v)
    (ratio : v/u ≤ h^ε) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (grade : 4.88 ≤ ε*(m:ℝ)) (hj : j ≤ m) :
    C * (v/u)^j * h^(ε*((m-j:ℕ):ℝ)) ≤ C*h^(2+1/8:ℝ) ∧
    C * u^2 * (v/u)^j * h^(ε*((m+2-j:ℕ):ℝ)) ≤ C*h^(2+1/8:ℝ) := by
  have moment := widthRatio_moment_le hh (div_nonneg hv.le hu.le) ratio
  have small : h^(ε*(m:ℝ)) ≤ h^(2+1/8:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [grade])
  have smaller : h^(ε*((m+2:ℕ):ℝ)) ≤ h^(2+1/8:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    push_cast
    linarith only [hε, grade]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((moment j m hj).trans small) hc
  · rw [mul_assoc (C * u^2)]
    exact mul_le_mul (mul_le_of_le_one_right hc (pow_le_one₀ hu.le hu1))
      ((moment j (m+2) (by omega)).trans smaller) (by positivity) hc

private theorem decayTransferPrice {h C R B : ℝ} {k m : ℕ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hk : k ≤ m) :
    |h| * (C*h^(2+1/8:ℝ)) + R*h^(2+1/8:ℝ) + 2*(2:ℝ)^k*(C*h^(2+1/8:ℝ))*B ≤
      (C + R + 2*(2:ℝ)^m*C*B) * h^(2+1/8:ℝ) := by
  rw [abs_of_pos hh]
  have powers : (2:ℝ)^k ≤ 2^m := pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ C*h^(2+1/8:ℝ) + R*h^(2+1/8:ℝ) + 2*(2:ℝ)^m*(C*h^(2+1/8:ℝ))*B :=
      add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hh1) le_rfl)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powers (by norm_num))
            (by positivity)) hb)
    _ = _ := by ring

variable (A : TransferAtlas n M idx) (b : TransferBlock)

local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _)

private theorem decayScaleSmooth (W : M → Y) (hW : ContMDiff IM IY ∞ W) (μ : ℝ) :
    ContMDiff IM IY ∞ (μ • W) :=
  (show ContDiff ℝ ∞ (fun v : Y ↦ μ • v) from contDiff_id.const_smul μ).contMDiff.comp hW

/-- The outgoing original residual at the true updated position, retaining
the full comparison power and the original block price. -/
theorem unsmoothedTransfer_comparison_decay (g : MetricData) (Fstar W V : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (hV : ContMDiff IM IY ∞ V)
    {μ h u v : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hentry : h ≤ unsmoothedTransferThreshold A b)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h ^ b.ε)
    (src : TransferSourceTables A b g Fstar W μ h u)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : (CriticalEmbedding.E n)) (hz : z ∈ e.target) (obs : TransferObservation A b e z)
    (corr : TransferCorrectionAt A b g Fstar W V μ h u v e z) (k : ℕ) (hk : k ≤ b.grade) :
    v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
      (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (installedPosition Fstar W μ + μ • V) x)) z‖ ≤
        unsmoothedTransferPrice A b * h ^ (2 + 1 / 8 : ℝ) := by
  let F := installedPosition Fstar W μ
  let Din := originalTransferDemand g F μ h
  let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W Din
  let Fs := installedPosition Fstar pair.1 μ
  have hF : ContMDiff IM IY ∞ F := hstar.add (decayScaleSmooth W hW μ)
  have hdef (p : M) : (μ ^ 2)⁻¹ • originalResidual g F p = h • Din.val p :=
    originalTransferDemand_spec g F μ h hh p
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' Din hdef
  have spec := smoothedCorrectionPair_spec b.grade (u * h ^ b.ε) A.part A.chart A.maximal
    A.subordinate A.cutoff (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.1)
    (fun i ↦ (A.regular i).2.2) W hW Din hD
  have hS : ContMDiff IM IY ∞ pair.1 := spec.2.2.1
  have hFs : ContMDiff IM IY ∞ Fs := hstar.add (decayScaleSmooth pair.1 hS μ)
  have moments := smoothedCorrectionPair_joint_moments_explicit A.chart A.maximal A.part
    A.subordinate A.cutoff A.radius_pos A.regular A.plateau b.grade b.overlap
    b.partitionPrice b.transitionPrice 1 1 b.partitionPrice.property b.transitionPrice.property
    zero_le_one zero_le_one b.ε b.ε_pos h u v μ hh (hentry.trans (min_le_left _ _)) hu hu1 hv.le
    g F W hF hW Din hdef src.tensor src.position e he z hz obs.overlap obs.partition obs.transition
  have hC : 0 < transferMomentPrice A b := transferMomentPrice_pos A b
  have hh1 : h ≤ 1 := hentry.trans (unsmoothedTransferThreshold_spec A b).2
  have bounds (j : ℕ) (hj : j ≤ b.grade) :=
    decayMomentCharge hh hh1 hu hu1 hv hratio b.ε_pos.le hC.le b.grade_slack hj
  have hB : 0 ≤ (b.velocityPrice : ℝ) := b.velocityPrice.property
  have hR : 0 ≤ (b.comparisonPrice : ℝ) := b.comparisonPrice.property
  have discount := Real.rpow_le_one hh.le hh1 (by norm_num : 0 ≤ (2/5 : ℝ))
  refine le_trans ?_ (decayTransferPrice (R:=(b.comparisonPrice : ℝ)) hh hh1 hC.le hB hk)
  exact decayFullTensorBound e he g F Fs (W - pair.1) V hF hFs (hW.sub hS) hV
    h μ hμ (installed_map_difference Fstar W pair.1 μ) Din pair.2 spec.2.2.2
    (fun y _ ↦ hdef (e.symm y)) z hz k hh hv
    (mul_nonneg hC.le (Real.rpow_nonneg hh.le _))
    (mul_nonneg hR (Real.rpow_nonneg hh.le _))
    (mul_nonneg hC.le (Real.rpow_nonneg hh.le _)) hB
    ((moments k hk).1.trans (bounds k hk).1) (corr.1 k hk)
    (fun j hj ↦ (moments j (hj.trans hk)).2.2.trans (bounds j (hj.trans hk)).2)
    (fun j hj ↦ (corr.2 j (hj.trans hk)).trans (mul_le_of_le_one_right hB discount))

private theorem decayAfterPrice {h U T : ℝ} (hh : 0 < h)
    (price : U*h^(1/64:ℝ) ≤ 1) (transfer : T ≤ U*h^(2+1/8:ℝ)) :
    T / h^(65/32:ℝ) ≤ (h^(65/32:ℝ))^(1/26:ℝ) := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mpr
  apply transfer.trans
  calc
    _ = (U*h^(1/64:ℝ)) * ((h^(65/32:ℝ))^(1/26:ℝ) * h^(65/32:ℝ)) := by
      rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh, mul_assoc, ← Real.rpow_add hh]
      rw [show (2+1/8:ℝ) = 1/64 + (65/32 * (1/26) + 65/32) by norm_num]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) price

/-- Payment at entry gives strict decay above the next normalized amplitude,
at each of the current block's derivative orders on the same chart. -/
theorem unsmoothedTransfer_normalized_decay (g : MetricData) (Fstar W V : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (hV : ContMDiff IM IY ∞ V)
    {μ h u v : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hentry : h ≤ unsmoothedTransferThreshold A b)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h ^ b.ε)
    (src : TransferSourceTables A b g Fstar W μ h u)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : CriticalEmbedding.E n) (hz : z ∈ e.target) (obs : TransferObservation A b e z)
    (corr : TransferCorrectionAt A b g Fstar W V μ h u v e z) (k : ℕ) (hk : k ≤ b.grade) :
    v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
      (originalTransferDemand g (installedPosition Fstar (W+V) μ) μ (h^(65/32:ℝ))).val) z‖ ≤
        (h^(65/32:ℝ))^(1/26:ℝ) := by
  have hnext : ContMDiff IM IY ∞ (installedPosition Fstar (W + V) μ) :=
    hstar.add (decayScaleSmooth (W + V) (hW.add hV) μ)
  have update : installedPosition Fstar (W + V) μ = installedPosition Fstar W μ + μ • V := by
    simp only [installedPosition, smul_add, add_assoc]
  have out := unsmoothedTransfer_comparison_decay A b g Fstar W V hstar hW hV hμ hh hentry
    hu hu1 hv hratio src e he z hz obs corr k hk
  rw [← update] at out
  change v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
    ((μ ^ 2)⁻¹ • originalResidual g (installedPosition Fstar (W + V) μ))) z‖ ≤ _ at out
  rw [chartTensorField_smul] at out
  rw [normalizedTransferDemand_jet_eq g _ μ hnext e he z hz k v (Real.rpow_pos_of_pos hh _)]
  exact decayAfterPrice hh (transferPrice_paid A b hh hentry) out

/-- Every raw edge, including a repeat at the same level, yields quantitative
decay of the original demand at its endpoint. The bound holds on the full
closed observation supports, using the correction recorded on that edge. -/
theorem PhysicalFiniteStep.original_decay
    {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
    {g : MetricData} {Fstar : M → Y} {σ guard : ℝ} {β cap : ℕ → ℝ} {t : ℕ}
    {sourceState resultState : PhysicalIterationState (n:=n) (M:=M)}
    (smooth : ContMDiff IM IY ∞ Fstar) (hσ : σ ≠ 0)
    (heps : (blocks t).ε = blockExponent t / 2048)
    (hβ₀ : 0 ≤ β t) (hβ : 2 * β t ≤ blockExponent t / 4096)
    (hm : (blocks t).grade ≤ (blocks (t+1)).grade)
    (entrance : cap t ≤ classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks t))
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ β cap guard t sourceState resultState)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (observe : ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks t)
      (blocks (t+1)).grade (ag.nativeCharts c s i) z) (k : ℕ) (hk : k ≤ (blocks t).grade) :
    resultState.width^k * ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g (installedPosition Fstar resultState.position σ) σ
        resultState.amplitude).val) z‖ ≤ resultState.amplitude^(1/26:ℝ) := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have hh := sourceState.positive
  have hh1 := sourceState.small.le
  have ratio : resultState.width/sourceState.width ≤ sourceState.amplitude^(blocks t).ε := by
    rw [step.outgoing]
    have powers := operation_decay_powers hh hh1 hβ₀ hβ step.input.2
    calc
      _ ≤ sourceState.amplitude^(blockExponent t/2) := by
        simpa only [PhysicalIterationState.width,pow_one] using powers.1 1 (by omega)
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_ge hh hh1
        rw [heps]
        linarith only [blockExponent_pos t]
  have paid := (step.entry.trans entrance).trans
    (classPropagationThreshold_spec atlas (blocks t)).2.1
  have target : z ∈ (atlas.chart i).target := (atlas.regular i).2.2 hz
  have result := unsmoothedTransfer_normalized_decay atlas (blocks t) g Fstar sourceState.position
    (sourceState.move resultState) smooth sourceState.smooth (sourceState.move_smooth resultState)
    hσ hh paid sourceState.width_pos sourceState.width_le_one resultState.width_pos ratio
    (step.input.1.sourceTables atlas (blocks t)) (atlas.chart i) (atlas.maximal i) z target
    (observe.current atlas (blocks t) hm) ((step.correction i z hz).current atlas (blocks t) hm) k hk
  rw [← sourceState.install resultState, ← step.amplitude] at result
  exact result

end CriticalEmbedding.Convergence

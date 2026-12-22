import CriticalEmbedding.Feedback.Neon2MainContinuumKernel
import CriticalEmbedding.Feedback.Neon2LetterAttenuation
import CriticalEmbedding.Endpoint.CubicPrimaryMean
import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorExtension
import CriticalEmbedding.NewBatch09.Normal.PhysicalOverlapBudget

/-!
# Zero-`Coefficients/` Single-Band Transport Primary & Mean Assembly (`Neon2MainTransportSingleBand`)

Pure zero-`Coefficients/` connector bridging `Neon2MainContinuumKernel`, `Neon2TransportRoomSolver`,
`Neon2TransportPrimaryCore`, `Neon2LetterAttenuation`, `PhysicalNormalMeanJets`, and `NewBatch09`
directly into `Neon2MainTransportAssemble`:

1. **Section 1 — Exact Injective Single-Letter `formalTrigMean` & `FixedGaussianMaterial` Hermitian Identity**:
   - `singleLetter_formalTrigMean_eq_sum_inducedMetric`: proves that for ANY zero-mean injective
     single-letter primary `W` (`W.label a = Finsupp.single (keyOf a) 1`),
     `formalTrigMean (physicalGramCoefficients ka ka e z u v)` equals literally the sum of
     `(1 / 2) * (quarticPacketComponent e u v (inducedMetric (W.realField a)) z + quarticPacketComponent e u v (inducedMetric (W.imagField a)) z)`
     in EVERY chart `e` (chart-covariant!).
   - `fixedGaussianMaterial_scaled_hermitian_tensor`: proves that the global smooth symmetric
     tensor `(1 / 2) • (inducedMetric (c • B.onManifold B.nativeReal) + inducedMetric (c • B.onManifold B.nativeImag))`
     has support closure inside `B.chart.symm '' B.body ⊆ site.window B.source` and equals literally
     `c ^ 2 * (markParamToPolynomialMark m).cutSlot ... (siteOffset d x center) u v` on `B.chart.target`
     whenever `m.width = d` and `m.weight = 1`.
2. **Section 2 — Multi-Chart Tensor Lift, Overlap `WeightedJetBound` & `QuarticComponentJet`**:
   - `matToBilin_opNorm_le_one` & `chartForm_weightedJetBound_of_basis_entries`: turns basis-entrywise
     `(i, j : Fin n)` scalar `WeightedJetBound`s (from `exists_univGrowingMenu_continuum_transport_price`
     or `exists_rescaled_subBall_quadrature_price_any_center`) into a `ChartForm (E n)` `WeightedJetBound`.
   - `room_chartForm_lift_tensorSection`: lifts any smooth room-local `W : E n → ChartForm (E n)`
     supported inside `site.window s` to a global smooth `TensorSection` via `chartSourceTensor_contMDiff_of_support_buffer`.
   - `exists_window_tensorSection_overlap_weightedJetBound`: pure Stage-A constant `C_ov ≥ 1`
     transferring ANY window-supported `TensorSection` from its owner chart to EVERY observer chart
     `site.obs b` via `exists_chartTensorField_overlap_weightedJetBound`.
   - `weightedJetBound_chartTensorField_to_quarticComponentJet`: turns any observer-chart
     `WeightedJetBound` on `chartTensorField (site.chart b) T` into `QuarticComponentJet` for
     `quarticPacketComponent (site.chart b) u v T`.
3. **Section 3 — Pure Stage-A Band-0 & Band-1 Transport Primary Prices & Arbitrary-`(N, P)` Attenuation**:
   - `transport_primary_stage0_prices`: produces BOTH Band-0 `QuarticWeightPrices 0 0 ... 1 1` AND
     Band-1 `Stage0MarginPrices ... 1 1 (1 / 80)` directly from `univGrowingMenu_observed_native_bound`
     and `universal_transport_linearStrain_jet`.
   - `transport_primary_letterAttenuatedVelocityWindow`: produces arbitrary-`(N, P_mom)`
     `LetterAttenuatedVelocityWindow` directly from `univGrowingMenu_attenuated_native_velocity`
     and `primary_attenuated_observed_velocity_of_native_jets`.
4. **Section 4 — General Multi-Step Room-Placed Normal Mean Jets (`hTotJet`, `hRoomJet`, `hMean0_hi`)**:
   - `placed_normalMeans_jets_and_hi`: delivers total `WeightedJetBound (N_ord + 1)`, per-summand
     active overlap + `(t + 1)`-jet bounds, AND arbitrary-order `N_Y` zero-loss `hMean0_hi` directly
     from `RealizedNormalMean.placed_native_jets_on_samples` + `placedNormalMean_observed`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2MainTransportSingleBand

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainManifoldNeumann
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Injective Single-Letter `formalTrigMean` & `FixedGaussianMaterial` Hermitian Identity -/

section SingleLetterFormalMean

variable {n : ℕ} {M «ι» : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

private lemma realVelocity_inner_eq_hermitian {d : ℕ} {w : ℂ} (hw : ‖w‖ = 1) (r₁ i₁ r₂ i₂ : E d) :
    let L := demodulatedVelocity w r₁ i₁
    let R := demodulatedVelocity w r₂ i₂
    let p₁ : E d × E d := (WithLp.toLp 2 (fun c => (L c).re), WithLp.toLp 2 (fun c => -(L c).im))
    let p₂ : E d × E d := (WithLp.toLp 2 (fun c => (R c).re), WithLp.toLp 2 (fun c => -(R c).im))
    (inner ℝ p₁.1 p₂.1 + inner ℝ p₁.2 p₂.2) / 2 =
      (1 / 2 : ℝ) * (inner ℝ r₁ r₂ + inner ℝ i₁ i₂) := by
  intro L R p₁ p₂
  have hwInv : conj w⁻¹ * w⁻¹ = 1 := by
    rw [Complex.conj_mul', norm_inv, hw, inv_one, Complex.ofReal_one, one_pow]
  have hCoord (c : Fin d) :
      (L c).re * (R c).re + (-(L c).im) * (-(R c).im) = r₁ c * r₂ c + i₁ c * i₂ c := by
    have hConj : (conj (L c) * R c).re = (L c).re * (R c).re + (-(L c).im) * (-(R c).im) := by
      simp [Complex.mul_re]
    rw [← hConj]
    have hProd : conj (L c) * R c =
        (conj w⁻¹ * w⁻¹) * (conj ((r₁ c : ℂ) + Complex.I * (i₁ c : ℂ)) * ((r₂ c : ℂ) + Complex.I * (i₂ c : ℂ))) := by
      dsimp only [L, R, demodulatedVelocity]
      rw [map_mul]
      ring
    rw [hProd, hwInv, one_mul]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
  have hSum : inner ℝ p₁.1 p₂.1 + inner ℝ p₁.2 p₂.2 = inner ℝ r₁ r₂ + inner ℝ i₁ i₂ := by
    simp only [PiLp.inner_apply, Real.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [p₁, p₂, WithLp.ofLp_toLp]
    have hc := hCoord c
    linarith only [hc]
  rw [hSum]
  ring

/-- **Chart-Covariant Single-Letter `formalTrigMean` Identity**:
For ANY zero-mean injective single-letter `MixedPhysicalWeight` (`W.label a = Finsupp.single (keyOf a) 1`),
`formalTrigMean (physicalGramCoefficients ka ka e z u v)` equals literally the sum of the Hermitian
`inducedMetric` components `(1 / 2) * (g_{Re a} + g_{Im a})` in EVERY chart `e`! -/
theorem singleLetter_formalTrigMean_eq_sum_inducedMetric
    (W : MixedPhysicalWeight Reg n M) (hMean : W.weight.mean = 0)
    (keyOf : Fin W.weight.count → Reg) (hInj : Function.Injective keyOf)
    (hLab : ∀ a, W.label a = Finsupp.single (keyOf a) 1)
    (tab : WeightCarrierTable W.weight)
    (ka : LiftedWeightCarriers tab (Reg →₀ ℤ)) (hKLab : ka.label = W.label)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients ka ka e z u v) =
      ∑ a : Fin W.weight.count,
        (1 / 2 : ℝ) *
          (quarticPacketComponent e u v (inducedMetric (I := IM) (W.weight.realField a)) z +
           quarticPacketComponent e u v (inducedMetric (I := IM) (W.weight.imagField a)) z) := by
  classical
  rw [physicalGramCoefficients_mean]
  simp only [Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity, jointRightVelocity,
    Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
    add_zero, zero_add, sub_zero, zero_div, ite_self, Finset.sum_const_zero]
  have hNoneL : realVelocityCoefficients tab e z u none = 0 :=
    realVelocityCoefficients_none_of_zero_mean tab hMean e z u
  have hNoneR : realVelocityCoefficients tab e z v none = 0 :=
    realVelocityCoefficients_none_of_zero_mean tab hMean e z v
  rw [Fintype.sum_option]
  have hFirstZero : ∑ j : Option (Fin W.weight.count),
      ((if ka.slotLabel none = ka.slotLabel j then
          (inner ℝ (realVelocityCoefficients tab e z u none).1 (realVelocityCoefficients tab e z v j).1 +
           inner ℝ (realVelocityCoefficients tab e z u none).2 (realVelocityCoefficients tab e z v j).2) / 2
        else 0) +
       (if ka.slotLabel none + ka.slotLabel j = 0 then
          (inner ℝ (realVelocityCoefficients tab e z u none).1 (realVelocityCoefficients tab e z v j).1 -
           inner ℝ (realVelocityCoefficients tab e z u none).2 (realVelocityCoefficients tab e z v j).2) / 2
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hNoneL]
  rw [hFirstZero, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_option]
  have hSecondNone :
      ((if ka.slotLabel (some a) = ka.slotLabel none then
          (inner ℝ (realVelocityCoefficients tab e z u (some a)).1 (realVelocityCoefficients tab e z v none).1 +
           inner ℝ (realVelocityCoefficients tab e z u (some a)).2 (realVelocityCoefficients tab e z v none).2) / 2
        else 0) +
       (if ka.slotLabel (some a) + ka.slotLabel none = 0 then
          (inner ℝ (realVelocityCoefficients tab e z u (some a)).1 (realVelocityCoefficients tab e z v none).1 -
           inner ℝ (realVelocityCoefficients tab e z u (some a)).2 (realVelocityCoefficients tab e z v none).2) / 2
        else 0)) = 0 := by
    simp [hNoneR]
  rw [hSecondNone, zero_add]
  have hNoSum (b : Fin W.weight.count) : ka.slotLabel (some a) + ka.slotLabel (some b) ≠ 0 := by
    intro h0
    have hEv := congrArg (fun f : Reg →₀ ℤ => f (keyOf a)) h0
    change ka.label a (keyOf a) + ka.label b (keyOf a) = 0 at hEv
    rw [hKLab, hLab a, hLab b, Finsupp.single_eq_same, Finsupp.single_apply] at hEv
    split_ifs at hEv <;> omega
  have hEqIff (b : Fin W.weight.count) : ka.slotLabel (some a) = ka.slotLabel (some b) ↔ b = a := by
    constructor
    · intro hEq
      have hEv := congrArg (fun f : Reg →₀ ℤ => f (keyOf a)) hEq
      change ka.label a (keyOf a) = ka.label b (keyOf a) at hEv
      rw [hKLab, hLab a, hLab b, Finsupp.single_eq_same, Finsupp.single_apply] at hEv
      by_cases hba : keyOf b = keyOf a
      · exact hInj hba
      · rw [if_neg hba] at hEv; omega
    · rintro rfl; rfl
  simp only [hNoSum, ↓reduceIte, add_zero, hEqIff, Finset.sum_ite_eq', Finset.mem_univ]
  exact realVelocity_inner_eq_hermitian (tab.unit a z)
    (weightChartVelocity e (W.weight.realField a) z u)
    (weightChartVelocity e (W.weight.imagField a) z u)
    (weightChartVelocity e (W.weight.realField a) z v)
    (weightChartVelocity e (W.weight.imagField a) z v)

/-- Global smooth Hermitian `TensorSection` `(1 / 2) • (inducedMetric (c • Re) + inducedMetric (c • Im))`
for a scaled `FixedGaussianMaterial`. -/
def scaledGaussianHermitianTensor [T2Space M] [Fintype «ι»]
    {site : MixedPhysicalSite Reg «ι» n M} (B : FixedGaussianMaterial site) (c : ℝ) : Tensor :=
  (1 / 2 : ℝ) •
    (inducedMetric (I := IM) (c • B.onManifold B.nativeReal) +
     inducedMetric (I := IM) (c • B.onManifold B.nativeImag))

/-- Exact support closure, smoothness, and source-chart `cutSlot` identification of
`scaledGaussianHermitianTensor` for any `univGrowingMenu` placement whose mark has `width = d`
and `weight = 1`! -/
theorem fixedGaussianMaterial_scaled_hermitian_tensor [T2Space M] [Fintype «ι»] {J : Type*} [Fintype J]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (site : MixedPhysicalSite Reg «ι» n M) (s : «ι») (m : MarkParam J n)
    (center : X) (d ρ_cut : Pos)
    (target : primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) center d ⊆ site.window s)
    (hmW : (markParamToPolynomialMark m).width = (d : ℝ))
    (hmWt : (markParamToPolynomialMark m).weight = 1)
    (c : ℝ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let B := U.material site s m center d ρ_cut target window
    let H := scaledGaussianHermitianTensor B c
    closure {x : M | H x ≠ 0} ⊆ B.chart.symm '' B.body ∧
    ContDiffOn ℝ ∞ (chartTensorField B.chart H) B.chart.target ∧
    ∀ x ∈ B.chart.target, ∀ u v : X,
      chartTensorField B.chart H x u v =
        c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
          (ρ_cut : ℝ) (siteOffset (d : ℝ) x center) u v := by
  intro U B H
  have hChartAtlas : B.chart ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart s) _ _
  have hReSm : ContMDiff IM IY ∞ (c • B.onManifold B.nativeReal) :=
    (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B.real_spec.1
  have hImSm : ContMDiff IM IY ∞ (c • B.onManifold B.nativeImag) :=
    (show ContDiff ℝ ∞ (fun v : Y => c • v) from contDiff_id.const_smul c).contMDiff.comp B.imag_spec.1
  have hSupp : closure {x : M | H x ≠ 0} ⊆ B.chart.symm '' B.body := by
    refine closure_minimal ?_ B.closedBody
    intro x hx
    by_contra hNot
    apply hx
    have hReOff : x ∉ tsupport (B.onManifold B.nativeReal) := fun h => hNot (B.real_spec.2.1 h)
    have hImOff : x ∉ tsupport (B.onManifold B.nativeImag) := fun h => hNot (B.imag_spec.2.1 h)
    have hReZ : (c • B.onManifold B.nativeReal) =ᶠ[𝓝 x] (fun _ : M => (0 : Y)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hReOff] with y hy
      simp [hy]
    have hImZ : (c • B.onManifold B.nativeImag) =ᶠ[𝓝 x] (fun _ : M => (0 : Y)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hImOff] with y hy
      simp [hy]
    ext v₁ v₂
    change (1 / 2 : ℝ) *
        (inner ℝ (mfderiv IM IY (c • B.onManifold B.nativeReal) x v₁)
                 (mfderiv IM IY (c • B.onManifold B.nativeReal) x v₂) +
         inner ℝ (mfderiv IM IY (c • B.onManifold B.nativeImag) x v₁)
                 (mfderiv IM IY (c • B.onManifold B.nativeImag) x v₂)) = 0
    rw [hReZ.mfderiv_eq, hImZ.mfderiv_eq]
    simp
  have hFields := growingPrimary_material_fields (U.mark m) χ compactχ smoothχ coord (fun _ => 0) powers
    site s center d ρ_cut target window
  have hEval (x : X) (hx : x ∈ B.chart.target) (u v : X) :
      chartTensorField B.chart H x u v =
        c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
          (ρ_cut : ℝ) (siteOffset (d : ℝ) x center) u v := by
    have hReEq : (c • B.onManifold B.nativeReal) ∘ (B.chart.symm : X → M) =ᶠ[𝓝 x] (c • B.nativeReal) := by
      filter_upwards [B.real_spec.2.2 x hx] with y hy
      change c • B.onManifold B.nativeReal (B.chart.symm y) = c • B.nativeReal y
      rw [hy]
    have hImEq : (c • B.onManifold B.nativeImag) ∘ (B.chart.symm : X → M) =ᶠ[𝓝 x] (c • B.nativeImag) := by
      filter_upwards [B.imag_spec.2.2 x hx] with y hy
      change c • B.onManifold B.nativeImag (B.chart.symm y) = c • B.nativeImag y
      rw [hy]
    have hVRe (w : X) :
        actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x w) =
          c • fderiv ℝ B.nativeReal x w := by
      rw [← fderiv_chart_repr_apply _ B.chart hChartAtlas hx (hReSm.contMDiffAt.mdifferentiableAt (by simp)),
        hReEq.fderiv_eq, fderiv_const_smul (B.native_regular.1.contDiffAt.differentiableAt (by simp))]
      rfl
    have hVIm (w : X) :
        actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x w) =
          c • fderiv ℝ B.nativeImag x w := by
      rw [← fderiv_chart_repr_apply _ B.chart hChartAtlas hx (hImSm.contMDiffAt.mdifferentiableAt (by simp)),
        hImEq.fderiv_eq, fderiv_const_smul (B.native_regular.2.contDiffAt.differentiableAt (by simp))]
      rfl
    change (1 / 2 : ℝ) *
        (inner ℝ (actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x u))
                 (actualVelocity (I := IM) (c • B.onManifold B.nativeReal) (B.chart.symm x) (inverseChartTangent B.chart x v)) +
         inner ℝ (actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x u))
                 (actualVelocity (I := IM) (c • B.onManifold B.nativeImag) (B.chart.symm x) (inverseChartTangent B.chart x v))) = _
    rw [hVRe u, hVRe v, hVIm u, hVIm v, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    let y := siteOffset (d : ℝ) x center
    have hxEq : center + (d : ℝ) • y = x := by
      dsimp only [y, siteOffset]
      rw [smul_smul, mul_inv_cancel₀ d.property.ne', one_smul, add_sub_cancel]
    have hHerm := GaussianPrimary.actual_hermitian B.frequency B.realShape B.imagShape
      d.property.ne' center y u v
      (B.smooth_shapes.1.contDiffAt.differentiableAt (by simp))
      (B.smooth_shapes.2.contDiffAt.differentiableAt (by simp))
    dsimp only at hHerm
    rw [hxEq] at hHerm
    have hPull : (1 / 2 : ℝ) * (c * (c * inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v)) +
        c * (c * inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))) =
        c ^ 2 * ((1 / 2 : ℝ) * (inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v) +
          inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))) := by ring
    rw [hPull, show B.nativeReal = GaussianPrimary.realPosition B.frequency B.realShape B.imagShape center (d : ℝ) from rfl,
      show B.nativeImag = GaussianPrimary.imagPosition B.frequency B.realShape B.imagShape center (d : ℝ) from rfl,
      hHerm]
    unfold PolynomialMark.cutSlot
    have hBfreq : B.frequency = (markParamToPolynomialMark m).frequency := rfl
    rw [hmWt, one_mul, hmW, hBfreq, show B.realShape = _ from hFields.1, show B.imagShape = _ from hFields.2]
    rfl
  have hSm : ContDiffOn ℝ ∞ (chartTensorField B.chart H) B.chart.target := by
    let F_sm : X → ChartForm X := fun x =>
      matToBilin n (WithLp.toLp 2 (fun q : Fin n × Fin n =>
        c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
          (ρ_cut : ℝ) (siteOffset (d : ℝ) x center)
          (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)))
    have hFsm : ContDiff ℝ ∞ F_sm := by
      have hSlotSm (q : Fin n × Fin n) : ContDiff ℝ ∞ (fun x : X =>
          c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
            (ρ_cut : ℝ) (siteOffset (d : ℝ) x center)
            (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)) := by
        have hCut := PolynomialMark.cutSlot_joint (fun _ : Unit => markParamToPolynomialMark m)
          ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
            fun _ => contDiff_const, fun _ => contDiff_const⟩
          χ smoothχ coord (fun _ => 0) powers (fun _ => (ρ_cut : ℝ)) contDiff_const
          (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)
        have hOff : ContDiff ℝ ∞ (fun x : X => ((), siteOffset (d : ℝ) x center)) :=
          contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul _)
        exact contDiff_const.mul (hCut.comp hOff)
      have hVecSm : ContDiff ℝ ∞ (fun x : X => WithLp.toLp 2 (fun q : Fin n × Fin n =>
          c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
            (ρ_cut : ℝ) (siteOffset (d : ℝ) x center)
            (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2))) := by
        let basisQ := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
        have hSumEq : (fun x : X => WithLp.toLp 2 (fun q : Fin n × Fin n =>
            c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
              (ρ_cut : ℝ) (siteOffset (d : ℝ) x center)
              (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2))) =
            fun x => ∑ q : Fin n × Fin n,
              (c ^ 2 * (markParamToPolynomialMark m).cutSlot χ coord (fun _ => 0) powers
                (ρ_cut : ℝ) (siteOffset (d : ℝ) x center)
                (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)) • basisQ q := by
          funext x
          simpa only [EuclideanSpace.basisFun_repr] using (basisQ.sum_repr _).symm
        rw [hSumEq]
        exact ContDiff.sum fun q _ => (hSlotSm q).smul contDiff_const
      exact (matToBilin n).contDiff.comp hVecSm
    refine hFsm.contDiffOn.congr fun x hx => ?_
    rw [← matToBilin_bilinToMat (chartTensorField B.chart H x)]
    congr 1
    ext q
    exact hEval x hx (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)
  exact ⟨hSupp, hSm, hEval⟩

end SingleLetterFormalMean

/-! ## Section 2: Multi-Chart Tensor Lift, Overlap `WeightedJetBound` & `QuarticComponentJet` -/

section TensorOverlapAndLift

variable {n : ℕ} {M «ι» : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [Fintype «ι»]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, X)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Operator norm bound `‖matToBilin n‖ ≤ 1` via Cauchy–Schwarz on `Fin n × Fin n`. -/
theorem matToBilin_opNorm_le_one (n : ℕ) : ‖matToBilin n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg u)) fun v => ?_
  rw [Real.norm_eq_abs, matToBilin_apply]
  let uv : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (fun q : Fin n × Fin n => u q.1 * v q.2)
  have hInner : ∑ i : Fin n, ∑ j : Fin n, M (i, j) * u i * v j = inner ℝ M uv := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Real.inner_apply, uv, WithLp.ofLp_toLp]; ring
  have huvNorm : ‖uv‖ = ‖u‖ * ‖v‖ := by
    have hSq : ‖uv‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [uv, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg uv, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  rw [hInner]
  exact (abs_real_inner_le_norm M uv).trans_eq (by rw [huvNorm])

/-- Convert basis-entrywise `(i, j : Fin n)` scalar `WeightedJetBound`s into a `ChartForm X`
`WeightedJetBound` with explicit factor `(n : ℝ) ^ 2`! -/
theorem chartForm_weightedJetBound_of_basis_entries {J : ℕ} {w : Pos} {O : Set X} (opO : IsOpen O)
    {W : X → ChartForm X} (hWsm : ContDiffOn ℝ ∞ W O) {B : ℝ} (hB : 0 ≤ B)
    (hEntries : ∀ i j : Fin n,
      WeightedJetBound J w O (fun x => W x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) B) :
    WeightedJetBound J w O W ((n : ℝ) ^ 2 * B) := by
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  let eqb := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
  have hDecomp : W = fun x => ∑ q : Fin n × Fin n,
      (W x (eb q.1) (eb q.2)) • matToBilin n (eqb q) := by
    funext x
    have hRep : bilinToMat (W x) = ∑ q : Fin n × Fin n, (W x (eb q.1) (eb q.2)) • eqb q := by
      simpa only [eqb, EuclideanSpace.basisFun_repr, bilinToMat, WithLp.ofLp_toLp] using
        (eqb.sum_repr (bilinToMat (W x))).symm
    conv_lhs => rw [← matToBilin_bilinToMat (W x), hRep, map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _
  have hFormSm (q : Fin n × Fin n) : ContDiffOn ℝ ∞ (fun x => W x (eb q.1) (eb q.2)) O :=
    ((hWsm.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hTerm (q : Fin n × Fin n) :
      ForcingJet J w O O (fun x => (W x (eb q.1) (eb q.2)) • matToBilin n (eqb q)) B := by
    let Lq : ℝ →L[ℝ] ChartForm X := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (matToBilin n (eqb q))
    have hLqNorm : ‖Lq‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
      change ‖t • matToBilin n (eqb q)‖ ≤ 1 * ‖t‖
      rw [norm_smul, one_mul]
      have h1 : ‖matToBilin n (eqb q)‖ ≤ 1 := by
        calc
          ‖matToBilin n (eqb q)‖ ≤ ‖matToBilin n‖ * ‖eqb q‖ := (matToBilin n).le_opNorm _
          _ ≤ 1 * 1 := by
            rw [eqb.norm_eq_one q]
            exact mul_le_mul_of_nonneg_right (matToBilin_opNorm_le_one n) zero_le_one
          _ = 1 := one_mul 1
      calc
        ‖t‖ * ‖matToBilin n (eqb q)‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg t)
        _ = ‖t‖ := mul_one _
    have hBase : ForcingJet J w O O (fun x => W x (eb q.1) (eb q.2)) B :=
      ⟨hFormSm q, (hFormSm q).of_le (by simp), hEntries q.1 q.2⟩
    have hLin := ForcingJet.linear opO Subset.rfl Lq hBase
    exact hLin.increase (by
      calc
        ‖Lq‖ * B ≤ 1 * B := mul_le_mul_of_nonneg_right hLqNorm hB
        _ = B := one_mul B)
  have hSum := ForcingJet.sum opO Subset.rfl (Finset.univ : Finset (Fin n × Fin n))
    (fun q x => (W x (eb q.1) (eb q.2)) • matToBilin n (eqb q)) (fun _ => B) (fun q _ => hTerm q)
  have hSumEq : ∑ _q : Fin n × Fin n, B = (n : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; ring
  rw [hSumEq] at hSum
  have hFunEq : (fun x => ∑ q : Fin n × Fin n, (W x (eb q.1) (eb q.2)) • matToBilin n (eqb q)) = W :=
    hDecomp.symm
  rw [hFunEq] at hSum
  exact hSum.budget.2

/-- Lift a smooth chart-local `ChartForm X` supported inside `site.window s` into a global smooth
`TensorSection` agreeing identically with `W` on `(site.chart s).target`! -/
def room_chartForm_lift_tensorSection
    (e : OpenPartialHomeomorph M X) (W : X → ChartForm X) : Tensor :=
  fun x => (if x ∈ e.source then maximalTensorReconstruct e W x else 0).toLinearMap₁₂

theorem room_chartForm_lift_tensorSection_spec
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (W : X → ChartForm X) (hW : ContDiffOn ℝ ∞ W e.target)
    {Q : Set X} (hsW : tsupport W ⊆ Q) (hbuf : closure (e.symm '' Q) ⊆ e.source) :
    let T := room_chartForm_lift_tensorSection e W
    closure {x : M | T x ≠ 0} ⊆ closure (e.symm '' Q) ∧
    ContDiffOn ℝ ∞ (chartTensorField e T) e.target ∧
    EqOn (chartTensorField e T) W e.target := by
  intro T
  obtain ⟨_, hClosed, _, hRead⟩ := chartSourceTensor_contMDiff_of_support_buffer e he W hW hsW hbuf
  have hNeq : {x : M | T x ≠ 0} ⊆ {x : M | (if x ∈ e.source then maximalTensorReconstruct e W x else 0) ≠ 0} := by
    intro x hx hZero
    apply hx
    dsimp only [T, room_chartForm_lift_tensorSection]
    rw [hZero]
    rfl
  refine ⟨(closure_mono hNeq).trans hClosed, hW.congr hRead, hRead⟩

/-- **Pure Stage-A Multi-Chart Window-Supported `TensorSection` Overlap Price**:
Depends ONLY on `(site.atlas, site.center, site.scale, site.window, site.closed, site.inside, J)`
— ZERO dependence on the tensor `T`, width `δ`, or bound `L`! -/
theorem exists_window_tensorSection_overlap_weightedJetBound
    (atlas : BufferedScalarAtlas «ι» n M) (center : «ι» → X) (scale : Pos)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (nativeChart (atlas.chart i) (center i) scale).source) (J : ℕ) :
    ∃ C_ov : ℝ, 1 ≤ C_ov ∧
      ∀ (s b : «ι») (T : Tensor),
        let es := nativeChart (atlas.chart s) (center s) scale
        let eb := nativeChart (atlas.chart b) (center b) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.cutoff b) (center b) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ window s →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L : ℝ),
          WeightedJetBound J δ es.target (chartTensorField es T) L →
          WeightedJetBound J δ obsB (chartTensorField eb T) (C_ov * L) := by
  classical
  have hPair (p : «ι» × «ι») :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Tensor),
        let es := nativeChart (atlas.chart p.1) (center p.1) scale
        let eb := nativeChart (atlas.chart p.2) (center p.2) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.cutoff p.2) (center p.2) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ window p.1 →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L : ℝ),
          WeightedJetBound J δ es.target (chartTensorField es T) L →
          WeightedJetBound J δ obsB (chartTensorField eb T) (C * L) := by
    let es := nativeChart (atlas.chart p.1) (center p.1) scale
    let eb := nativeChart (atlas.chart p.2) (center p.2) scale
    let obsB := tsupport (nativeOuterCutoff (atlas.cutoff p.2) (center p.2) scale)
    have hes : es ∈ IsManifold.maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (atlas.smoothChart p.1) _ _
    have heb : eb ∈ IsManifold.maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (atlas.smoothChart p.2) _ _
    have hObsTgt : obsB ⊆ eb.target := fun z hz =>
      nativeOuterCutoff_support_in_chart (atlas.supportCutoff p.2) (center p.2) scale hz
    have hObsComp : IsCompact obsB :=
      nativeOuterCutoff_hasCompactSupport (atlas.compactCutoff p.2) (center p.2) scale
    let K_ov : Set X := obsB ∩ eb.symm ⁻¹' (window p.1)
    have hKovComp : IsCompact K_ov := by
      have hClosedPre : IsClosed (Subtype.val ⁻¹' (eb.symm ⁻¹' window p.1) : Set obsB) :=
        (closed p.1).preimage (eb.symm.continuousOn.mono hObsTgt).restrict
      rw [← isCompact_iff_isCompact_univ] at hObsComp
      have hSubComp : IsCompact {x : obsB | eb.symm x.val ∈ window p.1} :=
        hClosedPre.isCompact
      have hImg : Subtype.val '' {x : obsB | eb.symm x.val ∈ window p.1} = K_ov := by
        ext z
        simp only [mem_image, mem_setOf_eq, Subtype.exists, exists_and_right, exists_eq_right, K_ov,
          mem_inter_iff, mem_preimage]
      rw [← hImg]
      exact hSubComp.image continuous_subtype_val
    have hKovSub : K_ov ⊆ eb.target ∩ eb.symm ⁻¹' es.source := fun z hz =>
      ⟨hObsTgt hz.1, inside p.1 hz.2⟩
    obtain ⟨C, hC1, hOv⟩ := exists_chartTensorField_overlap_weightedJetBound es eb hes heb K_ov hKovComp hKovSub J
    refine ⟨C, hC1, fun T hSm hSupp δ hδ1 L hJet => ?_⟩
    have hOnK := hOv T hSm δ hδ1 L hJet
    refine ⟨mul_nonneg (zero_le_one.trans hC1) hJet.1, fun j hj z hz => ?_⟩
    by_cases hzIn : eb.symm z ∈ window p.1
    · exact hOnK.2 j hj z ⟨hz, hzIn⟩
    · have hzNot : eb.symm z ∉ closure {x : M | T x ≠ 0} := fun h => hzIn (hSupp h)
      have hZeroC : chartTensorField eb T =ᶠ[𝓝 z] (fun _ : X => (0 : ChartForm X)) := by
        have hContAt : ContinuousAt (eb.symm : X → M) z :=
          eb.symm.continuousOn.continuousAt (eb.open_target.mem_nhds (hObsTgt hz))
        filter_upwards [hContAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hzNot)] with y hy
        have hTy : T (eb.symm y) = 0 := by
          by_contra hn
          exact hy (subset_closure hn)
        ext u v
        change T (eb.symm y) (inverseChartTangent eb y u) (inverseChartTangent eb y v) = 0
        rw [hTy]; rfl
      rw [(hZeroC.iteratedFDeriv ℝ j).eq_of_nhds]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero]
        exact mul_nonneg (zero_le_one.trans hC1) hJet.1
      · rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg (zero_le_one.trans hC1) hJet.1
  choose C_p hC1 hCspec using hPair
  let C_ov : ℝ := 1 + ∑ p : «ι» × «ι», C_p p
  have hCov1 : 1 ≤ C_ov := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => zero_le_one.trans (hC1 p))
  refine ⟨C_ov, hCov1, fun s b T hSm hSupp δ hδ1 L hJet => ?_⟩
  have h1 := hCspec (s, b) T hSm hSupp δ hδ1 L hJet
  have hLe : C_p (s, b) ≤ C_ov :=
    (Finset.single_le_sum (fun p _ => zero_le_one.trans (hC1 p)) (Finset.mem_univ (s, b))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨mul_nonneg (zero_le_one.trans hCov1) hJet.1, fun j hj z hz => ?_⟩
  exact (h1.2 j hj z hz).trans (mul_le_mul_of_nonneg_right hLe hJet.1)

/-- Convert an observer-chart `WeightedJetBound` on `chartTensorField e T` directly into a
`QuarticComponentJet` for `quarticPacketComponent e u v T` at any `δ ≤ w`! -/
def weightedJetBound_chartTensorField_to_quarticComponentJet
    (e : OpenPartialHomeomorph M X) (T : Tensor) {m : ℕ} {w : Pos} {O : Set X} {L : ℝ}
    (hSm : ContDiffOn ℝ ∞ (chartTensorField e T) e.target)
    (hJet : WeightedJetBound m w O (chartTensorField e T) L)
    {z : X} (hzO : z ∈ O) (hzTgt : z ∈ e.target)
    {k : ℕ} (hk : k ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδw : δ ≤ (w : ℝ)) (u v : X) :
    QuarticComponentJet (fun y => quarticPacketComponent e u v T y) z k δ (L * (‖u‖ * ‖v‖)) := by
  let ev : ChartForm X →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) u)
  have hEvNorm : ‖ev‖ ≤ ‖u‖ * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) fun B => ?_
    change ‖B u v‖ ≤ ‖u‖ * ‖v‖ * ‖B‖
    calc
      ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := (B u).le_opNorm v
      _ ≤ (‖B‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v)
      _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring
  have hEq : (fun y => quarticPacketComponent e u v T y) = fun y => ev (chartTensorField e T y) := rfl
  have hLin := ForcingJet.linear e.open_target (singleton_subset_iff.mpr hzTgt) ev
    (⟨hSm, hSm.of_le (by simp), hJet.1, fun j hj y hy => by
      rcases mem_singleton_iff.mp hy with rfl
      exact hJet.2 j hj y hzO⟩ : ForcingJet m w e.target {z} (chartTensorField e T) L)
  refine
    { window := e.target
      isOpen := e.open_target
      mem := hzTgt
      reg := (hLin.smooth.contDiffAt (e.open_target.mem_nhds hzTgt)).of_le (by simp) |>.contDiffWithinAt
      bound := ?_ }
  rw [iteratedFDerivWithin_of_isOpen k e.open_target hzTgt, hEq]
  have hBd := hLin.budget.2.2 k hk z (mem_singleton z)
  have hPow : δ ^ k ≤ (w : ℝ) ^ k := pow_le_pow_left₀ hδ0 hδw k
  calc
    δ ^ k * ‖iteratedFDeriv ℝ k (fun y => ev (chartTensorField e T y)) z‖
        ≤ (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y => ev (chartTensorField e T y)) z‖ :=
          mul_le_mul_of_nonneg_right hPow (norm_nonneg _)
    _ ≤ ‖ev‖ * L := hBd
    _ ≤ (‖u‖ * ‖v‖) * L := mul_le_mul_of_nonneg_right hEvNorm hJet.1
    _ = L * (‖u‖ * ‖v‖) := mul_comm _ _

end TensorOverlapAndLift

/-! ## Section 3: Pure Stage-A Band-0 & Band-1 Transport Primary Prices & Arbitrary-`(N, P)` Attenuation -/

section TransportPrimaryBand

variable {n : ℕ} {M «ι» : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem nativePacketBound_scale {e : OpenPartialHomeomorph M X} {z : X} {g : ℕ} {δ B : ℝ}
    {f : M → Y} (hSm : ContMDiff IM IY ∞ f) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (hz : z ∈ e.target) (hBd : NativePacketBound e z g δ f B) (c : ℝ) :
    NativePacketBound e z g δ (c • f) (|c| * B) := by
  refine ⟨?_, ?_⟩
  · change ‖c • f (e.symm z)‖ ≤ |c| * B
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hBd.1 (abs_nonneg c)
  · intro j hj
    have hAt : ContDiffAt ℝ (j + 1) (f ∘ (e.symm : X → M)) z :=
      ((hSm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
        (e.open_target.mem_nhds hz)).of_le (by simp)
    have hEq : (c • f) ∘ (e.symm : X → M) = fun x => c • (f ∘ (e.symm : X → M)) x := rfl
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) ((c • f) ∘ (e.symm : X → M)) e.target z‖ ≤ |c| * B
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz, hEq,
      iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_eq_abs]
    have hjB := hBd.2 j hj
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target hz] at hjB
    calc
      δ ^ j * (|c| * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖)
          = |c| * (δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : X → M)) z‖) := by ring
      _ ≤ |c| * B := mul_le_mul_of_nonneg_left hjB (abs_nonneg c)

private def quarticComponentJet_scale_linearStrain {site : MixedPhysicalSite Reg «ι» n M}
    {f : M → Y} (hSm : ContMDiff IM IY ∞ f) (c : ℝ) {b : «ι»} {z : X} {k : ℕ} {fee : ℝ} {u v : X}
    (hJet : QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference f) y)
      z k site.δ fee) :
    QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference (c • f)) y)
      z k site.δ (|c| * fee) := by
  have hLin : ∀ y, quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference (c • f)) y =
      c * quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y := by
    intro y
    change site.σ⁻¹ *
        (inner ℝ (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) (c • f) ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v)) +
         inner ℝ (actualVelocity (I := IM) (c • f) ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v))) =
      c * (site.σ⁻¹ *
        (inner ℝ (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) f ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v)) +
         inner ℝ (actualVelocity (I := IM) f ((site.chart b).symm y) (inverseChartTangent (site.chart b) y u))
                 (actualVelocity (I := IM) site.reference ((site.chart b).symm y) (inverseChartTangent (site.chart b) y v))))
    have vel : actualVelocity (I := IM) (c • f) ((site.chart b).symm y) =
        c • actualVelocity (I := IM) f ((site.chart b).symm y) :=
      ambientDerivative_const_rescale f hSm c ((site.chart b).symm y)
    rw [vel]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  refine
    { window := hJet.window
      isOpen := hJet.isOpen
      mem := hJet.mem
      reg := (hJet.reg.const_smul c).congr (fun y _ => hLin y) (hLin z)
      bound := ?_ }
  rw [iteratedFDerivWithin_of_isOpen k hJet.isOpen hJet.mem]
  have hAt : ContDiffAt ℝ k (fun y => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference f) y) z :=
    hJet.reg.contDiffAt (hJet.isOpen.mem_nhds hJet.mem)
  have hFun : (fun y => quarticPacketComponent (site.chart b) u v
      (linearStrain (I := IM) site.σ site.reference (c • f)) y) =
      fun y => c • quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y := funext hLin
  rw [hFun, iteratedFDeriv_const_smul_apply' hAt, norm_smul, Real.norm_eq_abs]
  have hB := hJet.bound
  rw [iteratedFDerivWithin_of_isOpen k hJet.isOpen hJet.mem] at hB
  calc
    site.δ ^ k * (|c| * ‖iteratedFDeriv ℝ k (fun y => quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference f) y) z‖)
        = |c| * (site.δ ^ k * ‖iteratedFDeriv ℝ k (fun y => quarticPacketComponent (site.chart b) u v
            (linearStrain (I := IM) site.σ site.reference f) y) z‖) := by ring
    _ ≤ |c| * fee := mul_le_mul_of_nonneg_left hB (abs_nonneg c)

/-- **Unified Band-0 & Band-1 Transport Primary Stage-0 Prices**:
Delivers BOTH Band-0 `QuarticWeightPrices 0 0 ... 1 1` AND Band-1 `Stage0MarginPrices ... 1 1 (1 / 80)`
simultaneously for any `univGrowingMenu`-based single-letter primary `W`! -/
theorem transport_primary_stage0_prices {J : Type*} [Fintype J] {stage : ℕ}
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (hMξ : 0 ≤ M_ξ)
    (site : MixedPhysicalSite Reg «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (W : Weight) (hMean : W.weight.mean = 0) (hWaveNe : ∀ a, W.weight.wavelength a ≠ 0)
    (m : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (src : Fin W.weight.count → «ι»)
    (markP : Fin W.weight.count → MarkParam J n)
    (hMarkMem : ∀ a, markP a ∈ (univGrowingMenu J n χ compactχ smoothχ coord grade powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters)
    (ctr : Fin W.weight.count → X) (d : Fin W.weight.count → Pos)
    (hd1 : ∀ a, (d a : ℝ) ≤ 1) (hBand : ∀ a, site.δ ≤ (d a : ℝ) ^ 2)
    (fit : ∀ a, primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (ctr a) (d a) ⊆ (site.chart (src a)).target)
    (win : ∀ a, (site.chart (src a)).symm '' primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (ctr a) (d a) ⊆
      site.window (src a))
    (mag : Fin W.weight.count → ℝ)
    (hRealEq : ∀ a,
      let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let ρ : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive _⟩
      let B := U.material site (src a) (markP a) (ctr a) (d a) ρ (fit a) (win a)
      W.weight.realField a = mag a • B.onManifold B.nativeReal)
    (C_cov M_mag : ℝ) (hCcov : 0 ≤ C_cov) (hMmag : 0 ≤ M_mag)
    (hOcc : ∀ b z, z ∈ site.obs b →
      let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let ρ : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive _⟩
      let occ := Finset.univ.filter (fun a : Fin W.weight.count =>
        let B := U.material site (src a) (markP a) (ctr a) (d a) ρ (fit a) (win a)
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ C_cov * site.amplitude ^ (-(2 * (n : ℝ) * par.β)))
    (hMagBd : ∀ a, |mag a| ≤ M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2))
    (S_ord : ℕ) (buffer : Pos) (E_str : ℝ≥0)
    (hProj : ∀ a,
      let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let ρ : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive _⟩
      let B := U.material site (src a) (markP a) (ctr a) (d a) ρ (fit a) (win a)
      ∀ x ∈ B.body, ∀ u v : X,
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
          ForcingJet m ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ V {x}
            (B.spatialSite.sourceProjection site.reference site.σ u v)
            (((B.width : ℝ) ^ 2 * ((B.width : ℝ) / buffer) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖)))
    (hRatio : ∀ a, (d a : ℝ) ^ 2 * ((d a : ℝ) / buffer) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (hVelAbsorb :
      let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m + 2)
      let P_tr := packetTransitionPrice T (m + 2) * spatialPrimaryNativePrice (m + 2) M_ξ (U.positionPrice (m + 3))
      (C_cov * M_mag * P_tr) * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (hErrAbsorb :
      let Q_str := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m : ℝ) * (E_str : ℝ)
      (C_cov * M_mag * Q_str) * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    (∀ b z, z ∈ site.obs b →
      Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := IM) (M := M)) W.weight site.reference
        (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
    (∀ b z, z ∈ site.obs b →
      Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m
        site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) := by
  classical
  let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
  let ρ : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive _⟩
  let B_of := fun a => U.material site (src a) (markP a) (ctr a) (d a) ρ (fit a) (win a)
  let T_tr := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m + 2)
  let P_tr := packetTransitionPrice T_tr (m + 2) * spatialPrimaryNativePrice (m + 2) M_ξ (U.positionPrice (m + 3))
  have hPtrNN : 0 ≤ P_tr := by
    have hT0 : 0 ≤ T_tr := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m + 2)).1
    dsimp only [P_tr]; unfold packetTransitionPrice spatialPrimaryNativePrice; positivity
  let Q_str : ℝ := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m : ℝ) * (E_str : ℝ)
  have hQstrNN : 0 ≤ Q_str := mul_nonneg (gaussianProjectionFactor site.atlas site.window site.closed site.inside m).2 E_str.2
  have hBoth (b : «ι») (z : X) (hz : z ∈ site.obs b) :
      Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := IM) (M := M)) W.weight site.reference
        (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1) ∧
      Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m
        site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ)) := by
    let occ := Finset.univ.filter (fun a : Fin W.weight.count =>
      (site.chart b).symm z ∈ (B_of a).chart.symm '' (B_of a).body)
    let pPrice : Fin W.weight.count → ℝ := fun a => if a ∈ occ then |mag a| * P_tr else 0
    let ePrice : ℕ → Fin W.weight.count → ℝ := fun _ a =>
      if a ∈ occ then |mag a| * (Q_str * site.amplitude ^ (2 : ℝ)) else 0
    have hzTgt : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have hChartB : site.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _
    have hNat (a : Fin W.weight.count) :
        NativePacketBound (site.chart b) z (m + 2) site.δ (W.weight.realField a) (pPrice a) := by
      have hBase := (univGrowingMenu_observed_native_bound χ compactχ smoothχ coord grade powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd hMξ (m + 2) site (src a) (markP a) (hMarkMem a)
        (ctr a) (d a) (hd1 a) (hBand a) ν hν (fit a) (win a) b z hz).1
      have hSc := nativePacketBound_scale (B_of a).real_spec.1 hChartB hzTgt hBase (mag a)
      rw [hRealEq a]
      by_cases ha : a ∈ occ
      · have hMem : (site.chart b).symm z ∈ (B_of a).chart.symm '' (B_of a).body := (Finset.mem_filter.mp ha).2
        dsimp only [B_of, U, ρ] at hMem
        simp only [pPrice, ha, ↓reduceIte]
        simpa only [hMem, ↓reduceIte] using hSc
      · have hNot : (site.chart b).symm z ∉ (B_of a).chart.symm '' (B_of a).body := fun h =>
          ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        dsimp only [B_of, U, ρ] at hNot
        simp only [pPrice, ha, ↓reduceIte]
        simpa only [hNot, ↓reduceIte, mul_zero] using hSc
    have hVelSum : ∑ a : Fin W.weight.count, pPrice a ≤
        (C_cov * M_mag * P_tr) * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
      have hSumEq : ∑ a : Fin W.weight.count, pPrice a = ∑ a ∈ occ, |mag a| * P_tr := by
        dsimp only [pPrice]
        rw [← Finset.sum_filter]; congr 1; ext a; simp
      have hPow : site.amplitude ^ (-(2 * (n : ℝ) * par.β)) * site.amplitude ^ ((n : ℝ) * par.β / 2) =
          site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
        rw [← Real.rpow_add site.positive]; congr 1; ring
      rw [hSumEq]
      calc
        ∑ a ∈ occ, |mag a| * P_tr
            ≤ ∑ _a ∈ occ, (M_mag * site.amplitude ^ ((n : ℝ) * par.β / 2)) * P_tr :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hMagBd a) hPtrNN
        _ = (occ.card : ℝ) * ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (C_cov * site.amplitude ^ (-(2 * (n : ℝ) * par.β))) *
              ((M_mag * P_tr) * site.amplitude ^ ((n : ℝ) * par.β / 2)) :=
              mul_le_mul_of_nonneg_right (hOcc b z hz)
                (mul_nonneg (mul_nonneg hMmag hPtrNN) (Real.rpow_nonneg site.positive.le _))
        _ = (C_cov * M_mag * P_tr) *
              (site.amplitude ^ (-(2 * (n : ℝ) * par.β)) * site.amplitude ^ ((n : ℝ) * par.β / 2)) := by ring
        _ = (C_cov * M_mag * P_tr) * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) := by rw [hPow]
    have hStr (k : ℕ) (hk : k ≤ m) (a : Fin W.weight.count) (u v : X) :
        Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) u v
          (linearStrain (I := IM) site.σ site.reference (W.weight.realField a)) y)
          z k site.δ (ePrice k a * (‖u‖ * ‖v‖))) := by
      obtain ⟨hBase⟩ := universal_transport_linearStrain_jet site (B_of a) m S_ord buffer E_str
        (hProj a) (hRatio a) b z hz k hk u v
      have hSc := quarticComponentJet_scale_linearStrain (B_of a).real_spec.1 (mag a) hBase
      rw [hRealEq a]
      refine ⟨?_⟩
      by_cases ha : a ∈ occ
      · have hMem : (site.chart b).symm z ∈ (B_of a).chart.symm '' (B_of a).body := (Finset.mem_filter.mp ha).2
        simp only [ePrice, ha, ↓reduceIte]
        have hEq : |mag a| * ((gaussianProjectionFactor site.atlas site.window site.closed site.inside m : ℝ) *
            (E_str : ℝ) * site.amplitude ^ (2 : ℝ) * (‖u‖ * ‖v‖)) =
            |mag a| * (Q_str * site.amplitude ^ (2 : ℝ)) * (‖u‖ * ‖v‖) := by
          dsimp only [Q_str]; ring
        simpa only [hMem, ↓reduceIte, hEq] using hSc
      · have hNot : (site.chart b).symm z ∉ (B_of a).chart.symm '' (B_of a).body := fun h =>
          ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        simp only [ePrice, ha, ↓reduceIte]
        simpa only [hNot, ↓reduceIte, zero_mul, mul_zero] using hSc
    have hErrSum (k : ℕ) (_ : k ≤ m) : ∑ a : Fin W.weight.count, ePrice k a ≤
        (C_cov * M_mag * Q_str) * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) :=
      transport_active_strain_sum_of_mode_bound par site.positive hMmag hQstrNN occ (hOcc b z hz)
        (fun a => |mag a|) hMagBd
    exact ⟨⟨transport_quarticWeightPrices_stage0 site par W.weight m b z hMean hWaveNe
        pPrice hNat (C_cov * M_mag * P_tr) hVelSum hVelAbsorb ePrice hStr
        (C_cov * M_mag * Q_str) hErrSum hErrAbsorb⟩,
      ⟨transport_stage0MarginPrices site par W.weight m b z hMean hWaveNe
        pPrice hNat (C_cov * M_mag * P_tr) hVelSum hVelAbsorb ePrice hStr
        (C_cov * M_mag * Q_str) hErrSum hErrAbsorb⟩⟩
  exact ⟨fun b z hz => (hBoth b z hz).1, fun b z hz => (hBoth b z hz).2⟩

/-- **Unified Arbitrary-`(N, P_mom)` `LetterAttenuatedVelocityWindow` for `univGrowingMenu` Primaries**:
Chains `univGrowingMenu_attenuated_native_velocity` + `primary_attenuated_observed_velocity_of_native_jets`
directly into `LetterAttenuatedVelocityWindow` at ANY `(N, P_mom)` with ZERO `h^(-2*n*β)` blowup! -/
theorem transport_primary_letterAttenuatedVelocityWindow {J : Type*} [Fintype J]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (hMξ : 0 ≤ M_ξ)
    (N P_mom : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ∃ C_att_u : ℝ, 0 < C_att_u ∧
      ∀ (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
        (W : Weight) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
        (hMean : W.weight.mean = 0) (hImag : ∀ a, ContMDiff IM IY ∞ (W.weight.imagField a))
        (keyOf : Fin W.weight.count → Reg) (hInj : Function.Injective keyOf)
        (hLab : ∀ a, W.label a = Finsupp.single (keyOf a) 1)
        (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
        (d : Pos) (hd1 : (d : ℝ) ≤ 1) (ρ_cut : Pos) (hρ1 : (ρ_cut : ℝ) ≤ 1)
        (markP : Fin W.weight.count → MarkParam J n) (hMarkMem : ∀ a, markP a ∈ U.parameters)
        (fit : ∀ a, primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (keyCenter (keyOf a)) d ⊆
          (site.chart (cover.source a)).target)
        (win : ∀ a, (site.chart (cover.source a)).symm ''
          primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (keyCenter (keyOf a)) d ⊆
          site.window (cover.source a))
        (mag : Fin W.weight.count → ℝ) (M_mag : ℝ) (hMmag : 0 ≤ M_mag) (hMagBd : ∀ a, |mag a| ≤ M_mag)
        (hMeta : ∀ a,
          let B := U.material site (cover.source a) (markP a) (keyCenter (keyOf a)) d ρ_cut (fit a) (win a)
          keyOwner (keyOf a) = cover.source a ∧
          keyScale (keyOf a) = d ∧
          wave (keyOf a) = (d : ℝ) ^ 2 ∧
          cover.body a ⊆ B.body ∧
          ∃ Ω : Set X, IsOpen Ω ∧ B.body ⊆ Ω ∧ Ω ⊆ B.chart.target ∧
            EqOn (phase (keyOf a) ∘ ((site.chart (cover.source a)).symm : X → M))
              (GaussianPrimary.phase (U.mark (markP a)).frequency (keyCenter (keyOf a))) Ω ∧
            EqOn (W.weight.realField a ∘ (B.chart.symm : X → M))
              (mag a • (B.onManifold B.nativeReal ∘ (B.chart.symm : X → M))) Ω ∧
            EqOn (W.weight.imagField a ∘ (B.chart.symm : X → M))
              (mag a • (B.onManifold B.nativeImag ∘ (B.chart.symm : X → M))) Ω)
        (rate_target : ForcingSeedRate) (τ : ℝ) (C_att : ℝ)
        (hRateCoeff :
          let chart := returnedVelocityChartPrice
            (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N
          let unitVal := M_mag * C_att_u * (1 + (2 : ℝ) ^ N * M_ξ)
          (cover.countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ))
        (hRateLoss : (cover.loss : ℝ) ≤ (rate_target.loss : ℝ) * τ)
        (hAttLe :
          let chart := returnedVelocityChartPrice
            (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N
          let unitVal := M_mag * C_att_u * (1 + (2 : ℝ) ^ N * M_ξ)
          (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ)),
        ∀ (key : Reg) (b : «ι») (z : X), z ∈ site.obs b →
          LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W b N P_mom d
            rate_target τ 0 keyOwner keyCenter keyScale key C_att z := by
  intro U
  obtain ⟨C_att_u, hCpos, hNat⟩ := univGrowingMenu_attenuated_native_velocity (M := M) («ι» := «ι»)
    χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd N P_mom
  refine ⟨C_att_u, hCpos, ?_⟩
  intro site phase wave W cover hMean hImag keyOf hInj hLab keyOwner keyCenter keyScale
    d hd1 ρ_cut hρ1 markP hMarkMem fit win mag M_mag hMmag hMagBd hMeta rate_target τ C_att
    hRateCoeff hRateLoss hAttLe key b z hz
  let Lₚ := site.withMaterialPhases phase wave
  let chart : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N
  let unitVal : ℝ := M_mag * C_att_u * (1 + (2 : ℝ) ^ N * M_ξ)
  have hUnitNN : 0 ≤ unitVal := by dsimp only [unitVal]; positivity
  let unitCost : ℝ≥0 := ⟨unitVal, hUnitNN⟩
  let countRate : ForcingSeedRate := ⟨cover.countRate, rate_target.loss⟩
  have hInWin (a : Fin W.weight.count) :
      (Lₚ.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a) :=
    (Set.image_mono (hMeta a).2.2.2.1).trans (win a)
  have hNative (a : Fin W.weight.count) (p : X) (hp : p ∈ cover.body a) :
      let e := Lₚ.chart (cover.source a)
      let T := WeightCarrierTable.integer W.weight W.label (Lₚ.phase (cover.source a)) (Lₚ.wavelength (cover.source a))
      let c := site.amplitude ^ (-(0 : ℝ≥0) * τ) * (unitCost : ℝ) /
        (1 + dist p (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P_mom
      ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ O ⊆ e.target ∧
        ForcingJet N d O {p} (fun y => (fullIntegerVelocityOperators T e y (some a)).1) c ∧
        ForcingJet N d O {p} (fun y => (fullIntegerVelocityOperators T e y (some a)).2) c := by
    intro e T c
    have hm := hMeta a
    let B := U.material site (cover.source a) (markP a) (keyCenter (keyOf a)) d ρ_cut (fit a) (win a)
    have hpB : p ∈ B.body := hm.2.2.2.1 hp
    obtain ⟨Ω, opΩ, hBodyΩ, hΩTgt, hPhΩ, hReΩ, hImΩ⟩ := hm.2.2.2.2
    have hJets := hNat site (cover.source a) (markP a) (hMarkMem a) (keyCenter (keyOf a)) d ρ_cut hd1 hρ1
      (fit a) (win a) W.weight a (keyOf a) T (Lₚ.phase (cover.source a)) (Lₚ.wavelength (cover.source a))
      Ω opΩ hBodyΩ hΩTgt
      (by
        change materialIntegerPhase (W.label a) (Lₚ.phase (cover.source a)) (Lₚ.wavelength (cover.source a)) = _
        rw [hLab a])
      (hImag a) hm.2.2.1 hPhΩ (mag a) hReΩ hImΩ p hpB
    have hFreqLe : ‖(U.mark (markP a)).frequency‖ ≤ M_ξ := by
      change ‖InnerProductSpace.toDual ℝ X (markP a).1.2.2‖ ≤ M_ξ
      rw [LinearIsometryEquiv.norm_map]
      simpa only [mem_closedBall, dist_zero_right] using (hMarkMem a).1.2.2
    have hFeeLe : |mag a| * (C_att_u / (1 + dist p (keyCenter (keyOf a)) / (d : ℝ)) ^ P_mom) *
        (1 + (2 : ℝ) ^ N * ‖(U.mark (markP a)).frequency‖) ≤ c := by
      have hDenPos : 0 < (1 + dist p (keyCenter (keyOf a)) / (d : ℝ)) ^ P_mom := by positivity
      have hFac : 1 + (2 : ℝ) ^ N * ‖(U.mark (markP a)).frequency‖ ≤ 1 + (2 : ℝ) ^ N * M_ξ := by
        have h1 : (2 : ℝ) ^ N * ‖(U.mark (markP a)).frequency‖ ≤ (2 : ℝ) ^ N * M_ξ :=
          mul_le_mul_of_nonneg_left hFreqLe (by positivity)
        linarith only [h1]
      have hCeq : c = unitVal / (1 + dist p (keyCenter (keyOf a)) / (d : ℝ)) ^ P_mom := by
        dsimp only [c, unitCost]
        rw [hm.2.1]
        simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul]
      rw [hCeq]
      have hLhsEq : |mag a| * (C_att_u / (1 + dist p (keyCenter (keyOf a)) / (d : ℝ)) ^ P_mom) *
          (1 + (2 : ℝ) ^ N * ‖(U.mark (markP a)).frequency‖) =
          (|mag a| * C_att_u * (1 + (2 : ℝ) ^ N * ‖(U.mark (markP a)).frequency‖)) /
            (1 + dist p (keyCenter (keyOf a)) / (d : ℝ)) ^ P_mom := by ring
      rw [hLhsEq]
      refine div_le_div_of_nonneg_right ?_ hDenPos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hMagBd a) hCpos.le) hFac (by positivity) (by positivity)
    exact ⟨Ω, opΩ, hBodyΩ hpB, hΩTgt, hJets.1.increase hFeeLe, hJets.2.increase hFeeLe⟩
  obtain ⟨O, fees, opO, hzO, hOsub, hTab, hPays, hAtt⟩ :=
    primary_attenuated_observed_velocity_of_native_jets site phase wave W cover hMean keyOf hInj hLab
      keyOwner keyCenter keyScale (fun a => (hMeta a).1) hInWin N P_mom d hd1 τ
      countRate unitCost chart 0 le_rfl hRateLoss le_rfl hNative b z hz
  have hPaysTarget : rate_target.Pays Lₚ.amplitude Lₚ.δ τ 0 (∑ a, fees a) := by
    refine ⟨hPays.nonneg, hPays.bound.trans ?_⟩
    unfold ForcingSeedRate.value ForcingSeedRate.times
    simp only [countRate, add_zero, NNReal.coe_mul, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero,
      mul_one]
    exact mul_le_mul_of_nonneg_right hRateCoeff (Real.rpow_nonneg site.positive.le _)
  have hAttTarget : (keyAttenWeight Lₚ keyOwner keyCenter keyScale key ((Lₚ.chart b).symm z)) ^ P_mom *
      (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support), fees (some a)) ≤
      C_att * rate_target.value Lₚ.amplitude Lₚ.δ τ 0 := by
    have h1 := hAtt key
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, NNReal.coe_mul] at h1
    have hGe1 : 1 ≤ site.amplitude ^ (-(rate_target.loss : ℝ) * τ) := by
      have hExpNP : -(rate_target.loss : ℝ) * τ ≤ 0 := by
        have hLossNN : (0 : ℝ) ≤ (cover.loss : ℝ) := cover.loss.property
        linarith only [hRateLoss, hLossNN]
      rw [← Real.rpow_zero site.amplitude]
      exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small hExpNP
    have hRhs : C_att * rate_target.value Lₚ.amplitude Lₚ.δ τ 0 =
        (C_att * (rate_target.coefficient : ℝ)) * site.amplitude ^ (-(rate_target.loss : ℝ) * τ) := by
      unfold ForcingSeedRate.value
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
      ring
    rw [hRhs]
    refine h1.trans ?_
    calc
      (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ) := hAttLe
      _ = (C_att * (rate_target.coefficient : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (C_att * (rate_target.coefficient : ℝ)) * site.amplitude ^ (-(rate_target.loss : ℝ) * τ) :=
          mul_le_mul_of_nonneg_left hGe1 ((mul_nonneg chart.property hUnitNN).trans hAttLe)
  exact ⟨O, fees, opO, hzO, hOsub, hTab, hPaysTarget, hAttTarget⟩

end TransportPrimaryBand

/-! ## Section 4: General Multi-Step Room-Placed Normal Mean Jets (`hTotJet`, `hRoomJet`, `hMean0_hi`) -/

section GeneralPlacedMeans

variable {n : ℕ} {M «ι» : Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

private lemma iteratedFDeriv_finiteNormalMean_active_norm_le {count : ℕ}
    (means : Fin count → QuarticMeanField n M) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) :
    let active := Finset.univ.filter (fun u : Fin count => e.symm z ∈ tsupport (means u).field)
    ‖iteratedFDeriv ℝ m ((finiteNormalMean Finset.univ means).field ∘ (e.symm : X → M)) z‖ ≤
      ∑ u ∈ active, ‖iteratedFDeriv ℝ m ((means u).field ∘ (e.symm : X → M)) z‖ := by
  classical
  intro active
  have hFun : (finiteNormalMean Finset.univ means).field ∘ (e.symm : X → M) =
      fun x => ∑ u : Fin count, ((means u).field ∘ (e.symm : X → M)) x := by
    funext x
    exact Finset.sum_apply (e.symm x) Finset.univ (fun u => (means u).field)
  have hReg (u : Fin count) : ContDiffAt ℝ m ((means u).field ∘ (e.symm : X → M)) z := by
    have hSmooth : ContMDiffAt IM IY ∞ (means u).field (e.symm z) := (means u).smooth.contMDiffAt
    have hChart : ContMDiffAt IM IM ∞ (e.symm : X → M) z :=
      contMDiffAt_symm_of_mem_maximalAtlas he hz
    exact ((hSmooth.comp z hChart).contDiffAt).of_le (by simp)
  rw [hFun, iteratedFDeriv_fun_sum_apply (fun u _ => hReg u)]
  have hSumZero : ∑ u : Fin count, iteratedFDeriv ℝ m ((means u).field ∘ (e.symm : X → M)) z =
      ∑ u ∈ active, iteratedFDeriv ℝ m ((means u).field ∘ (e.symm : X → M)) z := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _)]
    intro u _ huNot
    have hOff : e.symm z ∉ tsupport (means u).field := fun h =>
      huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have hZero : (means u).field ∘ (e.symm : X → M) =ᶠ[𝓝 z] (fun _ : X => (0 : Y)) :=
      (notMem_tsupport_iff_eventuallyEq.mp hOff).comp_tendsto
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz))
    rw [(hZero.iteratedFDeriv ℝ m).eq_of_nhds]
    rcases eq_or_ne m 0 with rfl | hm0
    · ext; rfl
    · rw [iteratedFDeriv_const_of_ne hm0, Pi.zero_apply]
  rw [hSumZero]
  exact norm_sum_le active _

/-- **General Multi-Step Placed Normal Mean Jets (`hTotJet`, `hRoomJet`, `hMean0_hi`)**:
Works for ANY finite family `summands : Fin count → QuarticMeanField n M` realized from
`NormalMeanChart`s `D_at u` (e.g. `(K + 1) × |R_idx|` multi-step Neumann means!), delivering:
1. `hTotJet`: `WeightedJetBound (N_ord + 1) v (site.obs b)` on `(finiteNormalMean Finset.univ summands).field ∘ (live.chart b).symm`,
2. `hRoomJet`: active overlap `≤ overlap` AND `(v : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ...‖ ≤ B_room` for all `t ≤ N_ord`,
3. `hMean0_hi`: zero-loss `meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf` + `∀ k ≤ N_Y` derivative bound! -/
theorem placed_normalMeans_jets_and_hi
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {count : ℕ} (summands : Fin count → QuarticMeanField n M)
    (owner : Fin count → «ι») (rank : Fin count → ℕ)
    (D_at : ∀ u, NormalMeanChart S (rank u) site.G (site.chart (owner u)) site.slope)
    (inWin : ∀ u, (site.chart (owner u)).symm '' (D_at u).support ⊆ site.window (owner u))
    (supp : ∀ u, tsupport (summands u).field ⊆ (site.chart (owner u)).symm '' (D_at u).support)
    (ann : ∀ u z, z ∈ (D_at u).domain → ∀ q ∈ ((D_at u).row z).ker, (D_at u).forcing z q = 0)
    (germ : ∀ u z, z ∈ (D_at u).domain →
      (summands u).field ∘ ((site.chart (owner u)).symm : X → M) =ᶠ[𝓝 z] (D_at u).position)
    (N_ord N_Y : ℕ) (hNY : N_Y ≤ N_ord)
    (v : Pos) (hv1 : (v : ℝ) ≤ 1) (hWider : Real.sqrt site.δ ≤ (v : ℝ)) (hδ1 : site.δ ≤ 1)
    (cost : ∀ u, RealizedNormalMean.SourcePrices (D_at u) N_ord v)
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos) (hCostLe : ∀ u, (cost u).positionPrice (D_at u) ≤ B_pos)
    (overlap : ℕ)
    (hOverlap : ∀ x : M,
      (Finset.univ.filter (fun u : Fin count => x ∈ (site.chart (owner u)).symm '' (D_at u).support)).card ≤ overlap)
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hBought : (overlap : ℝ) * (normalMeanChartPrice site N_ord : ℝ) * B_pos ≤ (B_mean_hi : ℝ)) :
    let live := site.withMaterialPhases phase wave
    let B_room : ℝ := (normalMeanChartPrice site N_ord : ℝ) * B_pos
    let B_tot : ℝ := (overlap : ℝ) * B_room
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    (∀ b : «ι», WeightedJetBound (N_ord + 1) v (site.obs b)
      ((finiteNormalMean Finset.univ summands).field ∘ ((site.chart b).symm : X → M)) B_tot) ∧
    (∀ b : «ι», ∀ z ∈ site.obs b,
      let active := Finset.univ.filter (fun u : Fin count => (site.chart b).symm z ∈ tsupport (summands u).field)
      active.card ≤ overlap ∧
      ∀ u ∈ active, ∀ t ≤ N_ord,
        (v : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ B_room) ∧
    (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
      ∀ k ≤ N_Y, (v : ℝ) ^ k *
        ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ summands).field ∘
          ((live.chart b).symm : X → M)) z‖ ≤ mf) := by
  classical
  intro live B_room B_tot meanRate₀_hi
  have hTarEq : (normalMeanChartPrice live N_ord : ℝ) = (normalMeanChartPrice site N_ord : ℝ) := rfl
  have hTarGe1 : (1 : ℝ) ≤ (normalMeanChartPrice site N_ord : ℝ) := one_le_normalMeanChartPrice site N_ord
  have hBroomNN : 0 ≤ B_room := mul_nonneg (normalMeanChartPrice site N_ord).2 hBpos
  have hBtotNN : 0 ≤ B_tot := mul_nonneg (Nat.cast_nonneg overlap) hBroomNN
  have hPair (u : Fin count) :=
    RealizedNormalMean.placed_native_jets_on_samples (D_at u) Subset.rfl
      (cost u).row (cost u).positive (cost u).classBound (cost u).rowJets
      (cost u).forcingJets (cost u).frameJets (summands u) (ann u) (germ u)
  have hRoomDeriv (b : «ι») (z : X) (hz : z ∈ site.obs b) (u : Fin count) (t : ℕ) (ht : t ≤ N_ord) :
      (v : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ ≤
        B_room := by
    have hObs : (v : ℝ) ^ t * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ ≤
        (normalMeanChartPrice site N_ord : ℝ) * ((cost u).positionPrice (D_at u) / (v : ℝ)) := by
      simpa only [hTarEq] using placedNormalMean_observed live (owner u) (D_at u) (summands u) hv1 (inWin u) (supp u)
        (hPair u).2 b z hz t ht
    have hMul := mul_le_mul_of_nonneg_right hObs v.property.le
    have hLhs : (v : ℝ) ^ t * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ *
        (v : ℝ) =
        (v : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ := by
      rw [pow_succ]; ring
    have hRhs : (normalMeanChartPrice site N_ord : ℝ) * ((cost u).positionPrice (D_at u) / (v : ℝ)) * (v : ℝ) =
        (normalMeanChartPrice site N_ord : ℝ) * (cost u).positionPrice (D_at u) := by
      field_simp [v.property.ne']
    rw [hLhs, hRhs] at hMul
    exact hMul.trans (mul_le_mul_of_nonneg_left (hCostLe u) (normalMeanChartPrice site N_ord).2)
  have hRoomZero (b : «ι») (z : X) (u : Fin count) :
      ‖(summands u).field ((site.chart b).symm z)‖ ≤ B_room := by
    by_cases hMem : (site.chart b).symm z ∈ (site.chart (owner u)).symm '' (D_at u).support
    · obtain ⟨p, hp, hEq⟩ := hMem
      have h0 := (hPair u).1.budget.2.2 0 (Nat.zero_le _) p ((D_at u).buffered hp)
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      rw [← hEq]
      exact (h0.trans (hCostLe u)).trans (le_mul_of_one_le_left hBpos hTarGe1)
    · have hOff : (site.chart b).symm z ∉ tsupport (summands u).field := fun h => hMem (supp u h)
      rw [image_eq_zero_of_notMem_tsupport hOff, norm_zero]
      exact hBroomNN
  have hActiveLe (b : «ι») (z : X) :
      (Finset.univ.filter (fun u : Fin count => (site.chart b).symm z ∈ tsupport (summands u).field)).card ≤
        overlap := by
    have hSub : Finset.univ.filter (fun u : Fin count => (site.chart b).symm z ∈ tsupport (summands u).field) ⊆
        Finset.univ.filter (fun u : Fin count => (site.chart b).symm z ∈ (site.chart (owner u)).symm '' (D_at u).support) :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, supp u (Finset.mem_filter.mp hu).2⟩
    exact (Finset.card_le_card hSub).trans (hOverlap ((site.chart b).symm z))
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨hBtotNN, fun k hk z hz => ?_⟩
    have hzTgt : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    let active := Finset.univ.filter (fun u : Fin count => (site.chart b).symm z ∈ tsupport (summands u).field)
    have hChartB : site.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _
    have hTri := iteratedFDeriv_finiteNormalMean_active_norm_le summands (site.chart b) hChartB z hzTgt k
    have hEach (u : Fin count) :
        (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ B_room := by
      cases k with
      | zero =>
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Function.comp_apply] using hRoomZero b z u
      | succ t =>
        exact hRoomDeriv b z hz u t (by omega)
    calc
      (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k ((finiteNormalMean Finset.univ summands).field ∘
          ((site.chart b).symm : X → M)) z‖
          ≤ (v : ℝ) ^ k * ∑ u ∈ active, ‖iteratedFDeriv ℝ k ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ :=
            mul_le_mul_of_nonneg_left hTri (pow_nonneg v.property.le k)
      _ = ∑ u ∈ active, (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k ((summands u).field ∘ ((site.chart b).symm : X → M)) z‖ :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _u ∈ active, B_room := Finset.sum_le_sum fun u _ => hEach u
      _ = (active.card : ℝ) * B_room := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (overlap : ℝ) * B_room := mul_le_mul_of_nonneg_right (by exact_mod_cast hActiveLe b z) hBroomNN
  · intro b z hz
    exact ⟨hActiveLe b z, fun u _ t ht => hRoomDeriv b z hz u t ht⟩
  · intro b z hz
    have hzTgt : z ∈ (live.chart b).target :=
      nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff b) (live.center b) live.scale hz
    have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hSumLe : ∑ _i : Unit, B_tot ≤
        (meanRate₀_hi.coefficient : ℝ) * site.amplitude ^ (-(meanRate₀_hi.loss : ℝ) * τ) *
          site.δ ^ ((1 - 3 * ((1 : ℕ) : ℝ)) / 2) := by
      simp only [Finset.univ_unique, Finset.sum_singleton, meanRate₀_hi, NNReal.coe_zero,
        neg_zero, zero_mul, Real.rpow_zero, mul_one,
        show (1 - 3 * ((1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      have hInv : (1 : ℝ) ≤ site.δ⁻¹ := (one_le_inv₀ hδPos).mpr hδ1
      have hBtotLe : B_tot ≤ (B_mean_hi : ℝ) := by
        dsimp only [B_tot, B_room]; rw [← mul_assoc]; exact hBought
      calc
        B_tot ≤ (B_mean_hi : ℝ) := hBtotLe
        _ = (B_mean_hi : ℝ) * 1 := (mul_one _).symm
        _ ≤ (B_mean_hi : ℝ) * site.δ⁻¹ := mul_le_mul_of_nonneg_left hInv B_mean_hi.2
    have hPays : meanRate₀_hi.Pays site.amplitude site.δ τ 1 (B_tot / (v : ℝ)) := by
      have h1 := normalMean_source_prices_pay meanRate₀_hi 1 site.positive hδPos v.property hWider
        (τ := τ) (fun _ : Unit => B_tot) (fun _ => hBtotNN) hSumLe
      simpa only [Finset.univ_unique, Finset.sum_singleton] using h1
    refine ⟨B_tot / (v : ℝ), hPays, fun k hk => ?_⟩
    let active := Finset.univ.filter (fun u : Fin count => (live.chart b).symm z ∈ tsupport (summands u).field)
    have hChartB : live.chart b ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (live.atlas.smoothChart b) _ _
    have hTri := iteratedFDeriv_finiteNormalMean_active_norm_le summands (live.chart b) hChartB z hzTgt (k + 1)
    have hEach (u : Fin count) :
        (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((summands u).field ∘ ((live.chart b).symm : X → M)) z‖ ≤
          B_room / (v : ℝ) := by
      have h1 := hRoomDeriv b z hz u k (hk.trans hNY)
      apply (le_div_iff₀ v.property).mpr
      have hEq : (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((summands u).field ∘ ((live.chart b).symm : X → M)) z‖ *
          (v : ℝ) =
          (v : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) ((summands u).field ∘ ((live.chart b).symm : X → M)) z‖ := by
        rw [pow_succ]; ring
      rw [hEq]; exact h1
    calc
      (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ summands).field ∘
          ((live.chart b).symm : X → M)) z‖
          ≤ (v : ℝ) ^ k * ∑ u ∈ active, ‖iteratedFDeriv ℝ (k + 1) ((summands u).field ∘
              ((live.chart b).symm : X → M)) z‖ :=
            mul_le_mul_of_nonneg_left hTri (pow_nonneg v.property.le k)
      _ = ∑ u ∈ active, (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) ((summands u).field ∘
            ((live.chart b).symm : X → M)) z‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _u ∈ active, B_room / (v : ℝ) := Finset.sum_le_sum fun u _ => hEach u
      _ = (active.card : ℝ) * (B_room / (v : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (overlap : ℝ) * (B_room / (v : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hActiveLe b z) (div_nonneg hBroomNN v.property.le)
      _ = B_tot / (v : ℝ) := by dsimp only [B_tot]; ring

end GeneralPlacedMeans

#print axioms singleLetter_formalTrigMean_eq_sum_inducedMetric
#print axioms fixedGaussianMaterial_scaled_hermitian_tensor
#print axioms matToBilin_opNorm_le_one
#print axioms chartForm_weightedJetBound_of_basis_entries
#print axioms room_chartForm_lift_tensorSection_spec
#print axioms exists_window_tensorSection_overlap_weightedJetBound
#print axioms weightedJetBound_chartTensorField_to_quarticComponentJet
#print axioms transport_primary_stage0_prices
#print axioms transport_primary_letterAttenuatedVelocityWindow
#print axioms placed_normalMeans_jets_and_hi

end CriticalEmbedding.Feedback.Neon2MainTransportSingleBand

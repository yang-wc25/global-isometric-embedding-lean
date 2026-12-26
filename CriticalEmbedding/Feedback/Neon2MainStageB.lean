import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure

/-!
# Stage-B / Stage-C Non-Circular Cap & Rate Assembly (`Neon2MainStageB`)

Ultra-lightweight zero-heavy-`Coefficients/` assembly module packaging the Stage-B (`stage = 0`,
folded into `request 0`) and Stage-C (`stage = k + 1`, folded into `extraCap (k + 1)`) pre-state
rates, palette budgets, and unified amplitude caps consumed by `Neon2UnconditionalMain.lean`:

1. **`twoBandPrimaryHiRate`** & **`twoBandStage0MeanHiRate`**:
   Exact high-order primary and Stage-0 mean `ForcingSeedRate` constructors matching
   `twoTierBaseCost` loss bounds by `rfl`.
2. **`twoBandStagePaletteBudget`**:
   Discharges all 7 enlarged cover inequalities of
   `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`.
3. **`exists_twoBand_stage_combined_cap`**:
   Produces ONE pure pre-state positive amplitude cap `cap : Pos` (`(cap : ℝ) < 1`) simultaneously
   satisfying:
   - `Neon2AttenuatedDrivenClosure.exists_twoBand_attenuated_entry_limit` (`cap ≤ limit`, directly
     discharging `p.amplitude ≤ limit` of `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`),
   - `Neon2MainStageGlue.exists_twoBand_palette_collar_cap` (ALL key-support, Stage-0 mean-width,
     and 1-hop/2-hop enlarged-palette collar bounds, uniformly over `0 < s ≤ 1`), AND
   - Mesh, Band-0 halo (`((128/33) * (2*√n + 2*(n+1)*A_cmp)) * h^par.η ≤ 1`), and Band-0/Band-1
     native velocity and strain margin bounds.
4. **`exists_stage2_budget2_cap`**:
   Produces ONE pre-state amplitude cap `cap ≤ 1` discharging all 4 inequalities of
   `Neon2TwoBandStage2Bridge.hBudget₂`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageB

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageGlue

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section PreStateRatesAndCaps

universe uM uI

variable {n q : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

/-- High-order primary `ForcingSeedRate` whose loss matches `twoTierBaseCost.primary.loss` identically. -/
def twoBandPrimaryHiRate (n stage : ℕ) (L_cnt C_hi : ℝ≥0) : ForcingSeedRate :=
  ⟨C_hi, L_cnt + ((quarticFeedbackOrder (stageNextGrade stage) (nativeGridFeedbackDepth n stage) : ℕ) : ℝ≥0)⟩

theorem twoBandPrimaryHiRate_loss_le (n stage : ℕ) (C_prim C_cnt L_cnt C_mean0 C_hi : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) :
    (twoBandPrimaryHiRate n stage L_cnt C_hi).loss ≤
      (twoTierBaseCost n stage (stageNextGrade stage) C_prim C_cnt L_cnt C_mean0 fee hfee).primary.loss :=
  le_rfl

/-- Zero-loss Stage-0 high-order mean `ForcingSeedRate` (`meanRate₀_hi.loss = 0`). -/
def twoBandStage0MeanHiRate (C_mean_hi : ℝ≥0) : ForcingSeedRate :=
  ⟨C_mean_hi, 0⟩

theorem twoBandStage0MeanHiRate_loss (C_mean_hi : ℝ≥0) :
    (twoBandStage0MeanHiRate C_mean_hi).loss = 0 :=
  rfl

/-- Elementary pre-state `rpow` absorption cap: for any `C` and `α > 0`, `∃ cap ≤ 1` with
`∀ 0 < h ≤ cap, C * h ^ α ≤ 1`. -/
private theorem stage2_rpow_absorb_cap (C α : ℝ) (hα : 0 < α) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α ≤ 1 := by
  let B : ℝ := max 1 C
  have hB1 : 1 ≤ B := le_max_left 1 C
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let cVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hα.le)
  refine ⟨⟨cVal, hcPos⟩, hc1, ?_⟩
  intro h hh hle
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ cVal ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc
    C * h ^ α ≤ B * h ^ α := mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)
    _ ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hPow hBpos.le
    _ = 1 := mul_inv_cancel₀ hBpos.ne'

/-- Packages all 7 enlarged primary-cover rate inequalities for `twoBandStageAPar` and
`twoBandStageACountLoss` directly matching `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`. -/
theorem twoBandStagePaletteBudget (n stage dv : ℕ) (c_exp : Pos)
    (coverCountRate coverLoss CU CP C_cnt : ℝ≥0)
    (hCoverLoss : coverLoss = ((n : ℝ≥0) * 2) * ⟨(twoBandStageAPar n stage dv c_exp).β,
      (twoBandStageAPar n stage dv c_exp).beta_pos.le⟩)
    (hCcnt : max coverCountRate (CU + CP) ≤ C_cnt) :
    let par := twoBandStageAPar n stage dv c_exp
    let L_cnt := twoBandStageACountLoss n stage dv c_exp
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let LP : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let C : ℝ≥0 := max coverCountRate (CU + CP)
    let L' : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    coverCountRate ≤ C ∧ coverLoss ≤ L' ∧
      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * (par.β + par.η) := by
  intro par L_cnt LU LP C L'
  have h2n : ((n : ℝ≥0) * 2 : ℝ≥0) ≤ L_cnt := by
    rw [mul_comm]
    exact twoBandStageACountLoss_ge_two_n n stage dv c_exp
  refine ⟨le_max_left _ _, le_of_eq hCoverLoss, le_max_right _ _, le_rfl, le_rfl, hCcnt, ?_⟩
  have h2nR : (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) ≤ (L_cnt : ℝ) := by exact_mod_cast h2n
  have hβLe : par.β ≤ par.β + par.η := le_add_of_nonneg_right par.eta_pos.le
  calc
    (L' : ℝ) = (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * par.β := by
      dsimp only [L']; rw [NNReal.coe_mul]; rfl
    _ ≤ (L_cnt : ℝ) * (par.β + par.η) :=
      mul_le_mul h2nR hβLe par.beta_pos.le L_cnt.property

/-- **Unified Pre-State Stage Cap (`exists_twoBand_stage_combined_cap`)**:
Computes ONE positive amplitude ceiling `cap : Pos` (`(cap : ℝ) < 1`, strictly independent of
`p : PhysicalIterationState` and `eScale`) simultaneously funding:
1. `exists_twoBand_attenuated_entry_limit` (at `cost₁ = twoTierBaseCost` with `L_cnt = twoBandStageACountLoss`),
2. `exists_twoBand_palette_collar_cap` (all key-support, Stage-0 mean-width, and 1/2-hop enlarged-palette
   chart comparison collars uniformly over `0 < s ≤ 1`), AND
3. Mesh, Band-0 halo, and Band-0 / Band-1 native velocity & strain margin bounds.

Instantiated at `stage = 0` inside Stage B (`request 0`) and at `stage = k + 1` inside Stage C
(`extraCap (k + 1)`). -/
theorem exists_twoBand_stage_combined_cap
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage dv : ℕ) (c_exp : Pos)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (C_prim C_cnt C_mean0 C_P C_M E₀ fixed₀_hi fixed₁_hi : ℝ≥0)
    (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee)
    (J₂ N_Y N_Z N_R : ℕ) (P₁_hi P_Y_hi P_Z_hi : ForcingSeedRate)
    (C_nat0 C_err0 C_nat1 C_err1 : ℝ) :
    let cmp := original_charged_chart_displacement_near atlas win
    let δ_cmp := cmp.choose
    let A_cmp := cmp.choose_spec.2.choose
    let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
    let L_cnt := twoBandStageACountLoss n stage dv c_exp
    let par := twoBandStageAPar n stage dv c_exp
    let m₀ := stageNextGrade stage
    let cost₁ := twoTierBaseCost n stage m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let attenLim : Pos := (exists_twoBand_attenuated_entry_limit (q := q) j dual basis atlas win
      stage m₀ rawRates kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M E₀ fraction
      J₂ N_Y N_Z N_R P₁_hi P_Y_hi P_Z_hi).choose
    let R1 := twoBandSuppCoeff1 n A_cmp
    let R2 := twoBandSuppCoeff2 n A_cmp
    0 < δ_cmp ∧ 1 ≤ A_cmp ∧ ChargedAtlasComparisonNear atlas win δ_cmp A_cmp ∧
      ∃ cap : Pos, (cap : ℝ) < 1 ∧ (cap : ℝ) ≤ (attenLim : ℝ) ∧
        ∀ (h s : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) → 0 < s → s ≤ 1 →
          let e := blockExponent stage
          let coarse : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
          let w : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
          ((s * (2 * materialGridRadius n coarse) ≤ δ_cmp ∧
            s * ((8 * R1 + 8 * R2) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
            8 * R2 * (coarse : ℝ) * h ^ (-par.β) ≤ w / 2) ∧
           ((coarse : ℝ) ≤ w ∧ w⁻¹ ≤ (h ^ (e + 2 * par.β)) ^ (-3 / 2 : ℝ)) ∧
           ((2 * A_cmp * (A_cmp + 1) + 2) * ((R_harm : ℝ) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
            2 * (A_cmp + 1) * ((R_harm : ℝ) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
            (2 * A_cmp + 2) * ((R_harm : ℝ) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
            (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
            2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
            (R_harm : ℝ) * (coarse : ℝ) * h ^ (-par.β) ≤ w)) ∧
          ((2 * ((n : ℝ) + 1)) * Real.sqrt (h ^ e) ≤ δ_cmp ∧
           ((128 / 33 : ℝ) * (2 * Real.sqrt (n : ℝ) + 2 * ((n : ℝ) + 1) * A_cmp)) * h ^ par.η ≤ 1 ∧
           C_nat0 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
           C_err0 * h ^ (1 / 4 : ℝ) ≤ 1 ∧
           C_nat1 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
           C_err1 * h ^ (1 / 4 : ℝ) ≤ 1) := by
  intro cmp δ_cmp A_cmp R_harm L_cnt par m₀ cost₁ attenLim R1 R2
  have hδ : 0 < δ_cmp := cmp.choose_spec.1
  have hA : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
  have hCmp : ChargedAtlasComparisonNear atlas win δ_cmp A_cmp := cmp.choose_spec.2.choose_spec.2
  obtain ⟨capP, _, hP⟩ := exists_twoBand_palette_collar_cap n stage par hδ hA
  obtain ⟨cMesh, _, hMesh⟩ := stage2_rpow_absorb_cap ((2 * ((n : ℝ) + 1)) / δ_cmp)
    (blockExponent stage / 2) (half_pos (blockExponent_pos stage))
  obtain ⟨cHalo, _, hHalo⟩ := stage2_rpow_absorb_cap
    ((128 / 33 : ℝ) * (2 * Real.sqrt (n : ℝ) + 2 * ((n : ℝ) + 1) * A_cmp)) par.η par.eta_pos
  obtain ⟨cN0, _, hN0⟩ := stage2_rpow_absorb_cap C_nat0 (1 / 100 : ℝ) (by norm_num)
  obtain ⟨cE0, _, hE0⟩ := stage2_rpow_absorb_cap C_err0 (1 / 4 : ℝ) (by norm_num)
  obtain ⟨cN1, _, hN1⟩ := stage2_rpow_absorb_cap C_nat1 (1 / 100 : ℝ) (by norm_num)
  obtain ⟨cE1, _, hE1⟩ := stage2_rpow_absorb_cap C_err1 (1 / 4 : ℝ) (by norm_num)
  have hAttenLt1 : (attenLim : ℝ) < 1 :=
    (exists_twoBand_attenuated_entry_limit (q := q) j dual basis atlas win
      stage m₀ rawRates kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M E₀ fraction
      J₂ N_Y N_Z N_R P₁_hi P_Y_hi P_Z_hi).choose_spec.2.1
  let cM : ℝ := min (cMesh : ℝ) (min (cHalo : ℝ) (min (cN0 : ℝ) (min (cE0 : ℝ) (min (cN1 : ℝ) (cE1 : ℝ)))))
  have hcMpos : 0 < cM :=
    lt_min cMesh.property (lt_min cHalo.property (lt_min cN0.property (lt_min cE0.property
      (lt_min cN1.property cE1.property))))
  let capVal : ℝ := min (attenLim : ℝ) (min (capP : ℝ) cM)
  have hCapPos : 0 < capVal := lt_min attenLim.property (lt_min capP.property hcMpos)
  refine ⟨hδ, hA, hCmp, ⟨capVal, hCapPos⟩, (min_le_left _ _).trans_lt hAttenLt1,
    min_le_left _ _, ?_⟩
  intro h s hh hle hs hs1 e coarse w
  have hleP : h ≤ (capP : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleM : h ≤ cM := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hleMesh : h ≤ (cMesh : ℝ) := hleM.trans (min_le_left _ _)
  have hleHalo : h ≤ (cHalo : ℝ) := hleM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleN0 : h ≤ (cN0 : ℝ) := hleM.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleE0 : h ≤ (cE0 : ℝ) := hleM.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hleN1 : h ≤ (cN1 : ℝ) := hleM.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hleE1 : h ≤ (cE1 : ℝ) := hleM.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hMeshOut : (2 * ((n : ℝ) + 1)) * Real.sqrt (h ^ e) ≤ δ_cmp := by
    have hb := hMesh h hh hleMesh
    rw [div_mul_eq_mul_div, div_le_one hδ] at hb
    have hsq : Real.sqrt (h ^ e) = h ^ (e / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
    rw [hsq]
    exact hb
  exact ⟨hP h s hh hleP hs hs1, hMeshOut, hHalo h hh hleHalo, hN0 h hh hleN0, hE0 h hh hleE0,
    hN1 h hh hleN1, hE1 h hh hleE1⟩

/-- **Pre-State Band-1 `hBudget₂` Amplitude Cap (`exists_stage2_budget2_cap`)**:
Produces ONE pre-state amplitude cap `cap ≤ 1` discharging ALL FOUR inequalities of
`Neon2TwoBandStage2Bridge.stage2_band1_primary_and_mean_of_radial_rooms`'s `hBudget₂`! -/
theorem exists_stage2_budget2_cap (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (p₂ degree Ngrid : ℕ)
    (hp₂ : (9 / 8 : ℝ) < ((p₂ + 1 : ℕ) : ℝ) * par.β)
    (hdeg : (9 / 8 : ℝ) < ((degree + 1 : ℕ) : ℝ) * par.β)
    (hNgrid : (9 / 8 : ℝ) < (Ngrid : ℝ) * par.β)
    (radius tail₂ angFee gridFee contFee epsAt : ℝ)
    (heps : 0 < epsAt) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
      h ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * h ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * h ^ (9 / 8 : ℝ) ∧
      ((h ^ par.β) ^ (p₂ + 1) + (h ^ par.β) ^ Ngrid) * gridFee +
        epsAt * h ^ (9 / 8 : ℝ) ≤ 2 * epsAt * h ^ (9 / 8 : ℝ) ∧
      contFee * (h ^ par.β) ^ (p₂ + 1) ≤ epsAt * h ^ (9 / 8 : ℝ) := by
  have hα1 : 0 < ((degree + 1 : ℕ) : ℝ) * par.β - 9 / 8 := sub_pos.mpr hdeg
  have hα2 : 0 < ((p₂ + 1 : ℕ) : ℝ) * par.β - 9 / 8 := sub_pos.mpr hp₂
  have hα3 : 0 < (Ngrid : ℝ) * par.β - 9 / 8 := sub_pos.mpr hNgrid
  obtain ⟨c0, hc0_1, h0⟩ := stage2_rpow_absorb_cap (2 * tail₂) par.β par.beta_pos
  obtain ⟨c1, _, h1⟩ := stage2_rpow_absorb_cap ((radius ^ (degree + 1) * angFee) / epsAt) _ hα1
  obtain ⟨c2, _, h2⟩ := stage2_rpow_absorb_cap ((2 * max 0 gridFee) / epsAt) _ hα2
  obtain ⟨c3, _, h3⟩ := stage2_rpow_absorb_cap ((2 * max 0 gridFee) / epsAt) _ hα3
  obtain ⟨c4, _, h4⟩ := stage2_rpow_absorb_cap (contFee / epsAt) _ hα2
  let capVal : ℝ := min (c0 : ℝ) (min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (c4 : ℝ))))
  have hCapPos : 0 < capVal :=
    lt_min c0.property (lt_min c1.property (lt_min c2.property (lt_min c3.property c4.property)))
  refine ⟨⟨capVal, hCapPos⟩, (min_le_left _ _).trans hc0_1, ?_⟩
  intro h hh hle
  have hle0 : h ≤ (c0 : ℝ) := hle.trans (min_le_left _ _)
  have hle1 : h ≤ (c1 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have h98pos : 0 < h ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos hh _
  have hSplit (k : ℕ) : (h ^ par.β) ^ k = h ^ ((k : ℝ) * par.β - 9 / 8) * h ^ (9 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1; ring
  have hTail : h ^ par.β * tail₂ ≤ 1 / 2 := by
    have hb := h0 h hh hle0; linarith only [hb]
  have hAng : (radius * h ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * h ^ (9 / 8 : ℝ) := by
    rw [mul_pow, hSplit (degree + 1)]
    have hb := h1 h hh hle1
    rw [div_mul_eq_mul_div, div_le_one heps] at hb
    have hmul := mul_le_mul_of_nonneg_right hb h98pos.le
    calc
      radius ^ (degree + 1) * (h ^ (((degree + 1 : ℕ) : ℝ) * par.β - 9 / 8) * h ^ (9 / 8 : ℝ)) * angFee
          = (radius ^ (degree + 1) * angFee * h ^ (((degree + 1 : ℕ) : ℝ) * par.β - 9 / 8)) * h ^ (9 / 8 : ℝ) := by ring
      _ ≤ epsAt * h ^ (9 / 8 : ℝ) := hmul
  have hGrid : ((h ^ par.β) ^ (p₂ + 1) + (h ^ par.β) ^ Ngrid) * gridFee +
      epsAt * h ^ (9 / 8 : ℝ) ≤ 2 * epsAt * h ^ (9 / 8 : ℝ) := by
    have hsumNN : 0 ≤ (h ^ par.β) ^ (p₂ + 1) + (h ^ par.β) ^ Ngrid := by positivity
    have hG1 : ((h ^ par.β) ^ (p₂ + 1) + (h ^ par.β) ^ Ngrid) * gridFee ≤
        ((h ^ par.β) ^ (p₂ + 1) + (h ^ par.β) ^ Ngrid) * max 0 gridFee :=
      mul_le_mul_of_nonneg_left (le_max_right 0 gridFee) hsumNN
    have hb2 := h2 h hh hle2
    have hb3 := h3 h hh hle3
    rw [div_mul_eq_mul_div, div_le_one heps] at hb2 hb3
    have hT1 : (h ^ par.β) ^ (p₂ + 1) * max 0 gridFee ≤ (epsAt / 2) * h ^ (9 / 8 : ℝ) := by
      rw [hSplit (p₂ + 1)]
      have hmul := mul_le_mul_of_nonneg_right hb2 h98pos.le
      linarith only [hmul]
    have hT2 : (h ^ par.β) ^ Ngrid * max 0 gridFee ≤ (epsAt / 2) * h ^ (9 / 8 : ℝ) := by
      rw [hSplit Ngrid]
      have hmul := mul_le_mul_of_nonneg_right hb3 h98pos.le
      linarith only [hmul]
    linarith only [hG1, hT1, hT2]
  have hCont : contFee * (h ^ par.β) ^ (p₂ + 1) ≤ epsAt * h ^ (9 / 8 : ℝ) := by
    rw [hSplit (p₂ + 1)]
    have hb := h4 h hh hle4
    rw [div_mul_eq_mul_div, div_le_one heps] at hb
    have hmul := mul_le_mul_of_nonneg_right hb h98pos.le
    calc
      contFee * (h ^ (((p₂ + 1 : ℕ) : ℝ) * par.β - 9 / 8) * h ^ (9 / 8 : ℝ))
          = (contFee * h ^ (((p₂ + 1 : ℕ) : ℝ) * par.β - 9 / 8)) * h ^ (9 / 8 : ℝ) := by ring
      _ ≤ epsAt * h ^ (9 / 8 : ℝ) := hmul
  exact ⟨hTail, hAng, hGrid, hCont⟩

end PreStateRatesAndCaps

#print axioms twoBandPrimaryHiRate_loss_le
#print axioms twoBandStage0MeanHiRate_loss
#print axioms twoBandStagePaletteBudget
#print axioms exists_twoBand_stage_combined_cap
#print axioms exists_stage2_budget2_cap

end CriticalEmbedding.Feedback.Neon2MainStageB

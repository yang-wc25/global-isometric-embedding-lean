import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
import CriticalEmbedding.Feedback.Neon2TwoBandMarginPaletteBridge

/-!
# Stage-B / Stage-C Non-Circular Cap & Rate Assembly (`Neon2MainStageB`)

Ultra-lightweight zero-`Coefficients/` assembly module packaging the Stage-B (`stage = 0`, folded
into `request 0`) and Stage-C (`stage = k + 1`, folded into `extraCap (k + 1)`) pre-state rates,
palette budgets, and unified amplitude caps consumed by `Neon2UnconditionalMain.lean`:

1. **`twoBandPrimaryHiRate`** & **`twoBandStage0MeanHiRate`**:
   Exact high-order primary and Stage-0 mean `ForcingSeedRate` constructors matching
   `twoTierBaseCost` loss bounds by `rfl`.
2. **`twoBandStagePaletteBudget`**:
   Wraps `twoBand_palette_rate_budget` + `twoBandStageACountLoss_bounds` to discharge all 7 enlarged
   cover inequalities of `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`.
3. **`exists_twoBand_stage_combined_cap`**:
   Produces ONE pure pre-state positive amplitude cap `cap : Pos` (`(cap : ℝ) < 1`) simultaneously
   satisfying:
   - `Neon2AttenuatedDrivenClosure.exists_twoBand_attenuated_entry_limit` (`cap ≤ limit`, directly
     discharging `p.amplitude ≤ limit` of `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`),
   - `Neon2MainStageGlue.exists_twoBand_palette_collar_cap` (ALL key-support, Stage-0 mean-width,
     and 1-hop/2-hop enlarged-palette collar bounds, uniformly over `0 < s ≤ 1`), AND
   - `Neon2TwoBandMarginPalette.exists_twoBand_margin_palette_cap` (mesh, Band-0 halo, Band-0/Band-1
     native velocity and strain margin bounds).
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
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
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
  have h2n : (n : ℝ≥0) * 2 ≤ twoBandStageACountLoss n stage dv c_exp := by
    rw [mul_comm]
    exact (twoBandStageACountLoss_bounds n stage dv c_exp).1
  exact twoBand_palette_rate_budget (twoBandStageAPar n stage dv c_exp)
    coverCountRate coverLoss CU CP C_cnt (twoBandStageACountLoss n stage dv c_exp)
    hCoverLoss hCcnt h2n

/-- **Unified Pre-State Stage Cap (`exists_twoBand_stage_combined_cap`)**:
Computes ONE positive amplitude ceiling `cap : Pos` (`(cap : ℝ) < 1`, strictly independent of
`p : PhysicalIterationState` and `eScale`) simultaneously funding:
1. `exists_twoBand_attenuated_entry_limit` (at `cost₁ = twoTierBaseCost` with `L_cnt = twoBandStageACountLoss`),
2. `exists_twoBand_palette_collar_cap` (all key-support, Stage-0 mean-width, and 1/2-hop enlarged-palette
   chart comparison collars uniformly over `0 < s ≤ 1`), AND
3. `exists_twoBand_margin_palette_cap` (mesh, halo, and Band-0 / Band-1 native velocity & strain margins).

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
    let cmp := original_charged_chart_displacement atlas win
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
    0 < δ_cmp ∧ 1 ≤ A_cmp ∧ ChargedAtlasComparison atlas win δ_cmp A_cmp ∧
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
           ((128 / 33 : ℝ) * twoBandPaletteRadius n A_cmp) * h ^ par.η ≤ 1 ∧
           C_nat0 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
           C_err0 * h ^ (1 / 4 : ℝ) ≤ 1 ∧
           C_nat1 * h ^ (1 / 100 : ℝ) ≤ 1 ∧
           C_err1 * h ^ (1 / 4 : ℝ) ≤ 1) := by
  intro cmp δ_cmp A_cmp R_harm L_cnt par m₀ cost₁ attenLim R1 R2
  obtain ⟨hδ, hA, hCmp, capM, _, hM⟩ :=
    exists_twoBand_margin_palette_cap atlas win stage par C_nat0 C_err0 C_nat1 C_err1
  obtain ⟨capP, _, hP⟩ := exists_twoBand_palette_collar_cap n stage par hδ hA
  have hAttenLt1 : (attenLim : ℝ) < 1 :=
    (exists_twoBand_attenuated_entry_limit (q := q) j dual basis atlas win
      stage m₀ rawRates kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M E₀ fraction
      J₂ N_Y N_Z N_R P₁_hi P_Y_hi P_Z_hi).choose_spec.2.1
  let capVal : ℝ := min (attenLim : ℝ) (min (capP : ℝ) (capM : ℝ))
  have hCapPos : 0 < capVal := lt_min attenLim.property (lt_min capP.property capM.property)
  refine ⟨hδ, hA, hCmp, ⟨capVal, hCapPos⟩, (min_le_left _ _).trans_lt hAttenLt1,
    min_le_left _ _, ?_⟩
  intro h s hh hle hs hs1 e coarse w
  have hleP : h ≤ (capP : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleM : h ≤ (capM : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hP h s hh hleP hs hs1, hM h hh hleM⟩

end PreStateRatesAndCaps

#print axioms twoBandPrimaryHiRate_loss_le
#print axioms twoBandStage0MeanHiRate_loss
#print axioms twoBandStagePaletteBudget
#print axioms exists_twoBand_stage_combined_cap

end CriticalEmbedding.Feedback.Neon2MainStageB

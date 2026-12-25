import CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance
import CriticalEmbedding.Feedback.Neon2MainStageClosure
import CriticalEmbedding.Feedback.Neon2MainCbkSlotBounds
import CriticalEmbedding.Feedback.Neon2MainCbkTransportBounds

/-!
# Unconditional Proof of `CriticalEmbedding.PrescribedMetricTarget` (`Neon2UnconditionalMain`)

Module 4D — the top-level root closure module proving **`CriticalEmbedding.PrescribedMetricTarget.{u}`**
unconditionally with:
- ZERO added premises,
- ZERO weakened signatures,
- ZERO `sorry`, `admit`, `sorryAx`, or custom axioms,
- strictly `[propext, Classical.choice, Quot.sound]`.

## Architecture
Calls `Neon2TwoBandRootEntrance.prescribedMetricTarget_of_twoBand_radial_step`:
- **Empty manifold (`¬ Nonempty M`)**: immediate empty `QuarticPacketFamily n M` (vacuous chart index).
- **Nonempty manifold (`Nonempty M`)**:
  - **Stage A (pre-`shapeOrder`)**: aggregates `cbk_halfRadius_conditioning_bounds`,
    `cbk_halfRadius_ratio_and_transport_bounds`, `exists_twoPartition_open_strata_nodes_halfRadius`,
    and `mkStageATwoBandOrders` to elect `(twoBandStageAComparison, twoBandStageAVelocity,
    twoBandStageAPar, ord.P_quad, ord.J₂_root)` with zero circularity.
  - **Stage B (`stage = 0`)**: invokes `exists_stage_twoBand_closure_pack` at `stage = 0`
    (with `R_row₂ 0 = tolerance + quote.Kfast + quote.η`, `K_reader 0`, `slowFee₂_0`, `jointFee₂_0`)
    and sets `request 0 := stageCap₀`.
  - **Stage C (`stage = k + 1`)**: invokes `exists_stage_twoBand_closure_pack` at every `stage = k + 1`
    and sets `extraCap (k + 1) := stageCapSucc k`.
  - **Single reached failed state `(stage, state)`**: dispatches `stage = 0` to Stage B's closure pack
    (via `state.amplitude ≤ h₀ ≤ request 0 = stageCap₀`) and `stage = k + 1` to Stage C's closure pack
    (via `state.amplitude ≤ extraCap (k + 1) = stageCapSucc k`), delivering `PhysicalQuarticPacketSolve`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2UnconditionalMain

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
open CriticalEmbedding.Feedback.Neon2MainStageOrders
open CriticalEmbedding.Feedback.Neon2MainStageClosure
open CriticalEmbedding.Feedback.Neon2TwoBandRootEntrance

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

universe u

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- **Unconditional Main Theorem**: proves `CriticalEmbedding.PrescribedMetricTarget.{u}` with
zero added premises, zero weakened statements, and only standard Lean axioms
`[propext, Classical.choice, Quot.sound]`. -/
theorem prescribedMetricTarget_unconditional : CriticalEmbedding.PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_twoBand_radial_step ?_
  intro n hn M _ _ _ _ _ _ g h₇ _ dist hd basis₀ eb j₀ met
    height hh s _hs g₀ cb db _hmargins lim refF _hsmoothRef _himmRef
    indices atlas _hcut _hcharts seed weight weak fields hpos «D» C ρ sf θ Kcore d ds copies χ code
    z m ε raw rawSmooth B' live p radius tolerance hradius _htol _hfit _hsmoothShape _hsmoothJet
    cbk _hquadFull δ₁ hδ hsmall bank _htolLe _hprices physical γ scalar _hphys _hγ _hscalar
    geometry _hcover _hpartCarry cap₂ _hcap₂ _hcap₂One _hsmooth₂ quote₀ _hangLaw₀
  by_cases hMne : Nonempty M
  · -- Nonempty closed smooth manifold `M`
    have hSpatial : 2 ≤ n := by omega
    let sheetsCap : ℕ := ∑ i : indices, Fintype.card (bank.Label i true)
    let arityCap : ℕ := bank.momentArityBound
    -- Stage A: Finite `cbk` conditioning, ratio-Lipschitz, and Joint-LLL parameters
    have hCondEx := cbk_halfRadius_conditioning_bounds cbk _hsmoothShape _hsmoothJet
    let floor := hCondEx.choose
    let cap_ang := hCondEx.choose_spec.choose
    let freq_r := hCondEx.choose_spec.choose_spec.choose
    let Bβ := hCondEx.choose_spec.choose_spec.choose_spec.choose
    let B_left := hCondEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hCondSp := hCondEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hfloor := hCondSp.1
    have hcap_ang := hCondSp.2.1
    have hfreq_r := hCondSp.2.2.1
    have hBβ := hCondSp.2.2.2.1
    have hBleft := hCondSp.2.2.2.2.1
    have hCbkCondA := hCondSp.2.2.2.2.2.1
    have hCbkCondB_fn := hCondSp.2.2.2.2.2.2
    have hRatEx := cbk_halfRadius_ratio_and_transport_bounds cbk _hsmoothShape _hsmoothJet
    let M_H_mat := hRatEx.choose
    let L_ratio := hRatEx.choose_spec.choose
    have hRatSp := hRatEx.choose_spec.choose_spec
    have hMHpos := hRatSp.1
    have hLrNN := hRatSp.2.1
    have hCbkRatA := hRatSp.2.2.1
    have hCbkRatB_fn := hRatSp.2.2.2
    have hLllEx :=
      exists_twoPartition_open_strata_nodes_halfRadius hradius bank (canonicalDualBasis n) eb
        _hquadFull _hsmoothShape hSpatial sheetsCap sheetsCap arityCap
    let ε₀ := hLllEx.choose
    have hε₀ := hLllEx.choose_spec.1
    let m₀_lll := hLllEx.choose_spec.2.choose
    let dv := hLllEx.choose_spec.2.choose_spec.choose
    have hLllSp := hLllEx.choose_spec.2.choose_spec.choose_spec
    have hm0Pos := hLllSp.1
    have hcExpPos := hLllSp.2.2.1
    have hOpenStrataAll := hLllSp.2.2.2
    let c_exp : Pos := ⟨min (1 / (2 * (m₀_lll : ℝ))) (1 / (4 * (n : ℝ))), hcExpPos⟩
    have hc1 : (c_exp : ℝ) ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m₀_lll : ℝ) := by exact_mod_cast hm0Pos
      have hdiv : 1 / (2 * (m₀_lll : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith only [hm1])]; linarith only [hm1]
      exact (min_le_left _ _).trans hdiv
    let ordAt (k : ℕ) :=
      mkStageATwoBandOrders.{u, 0} n k dv c_exp M floor cap_ang hfloor hcap_ang.le sheetsCap arityCap
    refine ⟨twoBandStageAComparison, twoBandStageAVelocity,
      fun k => twoBandStageAPar n k dv c_exp,
      fun k => (ordAt k).P_quad,
      fun k => (ordAt k).J₂_root,
      fun k => (ordAt k).hJ2root_pos, ?_⟩
    -- Stage B: `stage = 0` closure pack (`request 0 := stageCap₀`)
    intro L α guard hguard hL hα chosen hobs _hsrc quote _hangLaw _hquoteEq
      slots reserveSlot velocitySlot hstrata coord angular _hangInv K_reader hK_readerPos
      early₂ slowFee₂_0 jointFee₂_0 _hEarly₂ hslow₂_0
    let R_row₂_0_nn : ℝ := max (tolerance + quote.Kfast + quote.η) 0
    have hPack0Ex :=
      exists_stage_twoBand_closure_pack hn hMne _hcut hradius cbk bank _hsmoothShape _hsmoothJet
        geometry _hpartCarry 0 dv c_exp hc1 ε₀ hε₀
        (fun ib g' hib hg' => let ⟨s', p', h'⟩ := hOpenStrataAll ib g' hib hg'; ⟨s', p', h' 0⟩)
        floor cap_ang freq_r Bβ B_left hfloor hcap_ang hfreq_r hBβ hBleft
        (fun i room k => hCbkCondA i true room k)
        (fun I hI => let ⟨bg, bc, h1, h2, h3⟩ := hCbkCondB_fn I hI; ⟨bg, bc, h1, h2, fun i room k => h3 i true room k⟩)
        M_H_mat L_ratio hMHpos hLrNN
        (fun i room k => hCbkRatA i true room k)
        (fun I hI => let ⟨mm, cu, mu, h1, h2, h3, h4⟩ := hCbkRatB_fn I hI; ⟨mm, cu, mu, h1, h2, h3, fun i room k => h4 i true room k⟩)
        hL hα chosen hobs _hγ quote (slots 0) (reserveSlot 0) (velocitySlot 0)
        (hstrata 0).1 (hstrata 0).2.1 (hstrata 0).2.2.1 (hstrata 0).2.2.2
        R_row₂_0_nn (K_reader 0) slowFee₂_0 jointFee₂_0
        (le_max_right _ _) (hK_readerPos 0) hslow₂_0
    let stageCap₀ := hPack0Ex.choose
    have hSolve₀ := hPack0Ex.choose_spec.2
    let baseCosts : ℕ → NativeGridSeedCosts := fun k =>
      twoTierBaseCost n k (stageNextGrade k) 1 1 (twoBandStageACountLoss n k dv c_exp) 1 1 le_rfl
    let trivCharges : RegisteredRadialCharges :=
      ⟨fun _ _ _ _ => 0, fun _ _ _ _ => ⟨1, one_pos⟩, fun _ _ _ _ => ⟨1, one_pos⟩⟩
    let req : ℕ → ℝ := fun k => if k = 0 then (stageCap₀ : ℝ) else 1
    refine ⟨0, le_rfl, fun _ => 1, fun _ => one_pos, baseCosts, trivCharges, 1, one_pos,
      req, fun k => by dsimp only [req]; split_ifs; exacts [stageCap₀.property, one_pos],
      fun _ => 0, ?_⟩
    -- Stage C: `stage = k + 1` closure packs (`extraCap (k + 1) := stageCapSucc k`)
    intro Fout hsmoothFout _hclosedFout _hheightFout _hellipFout eScale hsmallE μ hμ hμ1
      initial _hinitPos rowCost inverseCost slow jointCost R_row₂ slowFee₂ jointFee₂
      _hrow0 _hinv0 _hslow0 _hjoint0 hRrow₂0 hRrow₂NN hslow₂0Eq hjoint₂0Eq hslow₂Ge1 own
    have hPackSucc (k : ℕ) :=
      exists_stage_twoBand_closure_pack hn hMne _hcut hradius cbk bank _hsmoothShape _hsmoothJet
        geometry _hpartCarry (k + 1) dv c_exp hc1 ε₀ hε₀
        (fun ib g' hib hg' => let ⟨s', p', h'⟩ := hOpenStrataAll ib g' hib hg'; ⟨s', p', h' (k + 1)⟩)
        floor cap_ang freq_r Bβ B_left hfloor hcap_ang hfreq_r hBβ hBleft
        (fun i room k' => hCbkCondA i true room k')
        (fun I hI => let ⟨bg, bc, h1, h2, h3⟩ := hCbkCondB_fn I hI; ⟨bg, bc, h1, h2, fun i room k' => h3 i true room k'⟩)
        M_H_mat L_ratio hMHpos hLrNN
        (fun i room k' => hCbkRatA i true room k')
        (fun I hI => let ⟨mm, cu, mu, h1, h2, h3, h4⟩ := hCbkRatB_fn I hI; ⟨mm, cu, mu, h1, h2, h3, fun i room k' => h4 i true room k'⟩)
        hL hα chosen hobs _hγ quote (slots (k + 1)) (reserveSlot (k + 1)) (velocitySlot (k + 1))
        (hstrata (k + 1)).1 (hstrata (k + 1)).2.1 (hstrata (k + 1)).2.2.1 (hstrata (k + 1)).2.2.2
        (R_row₂ (k + 1)) (K_reader (k + 1)) (slowFee₂ (k + 1)) (jointFee₂ (k + 1))
        (hRrow₂NN (k + 1)) (hK_readerPos (k + 1)) (hslow₂Ge1 (k + 1))
    choose stageCapSucc _hCapSuccLt1 hSolveSucc using hPackSucc
    let extraCap : ℕ → ℝ := fun k => match k with
      | 0 => 1
      | k + 1 => (stageCapSucc k : ℝ)
    refine ⟨extraCap, fun k => by cases k with | zero => exact one_pos | succ k => exact (stageCapSucc k).property, ?_⟩
    -- Reached-state dispatch
    intro caps' _hcapsPos _hcapsLe _hcapsExtra stage state
      _h₀ _σ _par _J _observer _detPrice _t _t_big _fee _d₀ _M₀_raw
      hStd hAmpH0 hH0Req _hExit hAmpExtra
      _hLow _hCharge _hRowRet _hBudget hWidthFit _hStage0Jet hRoomsRaw
    cases stage with
    | zero =>
      have hAmp0 : state.amplitude ≤ (stageCap₀ : ℝ) := hAmpH0.trans (by simpa only [req, ite_true] using hH0Req)
      have hR0Eq : R_row₂ 0 = R_row₂_0_nn := by
        dsimp only [R_row₂_0_nn]
        rw [← hRrow₂0, max_eq_left (hRrow₂NN 0)]
      exact hSolve₀ hsmoothFout hsmallE hμ hμ1 hStd hAmp0 hWidthFit (fun phase wave =>
        let hRR := hRoomsRaw phase wave
        let hRS := hRR.choose_spec
        let hE0 := hRS.2.2.2.2.2.1.choose_spec
        ⟨hRR.choose, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2.1,
          fun xm => by simpa only [hR0Eq] using hRS.2.2.2.2.1 xm,
          hE0.2.2.2.1, fun xm => (hE0.2.2.2.2.1 xm).1,
          fun xm => ⟨(hE0.2.2.2.2.2.2.1 xm).1, (hE0.2.2.2.2.2.2.1 xm).2.1⟩,
          hRS.2.2.2.2.2.2.2.1,
          fun xm => by simpa only [hslow₂0Eq, hjoint₂0Eq] using hRS.2.2.2.2.2.2.2.2 xm⟩)
    | succ k =>
      have hAmpSucc : state.amplitude ≤ (stageCapSucc k : ℝ) := hAmpExtra (Nat.succ_ne_zero k)
      exact hSolveSucc k hsmoothFout hsmallE hμ hμ1 hStd hAmpSucc hWidthFit (fun phase wave =>
        let hRR := hRoomsRaw phase wave
        let hRS := hRR.choose_spec
        let hE0 := hRS.2.2.2.2.2.1.choose_spec
        ⟨hRR.choose, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2.1, hRS.2.2.2.2.1,
          hE0.2.2.2.1, fun xm => (hE0.2.2.2.2.1 xm).1,
          fun xm => ⟨(hE0.2.2.2.2.2.2.1 xm).1, (hE0.2.2.2.2.2.2.1 xm).2.1⟩,
          hRS.2.2.2.2.2.2.2.1, hRS.2.2.2.2.2.2.2.2⟩)
  · -- Empty manifold `¬ Nonempty M`: vacuous `PhysicalQuarticPacketSolve` with empty `QuarticPacketFamily`
    let c1 : Pos := ⟨1, one_pos⟩
    let baseCosts : ℕ → NativeGridSeedCosts := fun k =>
      twoTierBaseCost n k (stageNextGrade k) 1 1 (twoBandStageACountLoss n k 1 c1) 1 1 le_rfl
    let trivCharges : RegisteredRadialCharges :=
      ⟨fun _ _ _ _ => 0, fun _ _ _ _ => ⟨1, one_pos⟩, fun _ _ _ _ => ⟨1, one_pos⟩⟩
    refine ⟨twoBandStageAComparison, twoBandStageAVelocity,
      fun k => twoBandStageAPar n k 1 c1, fun _ => 1, fun _ => 1, fun _ => le_rfl, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨0, le_rfl, fun _ => 1, fun _ => one_pos, baseCosts, trivCharges, 1, one_pos,
      fun _ => 1, fun _ => one_pos, fun _ => 0, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨{ count := fun _ => 0
             mean := fun _ _ => 0
             realField := fun _ j => j.elim0
             imagField := fun _ j => j.elim0
             meanSmooth := fun _ => contMDiff_const
             realSmooth := fun _ j => j.elim0
             wavelength := fun _ j => j.elim0 },
           fun a _ _ => False.elim (hMne ⟨a.val⟩)⟩

#print axioms prescribedMetricTarget_unconditional

end CriticalEmbedding.Feedback.Neon2UnconditionalMain

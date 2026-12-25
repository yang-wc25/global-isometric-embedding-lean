import CriticalEmbedding.Feedback.Neon2MainBandSetupCore
import CriticalEmbedding.Feedback.Neon2MainCbkAggregate
import CriticalEmbedding.Feedback.Neon2MainSubBallQuadratureAggregate
import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandRoomPack
import CriticalEmbedding.Feedback.Neon2MainBandBridge
import CriticalEmbedding.Feedback.Neon2MainBandCaps

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder Pointwise

namespace CriticalEmbedding.Feedback.Neon2MainBandSetup

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2MainBandBridge
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2MainStageOrders

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev bsDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] bsDualSeminorm

private abbrev bsFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bsFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] bsFormNorm bsFormSeminorm

private abbrev bsFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] bsFormSpace

private abbrev bsReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

private abbrev bsMeanReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (StrongDual ℝ S →L[ℝ] ChartForm V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := StrongDual ℝ S) (F := ChartForm V)

attribute [local instance 2300] bsReaderNorm bsMeanReaderNorm

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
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

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure Stage-A Compact Cutoff `χ` & Scaled Room Bump `η_room` -/
/-! ## Section 3: Generic Pre-State Single-Band Transport Pack & Post-State Executor -/

abbrev bsW (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e : ℝ) : Pos :=
  if isBand1
  then ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos e)⟩
  else ⟨33 * h ^ (e / 2 - e / 640) / 128, by have := Real.rpow_pos_of_pos hpos (e / 2 - e / 640); positivity⟩

abbrev bsD (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e β : ℝ) : Pos :=
  if isBand1
  then ⟨Real.sqrt (h ^ (e + 2 * β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos _)⟩
  else ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos e)⟩

abbrev bsStep (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e β : ℝ) : Pos :=
  ⟨(bsD isBand1 h hpos e β : ℝ) * h ^ β,
    mul_pos (bsD isBand1 h hpos e β).property (Real.rpow_pos_of_pos hpos β)⟩

abbrev bsWbig (h : ℝ) (hpos : 0 < h) (e : ℝ) : Pos :=
  ⟨2 * ((1 + 32 : ℝ) * h ^ (e / 2 - e / 512)),
    by have := Real.rpow_pos_of_pos hpos (e / 2 - e / 512); positivity⟩

section SingleBandPack

universe uM uL

/-- **Generic Pre-State Single-Band Transport Pack & Post-State Executor (`exists_singleBand_transport_pack`)**:
Invoked identically for Band 0 (`isBand1 = false`) and Band 1 (`isBand1 = true`) at any stage
`stage ≥ 0`! Aggregates EVERY pure Stage-A/B/C transport price and returns:
- pure pre-state `(C_mean_coeff, B_mean_hi, attCoeff, bandCap)` (`0 < bandCap < 1`), AND
- the post-state executor chaining `band_room_pack_of_uniform_prices` +
  `run_band_transport_with_elected_rules` (with `C_att = 1`!) for ANY reached partition `E₀`! -/
theorem exists_singleBand_transport_pack
    (isBand1 : Bool) {n q : ℕ} {M : Type uM} {L : Type uL}
    {J_grid : Type*} {S_grid F_sp : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
    [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    -- Fixed installation (`cbk`, `bank`, `atlas`, `geometry`)
    {pos : 0 < n} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n)
    {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} {fields_i : ReferencePulseFields (f := f_i) weight_i weak_i}
    {g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray_i : NativePhysicalSprayAt inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i (f := f_i)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B_i}
    {parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare (E n))
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ (E n))) (basis_grid : Module.Basis J_grid ℝ F_sp)
    -- Stage parameters & band orders
    (stage dv sheetsCap arityCap slots D_max : ℕ) (hslots : 0 < slots) (c_exp : Pos)
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad N_cut N_geo : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (hNgeo :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      max (max (max (S_ord + 2 + Q_data) (Q_ord + Q_data)) (S_ord + m_prim)) (J_neu + K + 2) ≤ N_geo)
    (hNquad : (2 : ℝ) < (N_quad : ℝ) * (twoBandStageAPar n stage dv c_exp).β)
    (hKneu : (2 : ℝ) < (K : ℝ) * ((twoBandStageAPar n stage dv c_exp).β / 2))
    (hPquad : P_quad = twoBandStageASubBallDegree n stage dv D_max c_exp)
    (hSexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (2 : ℝ) < (S_ord : ℝ) * (par.β / 2)
      else (2 : ℝ) < (S_ord : ℝ) * (e / 640 - par.β / 2))
    (hCutExp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then N_cut = 2 * S_ord
      else (S_ord : ℝ) * (e / 640) < (N_cut : ℝ) * (par.β / 2))
    (hQexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * par.β - ((S_ord + n : ℕ) : ℝ) * (par.β / 2)
      else (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * (e / 640) - ((S_ord + n : ℕ) : ℝ) * (par.β / 2))
    -- Pure Stage-A/B/C geometric & sub-ball constants
    (cG G₀ H₀ B_row I_row B_demand M₀_raw γ_cone slowFee₂ c_sub_min c_gap_min M_H_mat c_U : ℝ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hBdem0 : 0 ≤ B_demand)
    (hM0 : 0 ≤ M₀_raw) (hγ : 0 < γ_cone) (hSlow2 : 0 ≤ slowFee₂)
    (hcSub : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2) (hcGap : 0 < c_gap_min)
    (hMHmat : 0 < M_H_mat) (hcU : 0 < c_U)
    (hCbkRat : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
          (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
        z_anc ∈ (cbk.template o true room).window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2),
          ∀ t ∈ nativeSamplingUnitBall ((cbk.template o true room).cell k).d,
          ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', ((cbk.template o true room).cell k).sectionPoint w' + scale • t)
            ∀ r' c' : Fin n, ‖(α • ((cbk.template o true room).cell k).hessian pt) r' c'‖ ≤ M_H_mat) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
        z_anc ∈ (cbk.template o true room).window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
            w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2),
          ∀ t ∈ nativeSamplingUnitBall ((cbk.template o true room).cell k).d,
          ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', ((cbk.template o true room).cell k).sectionPoint w' + scale • t)
            let ξ := ((cbk.template o true room).source k.val).chart
              (1, ((cbk.template o true room).cell k).angle pt)
            let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (((cbk.template o true room).cell k).right pt) (((cbk.template o true room).cell k).left pt)
            let G := α • phaseRowGram pair.1 pair.2
            ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re)) :
    let par := twoBandStageAPar n stage dv c_exp
    let e := blockExponent stage
    let β := par.β
    let countRate : ℝ≥0 := transportOccCountCoeff (n := n) M L sheetsCap slots
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨β, par.beta_pos.le⟩
    ∃ (C_mean_coeff : ℝ) (B_mean_hi : ℝ≥0) (attCoeff : ℕ → ℕ → ℝ) (bandCap : Pos),
      0 ≤ C_mean_coeff ∧ (bandCap : ℝ) < 1 ∧ (∀ N_att P_mom : ℕ, 1 ≤ attCoeff N_att P_mom) ∧
      ∀ (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
        (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window)
        (hScaleSmall : (site.scale : ℝ) ≤ 1)
        (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
        (hExp : site.exponent = e + 2 * β)
        (hAmpLe : site.amplitude ≤ (bandCap : ℝ))
        (phase : Reg → M → ℝ) (wave : Reg → ℝ)
        (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
        (hCostMov : (3 : ℝ) ≤ (rawCost.meanMovement 0 : ℝ))
        (hCostErr : (3 : ℝ) ≤ (rawCost.meanError 0 : ℝ))
        (hCostMean : C_mean_coeff ≤ ((rawCost.mean 0).coefficient : ℝ))
        (T_dem : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
        (V_aux Z_aux : MixedPhysicalWeight Reg n M)
        {own : M → L}
        (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
          (registeredStressCoordinateMetric n)
          (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
              (originalCutoffBody atlas chart (own xm))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
              (originalCutoffBody atlas chart (own xm))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ (β / 2)) xm)
        (E₀ : ReachedGaussianPartition
          (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
              (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
          (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
              (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R)
        (trace : ∀ i : ↥E₀.labels, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R i.val) true)
        (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
        (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
        (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
        (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
        (hArityLe : ∀ i j, arity i j ≤ arityCap)
        (hDimLe : ∀ i : ↥E₀.labels, Module.finrank ℝ (radialMomentAmbient (arity i)) ≤ D_max),
        let h := site.amplitude
        let t : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let t_big : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 512)
        let ρ_sub : ℝ := (c_sub_min / 2) * h ^ (β / (4 * ((D_max : ℝ) + 1)))
        let gap : ℝ := c_gap_min * ((r / 2) * h ^ (β / 2))
        E₀.PhysicalBumps R (bsW isBand1 h site.positive e) →
        (∀ x, E₀.width x ≤ 16 * (bsW isBand1 h site.positive e : ℝ)) →
        (∀ i : ↥E₀.labels, 4 * (bsW isBand1 h site.positive e : ℝ) ≤ E₀.width i.val) →
        (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
          dist (site.chart (own i.val) p) (R i.val).center < 2 * (bsW isBand1 h site.positive e : ℝ)) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window = ball (R i.val).center t) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val)) →
        (∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o) →
        (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
          (R i.val).packet.window t B_row I_row) →
        (∀ i : ↥E₀.labels,
          WeightedJetBound N_geo (bsWbig h site.positive e) (closedBall (R i.val).center (bsWbig h site.positive e : ℝ)) (R i.val).normal.row B_row ∧
          WeightedJetBound N_geo (bsWbig h site.positive e) (closedBall (R i.val).center (bsWbig h site.positive e : ℝ)) (fderiv ℝ (R i.val).normal.row) B_row ∧
          WeightedJetBound N_geo (bsWbig h site.positive e) (closedBall (R i.val).center (bsWbig h site.positive e : ℝ)) (R i.val).normal.frame 2) →
        (∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
          cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2) →
        (∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
          (bsW isBand1 h site.positive e : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀) →
        (∀ i : ↥E₀.labels,
          ForcingJet N_geo (bsW isBand1 h site.positive e) (ball (R i.val).center (8 * (bsW isBand1 h site.positive e : ℝ)))
            (ball (R i.val).center (8 * (bsW isBand1 h site.positive e : ℝ)))
            (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀) →
        (∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target) →
        (∀ b : L, WeightedJetBound (J_neu + K) (bsW isBand1 h site.positive e) (site.obs b)
          (chartTensorField (site.chart b) T_dem.val) B_demand) →
        ∀ (m₂ : ↥E₀.labels → ℕ) (slots₂ : ∀ i : ↥E₀.labels, Fin (m₂ i) ≃ Fin (R i.val).packet.count),
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ‖(R i.val).packet.templateRaw (slots₂ i) z‖ ≤ M₀_raw) →
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₂ i), ∀ u : E n, ‖u‖ = 1 →
          ∃ qIdx, γ_cone / 2 ≤ inner ℝ (((R i.val).packet.templateRaw (slots₂ i) z a).2.1
            (((R i.val).packet.templateRaw (slots₂ i) z a).1 qIdx)) u) →
        (∀ i : ↥E₀.labels, WeightedJetBound (J_neu + K + 1) (bsW isBand1 h site.positive e) (R i.val).packet.window
          ((R i.val).packet.templateRaw (slots₂ i)) slowFee₂) →
        ∀ (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i)),
        ∀ (ht₀ : ∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity i)),
        (∀ (i : ↥E₀.labels) (j_r : Fin (R i.val).packet.count),
          ∀ z ∈ ball (R i.val).center (8 * (bsW isBand1 h site.positive e : ℝ)), ∀ (u) (hu : u ∈ radialMomentBody (arity i)),
          let hj : arity i j_r + 1 = (R i.val).packet.arity j_r := (congrFun (hShape i) j_r).symm
          let θ_u : nativeRadialBodies
              (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                  (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ g_i
                  (originalCutoffBody atlas chart (own i.val))) k => nativeSamplingUnitBall k)
              ((R i.val).packet.sheet j_r) ((R i.val).packet.arity j_r) :=
            ⟨castMarkSource hj ((t₀ i + c_sub_min • u) j_r),
              castMarkSource_mem_nativeRadialBodies' hj
                ((convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec (arity i)).2.1
                  (interior_subset (radialMomentBody_and_haar_spec (arity i)).2.2.1) (ht₀ i) hcSub hcSubHalf).1
                  hu j_r (mem_univ j_r))⟩
          let field := (R i.val).packet.original j_r
          let p_r := (z, field.offset z + ((r / 2) * h ^ (β / 2)) • θ_u.val)
          let pair_r := nativePhysicalPair (R i.val).normal.stress ((R i.val).normal.metric z) (R i.val).packet.basis
            ((R i.val).normal.row z) (fderiv ℝ (R i.val).normal.row z)
            (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
          let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
          ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
            gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
              ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|) →
        ∀ (node_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)), Fin slots → Set.Elem (radialMomentBody (arity v.1)))
          (pack_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)),
            RadialFixedMomentPacket (arity v.1) P_quad slots)
          (_hNodePull : ∀ v l, (node_all v l).val = t₀ v.1 + ρ_sub • ((pack_all v).rule.node l).val)
          (pack_def : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity i) P_quad slots)
          (tag : ℕ → Reg) (_hTagInj : Injective tag)
          (src : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))),
              Fin 1 × Fin slots)) → FixedGaussianMaterial site)
          (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos),
          let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β))).symm
          let roomOf := fun u : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)) =>
            ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)).symm u).1.1
          let pickOf := fun u : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)) =>
            index (roomOf u) ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)).symm u).1.2
          let slotOf := fun u : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)) =>
            ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)).symm u).2.2
          (∀ u : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots)),
            (src u).source = own (roomOf u).val ∧
            (src u).center = physicalLatticeSite (bsStep isBand1 h site.positive e β : ℝ) (pickOf u).2.val ∧
            (src u).frequency =
              ((R (roomOf u).val).packet.original (pickOf u).1).frequency
                (physicalLatticeSite (bsStep isBand1 h site.positive e β : ℝ) (pickOf u).2.val,
                 ((R (roomOf u).val).packet.original (pickOf u).1).offset (physicalLatticeSite (bsStep isBand1 h site.positive e β : ℝ) (pickOf u).2.val) +
                   (R (roomOf u).val).packet.samplingRadius •
                     ((R (roomOf u).val).packet.key (pickOf u).1
                       (radialMomentCommonRead (R (roomOf u).val).packet.sheet (R (roomOf u).val).packet.arity
                         (arity (roomOf u)) (hShape (roomOf u)) (node_all ⟨roomOf u, pickOf u⟩ (slotOf u)))).val) ∧
            keyOwner (tag u.val) = own (roomOf u).val ∧
            keyCenter (tag u.val) = physicalLatticeSite (bsStep isBand1 h site.positive e β : ℝ) (pickOf u).2.val ∧
            keyScale (tag u.val) = bsD isBand1 h site.positive e β ∧
            wave (tag u.val) = (bsD isBand1 h site.positive e β : ℝ) ^ 2 ∧
            phase (tag u.val) = rimAffineOfMat rim (src u)) →
          ∀ (τ : ℝ),
          ∃ (W : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
            (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave stage m_prim
              rawRates rawCost W V_aux Z_aux 0)
            (emb : Fin W.weight.count → Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i (bsStep isBand1 h site.positive e β)))), Fin 1 × Fin slots))),
            Injective emb ∧
            W.weight.mean = 0 ∧
            (∀ u, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
            (∀ u, W.label u = Finsupp.single (tag (emb u).val) 1 ∧
              cover.primary u = tag (emb u).val ∧
              cover.source u = own (roomOf (emb u)).val ∧
              cover.body u ⊆ (site.chart (cover.source u)).target ∧
              (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
              cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (bsW isBand1 h site.positive e : ℝ)) ∩
                closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((bsD isBand1 h site.positive e β : ℝ) * (2 / h ^ β)))) ∧
            cover.countRate = countRate ∧ cover.loss = loss_cov ∧
            KeyCenteredSupport site keyOwner keyCenter (2 * Real.sqrt (n : ℝ) * (bsD isBand1 h site.positive e β : ℝ) * h ^ (-β)) W ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W.weight site.reference
                (site.chart b) z m_prim (Real.sqrt h) site.σ h site.δ 1 1)) ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
                site.σ h site.δ 1 1 (1 / 80 : ℝ))) ∧
            (∀ b z, h * md.value b z ≤ (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))) ∧
            (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, (⟨B_mean_hi, 0⟩ : ForcingSeedRate).Pays h site.δ τ 1 mf ∧
              ∀ k ≤ N_Y, (bsW isBand1 h site.positive e : ℝ) ^ k *
                ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
                  (((site.withMaterialPhases phase wave).chart b).symm : E n → M)) z‖ ≤ mf) ∧
            (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate),
              attCoeff N_att P_mom ≤ (rate_target.coefficient : ℝ) →
              (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
              ∀ (key : Reg) (b : L) (z : E n), z ∈ site.obs b →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W b N_att P_mom
                  (bsD isBand1 h site.positive e β) rate_target τ 0
                  keyOwner keyCenter keyScale key 1 z) := by
  intro par e β countRate loss_cov
  have hn1 : 1 ≤ n := pos
  -- 1. Pure Stage-A cutoffs, partition/guard & uniform overlap prices
  let χ : E n → ℝ := fun y => stageCutoffBump n y
  have hχSpec := stageCutoffBump_spec n
  have compactχ : HasCompactSupport χ := hχSpec.1
  have smoothχ : ContDiff ℝ ∞ χ := hχSpec.2.1
  have plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1 := hχSpec.2.2.1
  have hχSupp : tsupport χ ⊆ closedBall (0 : E n) 2 := hχSpec.2.2.2
  have hEtaEx := exists_roomEtaBump_price n (J_neu + K + 2)
  let B_η := hEtaEx.choose
  have hBη0 := hEtaEx.choose_spec.1
  have hEtaAll := hEtaEx.choose_spec.2
  have hPartEx := smallMaterialBump_partition_and_guard_prices atlas geometry (J_neu + K + 2)
  let B_p := hPartEx.choose
  let B_g := hPartEx.choose_spec.choose
  have hBp0 := hPartEx.choose_spec.choose_spec.1
  have hBg0 := hPartEx.choose_spec.choose_spec.2.1
  have hPartAll := hPartEx.choose_spec.choose_spec.2.2
  have hOvEx := uniform_window_tensorSection_overlap_all atlas geometry (J_neu + K)
  let C_ov := hOvEx.choose
  have hCov1 := hOvEx.choose_spec.1
  have hOvAll := hOvEx.choose_spec.2
  -- 2. Finite `cbk` cokernel, box & ground-stress oscillation/jet bounds
  have hCbkEx := cbk_halfRadius_cokernel_and_box_bounds hDimS cbk hsmoothShape hsmoothJet
  let c_pd := hCbkEx.choose
  let M_ξ := hCbkEx.choose_spec.choose
  let M_ll := hCbkEx.choose_spec.choose_spec.choose_spec.choose
  have hCbkSp := hCbkEx.choose_spec.choose_spec.choose_spec.choose_spec
  have hc_pd := hCbkSp.1
  have hMξPos := hCbkSp.2.1
  have hMllPos := hCbkSp.2.2.2.1
  have hCbkBox := hCbkSp.2.2.2.2.1
  have hCbkIntrEx := hCbkSp.2.2.2.2.2 I_row hIrow0
  let c_intr := hCbkIntrEx.choose
  have hcIntr := hCbkIntrEx.choose_spec.1
  have hCbkCokAll := hCbkIntrEx.choose_spec.2
  have hCbkColEx :=
    cbk_halfRadius_groundStress_lip_and_jets cbk hsmoothShape hsmoothJet I_row B_row hIrow0 hBrow0 (J_neu + K + 1)
  let C_osc := hCbkColEx.choose
  let B_raw_col := hCbkColEx.choose_spec.choose
  have hCosc0 := hCbkColEx.choose_spec.choose_spec.1
  have hBraw0 := hCbkColEx.choose_spec.choose_spec.2.1
  have hCbkColAll := hCbkColEx.choose_spec.choose_spec.2.2
  -- 3. Room kernel-projector, graph, dual-frame, synthesis & segment prices
  let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
  let Q_data := max (J_neu + K + 2) Q_quad
  let N_j := max (S_ord + 2 + Q_data) (S_ord + m_prim)
  have hKerDualEx :=
    exists_room_kernelPart_graph_and_dual_jets (n := n) (k := criticalDim n - n) (M := M)
      (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      N_j I_row B_row (1 + I_row * B_row) hIrow0 hBrow0 (by positivity)
  let M_P := hKerDualEx.choose
  let M_dP := hKerDualEx.choose_spec.choose
  let M_incl := hKerDualEx.choose_spec.choose_spec.choose
  let P₁_dual := hKerDualEx.choose_spec.choose_spec.choose_spec.choose
  have hKerDualSp := hKerDualEx.choose_spec.choose_spec.choose_spec.choose_spec
  have hMP0 := hKerDualSp.1
  have hMdP0 := hKerDualSp.2.1
  have hMincl0 := hKerDualSp.2.2.1
  have hP10 := hKerDualSp.2.2.2.1
  have hKerDualAll := hKerDualSp.2.2.2.2
  let R₀_syn : ℝ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
  have hSynEx :=
    normalSynthesisMap_jet_of_normalMeanChart (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      j₀ N_geo B_row R₀_syn (1 + I_row) 2 1 hBrow0 (by dsimp only [R₀_syn]; positivity) (by linarith only [hIrow0]) (by norm_num) zero_le_one
  let E_syn := hSynEx.choose
  have hEsyn0 := hSynEx.choose_spec.1
  have hSynAll := hSynEx.choose_spec.2
  have hSegEx :=
    exists_room_stressArrays_segment_bound (n := n) (k := criticalDim n - n) (M := M) (κ := Fin n)
      j₀ S_ord m_prim ((n : ℝ) * M_H_mat) c_pd M_ξ M_P M_dP M_incl cG G₀ H₀
      (by positivity) hc_pd hMξPos.le hMP0 hMdP0 hMincl0 hcG hG₀ hH₀
  let C₀_seg := hSegEx.choose
  have hC0seg0 := hSegEx.choose_spec.1
  have hSegAll := hSegEx.choose_spec.2
  -- 4. Two-pass uniform quadrature, angular norm, mass, slow-jet & continuum-transport prices
  let D₀ := 3 * S_ord
  let cap := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
  have hAngEx1 :=
    exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) 1 hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap
  let M_ang := hAngEx1.choose
  let m_mass := hAngEx1.choose_spec.choose
  let M_mass := hAngEx1.choose_spec.choose_spec.choose
  have hAngSp1 := hAngEx1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hMang1 := hAngSp1.1
  have hmMassPos := hAngSp1.2.1
  have hMmass1 := hAngSp1.2.2.1
  have hMassAll := hAngSp1.2.2.2.2.2.1
  have hAngQuadDummy := hAngSp1.2.2.2.2.2.2
  let C_ratio : ℝ := max 1 (M_ang / c_gap_min)
  have hCrat1 : 1 ≤ C_ratio := le_max_left 1 _
  have hCbkSlowEx :=
    cbk_halfRadius_pullback_slow_jets cbk hsmoothShape hsmoothJet Q_data D_max B_row C_ratio hBrow0 (zero_le_one.trans hCrat1)
  let L_hx := hCbkSlowEx.choose
  let L_slow := hCbkSlowEx.choose_spec.choose
  have hLhx1 := hCbkSlowEx.choose_spec.choose_spec.1
  have hLslow0 := hCbkSlowEx.choose_spec.choose_spec.2.1
  have hCbkSlowAll := hCbkSlowEx.choose_spec.choose_spec.2.2
  have hUnifTrEx :=
    exists_uniform_angDim_transport_prices (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      (Module.finBasis ℝ (StressCoordinateModel n)) j₀
      S_ord Q_ord Q_quad (J_neu + K + 1) 1 m_prim N_cut (max (J_obs + 1) (m_prim + 3)) D_max
      χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
      ((n : ℝ) * M_H_mat) c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E_syn C₀_seg P₁_dual
      c_intr c_U B_η B_g
      (by positivity) hc_pd hMξPos.le hLhx1 hLslow0 hMP0 hMdP0 hMincl0 (zero_le_one.trans hCrat1)
      hcG hG₀ hH₀ hEsyn0 hC0seg0 hP10 hcIntr hcU hBη0 hBg0
  let C_hist := hUnifTrEx.choose
  let M_c_box := hUnifTrEx.choose_spec.choose
  let L_q := hUnifTrEx.choose_spec.choose_spec.choose
  let M_room_1 := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose
  let E_str := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let R_pad := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let C_env := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let C_tr := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let P_prof_B := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let C_att_B := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hUnifTrSp := hUnifTrEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hChist1 := hUnifTrSp.1
  have hMr10 := hUnifTrSp.2.2.2.1
  have hRpadPos := hUnifTrSp.2.2.2.2.1
  have hCenv0 := hUnifTrSp.2.2.2.2.2.1
  have hCtr0 := hUnifTrSp.2.2.2.2.2.2.1
  have hPprofPos := hUnifTrSp.2.2.2.2.2.2.2.1
  have hCattPos := hUnifTrSp.2.2.2.2.2.2.2.2.1
  have hUnifHist := hUnifTrSp.2.2.2.2.2.2.2.2.2.1
  have hUnifHom := hUnifTrSp.2.2.2.2.2.2.2.2.2.2.1
  have hUnifProj := hUnifTrSp.2.2.2.2.2.2.2.2.2.2.2.1
  have hUnifTr := hUnifTrSp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUnifProf := hUnifTrSp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAngEx2 :=
    exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap
  let A_quad := hAngEx2.choose_spec.choose_spec.choose_spec.choose
  let E_quad := hAngEx2.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hAngSp2 := hAngEx2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hAq0 := hAngSp2.2.2.2.1
  have hEq0 := hAngSp2.2.2.2.2.1
  have hQuadAll := hAngSp2.2.2.2.2.2.2
  -- 5. Uniform room sub-ball mean prices, `B_σ_cap`, `C_sqrt`, `B_pos`, and pre-state output fees
  have hRoomMeanEx1 :=
    exists_uniform_room_subBall_mean_prices (V := StrongDual ℝ (StressCoordinateModel n))
      n n sheetsCap (max (M₀_raw / m_mass + 1) M₀_raw) (γ_cone / (4 * M_mass)) (div_pos hγ (by positivity))
  let reserve_m := hRoomMeanEx1.choose
  have hResPos := hRoomMeanEx1.choose_spec.1
  have hRoomMeanEx2 :=
    hRoomMeanEx1.choose_spec.2 (J_neu + K + 1) (max 1 (max B_raw_col slowFee₂)) (le_max_left 1 _)
  let C_wt := hRoomMeanEx2.choose
  let C_gram := hRoomMeanEx2.choose_spec.choose
  let C_off := hRoomMeanEx2.choose_spec.choose_spec.choose
  let C_resp := hRoomMeanEx2.choose_spec.choose_spec.choose_spec.choose
  have hRoomMeanSp := hRoomMeanEx2.choose_spec.choose_spec.choose_spec.choose_spec
  have hCwt0 := hRoomMeanSp.1
  have hCgram0 := hRoomMeanSp.2.1
  have hCoff0 := hRoomMeanSp.2.2.1
  have hCresp0 := hRoomMeanSp.2.2.2.1
  have hRoomMeanSpec := hRoomMeanSp.2.2.2.2
  let C_scale : ℝ := reserve_m * (1 + ‖integerFeedbackStressRead j₀‖ * B_demand)
  have hCscale0 : 0 ≤ C_scale := by dsimp only [C_scale]; positivity
  let J_max := J_neu + K + 1
  let C_S : ℝ := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
  let B_base : ℝ := C_scale * C_wt
  let B_σ_cap : ℝ := B_base + 2 * C_S * (B_demand + B_base)
  have hBσCap0 : 0 ≤ B_σ_cap := by dsimp only [B_σ_cap, B_base, C_S]; positivity
  let M_room : ℝ := B_σ_cap * M_room_1
  have hMroom0 : 0 ≤ M_room := mul_nonneg hBσCap0 hMr10
  have hSqrtEx := exists_sqrt_on_floor_price n (J_neu + 1) B_σ_cap hBσCap0
  let C_sqrt := hSqrtEx.choose
  have hCsqrt0 := hSqrtEx.choose_spec.1
  have hSqrtAll := hSqrtEx.choose_spec.2
  let B_force_base : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
  let B_force_step : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
  let B_force_max_cap : ℝ := max B_force_base (B_force_step * (B_demand + B_base))
  let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
  let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
  let B_pos : ℝ := normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max_cap
  have hRrow0 : 0 ≤ R_row_sum := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hBrow0
  have hBforceCap0 : 0 ≤ B_force_max_cap := le_max_of_le_left (by dsimp only [B_force_base]; positivity)
  have hBpos0 : 0 ≤ B_pos :=
    mul_nonneg (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num)) hBforceCap0
  let chartMean := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J_neu) J_neu
  let B_tot_mean : ℝ := (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((chartMean : ℝ) * B_pos)
  have hBtot0 : 0 ≤ B_tot_mean := by dsimp only [B_tot_mean]; positivity
  let B_mean_hi : ℝ≥0 := ⟨B_tot_mean, hBtot0⟩
  let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
  let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
  let chartAtt (N_att : ℕ) := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside N_att) N_att
  let attCoeff (N_att P_mom : ℕ) : ℝ :=
    max 1 (max (countRate : ℝ) 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))))
  let T_pk := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (m_prim + 2)
  let P_tr_val : ℝ := packetTransitionPrice T_pk (m_prim + 2) *
    spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof_B + C_env (m_prim + 3) 0)
  let Q_str_val : ℝ := (gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m_prim : ℝ) * (E_str : ℝ)
  -- 6. Single pre-state amplitude ceiling `bandCap < 1` via `exists_singleBand_transport_caps`
  have hCenvObs0 : 0 ≤ C_env (J_obs + 1) 0 := hCenv0 (J_obs + 1) ((le_max_left _ _).trans hQord) 0
  have hCapsEx :=
    exists_singleBand_transport_caps isBand1 n stage dv D_max hn1 c_exp
      sheetsCap (physicalMaterialOverlap (n := n) M L) K J_obs J_neu S_ord Q_ord P_quad N_quad N_cut
      hK hNquad hKneu hPquad hSexp hCutExp hQexp
      r c_sub_min c_gap_min C_ratio M_ang M_mass M₀_raw γ_cone C_osc
      B_row I_row M_P M_ll c_intr B_p B_g C_gram C_wt C_tr C_ov C_scale B_demand
      C_hist R_pad P_prof_B (C_env (J_obs + 1) 0) M_ξ A_quad E_quad M_room C_sqrt
      P_tr_val Q_str_val B_tot_mean (countRate : ℝ)
      hr hcSub hcSubHalf hcGap hCrat1 hMmass1 hγ hcIntr
      hBp0 hBg0 hCgram0 hCwt0 hCtr0 (zero_le_one.trans hCov1) hCscale0 hBdem0 hChist1
      hRpadPos hPprofPos hCenvObs0 hMξPos.le hAq0 hEq0 hMroom0 hCsqrt0
      hBrow0 hIrow0 hMP0 hMllPos.le hCosc0 hM0 hBtot0
      ‖integerFeedbackStressRead j₀‖ (norm_nonneg _) m_prim
  have hεPos := hCapsEx.1
  have hε1 := hCapsEx.2.1
  have hε2 := hCapsEx.2.2.1
  let bandCap := hCapsEx.2.2.2.choose
  have hCapLt1 := hCapsEx.2.2.2.choose_spec.1
  have hCapsAll := hCapsEx.2.2.2.choose_spec.2
  refine ⟨B_tot_mean, B_mean_hi, attCoeff, bandCap, hBtot0, hCapLt1, fun _ _ => le_max_left 1 _, ?_⟩
  -- 7. Post-state execution for ANY reached partition `E₀`
  intro site rim hatlas hwin hScaleSmall hm hm1 hExp hAmpLe phase wave rawRates rawCost
    hCostMov hCostErr hCostMean T_dem V_aux Z_aux own R E₀ trace arity hShape hCntPos hCntLe hArityLe hDimLe
    h t t_big ρ_sub gap hBumps hWidthLe hWidthGe hCover2 hWinEq hWinObs hObsWin
    hPaidRow hBigJets hGram hPosG hRawHess hDemandSm hDemandJet m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ hSubBallRes node_all pack_all hNodePull pack_def tag hTagInj src keyOwner keyCenter keyScale
    index roomOf pickOf slotOf hSrcMatch τ
  let w : Pos := bsW isBand1 h site.positive e
  let d : Pos := bsD isBand1 h site.positive e β
  let r_step : Pos := bsStep isBand1 h site.positive e β
  let w_big : Pos := bsWbig h site.positive e
  let live := site.withMaterialPhases phase wave
  let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
  have hCAll := hCapsAll h site.positive hAmpLe
  have hCA := hCAll.1
  have hw1' := hCA.1
  have hdw' := hCA.2.1
  have hstepd' := hCA.2.2.1
  have hd1' := hCA.2.2.2.1
  have hwwbig' := hCA.2.2.2.2.1
  have hwbig1' := hCA.2.2.2.2.2.1
  have hw2t' := hCA.2.2.2.2.2.2.1
  have hδd2' := hCA.2.2.2.2.2.2.2.1
  have hδw' := hCA.2.2.2.2.2.2.2.2.1
  have hδd' := hCA.2.2.2.2.2.2.2.2.2.1
  have hSqrtδw' := hCA.2.2.2.2.2.2.2.2.2.2.1
  have hδ1' := hCA.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoarseW' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwInvδ' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgap1' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8wt' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8wwbig' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCB := hCAll.2.1
  have hOsc1' := hCB.1
  have hOscCone' := hCB.2.1
  have hRatioGap' := hCB.2.2.1
  have hPair' := hCB.2.2.2.1
  have hCok' := hCB.2.2.2.2.1
  have hPcl' := hCB.2.2.2.2.2.1
  have hCutReach' := hCB.2.2.2.2.2.2.1
  have hCutAnn' := hCB.2.2.2.2.2.2.2.1
  have hPad' := hCB.2.2.2.2.2.2.2.2.1
  have hPadBig' := hCB.2.2.2.2.2.2.2.2.2.1
  have hTailEnv1' := hCB.2.2.2.2.2.2.2.2.2.2.1
  have hRatio' := hCB.2.2.2.2.2.2.2.2.2.2.2
  have hCC := hCAll.2.2
  have hCRθ1' := hCC.1
  have hContr' := hCC.2.1
  have hPosCap' := hCC.2.2.1
  have hPaidPos0 := hCC.2.2.2.1
  have hMean1Val0 := hCC.2.2.2.2.1
  have hPaidErr0 := hCC.2.2.2.2.2.1
  have hVelAbs0 := hCC.2.2.2.2.2.2.1
  have hErrAbs0 := hCC.2.2.2.2.2.2.2
  have hSiteδ : site.δ = h ^ (e + 2 * β) := by
    change site.amplitude ^ site.exponent = _; rw [hExp]
  have hLiveδ : live.δ = h ^ (e + 2 * β) := hSiteδ
  have hwVal : (w : ℝ) = if isBand1 then Real.sqrt (h ^ e) else 33 * h ^ (e / 2 - e / 640) / 128 := by
    cases isBand1 <;> rfl
  have hdVal : (d : ℝ) = if isBand1 then Real.sqrt (h ^ (e + 2 * β)) else Real.sqrt (h ^ e) := by
    cases isBand1 <;> rfl
  have hρSubPos : 0 < ρ_sub := mul_pos (half_pos hcSub) (Real.rpow_pos_of_pos site.positive _)
  have hGapPos : 0 < gap := mul_pos hcGap (mul_pos (half_pos hr) (Real.rpow_pos_of_pos site.positive _))
  have h8wPos : 0 < 8 * (w : ℝ) := mul_pos (by norm_num) w.property
  have h4wPos : 0 < 4 * (w : ℝ) := mul_pos (by norm_num) w.property
  have hPriceEqs := site_atlas_window_prices_eq hatlas hwin
  -- Instantiate `partSq`, `guard`, and `η_room`
  have hPartInst := hPartAll hatlas hwin hScaleSmall R E₀ w hBumps hCover2
  let partSq := hPartInst.choose
  let guard := hPartInst.choose_spec.choose
  have hPartSpec := hPartInst.choose_spec.choose_spec
  have hEtaSpec (i : ↥E₀.labels) := hEtaAll (R i.val).center w
  have hBall8Win (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window := by
    rw [hWinEq i]; exact ball_subset_ball (by rw [hwVal]; exact h8wt')
  have hBall8Big (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ closedBall (R i.val).center (w_big : ℝ) :=
    (ball_subset_ball (by rw [hwVal]; exact h8wwbig')).trans ball_subset_closedBall
  have hRowBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).1
  have hDerBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (fderiv ℝ (R i.val).normal.row) B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.1
  have hFrBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.frame 2 :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.2
  -- Cokernel closeness & projector closeness from `norm_sub_le_of_weightedJet1`
  have hNj1 : 1 ≤ N_j := by dsimp only [N_j, Q_data]; omega
  have hNjLeGeo : N_j ≤ N_geo := by
    have h1 := hNgeo; dsimp only [N_j, Q_data, Q_quad] at h1 ⊢; omega
  have hCloseCok (i : ↥E₀.labels) (z : E n) (hz : z ∈ ball (R i.val).center (8 * (w : ℝ))) :
      ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ *
        ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤
          min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))) := by
    have hRow1 : WeightedJetBound 1 w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row :=
      weightedJetBound_mono_order_set (hNj1.trans hNjLeGeo) Subset.rfl (hRowBig i)
    have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball
      ((R i.val).normal.rowSmooth.mono ((hBall8Win i).trans (R i.val).packet.inDomain)) hRow1
      (mem_ball_self h8wPos) hz
    have hDist : ‖z - (R i.val).center‖ ≤ 8 * (w : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using (mem_ball.mp hz).le
    have hMetEq : (R i.val).normal.metric (R i.val).center = registeredStressCoordinateMetric n :=
      congrFun (R i.val).metric_eq _
    have hInv : ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤ I_row := by
      rw [hMetEq]; exact ((hPaidRow i).1 (R i.val).center (hBall8Win i (mem_ball_self h8wPos))).2.2.1
    have h1 : ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ ≤ (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) :=
      hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hBrow0 w_big.property.le))
    exact (mul_le_mul h1 hInv (norm_nonneg _) (mul_nonneg (div_nonneg hBrow0 w_big.property.le) h8wPos.le)).trans (by rw [hwVal]; exact hCok')
  have hGeoJets :
      ∀ (i : ↥E₀.labels),
        let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
          (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain)
          (closure (ball (R i.val).center (4 * (w : ℝ)))) (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _)
          (by rw [closure_ball _ h4wPos.ne']; exact closedBall_subset_ball (by linarith only [w.property]))
        let graph := purchasedGlobalKernelGraph D_Obig (R i.val).center (ball (R i.val).center (8 * (w : ℝ)))
          isOpen_ball (mem_ball_self h8wPos) Subset.rfl
          (fun z hz => (hCloseCok i z hz).trans_lt (by linarith only [hε1]))
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x)) M_P ∧
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x))) M_dP ∧
        ForcingJet Q_data w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          graph.inclusion M_incl ∧
        (∀ (z₀ : E n) (_hz₀ : z₀ ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z₀).ker),
          (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + I_row * B_row) →
          ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
            (∀ a, ContDiffOn ℝ ∞ (dual a) (ball (R i.val).center (8 * (w : ℝ)))) ∧
            (∀ y ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ t : StressCoordinateModel n,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
                ((R i.val).normal.row y) ((R i.val).normal.row y t) =
                ∑ a, dual a y t • materialKernelRows D_Obig z₀ basisZ y a) ∧
            ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              ∀ a : Fin n, ∀ t : StressCoordinateModel n,
                ForcingJet m_prim obs (ball (R i.val).center (8 * (w : ℝ))) {x} (fun y => dual a y t) (‖t‖ * P₁_dual)) ∧
        (∀ (z : E n) (_hz : z ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z).ker),
          (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
          ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
            (ξ₀ : StrongDual ℝ (E n)),
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
            let W := physicalCoframe H₀ hSymm hPos
            let Tw := (physicalStressArrays (R i.val).normal.stress (site.G ∘ ((site.chart (own i.val)).symm : E n → M))
              (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
            ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d w C₀_seg) := by
    intro i D_Obig graph
    have hKD := hKerDualAll D_Obig (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball
      (R i.val).center (mem_ball_self h8wPos) Subset.rfl (fun x _ => congrFun (R i.val).metric_eq x)
      w_big hwbig1'
      (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl (hRowBig i))
      (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl (hDerBig i))
      (fun x hx => ((hPaidRow i).1 x (hBall8Win i hx)).2.2.1)
      (fun z hz => (hCloseCok i z hz).trans (by linarith only [hε1]))
    have hPFJ := hKD.1
    have hDFJ := hKD.2.1
    have hInclFJ := hKD.2.2.1
    have hDualAt := hKD.2.2.2
    have hQdataLeNj : Q_data ≤ N_j := by dsimp only [N_j]; omega
    have hSmLeNj : S_ord + m_prim ≤ N_j := le_max_right _ _
    have hmLeNj : m_prim ≤ N_j := (Nat.le_add_left _ _).trans hSmLeNj
    refine ⟨hPFJ, hDFJ, ⟨hInclFJ.smooth, hInclFJ.budget.1.of_le (by exact_mod_cast hQdataLeNj),
        weightedJetBound_mono_order_set hQdataLeNj Subset.rfl hInclFJ.budget.2⟩,
      fun z₀ hz₀ basisZ hCoordBd => ?_, fun z hz basisZ hBasBd H₀ hSymm hPos ξ₀ hHX W Tw x hx => ?_⟩
    · have hPclose (y : E n) (hy : y ∈ ball (R i.val).center (8 * (w : ℝ))) :
          ‖metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row y) -
            metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row z₀)‖ * (2 * M_P + 1) ≤ 1 / 2 := by
        have hP1 := weightedJetBound_mono_order_set hNj1 Subset.rfl hPFJ.budget.2
        have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball hPFJ.smooth hP1 hz₀ hy
        have hDist : ‖y - z₀‖ ≤ 16 * (w : ℝ) := by
          have h1 : dist y (R i.val).center < 8 * (w : ℝ) := mem_ball.mp hy
          have h2 : dist z₀ (R i.val).center < 8 * (w : ℝ) := mem_ball.mp hz₀
          rw [← dist_eq_norm]
          linarith only [dist_triangle_right y z₀ (R i.val).center, h1, h2]
        have h3 : ‖metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row y) -
            metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row z₀)‖ ≤
            (M_P / (w_big : ℝ)) * (16 * (w : ℝ)) :=
          hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hMP0 w_big.property.le))
        exact (mul_le_mul_of_nonneg_right h3 (by linarith only [hMP0])).trans (by rw [hwVal]; exact hPcl')
      have hDualEx := hDualAt z₀ hz₀ basisZ hCoordBd hPclose
      refine ⟨hDualEx.choose, hDualEx.choose_spec.1, hDualEx.choose_spec.2.1, fun obs hObsW x hx a t' => ?_⟩
      have hJ := hDualEx.choose_spec.2.2 obs hObsW x hx a t'
      exact ⟨hJ.smooth, hJ.budget.1.of_le (by exact_mod_cast hmLeNj),
        weightedJetBound_mono_order_set hmLeNj Subset.rfl hJ.budget.2⟩
    · have hBase := room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
        (R i.val).normal (R i.val).tensor_eq (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))
        (ball (R i.val).center (4 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ))) (R i.val).packet.window
        isOpen_ball isOpen_ball (ball_subset_ball (by linarith only [w.property]))
        (by rw [closure_ball _ h4wPos.ne']; exact closedBall_subset_ball (by linarith only [w.property]))
        (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _) ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
        (closedBall (R i.val).center (2 * (w : ℝ))) (isCompact_closedBall _ _)
        (closedBall_subset_ball (by linarith only [w.property])) J_neu N_geo
        (by have := hNgeo; dsimp only at this; omega) w w (by rw [hwVal]; exact hw1')
        (by rw [hwVal]; exact hw2t') (by rw [hwVal]; exact hw2t')
        (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
        (fun z' hz' => hGram (own i.val) z' (hWinObs i (hBall8Win i hz')))
        (fun m' hm' z' hz' => hPosG (own i.val) m' hm' z' (hWinObs i (hBall8Win i hz')))
        (fun D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site (own i.val) w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
      have hSmLeGeo : S_ord + m_prim ≤ N_geo := hSmLeNj.trans hNjLeGeo
      have hGeoSm : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart (own i.val)).symm : E n → M))
          D_Obig.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
          (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ))) w w (S_ord + m_prim) cG G₀ R₀_syn (1 + I_row) 2 1 :=
        { hBase.2.2.2.1 with
          position := fun k hk => hBase.2.2.2.1.position k (hk.trans hSmLeGeo)
          rows := fun k h1 h2 => hBase.2.2.2.1.rows k h1 (h2.trans hSmLeGeo)
          frameJets := fun k hk => hBase.2.2.2.1.frameJets k (hk.trans hSmLeGeo) }
      have hHessSm : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀ :=
        ⟨(hRawHess i).smooth, (hRawHess i).budget.1.of_le (by exact_mod_cast hSmLeGeo),
          weightedJetBound_mono_order_set hSmLeGeo Subset.rfl (hRawHess i).budget.2⟩
      have hP_w : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y)) M_P :=
        ⟨hPFJ.smooth, hPFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
          weightedJetBound_mono_width (by rw [hwVal]; exact hwwbig')
            (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hPFJ.budget.2)⟩
      have hD_w : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fderiv ℝ (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y))) M_dP :=
        ⟨hDFJ.smooth, hDFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
          weightedJetBound_mono_width (by rw [hwVal]; exact hwwbig')
            (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hDFJ.budget.2)⟩
      exact hSegAll hm hm1 D_Obig (R i.val).tensor_eq (registeredStressCoordinateMetric n)
        (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball Subset.rfl (fun y _ => congrFun (R i.val).metric_eq y)
        w d (by rw [hwVal]; exact hw1') R₀_syn (1 + I_row) 2 1 hGeoSm hHessSm hP_w hD_w
        z hz basisZ hBasBd H₀ hSymm hPos ξ₀ hHX x hx
        (fun s' hs' => (convex_ball (R i.val).center (8 * (w : ℝ))).segment_subset hz hx
          (by rw [segment_eq_image']; exact ⟨s', hs', rfl⟩))
  -- 8. Run `band_room_pack_of_uniform_prices`
  have hScaleGap : ((r / 2) * h ^ (β / 2)) * M_ang ≤ C_ratio * gap := by
    have h1 : M_ang / c_gap_min ≤ C_ratio := le_max_right 1 _
    have h2 : M_ang ≤ C_ratio * c_gap_min := (div_le_iff₀ hcGap).mp h1
    dsimp only [gap]
    calc
      (r / 2) * h ^ (β / 2) * M_ang ≤ (r / 2) * h ^ (β / 2) * (C_ratio * c_gap_min) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_ratio * (c_gap_min * ((r / 2) * h ^ (β / 2))) := by ring
  have hRoomPack := band_room_pack_of_uniform_prices cbk hr bank hsmoothShape hsmoothJet
    site hm hm1 R E₀ trace arity hShape D_max hDimLe
    w d r_step w_big (β / 2) (half_pos par.beta_pos).le
    (by rw [hwVal]; exact hw1') (by rw [hwVal, hdVal]; exact hdw') (by rw [hwVal]; exact hwwbig')
    K J_obs J_neu m_prim S_ord Q_ord P_quad N_quad 1 N_cut hQuadLeNeu
    χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
    guard (fun i z => roomEtaBump n ((w : ℝ)⁻¹ • (z - (R i.val).center))) B_g B_η hBg0 hBη0
    (fun i => ⟨hPartSpec.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.2.1 i,
      hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i⟩)
    (fun i => hEtaSpec i) hBall8Win hWinObs hObsWin
    t B_row I_row cG G₀ H₀ (by rw [hwVal]; exact hw2t') hBrow0 hIrow0 hcG hG₀ hH₀
    N_geo hNgeo hPaidRow hRowBig hDerBig hFrBig hGram hPosG hRawHess
    M₀_raw γ_cone slowFee₂ hM0 hγ hSlow2 m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ c_sub_min ρ_sub gap hcSub hcSubHalf
    hρSubPos
    (by
      dsimp only [ρ_sub]
      have hPow1 : h ^ (β / (4 * ((D_max : ℝ) + 1))) ≤ 1 :=
        Real.rpow_le_one site.positive.le (hAmpLe.trans hCapLt1.le)
          (div_nonneg par.beta_pos.le (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg D_max) zero_le_one)))
      exact mul_le_of_le_one_right (half_pos hcSub).le hPow1)
    hGapPos hgap1' hSubBallRes
    M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
    C_ratio E_syn M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room_1 C_tr R_pad B_σ_cap
    E_str C_env hmMassPos hMmass1 hMHmat hc_pd hMllPos.le hcIntr hCosc0 hBraw0 hEsyn0
    hMP0 hMincl0 hChist1 hCtr0 hBσCap0
    hOsc1' hOscCone' (by rw [hwVal]; exact hRatioGap') hScaleGap (by rw [hwVal, hdVal]; exact hPair')
    (by rw [hwVal, hdVal]; exact hPad')
    (min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1))))) hεPos.le hε1 hε2 hCloseCok
    hGeoJets
    (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
    (fun o room k => ⟨fun z_anc hz w' hw' sc hsc t' ht' α hα =>
        let hB := hCbkBox o true room k z_anc hz w' hw' sc hsc t' ht' α hα
        ⟨hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩,
      hCbkCokAll o true room k⟩)
    hCbkRat
    (fun i room k z_anc hz stem hTube L_s α₀ L_α hLs hLα hSh hαM =>
      hCbkSlowAll (Module.finrank ℝ (radialMomentAmbient (arity i))) (hDimLe i) (own i.val) true room k
        z_anc hz stem (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball w w_big
        (by rw [hwVal]; exact hwwbig') gap hGapPos
        hgap1' (by rw [hwVal]; exact hRatioGap')
        (R i.val).normal.row ((R i.val).normal.rowSmooth.mono ((hBall8Win i).trans (R i.val).packet.inDomain))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only [Q_data, Q_quad] at this ⊢; omega) Subset.rfl (hRowBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only [Q_data, Q_quad] at this ⊢; omega) Subset.rfl (hDerBig i))
        hTube (physicalLatticeSite (r_step : ℝ) (fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋))
        _ ((isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_fst))).inter
          ((room_subBall_ang_open_nbhd (arity i) (ht₀ i) hcSub hcSubHalf hρSubPos
            (by dsimp only [ρ_sub]; exact mul_le_of_le_one_right (half_pos hcSub).le
              (Real.rpow_le_one site.positive.le (hAmpLe.trans hCapLt1.le)
                (div_nonneg par.beta_pos.le (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg D_max) zero_le_one)))))).1.preimage continuous_snd))
        (fun _ hq => hq.1) 0 L_s α₀ L_α hLs hLα hSh hαM)
    (fun i room k => ⟨(hCbkColAll (own i.val) true room k).1, fun z_anc hz stem hTube =>
      (hCbkColAll (own i.val) true room k).2 z_anc hz stem (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w_big
        (R i.val).normal.row (R i.val).normal.frame
        ((R i.val).normal.rowSmooth.mono ((ball_subset_ball (by linarith only [w.property])).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        ((R i.val).normal.frameSmooth.mono ((ball_subset_ball (by linarith only [w.property])).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith only [w.property])) (hRowBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith only [w.property])) (hDerBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith only [w.property])) (hFrBig i))
        hTube (fun x hx => ⟨_, ContinuousLinearMap.ext fun v => ((hPaidRow i).1 x (hBall8Win i (ball_subset_ball (by linarith only [w.property]) hx))).2.1 v,
          ((hPaidRow i).1 x (hBall8Win i (ball_subset_ball (by linarith only [w.property]) hx))).2.2.1⟩)⟩)
    (fun i j => sheetLaw_mass_bounds_of_shape (R i.val) (arity i) (hShape i) (hArityLe i) hMassAll j)
    (fun i => (hAngQuadDummy (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).1)
    hUnifHist hUnifHom hUnifProj hUnifTr
  -- 9. Run `run_band_transport_with_elected_rules`
  have hCRθ1 :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      C_R * θ_eff ≤ 1 := by
    rw [hwVal, hdVal]; exact hCRθ1'
  have hBposLe :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_max := max B_force_base (B_force_step * B₀)
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos := by
    intro C_room C_R θ_eff B₀ B_force_max
    have hB0Le : B₀ ≤ B_demand + B_base := by
      dsimp only [B₀]
      have h1 := mul_le_mul_of_nonneg_right hCRθ1 (mul_nonneg hCscale0 hCwt0)
      linarith only [h1]
    have hFmaxLe : B_force_max ≤ B_force_max_cap :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left hB0Le (by dsimp only [B_force_step]; positivity))
    have hEq : 2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) =
        normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max := by
      unfold normalMeanGeometryPrice halfCoefficientJetBudget; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hFmaxLe (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num))
  have hPaidPos' :
      h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
        ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * live.δ ^ (-3 / 2 : ℝ)) := by
    rw [hPriceEqs.1 J_neu, hLiveδ]
    have h1 : h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * (w : ℝ)⁻¹) ≤
        (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * (h ^ (e + 2 * β)) ^ (-3 / 2 : ℝ)) := by
      rw [hwVal]; exact hPaidPos0
    exact h1.trans (mul_le_mul_of_nonneg_right hCostMov (by positivity))
  have hPaidErr1 := hPaidErr0
  rw [← hwVal, ← hdVal] at hPaidErr1
  have hPaidErr' := hPaidErr1.trans (mul_le_mul_of_nonneg_right hCostErr (Real.rpow_nonneg site.positive.le _))
  have hRunEx :=
    run_band_transport_with_elected_rules (q := q) j₀ j_grid β_grid basis_grid site rim phase wave
      stage m_prim par rawRates rawCost T_dem V_aux Z_aux R E₀ arity hShape sheetsCap slots hslots hCntPos hCntLe
      w d r_step w_big (β / 2) (half_pos par.beta_pos).le rfl
      (by rw [hwVal]; exact hw1') (by rw [hwVal, hdVal]; exact hdw')
      (by rw [hdVal]; exact hstepd') (by rw [hdVal]; exact hd1')
      (by rw [hwVal]; exact hwwbig') (by rw [hSiteδ, hdVal]; exact hδd2')
      (by rw [hLiveδ, hwVal]; exact hδw') (by rw [hLiveδ, hdVal]; exact hδd')
      (by rw [hSiteδ, hwVal]; exact hSqrtδw') (by rw [hSiteδ]; exact hδ1')
      (by rw [hwVal]; exact hCoarseW') (by rw [hLiveδ, hwVal]; exact hwInvδ')
      hBumps hWidthLe hWidthGe K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad 1 N_cut
      hK hObsLeNeu hObsOrd hNY hQuadLeNeu hQord
      χ compactχ smoothχ 2 (by norm_num) hχSupp (by rw [hdVal]; exact hCutReach')
      partSq guard B_p B_g hBp0 hBg0
      ⟨hPartSpec.1, hPartSpec.2.1, hPartSpec.2.2.1, hPartSpec.2.2.2.1, hPartSpec.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.1,
        hPartSpec.2.2.2.2.2.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      hBall8Win hWinObs hObsWin t B_row I_row cG G₀ E_syn (by rw [hwVal]; exact hw2t')
      hBrow0 hIrow0 hcG hG₀ hEsyn0 N_geo (by have := hNgeo; dsimp only at this; omega)
      hPaidRow hGram hPosG
      (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
      t₀ ρ_sub gap hρSubPos hGapPos
      m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap E_str C_env C_att_B
      C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt
      hAq0 hEq0 hc_pd hMξPos.le hChist1 hMroom0 hCtr0 hPprofPos hCenv0 hCattPos
      hCwt0 hCgram0 hCoff0 hCresp0 hCscale0 hBdem0 (zero_le_one.trans hCov1) hCsqrt0
      (by rw [hwVal, hdVal]; exact hCutAnn')
      (by rw [hwVal, hdVal]; exact hPad')
      (by rw [hwVal, hdVal]; exact hPadBig')
      (by rw [hwVal, hdVal]; exact hTailEnv1')
      (by
        dsimp only [B_σ_cap, B_base]
        have h1 : B_demand + ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
            ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) * C_tr)) *
            ((d : ℝ) / (w : ℝ) + (d : ℝ) / (w : ℝ) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) * (C_scale * C_wt) ≤
            B_demand + C_scale * C_wt := by
          have h2 := mul_le_mul_of_nonneg_right hCRθ1 (mul_nonneg hCscale0 hCwt0)
          linarith only [h2]
        have hCS0 : 0 ≤ (2 : ℝ) ^ (2 * (J_neu + K + 1)) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hBp0) hCgram0) (norm_nonneg _)
        dsimp only [C_S]
        exact add_le_add_left (mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hCS0)) _)
      hRoomPack
      (fun i σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW hFjet L_at R_m R_def fit win =>
        let hQ := (hQuadAll (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).2
          site (own i.val) ((radialMomentCoordEquiv (arity i)).symm (t₀ i)) ρ_sub hρSubPos
          (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball (R i.val).center w d r_step
          ⟨h ^ (β / 2), Real.rpow_pos_of_pos site.positive _⟩
          (by rw [hdVal]; exact hstepd') (by rw [hwVal, hdVal]; exact hdw')
          (guard i) (hPartSpec.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
          σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW M_room hMroom0 hFjet L_at R_m R_def fit win
        ⟨hQ.2.1, hQ.2.2.2⟩)
      (fun s m hm' center ρ_cut hρ1 tgt win => hUnifProf site s m hm' center d ρ_cut hρ1 tgt win)
      (fun count hPos' hLe' O opO raw hRaw hNorm hMarg' hSlow =>
        let hM := hRoomMeanSpec count hPos' hLe' O opO w w le_rfl raw hRaw hNorm hMarg'
          (fun j' hj1 hjN x hx => (hSlow j' hj1 hjN x hx).trans (le_max_right 1 _))
        ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
          fun m_sq hm0 hm1 x hx j H hH => hM.2.2.2.2.2 (‖integerFeedbackStressRead j₀‖ * B_demand) C_scale m_sq
            (by positivity) le_rfl hm0 hm1 x hx j H hH⟩)
      hDemandSm hDemandJet
      (fun j hj s b T hSm hSupp δ hδ1 L' hL => by
        have hOv := hOvAll j hj site.center site.scale hScaleSmall s b T
        have hEqChart (o : L) : site.chart o = nativeChart (atlas.chart o) (site.center o) site.scale := by
          change nativeChart (site.atlas.chart o) _ _ = _; rw [hatlas]
        have hObsEq : site.obs b = tsupport (nativeOuterCutoff (atlas.cutoff b) (site.center b) site.scale) := by
          change tsupport (nativeOuterCutoff (site.atlas.cutoff b) _ _) = _; rw [hatlas]
        rw [hObsEq, hEqChart b]
        rw [hEqChart s] at hSm hL
        rw [hwin] at hSupp
        exact hOv hSm hSupp δ hδ1 L' hL)
      (by rw [hwVal, hdVal]; exact hContr')
      (by rw [hwVal, hdVal]; exact hPosCap')
      (fun i σ hSm hJet hFl => hSqrtAll (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w σ hSm hJet hFl)
      node_all pack_all hNodePull pack_def tag hTagInj src keyOwner keyCenter keyScale hSrcMatch
      (by rw [hwVal, hdVal]; exact hRatio')
      B_pos hBpos0 hBposLe B_mean_hi τ hPaidPos' hPaidErr'
      (by rw [hPriceEqs.1 J_neu]; exact hCostMean)
      (by rw [hPriceEqs.1 J_neu]; exact le_of_eq (by dsimp only [B_mean_hi, B_tot_mean]; ring))
      (by rw [hPriceEqs.2.2.1 (m_prim + 2)]; exact hVelAbs0)
      (by rw [hPriceEqs.2.2.2 m_prim]; exact hErrAbs0)
  have hRunSp := hRunEx.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨hRunEx.choose, hRunEx.choose_spec.choose, hRunEx.choose_spec.choose_spec.choose,
    hRunEx.choose_spec.choose_spec.choose_spec.choose,
    hRunSp.1, hRunSp.2.1, hRunSp.2.2.1, hRunSp.2.2.2.1, hRunSp.2.2.2.2.1, hRunSp.2.2.2.2.2.1,
    hRunSp.2.2.2.2.2.2.1, hRunSp.2.2.2.2.2.2.2.1, hRunSp.2.2.2.2.2.2.2.2.1, ?_,
    hRunSp.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro b z
    rw [hRunSp.2.2.2.2.2.2.2.2.2.1 b z, hPriceEqs.1 J_neu, hLiveδ]
    rw [hwVal]; exact hMean1Val0
  · intro N_att P_mom hNatt rate_target hCoeff hLoss key b z hz
    have hChEq : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att =
        chartAtt N_att := by
      dsimp only [chartAtt]; rw [hPriceEqs.2.1 N_att]
    have hUnitNN : 0 ≤ (chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)) := by
      have hCenvN : 0 ≤ C_env (N_att + 1) P_mom := hCenv0 (N_att + 1) hNatt P_mom
      dsimp only [M_mag, C_att_tot]; positivity
    have hBound1 : (countRate : ℝ) * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) ≤
        (rate_target.coefficient : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left (countRate : ℝ) 1) hUnitNN).trans
        ((le_max_right 1 _).trans hCoeff)
    have hBound2 : (chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)) ≤
        1 * (rate_target.coefficient : ℝ) := by
      rw [one_mul]
      calc
        _ = 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) := (one_mul _).symm
        _ ≤ max (countRate : ℝ) 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) :=
            mul_le_mul_of_nonneg_right (le_max_right (countRate : ℝ) 1) hUnitNN
        _ ≤ attCoeff N_att P_mom := le_max_right 1 _
        _ ≤ (rate_target.coefficient : ℝ) := hCoeff
    exact hRunSp.2.2.2.2.2.2.2.2.2.2.2 N_att P_mom hNatt rate_target 1 (by rw [hChEq]; exact hBound1) hLoss (by rw [hChEq]; exact hBound2) key b z hz

end SingleBandPack


end CriticalEmbedding.Feedback.Neon2MainBandSetup

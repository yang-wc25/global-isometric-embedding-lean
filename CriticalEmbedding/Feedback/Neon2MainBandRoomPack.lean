import CriticalEmbedding.Feedback.Neon2MainBandExecution
import CriticalEmbedding.Feedback.Neon2MainBandUniformPrices
import CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainBandExecution

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

private abbrev bandPackMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev bandPackMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] bandPackMapNorm bandPackMapSpace

private abbrev bandPackFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bandPackFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] bandPackFormNorm bandPackFormSpace

private abbrev bandPackStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] bandPackStressReaderNorm

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Box Monotonicity, Room Outer-Minus-Taylor Sum & Uniform-Dimension Stage-A Prices -/
/-! ## Section 3: Partition Room-Pack Builder & Generic Single-Band Transport Executor -/

section GenericBandExecutor

universe uM uL

/-- **Partition Room-Pack Builder (`band_room_pack_of_uniform_prices`)**:
Applies `room_base_sourcePrices_and_shapeSource` + `room_subBall_transport_pack_of_trace` to EVERY
room `i : ↥E₀.labels` of a reached Gaussian partition `E₀`, consuming all `cbk`/`bank`/`trace`/
`hGeoJets`/`hSubBallRes` inputs once and outputting the clean per-room transport pack `hRoomPack`
for `execute_transport_band_on_partition` (at pure Stage-A `B_σ_cap` and `M_room = B_σ_cap * M_room_1`). -/
theorem band_room_pack_of_uniform_prices
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    -- Fixed `cbk` / `bank` installation
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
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
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    -- Site, partition `E₀`, room traces & uniform dimension cap
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    {own : M → L} {a_scale : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
          (originalCutoffBody atlas chart (own xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
          (originalCutoffBody atlas chart (own xm))) k => nativeSamplingUnitBall k)) a_scale xm)
    (E₀ : ReachedGaussianPartition R)
    (trace : ∀ i : ↥E₀.labels, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R i.val) true)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
    (D_ang_max : ℕ)
    (hDimLe : ∀ i : ↥E₀.labels, Module.finrank ℝ (radialMomentAmbient (arity i)) ≤ D_ang_max)
    -- Scales, orders & cutoff
    (w d r_step w_big : Pos) (ν : ℝ) (hν : 0 ≤ ν)
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (K J_obs J_neu m_prim S_ord Q_ord P_quad N_quad k_tail N_cut : ℕ)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (guard η_room : ↥E₀.labels → E n → ℝ)
    (B_g B_η : ℝ) (hBg0 : 0 ≤ B_g) (hBη0 : 0 ≤ B_η)
    (hGuardSpec : ∀ i : ↥E₀.labels,
      ContDiff ℝ ∞ (guard i) ∧
      tsupport (guard i) ⊆ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ∧
      tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ∧
      WeightedJetBound (J_neu + K + 2) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) B_g)
    (hEtaSpec : ∀ i : ↥E₀.labels,
      ContDiff ℝ ∞ (η_room i) ∧ (∀ x, 0 ≤ η_room i x) ∧ (∀ x, η_room i x ≤ 1) ∧
      (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), η_room i x = 1) ∧
      tsupport (η_room i) ⊆ ball (R i.val).center (4 * (w : ℝ)) ∧
      WeightedJetBound (J_neu + K + 2) w univ (η_room i) B_η)
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    -- Purchased row bounds, `G` & `rawHessian` jets, raw room cone/slow jets, sub-ball resonance
    (t_row B_row I_row cG G₀ H₀ : ℝ) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (N_geo : ℕ)
    (hNgeo :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      max (max (max (S_ord + 2 + Q_data) (Q_ord + Q_data)) (S_ord + m_prim)) (J_neu + K + 2) ≤ N_geo)
    (hPaidRow : ∀ i : ↥E₀.labels,
      PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
        (R i.val).packet.window t_row B_row I_row)
    (hRowBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row)
    (hDerBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (fderiv ℝ (R i.val).normal.row) B_row)
    (hFrBig : ∀ i : ↥E₀.labels,
      WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.frame 2)
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
      (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hRawHess : ∀ i : ↥E₀.labels,
      ForcingJet N_geo w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
        (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀)
    (M₀_raw γ_cone slowFee₂ : ℝ) (hM0nn : 0 ≤ M₀_raw) (hγCone : 0 < γ_cone) (hSlow2nn : 0 ≤ slowFee₂)
    (m₂ : ↥E₀.labels → ℕ) (slots₂ : ∀ i : ↥E₀.labels, Fin (m₂ i) ≃ Fin (R i.val).packet.count)
    (hRawNorm : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ‖(R i.val).packet.templateRaw (slots₂ i) z‖ ≤ M₀_raw)
    (hRawMargin : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₂ i), ∀ u : E n, ‖u‖ = 1 →
      ∃ qIdx, γ_cone / 2 ≤ inner ℝ (((R i.val).packet.templateRaw (slots₂ i) z a).2.1
        (((R i.val).packet.templateRaw (slots₂ i) z a).1 qIdx)) u)
    (hRawJet : ∀ i : ↥E₀.labels, WeightedJetBound (J_neu + K + 1) w (R i.val).packet.window
      ((R i.val).packet.templateRaw (slots₂ i)) slowFee₂)
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i))
    (ht₀ : ∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity i))
    (c_sub_min ρ_sub gap : ℝ)
    (hcSubPos : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2)
    (hρPos : 0 < ρ_sub) (hρLe : ρ_sub ≤ c_sub_min / 2)
    (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hSubBallRes : ∀ (i : ↥E₀.labels) (j_r : Fin (R i.val).packet.count),
      ∀ z ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ u ∈ radialMomentBody (arity i),
      let hj : arity i j_r + 1 = (R i.val).packet.arity j_r := (congrFun (hShape i) j_r).symm
      let θ_u : nativeRadialBodies
          (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ g_i
              (originalCutoffBody atlas chart (own i.val))) k => nativeSamplingUnitBall k)
          ((R i.val).packet.sheet j_r) ((R i.val).packet.arity j_r) :=
        ⟨castMarkSource hj ((t₀ i + c_sub_min • u) j_r),
          castMarkSource_mem_nativeRadialBodies' hj
            ((convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec (arity i)).2.1
              (interior_subset (radialMomentBody_and_haar_spec (arity i)).2.2.1) (ht₀ i) hcSubPos hcSubHalf).1
              hu j_r (mem_univ j_r))⟩
      let field := (R i.val).packet.original j_r
      let p_r := (z, field.offset z + a_scale • θ_u.val)
      let pair_r := nativePhysicalPair (R i.val).normal.stress ((R i.val).normal.metric z) (R i.val).packet.basis
        ((R i.val).normal.row z) (fderiv ℝ (R i.val).normal.row z)
        (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
      let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
      ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
        gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
          ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|)
    -- Pure Stage-A uniform constants & `B_σ_cap`
    (M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      C_ratio E_syn M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room_1 C_tr R_pad B_σ_cap : ℝ)
    (E_str : ℝ≥0) (C_env : ℕ → ℕ → ℝ)
    (hmMassPos : 0 < m_mass) (hMmass1 : 1 ≤ M_mass)
    (hMHmat : 0 < M_H_mat) (hc : 0 < c_pd) (hMll : 0 ≤ M_ll)
    (hcIntr : 0 < c_intr) (hCosc0 : 0 ≤ C_osc) (hBraw0 : 0 ≤ B_raw_col) (hEsyn0 : 0 ≤ E_syn)
    (hMP0 : 0 ≤ M_P) (hMincl0 : 0 ≤ M_incl) (hChist1 : 1 ≤ C_hist) (hCtr0 : 0 ≤ C_tr) (hBσCap0 : 0 ≤ B_σ_cap)
    -- Smallness inequalities
    (hOsc1 : 3 * C_osc * a_scale ≤ 1)
    (hOscCone : M₀_raw * (3 * C_osc * a_scale) ≤ γ_cone / (4 * M_mass))
    (hRatioGap : (w : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (hScaleGap : a_scale * M_ang ≤ C_ratio * gap)
    (hPair : ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (ε_cok : ℝ) (hε0 : 0 ≤ ε_cok) (hε1 : ε_cok ≤ 1 / 8) (hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr)
    (hCloseCok : ∀ i : ↥E₀.labels, ∀ z ∈ ball (R i.val).center (8 * (w : ℝ)),
      ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ *
        ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤ ε_cok)
    -- Pre-instantiated `hGeoJets`, `hSynPrice`, `hCbk*`, `hMassBd`, `hAngNorm`, and `exists_uniform_angDim_transport_prices` #1-#4
    (hGeoJets :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let N_j := max (S_ord + 2 + Q_data) (S_ord + m_prim)
      ∀ (i : ↥E₀.labels),
        let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
          (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain)
          (closure (ball (R i.val).center (4 * (w : ℝ))))
          (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _)
          (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact closedBall_subset_ball (by linarith [w.property]))
        let graph := purchasedGlobalKernelGraph D_Obig (R i.val).center (ball (R i.val).center (8 * (w : ℝ)))
          isOpen_ball (mem_ball_self (mul_pos (by norm_num) w.property)) Subset.rfl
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
              Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d w C₀_seg))
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ (o : L) («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ → ∀ Ω Z : Set (E n), IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    (hCbkCok : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := α • src.chart (1, cell.angle pt)
            let H := α • cell.hessian pt
            (∀ v : EuclideanSpace ℂ (Fin n),
              c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
            ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
            Module.finrank ℝ (mixedStressPencil j₀ w'.2.1 ξ).ker = 2 ∧
            NativePhysicalSampleAt j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := α • src.chart (1, cell.angle pt)
            ∀ q' : StressCoordinateModel n, c_intr * ‖q'‖ ^ 2 ≤ intrCokernelQuad j₀ w'.2.1 ξ (cell.left pt) q'))
    (hCbkRat : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            ∀ r' c' : Fin n, ‖(α • cell.hessian pt) r' c'‖ ≤ M_H_mat) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := src.chart (1, cell.angle pt)
            let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt)
            let G := α • phaseRowGram pair.1 pair.2
            ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re))
    (hCbkSlow : ∀ (i : ↥E₀.labels) (room : cbk.rooms (own i.val) true) (k : (cbk.template (own i.val) true room).centers),
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))
      let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
      let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
      let Ω_u : Set (E n × Ang) := {q | c₀ + (w : ℝ) • q.1 ∈ ball (R i.val).center (8 * (w : ℝ)) ∧ q.2 ∈
        radialMomentCoordEquiv (arity i) ⁻¹' ((fun u => t₀ i + c_sub_min • u) '' interior (radialMomentBody (arity i)))}
      let T := cbk.template (own i.val) true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
      let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
      let K_shift : Set (NativeMarkSource 96 cell.d) :=
        (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
      let nominal : Stem → Raw := fun q =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q))
      ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ (stem : Stem),
        (∀ x ∈ ball (R i.val).center (8 * (w : ℝ)), dist (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x)) (nominal z_anc.val) ≤ r / 2) →
        ∀ (L_s : Ang →L[ℝ] NativeMarkSource 96 cell.d) (α₀ : ℝ) (L_α : Ang →L[ℝ] ℝ),
          ‖L_s‖ ≤ C_ratio * gap → ‖L_α‖ ≤ C_ratio * gap →
          (∀ q ∈ Ω_u, (0 : NativeMarkSource 96 cell.d) + L_s q.2 ∈ K_shift) →
          (∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)) →
          let pt (q : E n × Ang) :=
            let wq : Raw := (stem, ((R i.val).normal.row (c₀ + (w : ℝ) • q.1), fderiv ℝ (R i.val).normal.row (c₀ + (w : ℝ) • q.1)))
            (wq, cell.sectionPoint wq + ((0 : NativeMarkSource 96 cell.d) + L_s q.2))
          let H_q (q : E n × Ang) := (α₀ + L_α q.2) • cell.hessian (pt q)
          let ξ_q (q : E n × Ang) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
          let hx_q (q : E n × Ang) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_data oneWidth Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
            JetBudget Q_data oneWidth Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap))
    (hCbkCol : ∀ (i : ↥E₀.labels) (room : cbk.rooms (own i.val) true) (k : (cbk.template (own i.val) true room).centers),
      let T := cbk.template (own i.val) true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
      let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
      let K_shift : Set (NativeMarkSource 96 cell.d) :=
        (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
      let nominal : Stem → Raw := fun q =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w' : Raw, dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
          ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
            let p₁ := (w', cell.sectionPoint w' + sh₁)
            let p₂ := (w', cell.sectionPoint w' + sh₂)
            ‖rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w'.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
             rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w'.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
              C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ (stem : Stem),
          (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)),
            dist (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x)) (nominal z_anc.val) ≤ r / 2) →
          let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
            let wx : Raw := (stem, ((R i.val).normal.row x, fderiv ℝ (R i.val).normal.row x))
            let px := (wx, cell.sectionPoint wx + sh)
            rawGroundColumn j₀ (registeredStressCoordinateMetric n) ((R i.val).normal.frame x) ((R i.val).normal.row x)
              (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
          (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
            IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ⊆ W_j ∧
            ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
          ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            ContDiffOn ℝ ∞ (colAt sh α) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
            WeightedJetBound (J_neu + K + 1) w_big (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (colAt sh α) B_raw_col))
    (hMassBd : ∀ (i : ↥E₀.labels) (j : Fin (R i.val).packet.count),
      m_mass ≤ ((R i.val).packet.sheetLaw j).real Set.univ ∧
      ((R i.val).packet.sheetLaw j).real Set.univ ≤ M_mass ∧
      IsFiniteMeasure ((R i.val).packet.sheetLaw j) ∧ ((R i.val).packet.sheetLaw j) Set.univ ≠ 0)
    (hAngNorm : ∀ i : ↥E₀.labels, ‖(radialMomentCoordEquiv (arity i)).toContinuousLinearMap‖ ≤ M_ang)
    -- Direct outputs #1-#4 of `exists_uniform_angDim_transport_prices`
    (hUnifHist :
      let D₀ := 3 * S_ord
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ},
          0 < μ → μ ≤ 1 →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F e μ), «D».stress = j₀ →
          ∀ (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
            (O_big : Set (E n)) (opObig : IsOpen O_big) (hObigSub : O_big ⊆ «D».domain),
            (∀ x ∈ O_big, «D».metric x = met) →
          ∀ (x₀ : E n) (hx₀ : x₀ ∈ O_big)
            (hSmall : ∀ z ∈ O_big, ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
            (basK : Module.Basis (Fin n) ℝ («D».row x₀).ker),
            (∀ a : Fin n, ‖(basK a : StressCoordinateModel n)‖ = 1) →
            (∀ a : Fin n, ‖(basK.coord a).toContinuousLinearMap‖ ≤ 1) →
          ∀ (b w_big' : Pos), (b : ℝ) ≤ 1 → (b : ℝ) ≤ (w_big' : ℝ) →
          ∀ (gap' : ℝ), 0 < gap' → gap' ≤ 1 → (b : ℝ) / (w_big' : ℝ) ≤ C_ratio * gap' →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            let «G» := F ∘ (e.symm : E n → M)
            let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀ hObigSub hSmall
            PhysicalSourceRowGeometry j₀ μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (S_ord + 2 + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big O_big (fun y => metricKernelProjection met («D».row y)) M_P →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big O_big (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
            ForcingJet Q_data w_big' O_big O_big graph.inclusion M_incl →
            ∀ (c₀ : E n) (Ω_u : Set (E n × Ang)), IsOpen Ω_u →
              MapsTo (fun q : E n × Ang => c₀ + (b : ℝ) • q.1) Ω_u O_big →
              ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
                (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → StressCoordinateModel n),
              (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
                (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
              (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
              ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
              JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
                (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                 ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
              (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang =>
                  (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
                   ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              ‖graph.coordinates‖ ≤ M_P →
              let rows := fun p : E n × Ang => nativeGraphRows «D» graph basK p.1
              let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
              let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress «G» (rows p)
              let dir := fun (p : E n × Ang) l => physicalKernelSymbol «D».stress (rows p)
                (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
              let Lm : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r' a => (nativeGraphLeft «D» graph basK (lLeft p) r' a : ℂ)
              let Bm := fun p : E n × Ang => nativeRightColumn (bRight p)
              let Ucol := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (Lm p) (Bm p)
              let R_inv := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (Lm p)
              let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
              (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
                (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                  carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
                    (Lm (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, (twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
                ∀ v : EuclideanSpace ℂ (Fin 2),
                  c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                    twoColumnGram (Ucol (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                gap' ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2))) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross (Ucol (c₀ + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀ + (b : ℝ) • q.1, q.2)))|) →
              let fs := materialCoefficients Qop R_inv Lm Bm 1 Ucol (fun _ => (b : ℂ)) S_ord
              (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) ∧
              ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                JetBudget Q_data oneWidth Ω_u Ω_u
                  (fun q : E n × Ang =>
                    polyCutVec D₀ ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                      (c₀ + (b : ℝ) • q.1, q.2) l))
                  (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val)))
    (hUnifHom :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let Ang := EuclideanSpace ℝ (Fin d_ang)
        ∀ (b d' : Pos) (μ gap' : ℝ), 0 < μ → μ ≤ 1 → (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
          0 < gap' → ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹) ≤ 1 →
        ∀ («G» : E n → E (criticalDim n)) (frame : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n))
          (strength : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n - n))
          (O O_eta O_big : Set (E n)), IsOpen O → IsOpen O_eta → IsOpen O_big →
          O ⊆ O_eta → closure O_eta ⊆ O_big → IsCompact (closure O_eta) →
        ∀ (z₀ : E n), z₀ ∈ O_eta →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j₀ μ «G» frame strength O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + Q_data) b O_big O_big (normalSynthesisMap j₀ μ «G» frame strength) E_syn →
        ∀ (Ω_ang K_ang : Set Ang), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        ∀ (p₀ : Ang), p₀ ∈ K_ang →
        ∀ (c₀ : E n) (h' ν' : ℝ), h' ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν' →
        ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
          (∀ x ∈ O, η x = 1) → tsupport η ⊆ O_eta → WeightedJetBound (J_neu + K + 2) b univ η B_η →
        ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
          let rows := fun (u : Uidx) a =>
            markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ μ «G» frame strength H ξ
              (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let grade := fun u : Uidx => S_ord - u.1.val
          let shift := fun u : Uidx => u.2.val
          let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
          PolynomialMarkSmooth (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
          (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
          JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) →
          (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget Q_data oneWidth Ω_u Ω_u
              (fun q : E n × Ang => polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val))) →
          let markOf (r' : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
              (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r', (z, p))))
          let θ_tr : ℝ := ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹)
          ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
            ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
              q_path s p z ∈ U.parameters ∧
              (markParamToPolynomialMark (q_path s p z)).width = s * (d' : ℝ) ∧
              (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
            (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d' : ℝ) / (b : ℝ))) p z) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
              WeightedJetBound (J_neu + K + 2) b univ (fun z => q_path s p z) L_q ∧
              WeightedJetBound (J_neu + K + 1) b univ (fun z => deriv (fun r' => q_path r' p z) s) (L_q * θ_tr)) ∧
            (∀ (B_σ : ℝ), 0 ≤ B_σ → ∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
              WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
              ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
                let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                  guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                    cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                      χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h' ^ ν') trip.2
                ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    (hUnifProj :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        let P₀ := E n × EuclideanSpace ℝ (Fin d_ang)
        ∀ (site' : MixedPhysicalSite Reg L n M) (i' : L), 0 < site'.slope → site'.slope ≤ 1 →
          ∀ (b d' obs cut : Pos) (gap' : ℝ), (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
            (obs : ℝ) ≤ (d' : ℝ) ^ 2 → (cut : ℝ) ≤ 1 → 0 < gap' →
            (cut : ℝ) ^ N_cut ≤ ((d' : ℝ) / (b : ℝ)) ^ S_ord →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site'.G (site'.chart i') site'.slope), «D».stress = j₀ →
          ∀ (O : Set (E n)), IsOpen O → O ⊆ «D».domain → O ⊆ (site'.chart i').target →
            (site'.chart i').symm '' O ⊆ site'.window i' →
          ∀ (α : ℝ),
            let «G» := (site'.scale : ℝ)⁻¹ • (site'.reference ∘ ((site'.chart i').symm : E n → M))
            PhysicalShapeRowSource site'.slope α «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) «D».domain →
            (∀ y ∈ «D».domain, Function.Injective (fderiv ℝ «G» y)) →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            PhysicalSourceRowGeometry j₀ site'.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O O b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (Q_ord + 1) b O O (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (Q_ord + 1) b O O (normalSynthesisMap j₀ site'.slope «G» «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn →
          ∀ (K_s Ω_s : Set P₀) (T : NativeMaterialBuffer K_s Ω_s)
            (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
            (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
            (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (hp : p ∈ K_s),
            closedBall (z p) ((d' : ℝ) / (cut : ℝ) * R_pad) ⊆ O → buf p = (b : ℝ) →
            (hSymm : (H p).transpose = H p) →
            (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
            (∀ u : Fin fs.length, ∀ l : Fin n,
              ((fs.get u p) l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) l) ≤ C_hist * (1 + gap'⁻¹) ^ S_ord) →
            ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row (z p)).ker)
              (_hDim : Module.finrank ℝ («D».row (z p)).ker = n)
              (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
              (_hDualExp : ∀ y ∈ O, ∀ t : StressCoordinateModel n,
                t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv («D».row y) («D».row y t) =
                  ∑ a, dual a y t • materialKernelRows «D» (z p) basisZ y a)
              (_hDualJet : ∀ x ∈ O, ∀ a : Fin n, ∀ t : StressCoordinateModel n, ForcingJet m_prim obs O {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
              (b₀ : Fin 2 → StrongDual ℝ (E n)) (l : Fin 2 → StressCoordinateModel n)
              (sample : NativePhysicalSampleAt «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l (H p))
              (_ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row (z p)) (ξ p)).ker = 2)
              (_hRes :
                let pair := nativePhysicalPair «D».stress («D».metric (z p)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  («D».row (z p)) (fderiv ℝ «D».row (z p)) (ξ p) b₀ l
                let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
                ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                  ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                    ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0),
            fs.map (fun f => f p) = normalizeHistory (buf p : ℂ)
              (roomSourceVs hc site' i' «D» S_ord (H p) (ξ p) (z p) hSymm hHX basisZ b₀ l sample) →
            (∀ x ∈ O,
              (roomSourceTw hc site' i' «D» (H p) (ξ p) (z p) hSymm hHX basisZ).Segment m_prim S_ord 1
                (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p))
                (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p)) d'
                  (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d' b C₀_seg) →
            ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × P₀) n,
              A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
                (fun (u : Fin fs.length × Fin 3) a =>
                  markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site'.slope (roomSourceG site' i') «D».frame
                    (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ (fs.get u.1) (3 * S_ord) a u.2)
                z (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1) buf weight ξ H →
              A.cutoff = χ → A.coordinate = frozenCoordinate →
              A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
              A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
            ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d' ⊆ (site'.chart i').target,
            ∀ window : (site'.chart i').symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) (z p) d' ⊆ site'.window i',
            ∃ B_outer : FixedGaussianMaterial site',
              B_outer.source = i' ∧ B_outer.center = z p ∧ B_outer.width = d' ∧
              B_outer.frequency =
                ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site' i'
                  (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site' i' «D»
                    T H ξ fs hLen z buf weight p b d')
                  (z p) d' cut target window).frequency ∧
              B_outer.cutoff =
                ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site' i'
                  (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site' i' «D»
                    T H ξ fs hLen z buf weight p b d')
                  (z p) d' cut target window).cutoff ∧
              (∀ x ∈ B_outer.body, ∀ u v : E n,
                ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                  ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site'.reference site'.σ u v)
                    (((B_outer.width : ℝ) ^ 2 *
                      ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap'⁻¹))) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
              (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' •
                    ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site' i'
                      (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site' i' «D»
                        T H ξ fs hLen z buf weight p b d')
                      (z p) d' cut target window).realShape w')
                  (C_env N P_mom * (C_hist * (1 + gap'⁻¹) ^ S_ord) * ((d' : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
                ForcingJet N oneWidth univ {y}
                  (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' •
                    ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site' i'
                      (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site' i' «D»
                        T H ξ fs hLen z buf weight p b d')
                      (z p) d' cut target window).imagShape w')
                  (C_env N P_mom * (C_hist * (1 + gap'⁻¹) ^ S_ord) * ((d' : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)))
    (hUnifContTr :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ {Θ : Type} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
          (μ : Measure Θ) [IsProbabilityMeasure μ]
          (key : Θ → EuclideanSpace ℝ (Fin d_ang)), Continuous key →
        ∀ (count : ℕ) (O : Set (E n)), IsOpen O →
        ∀ (c : E n) (w' d' : Pos), (d' : ℝ) ≤ (w' : ℝ) →
        ∀ (R_g R_pad_g : ℝ), 0 ≤ R_g → 0 ≤ R_pad_g →
        ∀ (guard' : E n → ℝ), ContDiff ℝ ∞ guard' →
          tsupport guard' ⊆ O → tsupport guard' ⊆ closedBall c (R_g * (w' : ℝ)) →
          WeightedJetBound (J_neu + K + 2) w' O guard' B_g →
        ∀ (h' ν' θ_tr : ℝ), h' ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν' → 0 ≤ θ_tr →
          R_χ * ((d' : ℝ) / h' ^ ν') ≤ R_pad_g * (w' : ℝ) →
        ∀ (q_path : Fin count → ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path a p.1.1 p.1.2 p.2)) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ x : E n, q_path a s p x ∈ U.parameters) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k', 1 ≤ k' → k' ≤ J_neu + K + 2 → ∀ x : E n,
            (w' : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
            WeightedJetBound (J_neu + K + 1) w' univ (fun x => deriv (fun r' => q_path a r' (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin count → E n → ChartForm (E n)),
          (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
          (∀ a, ∀ x ∈ O, ∀ r_i c_j,
            Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
              ∫ θ : Θ, (∫ y : E n, U.fullSlot (EuclideanSpace.basisFun (Fin n) ℝ r_i)
                (EuclideanSpace.basisFun (Fin n) ℝ c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
            (nativeSlotPowers (J := Uidx) cap Q_ord) (h' ^ ν') trip.2
        let Φ_cut_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin count, angularSiteContinuum μ key (guardedSqExt O guard' (s_i a)) (F_sheet a) (d' : ℝ) x
        let Φ₀_chart : (Fin count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard' x ^ 2) • ∑ a : Fin count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c ((R_g + R_pad_g) * (w' : ℝ))) ∧
        (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) w' O (s_i a) B_s) →
          WeightedJetBound j w' univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
              C_tr * ((d' : ℝ) / (w' : ℝ) + θ_tr + h' ^ ((k_tail : ℝ) * ν')) * B_s))) :
    let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
    let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
    let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
    let M_room : ℝ := B_σ_cap * M_room_1
    ∀ i : ↥E₀.labels,
      let μ := samplingProbability (radialMomentHaar (arity i))
      let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
      let K_ang := contractedAngularBody (radialMomentCoordinate (arity i)) a_ang ρ_sub
      let key : ↥(radialMomentBody (arity i)) → (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
      let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
      let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
      ∃ (raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) (R i.val).packet.count n)
        (q_path : Fin (R i.val).packet.count → ℝ → (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) → E n → MarkParam Slot n),
        ContDiffOn ℝ ∞ raw_sub (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
        (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
        (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin (R i.val).packet.count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
        (∀ k' : ℕ, 1 ≤ k' → k' ≤ J_neu + K + 1 → ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
        (∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))), ∀ w' : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w' = 0 →
          ∀ q' ∈ ((R i.val).normal.row z).ker, w' q' = 0) ∧
        (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))))) × E n => q_path a p.1.1 p.1.2 p.2)) ∧
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))), ∀ z : E n,
          q_path a s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
        (∀ a, ∀ (σ_s : E n → ℝ), ContDiffOn ℝ ∞ σ_s (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) → WeightedJetBound Q_quad w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) σ_s B_σ_cap →
          ∀ p ∈ K_ang, ∀ u : E n, c₀ + (w : ℝ) • u ∈ tsupport (guard i) → ∀ y : E n, ∀ q' ≤ Q_quad,
            let F_unit : (((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) σ_s (c₀ + (w : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_path a 1 trip.1.1 (c₀ + (w : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
            ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
        (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
          (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord →
          ∀ a : Fin (R i.val).packet.count, ∀ p ∈ K_ang, ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))),
          closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ ball (R i.val).center (8 * (w : ℝ)) →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart (own i.val)).target,
          ∀ window : (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window (own i.val),
          let B := U.material site (own i.val) (q_path a 1 p z) z d cut target window
          let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = own i.val ∧ B_outer.center = z ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N oneWidth univ {y}
                (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • B.realShape w')
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N oneWidth univ {y}
                (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • B.imagShape w')
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
        (let F_sheet : Fin (R i.val).packet.count → (((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i))))) × E n) × E n) → ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
              (nativeSlotPowers (J := Uidx) cap Q_ord) (site.amplitude ^ ν) trip.2
          let Φ_cut_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
            ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key (guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (s_i a)) (F_sheet a) (d : ℝ) x
          let Φ₀_chart : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
            (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (R i.val).normal.stress ((raw_sub x).1 a)
          (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
          (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
            ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
          (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
          (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
          (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
            tsupport (Φ_cut_chart s_i) ⊆ closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
          (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
            (∀ a, WeightedJetBound (j + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (s_i a) B_s) →
            WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
              (((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
                C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
        (∀ (a : Fin (R i.val).packet.count) (θ t_sub : radialMomentBody (arity i)),
          t_sub.val = t₀ i + ρ_sub • θ.val → ∀ z ∈ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))),
          (U.mark (q_path a 1 (key θ) z)).frequency =
            ((R i.val).packet.original a).frequency
              (z, ((R i.val).packet.original a).offset z +
                (R i.val).packet.samplingRadius •
                  ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                    (arity i) (hShape i) t_sub)).val)) := by
  intro D₀ cap Uidx Slot U θ_tr Q_quad M_room i μ a_ang K_ang key m₀ c₀
  classical
  let O : Set (E n) := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
  let Q_data := max (J_neu + K + 2) Q_quad
  let O_eta : Set (E n) := ball (R i.val).center (4 * (w : ℝ))
  let O_big : Set (E n) := ball (R i.val).center (8 * (w : ℝ))
  have hOOeta : O ⊆ O_eta := ball_subset_ball (by linarith [w.property])
  have hClEtaBig : closure O_eta ⊆ O_big := by
    rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact closedBall_subset_ball (by linarith [w.property])
  have hClEtaComp : IsCompact (closure O_eta) := by
    rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _
  have hGuardComp : HasCompactSupport (guard i) :=
    (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
      (isClosed_tsupport _) (hGuardSpec i).2.2.1
  have hBase := room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
    (R i.val).normal (R i.val).tensor_eq O O_eta O_big (R i.val).packet.window
    isOpen_ball isOpen_ball hOOeta hClEtaBig hClEtaComp
    ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
    (tsupport (guard i)) hGuardComp (hGuardSpec i).2.1
    J_neu N_geo (by omega) w w hw1 hwLe hwLe (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
    (fun z hz => hGram (own i.val) z (hWinObs i (hBall8Win i hz)))
    (fun m hm z hz => hPosG (own i.val) m hm z (hWinObs i (hBall8Win i hz)))
    (hSynPrice (own i.val))
  have hObigTarget : O_big ⊆ (site.chart (own i.val)).target :=
    (hBall8Win i).trans ((hWinObs i).trans fun z hz =>
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own i.val)) _ _ hz)
  have hObigSiteWin : (site.chart (own i.val)).symm '' O_big ⊆ site.window (own i.val) := by
    rintro _ ⟨z, hz, rfl⟩; exact hObsWin (own i.val) z (hWinObs i (hBall8Win i hz))
  have hQdataLeN : max Q_data (J_neu + K + 1) ≤ N_geo := by dsimp only [Q_data]; omega
  have hRowJ : WeightedJetBound (max Q_data (J_neu + K + 1)) w_big O_big (R i.val).normal.row B_row :=
    ⟨(hRowBig i).1, fun m hm z hz => (hRowBig i).2 m (hm.trans hQdataLeN) z hz⟩
  have hDerJ : WeightedJetBound (max Q_data (J_neu + K + 1)) w_big O_big (fderiv ℝ (R i.val).normal.row) B_row :=
    ⟨(hDerBig i).1, fun m hm z hz => (hDerBig i).2 m (hm.trans hQdataLeN) z hz⟩
  have hFrJ : WeightedJetBound (J_neu + K + 1) w_big O_big (R i.val).normal.frame 2 :=
    ⟨(hFrBig i).1, fun m hm z hz => (hFrBig i).2 m (hm.trans (by omega)) z hz⟩
  have hInvBd : ∀ x ∈ O_big, ‖metricRowRightInverse (registeredStressCoordinateMetric n) ((R i.val).normal.row x)‖ ≤ I_row :=
    fun x hx => ((hPaidRow i).1 x (hBall8Win i hx)).2.2.1
  have hGeoHist := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : S_ord + 2 + Q_data ≤ N_geo) hBase.2.2.2.1
  have hHessHist := forcingJet_mono_order (by dsimp only [Q_data]; omega : S_ord + 2 + Q_data ≤ N_geo) (hRawHess i)
  have hGeoHom := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) hBase.2.2.2.1
  have hHessHom := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) (hRawHess i)
  have hSynHom := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + Q_data ≤ N_geo) hBase.2.2.2.2.1
  have hGeoProj := physicalSourceRowGeometry_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) hBase.2.2.2.1
  have hHessProj := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) (hRawHess i)
  have hSynProj := forcingJet_mono_order (by dsimp only [Q_data]; omega : Q_ord + 1 ≤ N_geo) hBase.2.2.2.2.1
  have hPFJ_hist := forcingJet_mono_order (le_max_left (S_ord + 2 + Q_data) (S_ord + m_prim)) (hGeoJets i).1
  have hDFJ_hist := forcingJet_mono_order (le_max_left (S_ord + 2 + Q_data) (S_ord + m_prim)) (hGeoJets i).2.1
  have hKeyCont : Continuous key :=
    continuous_const.add ((angularVector_continuous _ (radialMomentCoordinate_continuous (arity i))).const_smul ρ_sub)
  have hΩ_ang_spec := room_subBall_ang_open_nbhd (arity i) (ht₀ i) hcSubPos hcSubHalf hρPos hρLe
  let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
    O_big isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain) (closure O_eta) hClEtaComp hClEtaBig
  obtain ⟨raw_sub, q_path, hRawSm, hRawN, hRawM, hRawJ, hRawA, hqSm, hqBox, hqFu, hqPr, hContTr, hqFr⟩ :=
    room_subBall_transport_pack_of_trace cbk hr bank hsmoothShape hsmoothJet (R i.val) (trace i) (arity i) (hShape i)
      (ht₀ i) hcSubPos hcSubHalf hρPos hρLe
      (S_ord := S_ord) (Q_ord := Q_ord) (Q_quad := Q_quad) (Q_data := Q_data)
      (J_max := J_neu + K + 1) (k_tail := k_tail) (m_proj := m_prim) (N_cut := N_cut) (N_raw := J_neu + K + 1)
      χ compactχ smoothχ plateauχ R_χ hRχ hχSupp
      M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      M₀_raw γ_cone slowFee₂ I_row B_row C_ratio cG G₀ H₀ E_syn B_η B_g B_σ_cap
      M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room C_tr R_pad C_env E_str
      (hAngNorm i) (hMassBd i) hmMassPos hMmass1 hM0nn hγCone hMHmat hc hcIntr hMll
      hBraw0 hCosc0 hSlow2nn hIrow0 hBrow0 hMP0 hMincl0 hChist1 hCtr0 hOsc1 hOscCone
      hm hm1 w d w_big w hw1 hdw hwwbig hwwbig gap hgap hgap1 hRatioGap hScaleGap hPair
      O O_eta O_big isOpen_ball isOpen_ball isOpen_ball hOOeta hClEtaBig hClEtaComp
      (hBall8Win i) hObigTarget hObigSiteWin (convex_ball _ _)
      (R i.val).center (mem_ball_self (mul_pos (by norm_num) w.property)) (R i.val).center c₀
      hRowJ hDerJ hFrJ hInvBd ε_cok hε0 hε1 hε2 (hCloseCok i)
      (hGeoJets i).1 (hGeoJets i).2.1 (hGeoJets i).2.2.1 (hGeoJets i).2.2.2.1 (hGeoJets i).2.2.2.2
      ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ hBase.2.1 hBase.2.2.1
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
      hGeoHist hHessHist hGeoHom hHessHom hSynHom
      site.amplitude ν ⟨site.positive, site.small⟩ hν
      (η_room i) (hEtaSpec i).1 (hEtaSpec i).2.1 (hEtaSpec i).2.2.1 (hEtaSpec i).2.2.2.1
      (hEtaSpec i).2.2.2.2.1 (hEtaSpec i).2.2.2.2.2
      (guard i) (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (hGuardSpec i).1 (hGuardSpec i).2.1 (hGuardSpec i).2.2.1 hBg0 (hGuardSpec i).2.2.2 hPad
      (m₂ i) (slots₂ i) (hRawNorm i) (hRawMargin i) (hRawJet i) (hSubBallRes i)
      (hCbkCok (own i.val)) (hCbkRat (own i.val)) (hCbkSlow i) (hCbkCol i)
      (fun H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL basK hBasN hCoordN hCoordMP =>
        hUnifHist _ (hDimLe i) hm hm1 D_Obig (R i.val).tensor_eq (registeredStressCoordinateMetric n)
          O_big isOpen_ball Subset.rfl (fun x _ => congrFun (R i.val).metric_eq x)
          (R i.val).center (mem_ball_self (mul_pos (by norm_num) w.property))
          (fun z hz => (hCloseCok i z hz).trans_lt (by linarith only [hε1]))
          basK hBasN hCoordN w w_big hw1 hwwbig gap hgap hgap1 hRatioGap
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoHist hHessHist hPFJ_hist hDFJ_hist (hGeoJets i).2.2.1
          c₀ _ ((isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_fst))).inter
            (hΩ_ang_spec.1.preimage continuous_snd))
          (fun _ hq => hq.1) H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL hCoordMP)
      (fun H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet => by
        obtain ⟨q_p, h1, h2, h3, h4, h5⟩ := hUnifHom _ (hDimLe i) w d site.slope gap hm hm1 hw1 hdw hgap hPair
          (site.G ∘ ((site.chart (own i.val)).symm : E n → M)) (R i.val).normal.frame
          (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
          O O_eta O_big isOpen_ball isOpen_ball isOpen_ball hOOeta hClEtaBig hClEtaComp
          (R i.val).center (mem_ball_self (mul_pos (by norm_num) w.property))
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoHom hHessHom hSynHom _ K_ang hΩ_ang_spec.1 hΩ_ang_spec.2.1 hΩ_ang_spec.2.2.1
          a_ang hΩ_ang_spec.2.2.2.1 c₀ site.amplitude ν ⟨site.positive, site.small⟩ hν
          (η_room i) (hEtaSpec i).1 (hEtaSpec i).2.1 (hEtaSpec i).2.2.1 (hEtaSpec i).2.2.2.1
          (hEtaSpec i).2.2.2.2.1 (hEtaSpec i).2.2.2.2.2 H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet
        exact ⟨q_p, h1, h2, h3, h4, h5 B_σ_cap hBσCap0⟩)
      (fun obs cut hobs hcut1 hCutAnn H ξ bRight lLeft T fs hLen p hp hBallO hSymm hHX hDegNorm
        basisZ hDimZ dual hDualExp hDualJet sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window =>
        hUnifProj _ (hDimLe i) site (own i.val) hm hm1 w d obs cut gap hw1 hdw hobs hcut1 hgap hCutAnn
          D_Obig (R i.val).tensor_eq O_big isOpen_ball Subset.rfl hObigTarget hObigSiteWin
          ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ hBase.2.1 hBase.2.2.1
          ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
          hGeoProj hHessProj hSynProj _ _ T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p hp
          hBallO rfl hSymm hHX hDegNorm basisZ hDimZ dual hDualExp hDualJet (bRight p) (lLeft p)
          sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window)
      (fun q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq =>
        hUnifContTr _ (hDimLe i) μ key hKeyCont (R i.val).packet.count O isOpen_ball (R i.val).center
          w d hdw (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
          (guard i) (hGuardSpec i).1 (hGuardSpec i).2.1 (hGuardSpec i).2.2.1 (hGuardSpec i).2.2.2
          site.amplitude ν θ_tr ⟨site.positive, site.small⟩ hν
          (mul_nonneg (div_nonneg d.property.le w.property.le) (add_nonneg zero_le_one (inv_nonneg.mpr hgap.le))) hPad
          q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq)
  have hGuardQ : WeightedJetBound Q_quad w O (guard i) B_g :=
    ⟨(hGuardSpec i).2.2.2.1, fun m hm x hx => (hGuardSpec i).2.2.2.2 m (by dsimp only [Q_quad] at hm; omega) x hx⟩
  refine ⟨raw_sub, q_path, hRawSm, hRawN, hRawM, hRawJ, hRawA, hqSm, hqBox,
    fun a σ_s hσSm hσJet p hp u hu y q' hq' =>
      hqFu a (guard i) σ_s (hGuardSpec i).1 (hGuardSpec i).2.1 hσSm hGuardQ hσJet p hp u hu y q' hq',
    hqPr, hContTr, hqFr⟩


end GenericBandExecutor


end CriticalEmbedding.Feedback.Neon2MainBandExecution

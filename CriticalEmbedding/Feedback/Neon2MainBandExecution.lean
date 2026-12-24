import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainBandUniformPrices
import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Coefficients.NativeFixedSiteMomentAtoms

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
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
open CriticalEmbedding.Feedback.Neon2MainTransportBandSolver
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2TwoScale

private abbrev bandMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev bandMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] bandMapNorm bandMapSpace

private abbrev bandFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bandFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] bandFormNorm bandFormSpace

private abbrev bandStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] bandStressReaderNorm

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Box Monotonicity, Room Outer-Minus-Taylor Sum & Uniform-Dimension Stage-A Prices -/

section GenericBandExecutor

universe uM uL

lemma physicalSourceRowGeometry_mono_order {n q : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {μ : ℝ} {G : E n → E (criticalDim n)}
    {frame : E n → E q →L[ℝ] E (criticalDim n)} {strength : E n → E q →L[ℝ] E q}
    {Ω Z : Set (E n)} {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N₁ N₂ : ℕ} (hLe : N₁ ≤ N₂)
    (h : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N₂ cG G₀ R₀ R_B F₀ E₀) :
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N₁ cG G₀ R₀ R_B F₀ E₀ :=
  { h with
    position := fun i hi => h.position i (hi.trans hLe)
    rows := fun d h1 h2 => h.rows d h1 (h2.trans hLe)
    frameJets := fun d hd => h.frameJets d (hd.trans hLe) }

lemma forcingJet_mono_order {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hLe : N₁ ≤ N₂) {w : Pos} {Ω Z : Set (E n)} {f : E n → V} {B : ℝ}
    (h : ForcingJet N₂ w Ω Z f B) : ForcingJet N₁ w Ω Z f B :=
  ⟨h.smooth, h.budget.1.of_le (by exact_mod_cast hLe), h.budget.2.1, fun k hk => h.budget.2.2 k (hk.trans hLe)⟩

private lemma primaryCutoffBody_eq_of_eq {n : ℕ} {c₁ c₂ : E n → ℝ} {z₁ z₂ : E n} {w₁ w₂ : Pos}
    (hc : c₁ = c₂) (hz : z₁ = z₂) (hw : w₁ = w₂) :
    primaryCutoffBody c₁ z₁ w₁ = primaryCutoffBody c₂ z₂ w₂ := by
  subst hc; subst hz; subst hw; rfl

/-- **Generic Single-Band Transport Executor (`execute_transport_band_on_partition`)**:
Invoked verbatim for BOTH Band 0 (`site` on `site.demand`, `w = t / 128`, `d = d₀`) and Band 1
(`{ site with demand := T_unit }`, `w = d₀`, `d = d₁`)!
Zero `cbk`/`bank`/`trace` dependencies — consumes `hRoomPack` (from `band_room_pack_of_uniform_prices`),
`hQuadSpec`, `hProfB`, `hMeanRoomPrice`, `room_base_sourcePrices_and_shapeSource`,
`room_outerWave_hermitian_diff_sum_jet`, and `solve_singleBand_transport_primary_and_mean` to produce
`(W_tr, cover_tr, md, eW)` with exact outer waves `B_outer` matching `(R.packet.original).frequency`! -/
theorem execute_transport_band_on_partition
    {n q : ℕ} {M : Type uM} {L : Type uL} {J_grid : Type*} {S_grid F_sp : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [decL : DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
    [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    -- Site, grid, phases, room family `R` & partition `E₀`
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare (E n))
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ (E n))) (basis_grid : Module.Basis J_grid ℝ F_sp)
    (site : MixedPhysicalSite Reg L n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r_stage m_grade : ℕ) (par : PhysicalFeedbackParameters n r_stage)
    (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (T_dem : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (V_aux Z_aux : MixedPhysicalWeight Reg n M)
    {own : M → L} {a_scale : ℝ}
    {Hh : L → Type*}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : Hh (own xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own xm)) k => nativeSamplingUnitBall k)) a_scale xm)
    (E₀ : ReachedGaussianPartition (H := Hh) (owner := own)
      (law := fun i => nativeRadialLaws (fun (_ : Hh i) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun i => nativeRadialBodies (fun (_ : Hh i) k => nativeSamplingUnitBall k)) R)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
    (sheetsCap : ℕ)
    (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
    -- Scales, orders & cutoff
    (w d r_step w_big : Pos) (ν : ℝ) (hν : 0 ≤ ν)
    (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ)) (hrd : (r_step : ℝ) ≤ (d : ℝ))
    (hd1 : (d : ℝ) ≤ 1) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (hBand : site.δ ≤ (d : ℝ) ^ 2)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hδd : (site.withMaterialPhases phase wave).δ ≤ (d : ℝ))
    (hWider : Real.sqrt site.δ ≤ (w : ℝ)) (hδ1 : site.δ ≤ 1)
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r_stage) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad k_tail N_cut : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    -- Small-bump partition & guard
    (partSq : ↥E₀.labels → M → ℝ) (guard : ↥E₀.labels → E n → ℝ)
    (B_p B_g : ℝ) (hBp0 : 0 ≤ B_p) (hBg0 : 0 ≤ B_g)
    (hPartSpec :
      let O (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
      let Q_cut (i : ↥E₀.labels) : Set (E n) := closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))
      (∀ x : M, ∑ i : ↥E₀.labels, partSq i x = 1) ∧
      (∀ i x, 0 ≤ partSq i x ∧ partSq i x ≤ 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => partSq i ((site.chart (own i.val)).symm x)) (O i)) ∧
      (∀ i, ∀ x ∈ O i, partSq i ((site.chart (own i.val)).symm x) ≠ 0 → guard i x = 1) ∧
      (∀ i (y : M), y ∉ (site.chart (own i.val)).symm '' tsupport (guard i) → partSq i y = 0) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (fun x => partSq i ((site.chart (own i.val)).symm x)) B_p) ∧
      (∀ i, ContDiff ℝ ∞ (guard i)) ∧
      (∀ i, tsupport (guard i) ⊆ O i) ∧
      (∀ i, tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' tsupport (guard i)) ⊆ site.window (own i.val)) ∧
      (∀ i, WeightedJetBound (J_neu + K + 1) w (O i) (guard i) B_g) ∧
      (∀ i, closure ((site.chart (own i.val)).symm '' Q_cut i) ⊆ site.window (own i.val)) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ closure ((site.chart (own i.val)).symm '' (Q_cut i ∪ tsupport (guard i))))).card ≤
          physicalMaterialOverlap (n := n) M L) ∧
      (∀ x : M,
        (Finset.univ.filter (fun i : ↥E₀.labels =>
          x ∈ (site.chart (own i.val)).symm '' tsupport (guard i))).card ≤
          physicalMaterialOverlap (n := n) M L))
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    -- Base row bounds & `G` bounds (for `room_base_sourcePrices_and_shapeSource` → `baseCost i`)
    (t_row B_row I_row cG G₀ E_syn : ℝ) (hwLe : (w : ℝ) ≤ 2 * t_row)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hEsyn0 : 0 ≤ E_syn)
    (N_geo : ℕ) (hJneuNgeo : J_neu + 1 ≤ N_geo)
    (hPaidRow : ∀ i : ↥E₀.labels,
      PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
        (R i.val).packet.window t_row B_row I_row)
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
      (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ (o : L) («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ → ∀ Ω Z : Set (E n), IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    -- Sub-ball centers, Stage-A prices, and smallness bounds
    (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i))
    (ρ_sub gap : ℝ) (hρPos : 0 < ρ_sub) (hgap : 0 < gap)
    (m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap : ℝ)
    (E_str : ℝ≥0) (C_env C_att_B : ℕ → ℕ → ℝ)
    (C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt : ℝ)
    (hAquad0 : 0 ≤ A_quad) (hEquad0 : 0 ≤ E_quad)
    (hc : 0 < c_pd) (hMξ : 0 ≤ M_ξ) (hChist1 : 1 ≤ C_hist) (hMroom0 : 0 ≤ M_room)
    (hCtr0 : 0 ≤ C_tr) (hPprofPos : 0 < P_prof_B)
    (hCenv0 : ∀ N ≤ Q_ord, ∀ P_mom : ℕ, 0 ≤ C_env N P_mom)
    (hCattPos : ∀ N_att P_mom : ℕ, 0 < C_att_B N_att P_mom)
    (hCwt0 : 0 ≤ C_wt) (hCgram0 : 0 ≤ C_gram) (hCoff0 : 0 ≤ C_off) (hCresp0 : 0 ≤ C_resp)
    (hCscale0 : 0 ≤ C_scale) (hBdem0 : 0 ≤ B_demand) (hCov0 : 0 ≤ C_ov) (hCsqrt0 : 0 ≤ C_sqrt)
    (hCutAnn : (site.amplitude ^ ν) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (hPadBig : (d : ℝ) / site.amplitude ^ ν * R_pad ≤ (9 / 2 : ℝ) * (w : ℝ))
    (hTailEnv1 : (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) ≤ 1)
    (hBσCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_scale * C_wt + 2 * C_S * (B_demand + C_R * θ_eff * (C_scale * C_wt)) ≤ B_σ_cap)
    -- Pre-computed room pack (from `band_room_pack_of_uniform_prices`), quadrature, profile & mean prices
    (hRoomPack :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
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
                      (arity i) (hShape i) t_sub)).val)))
    (hQuadSpec :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (i : ↥E₀.labels),
        let μ := samplingProbability (radialMomentHaar (arity i))
        let coords := radialMomentCoordinate (arity i)
        let a_ang := (radialMomentCoordEquiv (arity i)).symm (t₀ i)
        ∀ (σ_tot amp : Fin (R i.val).packet.count → E n → ℝ),
          (∀ a, ContDiffOn ℝ ∞ (σ_tot a) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ_tot a x) →
          (∀ a, ∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), amp a x ^ 2 = guard i x ^ 2 * σ_tot a x) →
          (∀ a x, guard i x = 0 → amp a x = 0) →
        ∀ (q_ang : Fin (R i.val).packet.count → EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) → E n → MarkParam Slot n),
          (∀ a, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n => q_ang a p.1 p.2)) →
          (∀ a p z, (markParamToPolynomialMark (q_ang a p z)).width = (d : ℝ) ∧
            (markParamToPolynomialMark (q_ang a p z)).weight = 1) →
          let ρ_cut : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive ν⟩
          let F_sheet : Fin (R i.val).packet.count → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n) × E n) →
              ChartForm (E n) := fun a trip =>
            cutSlotChartForm (U.mark (q_ang a trip.1.1 trip.1.2)) χ frozenCoordinate
              (nativeSlotPowers (J := Uidx) cap Q_ord) (ρ_cut : ℝ) trip.2
          (∀ a, ∀ p ∈ contractedAngularBody coords a_ang ρ_sub, ∀ u : E n,
            let m₀ : Fin n → ℤ := fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋
            let c₀ : E n := physicalLatticeSite (r_step : ℝ) m₀
            c₀ + (w : ℝ) • u ∈ tsupport (guard i) →
            ∀ y : E n, ∀ q' ≤ max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1),
            let F_unit : ((EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) × E n) × E n) →
                ChartForm (E n) := fun trip =>
              guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a) (c₀ + (w : ℝ) • trip.1.2) •
                F_sheet a ((trip.1.1, c₀ + (w : ℝ) • trip.1.2), trip.2)
            ‖iteratedFDeriv ℝ q' F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) →
          let sites := physicalLatticeSites (tsupport (guard i))
            ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
              (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step
          ∀ (L_at : ℕ)
            (R_m : ∀ (_a : Fin (R i.val).packet.count) (_m : ↥sites), PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (_R_def : PositiveMomentRule μ
              (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad) coords) L_at)
            (fit : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
                (site.chart (own i.val)).target)
            (win : ∀ (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at),
              (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y))
                (physicalLatticeSite (r_step : ℝ) m.val) d ⊆ site.window (own i.val)),
            let key := fun θ => a_ang + ρ_sub • angularVector coords θ
            let B_mat := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              U.material site (own i.val) (q_ang a (key ((R_m a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
                (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (fit a m l) (win a m l)
            let mag := fun (a : Fin (R i.val).packet.count) (m : ↥sites) (l : Fin L_at) =>
              Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (R_m a m).weight l) *
                amp a (physicalLatticeSite (r_step : ℝ) m.val)
            let H_room : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
              ∑ a : Fin (R i.val).packet.count, ∑ m : ↥sites, ∑ l : Fin L_at, scaledGaussianHermitianTensor (B_mat a m l) (mag a m l)
            let Φ_cut_room : E n → ChartForm (E n) := fun x =>
              ∑ a : Fin (R i.val).packet.count, angularSiteContinuum μ key
                (guardedSqExt (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (guard i) (σ_tot a)) (F_sheet a) (d : ℝ) x
            (ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_room) (site.chart (own i.val)).target) ∧
            WeightedJetBound J_obs d (site.chart (own i.val)).target
              (fun x => Φ_cut_room x - chartTensorField (site.chart (own i.val)) H_room x)
              (((R i.val).packet.count : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)))
    (hProfB :
      let D₀ := 3 * S_ord; let cap := n * (D₀ + 1); let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (s : L) (m : MarkParam Slot n), m ∈ U.parameters →
        ∀ (center : E n) (ρ_cut : Pos), (ρ_cut : ℝ) ≤ 1 → ∀ target window,
        let B := U.material site s m center d ρ_cut target window
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.realShape y) P_prof_B ∧
        ForcingJet (max (J_obs + 1) (m_prim + 3)) oneWidth univ univ (fun y => GaussianPrimary.envelope y • B.imagShape y) P_prof_B ∧
        ∀ (N_att P_mom : ℕ) (y : E n),
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.realShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet (N_att + 1) oneWidth univ {y} (fun u => GaussianPrimary.envelope u • B.imagShape u)
            (C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom))
    -- Room mean solver prices, demand, overlap, sqrt & Neumann budgets
    (hMeanRoomPrice :
      ∀ (count : ℕ), 0 < count → count ≤ sheetsCap →
      ∀ (O : Set (E n)), IsOpen O →
      ∀ raw : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) count n,
        ContDiffOn ℝ ∞ raw O →
        (∀ x ∈ O, ‖raw x‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) →
        (∀ x ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin count, γ_cone / (4 * M_mass) ≤ inner ℝ (roomVec (raw x) j) u) →
        (∀ j' : ℕ, 1 ≤ j' → j' ≤ J_neu + K + 1 → ∀ x ∈ O, (w : ℝ) ^ j' * ‖iteratedFDeriv ℝ j' raw x‖ ≤ max B_raw_col slowFee₂) →
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomPosWeight (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomPosWeight (raw x) j) C_wt) ∧
        (∀ j : Fin count, ContDiffOn ℝ ∞ (fun x => roomGramMap (raw x) j) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomGramMap (raw x) j) C_gram) ∧
        (ContDiffOn ℝ ∞ (fun x => roomOffsetMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomOffsetMean (raw x)) C_off) ∧
        (ContDiffOn ℝ ∞ (fun x => roomRespMean (raw x)) O ∧
          WeightedJetBound (J_neu + K + 1) w O (fun x => roomRespMean (raw x)) C_resp) ∧
        (∀ x ∈ O, (raw x).2 (roomOffsetMean (raw x)) = 0 ∧ ∀ H, (raw x).2 (roomRespMean (raw x) H) = 0) ∧
        (∀ (m_sq : ℝ), 0 ≤ m_sq → m_sq ≤ 1 → ∀ x ∈ O, ∀ j : Fin count, ∀ H : StrongDual ℝ (StressCoordinateModel n),
          ‖H‖ ≤ ‖integerFeedbackStressRead j₀‖ * B_demand →
          1 ≤ C_scale * roomPosWeight (raw x) j + m_sq * roomGramMap (raw x) j H))
    (hDemandSm : ∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target)
    (hDemandJet : ∀ b : L, WeightedJetBound (J_neu + K) w (site.obs b)
      (chartTensorField (site.chart b) T_dem.val) B_demand)
    (hOverlapPrice_j : ∀ j ≤ J_neu + K, ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L' : ℝ),
        WeightedJetBound j δ (site.chart s).target (chartTensorField (site.chart s) T) L' →
        WeightedJetBound j δ (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L'))
    (hContr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      C_R * C_S * θ_eff ≤ 1 / 2)
    (hPosCap :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)) ≤ 1 / 2)
    (hSqrtPrice :
      ∀ i : ↥E₀.labels, ∀ σ : E n → ℝ,
        ContDiffOn ℝ ∞ σ (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) →
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) σ B_σ_cap →
        (∀ x ∈ ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)), (1 / 2 : ℝ) ≤ σ x) →
        ContDiffOn ℝ ∞ (fun x => Real.sqrt (σ x)) (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) ∧
        WeightedJetBound (J_neu + 1) w (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) (fun x => Real.sqrt (σ x)) C_sqrt)
    -- Pre-elected moment rules, global keys, phase/wave matching & absorption budgets
    (L_at : ℕ)
    (rule : ∀ (i : ↥E₀.labels) (_a : Fin (R i.val).packet.count)
      (_m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)),
      PositiveMomentRule (samplingProbability (radialMomentHaar (arity i)))
        (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad)
          (radialMomentCoordinate (arity i))) L_at)
    (rule_def : ∀ i : ↥E₀.labels,
      PositiveMomentRule (samplingProbability (radialMomentHaar (arity i)))
        (polynomialMoments (polynomialMomentExponent (σ := Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) P_quad)
          (radialMomentCoordinate (arity i))) L_at)
    (node_sub : ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step))
      (l : Fin L_at), radialMomentBody (arity i))
    (hNodeSubEq : ∀ i a m l, (node_sub i a m l).val = t₀ i + ρ_sub • ((rule i a m).node l).val)
    (keyOf : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at) → Reg)
    (hKeyInj : Function.Injective keyOf)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (hPhaseWave : ∀ i a m l,
      let pos := physicalLatticeSite (r_step : ℝ) m.val
      let ξ_exp := ((R i.val).packet.original a).frequency
        (pos, ((R i.val).packet.original a).offset pos +
          (R i.val).packet.samplingRadius •
            ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
              (arity i) (hShape i) (node_sub i a m l))).val)
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) pos d
      keyOwner (keyOf ⟨i, a, m, l⟩) = own i.val ∧
      keyCenter (keyOf ⟨i, a, m, l⟩) = pos ∧
      keyScale (keyOf ⟨i, a, m, l⟩) = d ∧
      wave (keyOf ⟨i, a, m, l⟩) = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set (E n), IsOpen Ω ∧ body ⊆ Ω ∧ Ω ⊆ (site.chart (own i.val)).target ∧
        EqOn (phase (keyOf ⟨i, a, m, l⟩) ∘ ((site.chart (own i.val)).symm : E n → M))
          (GaussianPrimary.phase ξ_exp pos) Ω)
    (countRate : ℝ≥0)
    (hOcc : ∀ b z, z ∈ site.obs b →
      let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i))
          ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
            (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at
      let occ := Finset.univ.filter (fun idx : Idx =>
        let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
        (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm '' body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)))
    (hStepRatio : (r_step : ℝ) / (d : ℝ) ≤ site.amplitude ^ par.β)
    (hRatio :
      let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
      (d : ℝ) ^ 2 * ((d : ℝ) / (buffer_eff : ℝ)) ^ S_ord ≤ site.amplitude ^ (2 : ℝ))
    (B_pos : ℝ) (hBpos : 0 ≤ B_pos)
    (hBposLe :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_base := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
      let B_force_max := max B_force_base (B_force_step * B₀)
      let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
      let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos)
    (B_mean_hi : ℝ≥0) (τ : ℝ)
    (hPaidPos :
      let overlap := (K + 1) * physicalMaterialOverlap (n := n) M L
      let B_room := (normalMeanChartPrice site J_neu : ℝ) * B_pos
      let B_tot := (overlap : ℝ) * B_room
      site.amplitude * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + site.amplitude ^ ((k_tail : ℝ) * ν)
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let q_n := C_R * C_S * θ_eff
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
      let err_diff : ℝ := (sheetsCap : ℝ) * (2 * R_χ + 3) ^ n * ((site.amplitude ^ ν)⁻¹) ^ n * M_mag ^ 2 *
        ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
      let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
      site.amplitude * ((physicalMaterialOverlap (n := n) M L : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤
        (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos) ≤
        ((rawCost.mean 0).coefficient : ℝ))
    (hBoughtHi :
      (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * (normalMeanChartPrice site J_neu : ℝ) * B_pos ≤
        (B_mean_hi : ℝ))
    (hVelAbsorb :
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside (m_prim + 2)
      let P_prof_tot : ℝ := P_prof_B + C_env (m_prim + 3) 0
      let P_tr := packetTransitionPrice T (m_prim + 2) * spatialPrimaryNativePrice (m_prim + 2) M_ξ P_prof_tot
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * P_tr) * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (hErrAbsorb :
      let Q_str := (gaussianProjectionFactor site.atlas site.window site.closed site.inside m_prim : ℝ) * (E_str : ℝ)
      let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
      ((countRate : ℝ) * M_mag * Q_str) * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
    let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
    let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i))
        ((isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
          (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)) r_step)), Fin L_at
    ∃ (W : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live W)
      (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave r_stage m_grade
        rawRates rawCost W V_aux Z_aux 0)
      (eW : Fin W.weight.count ≃ Idx),
      W.weight.mean = 0 ∧
      (∀ u, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
      (∀ u, W.label u = Finsupp.single (keyOf (eW u)) 1 ∧ cover.primary u = keyOf (eW u) ∧
        cover.source u = own (eW u).1.val ∧
        cover.body u = primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
          (physicalLatticeSite (r_step : ℝ) (eW u).2.2.1.val) d) ∧
      cover.countRate = countRate ∧ cover.loss = loss_cov ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W.weight site.reference
          (site.chart b) z m_prim (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
      (∀ b z, z ∈ site.obs b →
        Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
          site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
      (∀ b z, md.value b z =
        ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n r_stage) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ∧
      (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
        ∀ k ≤ N_Y, (w : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
            ((live.chart b).symm : E n → M)) z‖ ≤ mf) ∧
      (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate) (C_att : ℝ),
        let chart := returnedVelocityChartPrice
          (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att
        let unitVal := M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)
        (countRate : ℝ) * ((chart : ℝ) * unitVal) ≤ (rate_target.coefficient : ℝ) →
        (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
        (chart : ℝ) * unitVal ≤ C_att * (rate_target.coefficient : ℝ) →
        ∀ (key : Reg) (b : L) (z : E n), z ∈ site.obs b →
          LetterAttenuatedVelocityWindow live W b N_att P_mom d rate_target τ 0
            keyOwner keyCenter keyScale key C_att z) := by
  intro live meanRate₀_hi loss_cov M_mag C_att_tot Idx
  classical
  let O (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))
  let O_eta (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center (4 * (w : ℝ))
  let O_big (i : ↥E₀.labels) : Set (E n) := ball (R i.val).center (8 * (w : ℝ))
  let ρ_cut : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive ν⟩
  have hρCut1 : (ρ_cut : ℝ) ≤ 1 := Real.rpow_le_one site.positive.le site.small hν
  let D₀ := 3 * S_ord
  let cap := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
  let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
    (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
  -- 1. Extract per-room `(raw_sub i, q_path i, hProj i, Φ_cut_chart i, hFreq i)` from `hRoomPack`
  choose raw_sub q_path hRawSm hRawNormSub hRawMargSub hRawJetSub hRawAnnSub
    hqSm hqBox hqFunit hqProj hContTr hqFreq using hRoomPack
  -- 2. Construct `D_at i` and pure Stage-A `baseCost i` via `room_base_sourcePrices_and_shapeSource`
  have hOinBig (i : ↥E₀.labels) : O i ⊆ O_big i := ball_subset_ball (by linarith [w.property])
  have hOobs (i : ↥E₀.labels) : O i ⊆ site.obs (own i.val) :=
    (hOinBig i).trans ((hBall8Win i).trans (hWinObs i))
  have hGuardComp (i : ↥E₀.labels) : HasCompactSupport (guard i) :=
    (isCompact_closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))).of_isClosed_subset
      (isClosed_tsupport _) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
  let D_at (i : ↥E₀.labels) :
      NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart (own i.val)) site.slope :=
    restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal (O i) isOpen_ball
      (((hOinBig i).trans (hBall8Win i)).trans (R i.val).packet.inDomain)
      (tsupport (guard i)) (hGuardComp i) (hPartSpec.2.2.2.2.2.2.2.1 i)
  have hBaseRoom (i : ↥E₀.labels) :=
    room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
      (R i.val).normal (R i.val).tensor_eq (O i) (O_eta i) (O_big i) (R i.val).packet.window
      isOpen_ball isOpen_ball (ball_subset_ball (by linarith [w.property]))
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact closedBall_subset_ball (by linarith [w.property]))
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _)
      ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
      (tsupport (guard i)) (hGuardComp i) (hPartSpec.2.2.2.2.2.2.2.1 i)
      J_neu N_geo hJneuNgeo w w hw1 hwLe hwLe (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
      (fun z hz => hGram (own i.val) z (hWinObs i (hBall8Win i hz)))
      (fun m hm z hz => hPosG (own i.val) m hm z (hWinObs i (hBall8Win i hz)))
      (hSynPrice (own i.val))
  choose baseCost hBaseLower hBaseFrame hBaseRow using fun i => (hBaseRoom i).2.2.2.2.2
  -- 3. Construct per-atom reference `B_ref i a m l` and exact forward outer wave `B_outer i a m l`
  let sites (i : ↥E₀.labels) := physicalLatticeSites (tsupport (guard i)) (hGuardComp i) r_step
  let keyAng (i : ↥E₀.labels) (θ : radialMomentBody (arity i)) :=
    (radialMomentCoordEquiv (arity i)).symm (t₀ i) + ρ_sub • angularVector (radialMomentCoordinate (arity i)) θ
  have hAtomInQ (i : ↥E₀.labels) (m : ↥(sites i)) :
      primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ)) := by
    have hmG : physicalLatticeSite (r_step : ℝ) m.val ∈ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) :=
      hPartSpec.2.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    refine (primaryCutoffBody_subset_closedBall_ex hRχ hχSupp _ d ρ_cut).trans ?_
    intro x hx
    rw [mem_closedBall] at hmG hx ⊢
    have hTri := dist_triangle x (physicalLatticeSite (r_step : ℝ) m.val) (R i.val).center
    linarith only [hTri, hx, hmG, hPad]
  have hAtomFit (i : ↥E₀.labels) (m : ↥(sites i)) :
      primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        (site.chart (own i.val)).target :=
    (hAtomInQ i m).trans ((closedBall_subset_ball (by linarith [w.property])).trans
      ((hBall8Win i).trans ((hWinObs i).trans fun z hz =>
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own i.val)) _ _ hz)))
  have hAtomWin (i : ↥E₀.labels) (m : ↥(sites i)) :
      (site.chart (own i.val)).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) (physicalLatticeSite (r_step : ℝ) m.val) d ⊆
        site.window (own i.val) :=
    (Set.image_mono (hAtomInQ i m)).trans (subset_closure.trans (hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1 i))
  let B_ref (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) : FixedGaussianMaterial site :=
    U.material site (own i.val) (q_path i a 1 (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
      (physicalLatticeSite (r_step : ℝ) m.val) d ρ_cut (hAtomFit i m) (hAtomWin i m)
  let buffer_eff : Pos := ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩
  have hOuterEx (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      ∃ B_outer : FixedGaussianMaterial site,
        B_outer.source = own i.val ∧ B_outer.center = physicalLatticeSite (r_step : ℝ) m.val ∧
        B_outer.width = d ∧ B_outer.frequency = (B_ref i a m l).frequency ∧
        B_outer.cutoff = (B_ref i a m l).cutoff ∧
        (∀ x ∈ B_outer.body, ∀ u v : E n,
          ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
            ForcingJet m_prim ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ V {x}
              (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
              (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
        (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
          ForcingJet N oneWidth univ {y}
            (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' • (B_ref i a m l).realShape w')
            (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
          ForcingJet N oneWidth univ {y}
            (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' • (B_ref i a m l).imagShape w')
            (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)) := by
    have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
      hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    have hBall8 : closedBall (physicalLatticeSite (r_step : ℝ) m.val) ((d : ℝ) / (ρ_cut : ℝ) * R_pad) ⊆ O_big i := by
      intro x hx
      rw [mem_ball] at hmO ⊢; rw [mem_closedBall] at hx
      have hTri := dist_triangle x (physicalLatticeSite (r_step : ℝ) m.val) (R i.val).center
      linarith only [hTri, hx, hmO, hPadBig]
    have hkMem : keyAng i ((rule i a m).node l) ∈
        contractedAngularBody (radialMomentCoordinate (arity i)) ((radialMomentCoordEquiv (arity i)).symm (t₀ i)) ρ_sub :=
      ⟨(ρ_sub, (rule i a m).node l), ⟨⟨hρPos.le, le_rfl⟩, mem_univ _⟩, rfl⟩
    exact hqProj i ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩ ρ_cut hBand hρCut1 hCutAnn
      a (keyAng i ((rule i a m).node l)) hkMem (physicalLatticeSite (r_step : ℝ) m.val) hmO
      hBall8 (hAtomFit i m) (hAtomWin i m)
  choose B_outer hBoSrc hBoCtr hBoW hBoFreq hBoCut hBoProj hBoEnv using hOuterEx
  -- 4. Verify `B_outer` metadata, profile, attenuated profile, and combined room quadrature + diff error
  have hRefFreqBd (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      ‖(B_ref i a m l).frequency‖ ≤ M_ξ := by
    have hMem := (hqBox i a 1 ⟨zero_le_one, le_rfl⟩ (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val)).1
    have hFr := hMem.1.2.2
    rw [mem_closedBall, dist_zero_right] at hFr
    change ‖InnerProductSpace.toDual ℝ (E n) _‖ ≤ M_ξ
    simpa only [LinearIsometryEquiv.norm_map] using hFr
  have hRefProfAll (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :=
    hProfB (own i.val) (q_path i a 1 (keyAng i ((rule i a m).node l)) (physicalLatticeSite (r_step : ℝ) m.val))
      (hqBox i a 1 ⟨zero_le_one, le_rfl⟩ _ _).1 (physicalLatticeSite (r_step : ℝ) m.val) ρ_cut hρCut1
      (hAtomFit i m) (hAtomWin i m)
  let P_prof_tot : ℝ≥0 := ⟨P_prof_B + C_env (m_prim + 3) 0,
    add_nonneg hPprofPos.le (hCenv0 (m_prim + 3) ((le_max_right _ _).trans hQord) 0)⟩
  have hPlacedProf (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      ForcingJet (m_prim + 3) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y) (P_prof_tot : ℝ) ∧
      ForcingJet (m_prim + 3) oneWidth univ univ (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y) (P_prof_tot : ℝ) := by
    have hmQ : m_prim + 3 ≤ Q_ord := (le_max_right _ _).trans hQord
    have hDRe : ForcingJet (m_prim + 3) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y -
          GaussianPrimary.envelope y • (B_ref i a m l).realShape y) (C_env (m_prim + 3) 0) :=
      ⟨(hBoEnv i a m l (m_prim + 3) hmQ 0 0).1.smooth, (hBoEnv i a m l (m_prim + 3) hmQ 0 0).1.budget.1,
        hCenv0 (m_prim + 3) hmQ 0, fun k' hk' y _ => by
          have h1 := (hBoEnv i a m l (m_prim + 3) hmQ 0 y).1.budget.2.2 k' hk' y (mem_singleton y)
          rw [pow_zero, div_one] at h1
          exact h1.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 _ hmQ 0) hTailEnv1)⟩
    have hDIm : ForcingJet (m_prim + 3) oneWidth univ univ
        (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y -
          GaussianPrimary.envelope y • (B_ref i a m l).imagShape y) (C_env (m_prim + 3) 0) :=
      ⟨(hBoEnv i a m l (m_prim + 3) hmQ 0 0).2.smooth, (hBoEnv i a m l (m_prim + 3) hmQ 0 0).2.budget.1,
        hCenv0 (m_prim + 3) hmQ 0, fun k' hk' y _ => by
          have h1 := (hBoEnv i a m l (m_prim + 3) hmQ 0 y).2.budget.2.2 k' hk' y (mem_singleton y)
          rw [pow_zero, div_one] at h1
          exact h1.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 _ hmQ 0) hTailEnv1)⟩
    have hRefRe := forcingJet_mono_order (le_max_right (J_obs + 1) (m_prim + 3)) (hRefProfAll i a m l).1
    have hRefIm := forcingJet_mono_order (le_max_right (J_obs + 1) (m_prim + 3)) (hRefProfAll i a m l).2.1
    exact ⟨ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hRefRe hDRe)
        (fun y _ => ((add_comm (GaussianPrimary.envelope y • (B_ref i a m l).realShape y) _).trans (sub_add_cancel _ _)).symm),
      ForcingJet.congr isOpen_univ Subset.rfl (ForcingJet.add isOpen_univ Subset.rfl hRefIm hDIm)
        (fun y _ => ((add_comm (GaussianPrimary.envelope y • (B_ref i a m l).imagShape y) _).trans (sub_add_cancel _ _)).symm)⟩
  have hPlacedAtt (N_att P_mom : ℕ) (hNQ : N_att + 1 ≤ Q_ord) (i : ↥E₀.labels)
      (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) (y : E n) :
      ForcingJet (N_att + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • (B_outer i a m l).realShape u)
        (C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom) ∧
      ForcingJet (N_att + 1) oneWidth univ {y}
        (fun u => GaussianPrimary.envelope u • (B_outer i a m l).imagShape u)
        (C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom) := by
    have hRef := (hRefProfAll i a m l).2.2 N_att P_mom y
    have hDiff := hBoEnv i a m l (N_att + 1) hNQ P_mom y
    have hDiffUp : C_env (N_att + 1) P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom ≤
        C_env (N_att + 1) P_mom / (1 + ‖y‖) ^ P_mom := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_assoc]; exact mul_le_of_le_one_right (hCenv0 (N_att + 1) hNQ P_mom) hTailEnv1
    have hAddEq : C_att_B N_att P_mom / (1 + ‖y‖) ^ P_mom + C_env (N_att + 1) P_mom / (1 + ‖y‖) ^ P_mom =
        C_att_tot N_att P_mom / (1 + ‖y‖) ^ P_mom := by
      dsimp only [C_att_tot]; rw [add_div]
    exact ⟨(ForcingJet.congr isOpen_univ (subset_univ {y})
        (ForcingJet.add isOpen_univ (subset_univ {y}) hRef.1 (hDiff.1.increase hDiffUp))
        (fun u _ => ((add_comm (GaussianPrimary.envelope u • (B_ref i a m l).realShape u) _).trans (sub_add_cancel _ _)).symm)).increase (le_of_eq hAddEq),
      (ForcingJet.congr isOpen_univ (subset_univ {y})
        (ForcingJet.add isOpen_univ (subset_univ {y}) hRef.2 (hDiff.2.increase hDiffUp))
        (fun u _ => ((add_comm (GaussianPrimary.envelope u • (B_ref i a m l).imagShape u) _).trans (sub_add_cancel _ _)).symm)).increase (le_of_eq hAddEq)⟩
  -- 5. Combine `room_hermitian_quadrature_error` (`B_ref`) + `room_outerWave_hermitian_diff_sum_jet` (`B_outer - B_ref`)
  let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
  have hEdiffNN : 0 ≤ E_diff_h := by
    have h1 := hCenv0 (J_obs + 1) ((le_max_left _ _).trans hQord) 0
    have hCh : 0 ≤ C_hist := zero_le_one.trans hChist1
    have hd : 0 < (d : ℝ) := d.property
    have hw : 0 < (w : ℝ) := w.property
    dsimp only [E_diff_h]; positivity
  let err_diff : ℝ := (sheetsCap : ℝ) * (2 * R_χ + 3) ^ n * ((ρ_cut : ℝ)⁻¹) ^ n * M_mag ^ 2 *
    ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
  let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
  have hErrQuadNN : 0 ≤ err_quad := by
    have hr : 0 < (r_step : ℝ) := r_step.property
    have hd : 0 < (d : ℝ) := d.property
    dsimp only [err_quad]; positivity
  have hErrDiffNN : 0 ≤ err_diff := by
    have hρc : 0 < (ρ_cut : ℝ) := ρ_cut.property
    dsimp only [err_diff, M_mag]; positivity
  let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
  let θ_eff : ℝ := (d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)
  let C_room : ℝ := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) * C_tr
  let Φ_cut_chart (i : ↥E₀.labels) : (Fin (R i.val).packet.count → E n → ℝ) → E n → ChartForm (E n) :=
    fun s_i x => ∑ a : Fin (R i.val).packet.count,
      angularSiteContinuum (samplingProbability (radialMomentHaar (arity i))) (keyAng i)
        (guardedSqExt (O i) (guard i) (s_i a))
        (fun trip => cutSlotChartForm (U.mark (q_path i a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
          (nativeSlotPowers (J := Uidx) cap Q_ord) (ρ_cut : ℝ) trip.2) (d : ℝ) x
  have hContTrUnpack (i : ↥E₀.labels) :
      (∀ s_i x u v, Φ_cut_chart i s_i x u v = Φ_cut_chart i s_i x v u) ∧
      (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) (O i)) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (O i)) →
        ∀ x, Φ_cut_chart i (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart i s₁ x + Φ_cut_chart i s₂ x) ∧
      (∀ x, Φ_cut_chart i (fun _ _ => 0) x = 0) ∧
      (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) → ContDiff ℝ ∞ (Φ_cut_chart i s_i)) ∧
      (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) →
        tsupport (Φ_cut_chart i s_i) ⊆ closedBall (R i.val).center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
      (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) (O i)) →
        (∀ a, WeightedJetBound (j + 1) w (O i) (s_i a) B_s) →
        WeightedJetBound j w univ (fun x => Φ_cut_chart i s_i x -
          (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (R i.val).normal.stress ((raw_sub i x).1 a))
          (((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
            C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s)) :=
    hContTr i
  have hRoomQuadTot :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      ∀ (i : ↥E₀.labels) (σ_i amp_i : Fin (R i.val).packet.count → E n → ℝ),
        (∀ a, ContDiffOn ℝ ∞ (σ_i a) (O i)) →
        (∀ a, WeightedJetBound (J_neu + 1) w (O i) (σ_i a) (B_base + 2 * C_S * B₀)) →
        (∀ a, ∀ x ∈ O i, (1 / 2 : ℝ) ≤ σ_i a x) →
        (∀ a, ∀ x ∈ O i, amp_i a x ^ 2 = guard i x ^ 2 * σ_i a x) →
        (∀ a x, guard i x = 0 → amp_i a x = 0) →
        (∀ a, WeightedJetBound (J_neu + 1) w (O i) (amp_i a) M_mag) →
        let mag_i := fun (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) =>
          Real.sqrt (((r_step : ℝ) / (d : ℝ)) ^ n * (rule i a m).weight l) * amp_i a (physicalLatticeSite (r_step : ℝ) m.val)
        let H_outer : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
          ∑ a : Fin (R i.val).packet.count, ∑ m : ↥(sites i), ∑ l : Fin L_at,
            scaledGaussianHermitianTensor (B_outer i a m l) (mag_i a m l)
        ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_outer) (site.chart (own i.val)).target ∧
        WeightedJetBound J_obs d (site.chart (own i.val)).target
          (fun x => Φ_cut_chart i σ_i x - chartTensorField (site.chart (own i.val)) H_outer x) (err_quad + err_diff) := by
    intro J_max C_S C_R B_base B₀ i σ_i amp_i hσSm hσJet hσPos hAmpSq hAmpZero hAmpJet mag_i H_outer
    let H_ref : TensorSection (I := 𝓘(ℝ, E n)) (M := M) :=
      ∑ a : Fin (R i.val).packet.count, ∑ m : ↥(sites i), ∑ l : Fin L_at,
        scaledGaussianHermitianTensor (B_ref i a m l) (mag_i a m l)
    have hσCap (a : Fin (R i.val).packet.count) :
        WeightedJetBound (max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)) w (O i) (σ_i a) B_σ_cap :=
      ⟨(hσJet a).1.trans hBσCap, fun k' hk' x hx => ((hσJet a).2 k' (hk'.trans hQuadLeNeu) x hx).trans hBσCap⟩
    obtain ⟨hHrefSm, hQuadRef⟩ :=
      hQuadSpec i σ_i amp_i hσSm hσPos hAmpSq hAmpZero (fun a => q_path i a 1)
        (fun a => (hqSm i a).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
        (fun a p z => by
          have h1 := hqBox i a 1 ⟨zero_le_one, le_rfl⟩ p z
          exact ⟨by simpa only [one_mul] using h1.2.1, h1.2.2⟩)
        (fun a p hp u hu y q' hq' => hqFunit i a (σ_i a) (hσSm a) (hσCap a) p hp u hu y q' hq')
        L_at (rule i) (rule_def i) (fun _ m _ => hAtomFit i m) (fun _ m _ => hAtomWin i m)
    have hDiffJetAt (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
        ForcingJet (J_obs + 1) oneWidth univ univ
          (fun y => GaussianPrimary.envelope y • (B_outer i a m l).realShape y -
            GaussianPrimary.envelope y • (B_ref i a m l).realShape y) E_diff_h ∧
        ForcingJet (J_obs + 1) oneWidth univ univ
          (fun y => GaussianPrimary.envelope y • (B_outer i a m l).imagShape y -
            GaussianPrimary.envelope y • (B_ref i a m l).imagShape y) E_diff_h := by
      have hJleQ : J_obs + 1 ≤ Q_ord := (le_max_left _ _).trans hQord
      exact ⟨⟨(hBoEnv i a m l (J_obs + 1) hJleQ 0 0).1.smooth, (hBoEnv i a m l (J_obs + 1) hJleQ 0 0).1.budget.1, hEdiffNN,
          fun k' hk' y _ => by
            have h1 := (hBoEnv i a m l (J_obs + 1) hJleQ 0 y).1.budget.2.2 k' hk' y (mem_singleton y)
            simpa only [pow_zero, div_one] using h1⟩,
        ⟨(hBoEnv i a m l (J_obs + 1) hJleQ 0 0).2.smooth, (hBoEnv i a m l (J_obs + 1) hJleQ 0 0).2.budget.1, hEdiffNN,
          fun k' hk' y _ => by
            have h1 := (hBoEnv i a m l (J_obs + 1) hJleQ 0 y).2.budget.2.2 k' hk' y (mem_singleton y)
            simpa only [pow_zero, div_one] using h1⟩⟩
    obtain ⟨hDiffSm, hDiffBd⟩ :=
      room_outerWave_hermitian_diff_sum_jet site (own i.val) (R i.val).packet.count L_at (sites i)
        d r_step ρ_cut hd1 hrd hρCut1 χ R_χ hRχ hχSupp M_ξ hMξ J_obs P_prof_B E_diff_h hPprofPos.le hEdiffNN
        (B_ref i) (B_outer i)
        (fun a m l => ⟨rfl, rfl, rfl, hRefFreqBd i a m l, rfl⟩)
        (fun a m l => ⟨hBoSrc i a m l, hBoCtr i a m l, hBoW i a m l, hBoFreq i a m l, hBoCut i a m l⟩)
        (fun a m l => ⟨forcingJet_mono_order (le_max_left _ _) (hRefProfAll i a m l).1,
          forcingJet_mono_order (le_max_left _ _) (hRefProfAll i a m l).2.1⟩)
        hDiffJetAt (fun a m l => (rule i a m).weight l)
        (fun a m l => ((rule i a m).positive l).le) (fun a m => (rule i a m).total)
        amp_i M_mag (by dsimp only [M_mag]; positivity)
        (fun a m => by
          have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
            hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            (hAmpJet a).2 0 (Nat.zero_le _) _ hmO)
    have hOuterSm : ContDiffOn ℝ ∞ (chartTensorField (site.chart (own i.val)) H_outer) (site.chart (own i.val)).target := by
      have hEq : chartTensorField (site.chart (own i.val)) H_outer =
          fun x => chartTensorField (site.chart (own i.val)) (H_outer - H_ref) x +
            chartTensorField (site.chart (own i.val)) H_ref x := by
        funext x; rw [chartTensorField_sub]; simp
      rw [hEq]; exact hDiffSm.add hHrefSm
    refine ⟨hOuterSm, add_nonneg hErrQuadNN hErrDiffNN, fun k' hk' x hx => ?_⟩
    have hPhiSm : ContDiffOn ℝ ∞ (Φ_cut_chart i σ_i) (site.chart (own i.val)).target :=
      ((hContTrUnpack i).2.2.2.1 σ_i hσSm).contDiffOn
    have hSubEq : (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_outer y) =
        (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) -
          chartTensorField (site.chart (own i.val)) (H_outer - H_ref) := by
      funext y
      simp only [Pi.sub_apply, chartTensorField_sub] <;> abel
    rw [hSubEq]
    have hAt1 : ContDiffAt ℝ k' (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) x :=
      ((hPhiSm.sub hHrefSm).contDiffAt ((site.chart (own i.val)).open_target.mem_nhds hx)).of_le (by simp)
    have hAt2 : ContDiffAt ℝ k' (chartTensorField (site.chart (own i.val)) (H_outer - H_ref)) x :=
      (hDiffSm.contDiffAt ((site.chart (own i.val)).open_target.mem_nhds hx)).of_le (by simp)
    rw [iteratedFDeriv_sub_apply hAt1 hAt2]
    have hCntCast : ((R i.val).packet.count : ℝ) ≤ (sheetsCap : ℝ) := by exact_mod_cast hCntLe i
    have hB1 : (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun y => Φ_cut_chart i σ_i y - chartTensorField (site.chart (own i.val)) H_ref y) x‖ ≤ err_quad :=
      (hQuadRef.2 k' hk' x hx).trans (mul_le_mul_of_nonneg_right hCntCast (by
        have hr : 0 < (r_step : ℝ) := r_step.property; have hd : 0 < (d : ℝ) := d.property; positivity))
    have hB2 : (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (chartTensorField (site.chart (own i.val)) (H_outer - H_ref)) x‖ ≤ err_diff := by
      have hU := hDiffBd.2 k' hk' x hx
      have hρc : 0 < (ρ_cut : ℝ) := ρ_cut.property
      refine hU.trans ?_
      dsimp only [err_diff]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCntCast (by positivity)) (by positivity)) (sq_nonneg _)) (by positivity)
    calc
      (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x - iteratedFDeriv ℝ k' _ x‖
          ≤ (d : ℝ) ^ k' * (‖iteratedFDeriv ℝ k' _ x‖ + ‖iteratedFDeriv ℝ k' _ x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg d.property.le k')
      _ = (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x‖ + (d : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' _ x‖ := by ring
      _ ≤ err_quad + err_diff := add_le_add hB1 hB2
  -- 6. Invoke `solve_singleBand_transport_primary_and_mean`
  have hMeanRoom (i : ↥E₀.labels) :=
    hMeanRoomPrice (R i.val).packet.count (hCntPos i) (hCntLe i) (O i) isOpen_ball (raw_sub i)
      (hRawSm i) (hRawNormSub i) (hRawMargSub i) (hRawJetSub i)
  have hPhiDiff (i : ↥E₀.labels) (j : ℕ) (hj : j ≤ J_neu + K) (s_i : Fin (R i.val).packet.count → E n → ℝ)
      (B_s : ℝ) (hBs : 0 ≤ B_s) (hs : ∀ a, ContDiffOn ℝ ∞ (s_i a) (O i))
      (hsJet : ∀ a, WeightedJetBound (j + 1) w (O i) (s_i a) B_s) :
      WeightedJetBound j w (site.chart (own i.val)).target
        (fun x => Φ_cut_chart i s_i x -
          (guard i x ^ 2) • ∑ a : Fin (R i.val).packet.count, s_i a x • normalMeanStressReader (D_at i).stress ((raw_sub i x).1 a))
        (C_room * θ_eff * B_s) := by
    have hD := (hContTrUnpack i).2.2.2.2.2 j (by omega) s_i B_s hBs hs hsJet
    have hCntCast : ((R i.val).packet.count : ℝ) ≤ (sheetsCap : ℝ) := by exact_mod_cast hCntLe i
    have hUp : ((R i.val).packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) *
        C_tr * θ_eff * B_s ≤ C_room * θ_eff * B_s := by
      have hd : 0 < (d : ℝ) := d.property
      have hw : 0 < (w : ℝ) := w.property
      have hs : 0 < site.amplitude := site.positive
      dsimp only [C_room]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCntCast (sq_nonneg _)) (by positivity)) hCtr0)
        (by dsimp only [θ_eff, θ_tr]; positivity)) hBs
    exact ⟨by
        have hd : 0 < (d : ℝ) := d.property; have hw : 0 < (w : ℝ) := w.property; have hs : 0 < site.amplitude := site.positive
        dsimp only [C_room, θ_eff, θ_tr]; positivity,
      fun k' hk' x _ => (hD.2 k' hk' x (mem_univ x)).trans hUp⟩
  have hBposAt (i : ↥E₀.labels) :
      let J_max := J_neu + K + 1
      let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let B_base := C_scale * C_wt
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_base := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
      let B_force_step := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
      let B_force_max := max B_force_base (B_force_step * B₀)
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * (baseCost i).frame * 1) *
        halfCoefficientJetBudget (J_neu + 1) (baseCost i).lower
          (‖bilinearEntries n‖ * ∑ l, (baseCost i).row l) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos := by
    simpa only [hBaseFrame i, hBaseLower i, hBaseRow i] using hBposLe
  have hChargedBody (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      (B_outer i a m l).body =
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) m.val) d :=
    primaryCutoffBody_eq_of_eq (hBoCut i a m l) (hBoCtr i a m l) (hBoW i a m l)
  have hPhaseOuter (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      let pos := physicalLatticeSite (r_step : ℝ) m.val
      let B := B_outer i a m l
      keyOwner (keyOf ⟨i, a, m, l⟩) = own i.val ∧
      keyCenter (keyOf ⟨i, a, m, l⟩) = pos ∧
      keyScale (keyOf ⟨i, a, m, l⟩) = d ∧
      wave (keyOf ⟨i, a, m, l⟩) = (d : ℝ) ^ 2 ∧
      ∃ Ω : Set (E n), IsOpen Ω ∧ B.body ⊆ Ω ∧ Ω ⊆ (site.chart (own i.val)).target ∧
        EqOn (phase (keyOf ⟨i, a, m, l⟩) ∘ ((site.chart (own i.val)).symm : E n → M))
          (GaussianPrimary.phase B.frequency pos) Ω := by
    have hP := hPhaseWave i a m l
    have hmO : physicalLatticeSite (r_step : ℝ) m.val ∈ O i :=
      hPartSpec.2.2.2.2.2.2.2.1 i ((mem_physicalLatticeSites _ _ r_step m.val).mp m.property)
    have hFreqEq : (B_outer i a m l).frequency =
        ((R i.val).packet.original a).frequency
          (physicalLatticeSite (r_step : ℝ) m.val,
            ((R i.val).packet.original a).offset (physicalLatticeSite (r_step : ℝ) m.val) +
              (R i.val).packet.samplingRadius •
                ((R i.val).packet.key a (radialMomentCommonRead (R i.val).packet.sheet (R i.val).packet.arity
                  (arity i) (hShape i) (node_sub i a m l))).val) := by
      rw [hBoFreq i a m l]
      exact hqFreq i a ((rule i a m).node l) (node_sub i a m l) (hNodeSubEq i a m l) _ hmO
    have hBodyEq := hChargedBody i a m l
    refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_⟩
    rw [hBodyEq, hFreqEq]; exact hP.2.2.2.2
  have hOccOuter (b : L) (z : E n) (hz : z ∈ site.obs b) :
      let occ := Finset.univ.filter (fun idx : Idx =>
        let B := B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        (site.chart b).symm z ∈ B.chart.symm '' B.body)
      (occ.card : ℝ) ≤ (countRate : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
    have hSub : (Finset.univ.filter (fun idx : Idx =>
        (site.chart b).symm z ∈ (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).chart.symm ''
          (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).body)) ⊆
        Finset.univ.filter (fun idx : Idx =>
          (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm ''
            primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
              (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d) := by
      intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      refine ⟨Finset.mem_univ idx, ?_⟩
      have hCh : (B_outer idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).chart = site.chart (own idx.1.val) :=
        congrArg site.chart (hBoSrc idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      have hBd := hChargedBody idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
      exact Eq.mp (congrArg₂ (fun (chart : OpenPartialHomeomorph M (E n)) (body : Set (E n)) =>
        (site.chart b).symm z ∈ chart.symm '' body) hCh hBd) hidx.2
    exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hOcc b z hz)
  let site_dem : MixedPhysicalSite Reg L n M := { site with demand := T_dem }
  let B_outer_dem (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (m : ↥(sites i)) (l : Fin L_at) :
      FixedGaussianMaterial site_dem :=
    let B := B_outer i a m l
    ⟨B.source, B.center, B.width, B.frequency, B.cutoff, B.regular, B.compact,
      B.cosine, B.sine, B.cosine_regular, B.sine_regular, B.target, B.window⟩
  obtain ⟨W, cover_d, md, eW, hMean0, hImagSm, hModeMeta, hCovCnt, hCovLoss,
      hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩ :=
    solve_singleBand_transport_primary_and_mean (q := q) χ M_ξ hMξ j_grid β_grid basis_grid
      site_dem phase wave r_stage m_grade par rawRates rawCost V_aux Z_aux
      w d r_step ν
      (fun i => own i.val) (fun i => (R i.val).packet.count) n O (fun _ => isOpen_ball) hOobs
      (fun i => (R i.val).center) (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      guard B_g hBg0 hPartSpec.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.2.1
      hPartSpec.2.2.2.2.2.2.2.2.2.1 partSq B_p hBp0 hPartSpec.1 hPartSpec.2.1 hPartSpec.2.2.1
      hPartSpec.2.2.2.1 hPartSpec.2.2.2.2.1 (fun _ => criticalDim n - n) D_at
      (fun _ => rfl) (fun _ => rfl) raw_sub
      (fun i a => contDiffOn_pi.mp (hRawSm i).fst a)
      hRawAnnSub hw1 hdw hrd hd1 hBand hδw hδd hWider hδ1 hCoarseW hwInvLe
      K J_obs J_neu N_Y m_prim Q_ord hK hObsLeNeu hObsOrd hNY
      hPartSpec.2.2.2.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.1
      C_wt C_gram C_off C_resp hCwt0 hCgram0 hCoff0 hCresp0
      (fun i => (hMeanRoom i).1) (fun i => (hMeanRoom i).2.1) (fun i => (hMeanRoom i).2.2.1)
      (fun i => (hMeanRoom i).2.2.2.1) (fun i => (hMeanRoom i).2.2.2.2.1)
      ‖normalMeanStressReader j₀‖ ‖integerFeedbackStressRead j₀‖
      (ContinuousLinearMap.opNorm_nonneg (normalMeanStressReader j₀))
      (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j₀))
      (fun i => by change ‖normalMeanStressReader (R i.val).normal.stress‖ ≤ _; rw [(R i.val).tensor_eq])
      (fun i => by change ‖integerFeedbackStressRead (R i.val).normal.stress‖ ≤ _; rw [(R i.val).tensor_eq])
      C_scale B_demand hCscale0 hBdem0 hDemandSm hDemandJet
      (fun i x hx a m_sq hm0 hm1 H hH => (hMeanRoom i).2.2.2.2.2 m_sq hm0 hm1 x hx a H hH)
      Φ_cut_chart (fun i => (hContTrUnpack i).1) (fun i => (hContTrUnpack i).2.1) (fun i => (hContTrUnpack i).2.2.1)
      hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1 (fun i s_i hs => ((hContTrUnpack i).2.2.2.1 s_i hs).contDiffOn)
      (fun i => (hContTrUnpack i).2.2.2.2.1) C_room θ_eff
      (by dsimp only [C_room]; positivity)
      (by have hd : 0 < (d : ℝ) := d.property; have hw : 0 < (w : ℝ) := w.property; have hs : 0 < site.amplitude := site.positive
          dsimp only [θ_eff, θ_tr]; positivity) hPhiDiff
      C_ov hCov0 hOverlapPrice_j (physicalMaterialOverlap (n := n) M L) (physicalMaterialOverlap (n := n) M L)
      hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.1 hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.2
      hContr hPosCap hCsqrt0
      (fun i σ hσSm hσJ hσP => hSqrtPrice i σ hσSm ⟨hσJ.1.trans hBσCap, fun k' hk' x hx => (hσJ.2 k' hk' x hx).trans hBσCap⟩ hσP)
      baseCost B_pos hBpos hBposAt L_at B_outer_dem
      (fun i a m l => ⟨hBoSrc i a m l, hBoCtr i a m l, hBoW i a m l, by rw [hBoFreq i a m l]; exact hRefFreqBd i a m l, hBoCut i a m l⟩)
      P_prof_tot hPlacedProf C_att_tot
      (fun N_att P_mom hNQ => add_nonneg (hCattPos N_att P_mom).le (hCenv0 (N_att + 1) hNQ P_mom))
      hPlacedAtt (fun i a m l => (rule i a m).weight l)
      (fun i a m l => ((rule i a m).positive l).le)
      (fun i a m l => (Finset.single_le_sum (fun l' _ => ((rule i a m).positive l').le) (Finset.mem_univ l)).trans_eq (rule i a m).total)
      (fun i a m l => (hChargedBody i a m l).subset.trans (hAtomInQ i m))
      (err_quad + err_diff) (add_nonneg hErrQuadNN hErrDiffNN) hRoomQuadTot
      keyOf hKeyInj keyOwner keyCenter keyScale hPhaseOuter countRate hOccOuter hStepRatio
      S_ord ⟨(w : ℝ) / (1 + gap⁻¹), div_pos w.property (add_pos zero_lt_one (inv_pos.mpr hgap))⟩ E_str
      (fun i a m l => hBoProj i a m l) hRatio B_mean_hi τ
      hPaidPos hPaidErr hMeanCoeff hBoughtHi hVelAbsorb hErrAbsorb
  let cover : MixedPrimaryCover live W :=
    ⟨cover_d.source, cover_d.body, cover_d.primary, cover_d.closed, cover_d.realBody,
      cover_d.imagBody, cover_d.label, cover_d.countRate, cover_d.loss, cover_d.count⟩
  refine ⟨W, cover, ?_⟩
  -- The single-band solver indexes the mean data by classical label equality.
  have label_eq : decL = (fun x y : L => Classical.propDecidable (x = y)) :=
    Subsingleton.elim _ _
  rw [label_eq]
  exact ⟨md, eW, hMean0, hImagSm, hModeMeta, hCovCnt, hCovLoss,
    hQuartic, hMargin, hMdVal, hMeanHi, hAtt⟩

end GenericBandExecutor

end CriticalEmbedding.Feedback.Neon2MainBandExecution

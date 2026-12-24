import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandCaps
import CriticalEmbedding.Feedback.Neon2MainBandExecution

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainBandSetup

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2MainStageOrders

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section SetupCore

universe uM uL

lemma site_atlas_window_prices_eq {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {atlas : BufferedScalarAtlas L n M} {geometry : MixedPriceGeometry atlas}
    {site : MixedPhysicalSite Reg L n M}
    (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window) :
    (∀ J, normalMeanChartPrice site J =
      returnedVelocityChartPrice (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J) ∧
    (∀ N, site.atlas.returnedVelocityTransition site.window site.closed site.inside N =
      atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside N) ∧
    (∀ N, site.atlas.integerPacketTransitionCost site.window site.closed site.inside N =
      atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside N) ∧
    (∀ N, gaussianProjectionFactor site.atlas site.window site.closed site.inside N =
      gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside N) := by
  cases site
  dsimp only at hatlas hwin
  subst hatlas
  subst hwin
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma purchasedNormalRowBounds_mono_order {n k : ℕ} {M : Type uM} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S k F e σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {ord₁ ord₂ : ℕ} (hle : ord₁ ≤ ord₂) {room : Set (E n)} {t B I : ℝ}
    (h : PurchasedNormalRowBounds N met ord₂ room t B I) :
    PurchasedNormalRowBounds N met ord₁ room t B I := by
  refine ⟨fun z hz => ?_, fun v hv Z hZ => ?_⟩
  · obtain ⟨hSurj, hRI, hNorm, hDer⟩ := h.1 z hz
    exact ⟨hSurj, hRI, hNorm, fun k hk => hDer k (hk.trans (Nat.add_le_add_right hle 513))⟩
  · obtain ⟨hR, hD, hF⟩ := h.2 v hv Z hZ
    exact ⟨⟨hR.1, fun m hm => hR.2 m (hm.trans hle)⟩,
      ⟨hD.1, fun m hm => hD.2 m (hm.trans hle)⟩,
      ⟨hF.1, fun m hm => hF.2 m (hm.trans hle)⟩⟩

lemma weightedJetBound_mono_order_set {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {w : Pos} {S₁ S₂ : Set (E n)} (hS : S₁ ⊆ S₂)
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N₂ w S₂ f B) :
    WeightedJetBound N₁ w S₁ f B :=
  ⟨h.1, fun k hk x hx => h.2 k (hk.trans hN) x (hS hx)⟩

lemma weightedJetBound_mono_width {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w₁ w₂ : Pos} (hw : (w₁ : ℝ) ≤ (w₂ : ℝ)) {S : Set (E n)}
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N w₂ S f B) :
    WeightedJetBound N w₁ S f B :=
  ⟨h.1, fun k hk x hx =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w₁.property.le hw k) (norm_nonneg _)).trans (h.2 k hk x hx)⟩

lemma weightedJetBound_mono_order_scale {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {w₁ w₂ : Pos} (hw : (w₁ : ℝ) ≤ (w₂ : ℝ)) {S : Set (E n)}
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N₂ w₂ S f B) :
    WeightedJetBound N₁ w₁ S f B :=
  weightedJetBound_mono_width hw (weightedJetBound_mono_order_set hN Subset.rfl h)

lemma sheetLaw_mass_bounds_of_shape {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {Hh : L → Type*} {site : MixedPhysicalSite Reg L n M} {o : L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)} {a_scale : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site o j₀
      (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    {arityCap : ℕ} (hArLe : ∀ j, arity j ≤ arityCap)
    {m_mass M_mass : ℝ}
    (hMassAll : ∀ d ≤ arityCap,
      let m_d := (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d))
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))).real Set.univ
      m_mass ≤ m_d ∧ m_d ≤ M_mass)
    (j : Fin R.packet.count) :
    m_mass ≤ (R.packet.sheetLaw j).real Set.univ ∧
    (R.packet.sheetLaw j).real Set.univ ≤ M_mass ∧
    IsFiniteMeasure (R.packet.sheetLaw j) ∧ (R.packet.sheetLaw j) Set.univ ≠ 0 := by
  have hj : R.packet.arity j = arity j + 1 := congrFun hShape j
  have hSpec := nativeRadialHaar_sheet_spec (arity j)
  have hBd := hMassAll (arity j) (hArLe j)
  have hAux (k : ℕ) (hk : k = arity j + 1) :
      let ν := compactMaterialHaar
        (nativeRadialBodies (fun (_ : Hh o) m => nativeSamplingUnitBall m) (R.packet.sheet j) k)
        (nativeRadialLaws (fun (_ : Hh o) m => (volume : Measure (NativeMarkSource 96 m))) (R.packet.sheet j) k)
      m_mass ≤ ν.real Set.univ ∧ ν.real Set.univ ≤ M_mass ∧ IsFiniteMeasure ν ∧ ν Set.univ ≠ 0 := by
    subst hk
    exact ⟨hBd.1, hBd.2, hSpec.2.1, hSpec.2.2.1⟩
  exact hAux (R.packet.arity j) hj

lemma uniform_window_tensorSection_overlap_all {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ C_ov : ℝ, 1 ≤ C_ov ∧
      ∀ j ≤ J, ∀ (center : L → E n) (scale : Pos), (scale : ℝ) ≤ 1 →
      ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
        let es := nativeChart (atlas.chart s) (center s) scale
        let eb := nativeChart (atlas.chart b) (center b) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.cutoff b) (center b) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ geometry.window s →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L_jet : ℝ),
          WeightedJetBound j δ es.target (chartTensorField es T) L_jet →
          WeightedJetBound j δ obsB (chartTensorField eb T) (C_ov * L_jet) := by
  classical
  choose cAt hc1 hAt using fun j : Fin (J + 1) =>
    exists_uniform_window_tensorSection_overlap_weightedJetBound atlas geometry j.val
  have hne : (Finset.univ : Finset (Fin (J + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let C_ov : ℝ := Finset.univ.sup' hne cAt
  have hCov1 : 1 ≤ C_ov := (hc1 ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' cAt (Finset.mem_univ _))
  refine ⟨C_ov, hCov1, ?_⟩
  intro j hj center scale hsc s b T es eb obsB hSm hSupp δ hδ1 L_jet hL
  let jF : Fin (J + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hRaw := hAt jF center scale hsc s b T hSm hSupp δ hδ1 L_jet hL
  have hCle : cAt jF ≤ C_ov := Finset.le_sup' cAt (Finset.mem_univ jF)
  exact ⟨mul_nonneg (zero_le_one.trans hCov1) hL.1, fun k hk z hz =>
    (hRaw.2 k hk z hz).trans (mul_le_mul_of_nonneg_right hCle hL.1)⟩

/-- Single-room cokernel closeness from the `w_big`-weighted row jet bound. -/
theorem room_cokernel_closeness_of_row_jet {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (o : L)
    (N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.reference (site.chart o) site.σ)
    (center : E n) (window : Set (E n))
    (w w_big : Pos) (N_geo : ℕ) (hNgeo1 : 1 ≤ N_geo)
    (t B_row I_row ε_cok : ℝ) (hBrow0 : 0 ≤ B_row)
    (hBall8Win : ball center (8 * (w : ℝ)) ⊆ window)
    (hWinDom : window ⊆ N₁.domain)
    (hMetEq : ∀ y, N₁.metric y = registeredStressCoordinateMetric n)
    (hPaidRow : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) N_geo window t B_row I_row)
    (hRowBig : WeightedJetBound N_geo w_big (ball center (8 * (w : ℝ))) N₁.row B_row)
    (hCok : (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) * I_row ≤ ε_cok) :
    ∀ z ∈ ball center (8 * (w : ℝ)),
      ‖N₁.row z - N₁.row center‖ * ‖metricRowRightInverse (N₁.metric center) (N₁.row center)‖ ≤ ε_cok := by
  intro z hz
  have hRow1 : WeightedJetBound 1 w_big (ball center (8 * (w : ℝ))) N₁.row B_row :=
    weightedJetBound_mono_order_set hNgeo1 Subset.rfl hRowBig
  have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball
    (N₁.rowSmooth.mono (hBall8Win.trans hWinDom)) hRow1
    (mem_ball_self (mul_pos (by norm_num) w.property)) hz
  have hDist : ‖z - center‖ ≤ 8 * (w : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using (mem_ball.mp hz).le
  have hInv : ‖metricRowRightInverse (N₁.metric center) (N₁.row center)‖ ≤ I_row := by
    rw [hMetEq center]
    exact (hPaidRow.1 center (hBall8Win (mem_ball_self (mul_pos (by norm_num) w.property)))).2.2.1
  have h1 : ‖N₁.row z - N₁.row center‖ ≤ (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) :=
    hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hBrow0 w_big.property.le))
  have hNN : 0 ≤ (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) :=
    mul_nonneg (div_nonneg hBrow0 w_big.property.le) (mul_nonneg (by norm_num) w.property.le)
  exact (mul_le_mul h1 hInv (norm_nonneg _) hNN).trans hCok

/-- Single-room kernel projector, derivative, global kernel-graph inclusion, dual frame, and
coframe stress-array segment jets (`hGeoJets` in `Neon2MainBandSetup`). -/
theorem room_geoJets_of_normalMeanChart {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    (o : L) (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.reference (site.chart o) site.σ)
    (hStress : N₁.stress = j₀)
    (hMetEq : ∀ y, N₁.metric y = registeredStressCoordinateMetric n)
    (center : E n) (window : Set (E n))
    (w d w_big : Pos)
    (hw1 : (w : ℝ) ≤ 1) (hwwbig : (w : ℝ) ≤ (w_big : ℝ)) (hwbig1 : (w_big : ℝ) ≤ 1)
    (J_neu S_ord m_prim Q_data N_j N_geo : ℕ)
    (hNj1 : 1 ≤ N_j) (hNjLeGeo : N_j ≤ N_geo) (hQdataLeNj : Q_data ≤ N_j)
    (hSmLeNj : S_ord + m_prim ≤ N_j) (hJneuLeGeo : J_neu + 1 ≤ N_geo)
    (t B_row I_row cG G₀ H₀ E_syn M_P M_dP M_incl P₁_dual C₀_seg M_H_mat c_pd M_ξ ε_cok : ℝ)
    (hw2t : (w : ℝ) ≤ 2 * t) (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hEsyn0 : 0 ≤ E_syn) (hMP0 : 0 ≤ M_P) (hε1 : ε_cok ≤ 1 / 8)
    (hBall8Win : ball center (8 * (w : ℝ)) ⊆ window)
    (hWinDom : window ⊆ N₁.domain)
    (hPaidRow : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) N_geo window t B_row I_row)
    (hRowBig : WeightedJetBound N_geo w_big (ball center (8 * (w : ℝ))) N₁.row B_row)
    (hDerBig : WeightedJetBound N_geo w_big (ball center (8 * (w : ℝ))) (fderiv ℝ N₁.row) B_row)
    (hGram : ∀ z' ∈ ball center (8 * (w : ℝ)), ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z' v‖ ^ 2)
    (hPosG : ∀ m' ≤ N_geo, ∀ z' ∈ ball center (8 * (w : ℝ)),
      (w : ℝ) ^ m' * ‖iteratedFDeriv ℝ (m' + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z'‖ ≤ G₀)
    (hRawHess : ForcingJet N_geo w (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart o).symm : E n → M))) H₀)
    (hCloseCok : ∀ z ∈ ball center (8 * (w : ℝ)),
      ‖N₁.row z - N₁.row center‖ * ‖metricRowRightInverse (N₁.metric center) (N₁.row center)‖ ≤ ε_cok)
    (hPcl : (M_P / (w_big : ℝ)) * (16 * (w : ℝ)) * (2 * M_P + 1) ≤ 1 / 2)
    (hKerDual : ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope)
      (O : Set (E n)) (opO : IsOpen O) (x₀ : E n) (hx₀ : x₀ ∈ O) (hOsub : O ⊆ «D».domain)
      (hMetO : ∀ x ∈ O, «D».metric x = registeredStressCoordinateMetric n)
      (w_b : Pos) (hwb1 : (w_b : ℝ) ≤ 1)
      (hRowJet : WeightedJetBound N_j w_b O «D».row B_row)
      (hRowDerivJet : WeightedJetBound N_j w_b O (fderiv ℝ «D».row) B_row)
      (hInvBd : ∀ x ∈ O, ‖metricRowRightInverse (registeredStressCoordinateMetric n) («D».row x)‖ ≤ I_row)
      (hRowClose : ∀ z ∈ O,
        ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ ≤ 1 / 2),
      let P := fun x : E n => metricKernelProjection (registeredStressCoordinateMetric n) («D».row x)
      let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hOsub
        (fun z hz => (hRowClose z hz).trans_lt (by norm_num))
      ForcingJet N_j w_b O O P M_P ∧
      ForcingJet N_j w_b O O (fderiv ℝ P) M_dP ∧
      ForcingJet N_j w_b O O graph.inclusion M_incl ∧
      ∀ (z₀ : E n) (_hz₀ : z₀ ∈ O) (basisZ : Module.Basis (Fin n) ℝ («D».row z₀).ker)
        (_hCoordBd : ∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + I_row * B_row)
        (hPclose : ∀ y ∈ O, ‖P y - P z₀‖ * (2 * M_P + 1) ≤ 1 / 2),
        ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
          (∀ a, ContDiffOn ℝ ∞ (dual a) O) ∧
          (∀ y ∈ O, ∀ t' : StressCoordinateModel n,
            t' - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
              («D».row y) («D».row y t') =
              ∑ a, dual a y t' • materialKernelRows «D» z₀ basisZ y a) ∧
          ∀ (obs : Pos), (obs : ℝ) ≤ (w_b : ℝ) → ∀ x ∈ O, ∀ a : Fin n, ∀ t' : StressCoordinateModel n,
            ForcingJet N_j obs O {x} (fun y => dual a y t') (‖t'‖ * P₁_dual))
    (hSynPrice :
      let R₀ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
      ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope),
        «D».stress = j₀ →
        ∀ Ω Z : Set (E n), IsOpen Ω → Z ⊆ Ω → Ω ⊆ «D».domain →
          PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) Ω Z w w N_geo cG G₀ R₀ (1 + I_row) 2 1 →
          (∀ x ∈ Z, ‖«D».row x‖ ≤ B_row) →
          ForcingJet N_geo w Ω Z (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
            «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    (hSeg : ∀ (hμ : 0 < site.slope) (hμ1 : site.slope ≤ 1)
      («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site.G (site.chart o) site.slope)
      (hDj : «D».stress = j₀)
      (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
      (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ «D».domain) (hMetO : ∀ y ∈ O, «D».metric y = met)
      (b d' : Pos) (hb1 : (b : ℝ) ≤ 1)
      (R₀ R_B F₀ E₁ : ℝ),
      let «G» := site.G ∘ ((site.chart o).symm : E n → M)
      PhysicalSourceRowGeometry j₀ site.slope «G» «D».frame
        (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O O b b (S_ord + m_prim) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (S_ord + m_prim) b O O (ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (S_ord + m_prim) b O O (fun y : E n => metricKernelProjection met («D».row y)) M_P →
      ForcingJet (S_ord + m_prim) b O O (fderiv ℝ (fun y : E n => metricKernelProjection met («D».row y))) M_dP →
      ∀ (z : E n) (_hz : z ∈ O) (basisZ : Module.Basis (Fin n) ℝ («D».row z).ker)
        (_hBasBd : ∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl)
        (H : Matrix (Fin n) (Fin n) ℂ) (hSymm : H.transpose = H)
        (hPos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ (E n))
        (_hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ),
        let W := physicalCoframe H hSymm hPos
        let rowsZ := materialKernelRows «D» z basisZ
        let Tw := (physicalStressArrays «D».stress «G» rowsZ ξ).inCoframe W (nativeRoot H)
        ∀ x ∈ O, (∀ s' ∈ Icc (0 : ℝ) 1, z + s' • (x - z) ∈ O) →
          Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d' (W x)) d' b C₀_seg) :
    let D_Obig := restrictNormalMeanChartToSiteG site o N₁
      (ball center (8 * (w : ℝ))) isOpen_ball (hBall8Win.trans hWinDom)
      (closure (ball center (4 * (w : ℝ))))
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _)
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact closedBall_subset_ball (by linarith [w.property]))
    let graph := purchasedGlobalKernelGraph D_Obig center (ball center (8 * (w : ℝ)))
      isOpen_ball (mem_ball_self (mul_pos (by norm_num) w.property)) Subset.rfl
      (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
    ForcingJet N_j w_big (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
      (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row x)) M_P ∧
    ForcingJet N_j w_big (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
      (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row x))) M_dP ∧
    ForcingJet Q_data w_big (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
      graph.inclusion M_incl ∧
    (∀ (z₀ : E n) (_hz₀ : z₀ ∈ ball center (8 * (w : ℝ)))
      (basisZ : Module.Basis (Fin n) ℝ (N₁.row z₀).ker),
      (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + I_row * B_row) →
      ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
        (∀ a, ContDiffOn ℝ ∞ (dual a) (ball center (8 * (w : ℝ)))) ∧
        (∀ y ∈ ball center (8 * (w : ℝ)), ∀ t' : StressCoordinateModel n,
          t' - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
            (N₁.row y) (N₁.row y t') =
            ∑ a, dual a y t' • materialKernelRows D_Obig z₀ basisZ y a) ∧
        ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ ball center (8 * (w : ℝ)),
          ∀ a : Fin n, ∀ t' : StressCoordinateModel n,
            ForcingJet m_prim obs (ball center (8 * (w : ℝ))) {x} (fun y => dual a y t') (‖t'‖ * P₁_dual)) ∧
    (∀ (z : E n) (_hz : z ∈ ball center (8 * (w : ℝ)))
      (basisZ : Module.Basis (Fin n) ℝ (N₁.row z).ker),
      (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
      ∀ (H : Matrix (Fin n) (Fin n) ℂ) (hSymm : H.transpose = H) (hPos : (phaseImaginaryWeight H).PosDef)
        (ξ₀ : StrongDual ℝ (E n)),
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
        let W := physicalCoframe H hSymm hPos
        let Tw := (physicalStressArrays N₁.stress (site.G ∘ ((site.chart o).symm : E n → M))
          (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H)
        ∀ x ∈ ball center (8 * (w : ℝ)),
          Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d w C₀_seg) := by
  intro D_Obig graph
  obtain ⟨hPFJ, hDFJ, hInclFJ, hDualAt⟩ := hKerDual D_Obig (ball center (8 * (w : ℝ))) isOpen_ball
    center (mem_ball_self (mul_pos (by norm_num) w.property)) Subset.rfl (fun x _ => hMetEq x)
    w_big hwbig1
    (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl hRowBig)
    (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl hDerBig)
    (fun x hx => (hPaidRow.1 x (hBall8Win hx)).2.2.1)
    (fun z hz => (hCloseCok z hz).trans (by linarith only [hε1]))
  have hmLeNj : m_prim ≤ N_j := (Nat.le_add_left _ _).trans hSmLeNj
  refine ⟨hPFJ, hDFJ, ⟨hInclFJ.smooth, hInclFJ.budget.1.of_le (by exact_mod_cast hQdataLeNj),
      weightedJetBound_mono_order_set hQdataLeNj Subset.rfl hInclFJ.budget.2⟩,
    fun z₀ hz₀ basisZ hCoordBd => ?_, ?_⟩
  · have hPclose (y : E n) (hy : y ∈ ball center (8 * (w : ℝ))) :
        ‖metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row y) -
          metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row z₀)‖ * (2 * M_P + 1) ≤ 1 / 2 := by
      have hP1 := weightedJetBound_mono_order_set hNj1 Subset.rfl hPFJ.budget.2
      have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball hPFJ.smooth hP1 hz₀ hy
      have hDist : ‖y - z₀‖ ≤ 16 * (w : ℝ) := by
        have h1 : dist y center < 8 * (w : ℝ) := mem_ball.mp hy
        have h2 : dist z₀ center < 8 * (w : ℝ) := mem_ball.mp hz₀
        rw [← dist_eq_norm]
        linarith only [dist_triangle_right y z₀ center, h1, h2]
      have h3 : ‖metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row y) -
          metricKernelProjection (registeredStressCoordinateMetric n) (N₁.row z₀)‖ ≤
          (M_P / (w_big : ℝ)) * (16 * (w : ℝ)) :=
        hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hMP0 w_big.property.le))
      exact (mul_le_mul_of_nonneg_right h3 (by linarith only [hMP0])).trans hPcl
    obtain ⟨dual, hDualSm, hDualExp, hDualJet⟩ := hDualAt z₀ hz₀ basisZ hCoordBd hPclose
    refine ⟨dual, hDualSm, hDualExp, fun obs hObsW x hx a t' => ?_⟩
    have hJ := hDualJet obs hObsW x hx a t'
    exact ⟨hJ.smooth, hJ.budget.1.of_le (by exact_mod_cast hmLeNj),
      weightedJetBound_mono_order_set hmLeNj Subset.rfl hJ.budget.2⟩
  · intro z hz basisZ hBasBd H hSymm hPos ξ₀ hHX W Tw x hx
    have hBase := room_base_sourcePrices_and_shapeSource site o j₀ (registeredStressCoordinateMetric n)
      N₁ hStress (ball center ((7 / 2 : ℝ) * (w : ℝ)))
      (ball center (4 * (w : ℝ))) (ball center (8 * (w : ℝ))) window
      isOpen_ball isOpen_ball (ball_subset_ball (by linarith [w.property]))
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact closedBall_subset_ball (by linarith [w.property]))
      (by rw [closure_ball _ (mul_pos (by norm_num) w.property).ne']; exact isCompact_closedBall _ _)
      (hBall8Win.trans hWinDom) hBall8Win
      (closedBall center (2 * (w : ℝ))) (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith [w.property])) J_neu N_geo hJneuLeGeo
      w w hw1 hw2t hw2t
      hPaidRow hBrow0 hIrow0 hcG hG₀ hEsyn0 hGram hPosG hSynPrice
    have hSmLeGeo : S_ord + m_prim ≤ N_geo := hSmLeNj.trans hNjLeGeo
    let R₀_syn : ℝ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
    have hGeoSm : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart o).symm : E n → M))
        D_Obig.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
        (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ))) w w (S_ord + m_prim) cG G₀ R₀_syn (1 + I_row) 2 1 :=
      { hBase.2.2.2.1 with
        position := fun k hk => hBase.2.2.2.1.position k (hk.trans hSmLeGeo)
        rows := fun k h1 h2 => hBase.2.2.2.1.rows k h1 (h2.trans hSmLeGeo)
        frameJets := fun k hk => hBase.2.2.2.1.frameJets k (hk.trans hSmLeGeo) }
    have hHessSm : ForcingJet (S_ord + m_prim) w (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
        (ShapeResponse.rawHessian (site.G ∘ ((site.chart o).symm : E n → M))) H₀ :=
      ⟨hRawHess.smooth, hRawHess.budget.1.of_le (by exact_mod_cast hSmLeGeo),
        weightedJetBound_mono_order_set hSmLeGeo Subset.rfl hRawHess.budget.2⟩
    have hP_w : ForcingJet (S_ord + m_prim) w (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
        (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y)) M_P :=
      ⟨hPFJ.smooth, hPFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
        weightedJetBound_mono_width hwwbig (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hPFJ.budget.2)⟩
    have hD_w : ForcingJet (S_ord + m_prim) w (ball center (8 * (w : ℝ))) (ball center (8 * (w : ℝ)))
        (fderiv ℝ (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y))) M_dP :=
      ⟨hDFJ.smooth, hDFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
        weightedJetBound_mono_width hwwbig (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hDFJ.budget.2)⟩
    exact hSeg hm hm1 D_Obig hStress (registeredStressCoordinateMetric n)
      (ball center (8 * (w : ℝ))) isOpen_ball Subset.rfl (fun y _ => hMetEq y)
      w d hw1 R₀_syn (1 + I_row) 2 1 hGeoSm hHessSm hP_w hD_w
      z hz basisZ hBasBd H hSymm hPos ξ₀ hHX x hx
      (fun s' hs' => (convex_ball center (8 * (w : ℝ))).segment_subset hz hx
        (by rw [segment_eq_image']; exact ⟨s', hs', rfl⟩))

lemma bandSetup_scale_gap_le {a_scale M_ang c_gap_min C_ratio : ℝ}
    (ha0 : 0 ≤ a_scale) (hcGap : 0 < c_gap_min) (hCrat : M_ang / c_gap_min ≤ C_ratio) :
    a_scale * M_ang ≤ C_ratio * (c_gap_min * a_scale) := by
  have h2 : M_ang ≤ C_ratio * c_gap_min := (div_le_iff₀ hcGap).mp hCrat
  calc
    a_scale * M_ang ≤ a_scale * (C_ratio * c_gap_min) := mul_le_mul_of_nonneg_left h2 ha0
    _ = C_ratio * (c_gap_min * a_scale) := by ring

end SetupCore

section BudgetAlgebra

private abbrev setupDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

private abbrev setupFormNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

private abbrev setupFormSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2400] setupDualSeminorm setupFormNorm setupFormSpace

private abbrev setupBilinearEntriesNorm (n : ℕ) :
    NormedAddCommGroup ((E n →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := E n →L[ℝ] E n →L[ℝ] ℝ) (F := EuclideanSpace ℝ (Fin n × Fin n))

attribute [local instance 2400] setupBilinearEntriesNorm

lemma bandSetup_mean_pos_budget_le (n J_neu : ℕ)
    (α_src R_row_sum B_demand C_R θ_eff C_scale C_wt B_force_base B_force_step : ℝ)
    (hRrow0 : 0 ≤ R_row_sum) (hCRθ1 : C_R * θ_eff ≤ 1)
    (hCscale0 : 0 ≤ C_scale) (hCwt0 : 0 ≤ C_wt) (hFstep0 : 0 ≤ B_force_step) :
    let B_base := C_scale * C_wt
    let B₀ := B_demand + C_R * θ_eff * B_base
    let B_force_max := max B_force_base (B_force_step * B₀)
    let B_force_max_cap := max B_force_base (B_force_step * (B_demand + B_base))
    2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
      halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤
      normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max_cap := by
  intro B_base B₀ B_force_max B_force_max_cap
  have hB0Le : B₀ ≤ B_demand + B_base := by
    dsimp only [B₀, B_base]
    have h1 := mul_le_mul_of_nonneg_right hCRθ1 (mul_nonneg hCscale0 hCwt0)
    linarith only [h1]
  have hFmaxLe : B_force_max ≤ B_force_max_cap :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hB0Le hFstep0)
  have hEq : 2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
      halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) =
      normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max := by
    unfold normalMeanGeometryPrice halfCoefficientJetBudget; ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hFmaxLe (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num))

end BudgetAlgebra

section TailAlgebra

lemma bandSetup_sigma_cap_step (J_max : ℕ)
    (B_demand C_R θ_eff C_scale C_wt B_p C_gram readNorm : ℝ)
    (hCRθ1 : C_R * θ_eff ≤ 1) (hCscale0 : 0 ≤ C_scale) (hCwt0 : 0 ≤ C_wt)
    (hBp0 : 0 ≤ B_p) (hCgram0 : 0 ≤ C_gram) (hRead0 : 0 ≤ readNorm) :
    let C_S : ℝ := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * readNorm
    let B_base : ℝ := C_scale * C_wt
    B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base) ≤ B_base + 2 * C_S * (B_demand + B_base) := by
  intro C_S B_base
  have h1 : B_demand + C_R * θ_eff * B_base ≤ B_demand + B_base := by
    have h2 := mul_le_mul_of_nonneg_right hCRθ1 (mul_nonneg hCscale0 hCwt0)
    linarith only [h2]
  have hCS0 : 0 ≤ C_S :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hBp0) hCgram0) hRead0
  nlinarith only [h1, hCS0]

lemma bandSetup_att_coeff_bounds (N_att : ℕ)
    (countRate chartAtt M_mag C_att_tot M_ξ rateCoeff : ℝ)
    (hUnitNN : 0 ≤ chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ)))
    (hCoeff : max 1 (max countRate 1 * (chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ)))) ≤ rateCoeff) :
    countRate * (chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ))) ≤ rateCoeff ∧
    chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ)) ≤ 1 * rateCoeff := by
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left countRate 1) hUnitNN).trans ((le_max_right 1 _).trans hCoeff), ?_⟩
  rw [one_mul]
  calc
    chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ))
        = 1 * (chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ))) := (one_mul _).symm
    _ ≤ max countRate 1 * (chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ))) :=
        mul_le_mul_of_nonneg_right (le_max_right countRate 1) hUnitNN
    _ ≤ max 1 (max countRate 1 * (chartAtt * (M_mag * C_att_tot * (1 + (2 : ℝ) ^ N_att * M_ξ)))) := le_max_right 1 _
    _ ≤ rateCoeff := hCoeff

end TailAlgebra

end CriticalEmbedding.Feedback.Neon2MainBandSetup

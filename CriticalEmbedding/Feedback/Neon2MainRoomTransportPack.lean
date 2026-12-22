import CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
import CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
import CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
import CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

/-!
# Per-Room Sub-Ball Homotopy, `sourceProjection` & Continuum Transport Pack (`Neon2MainRoomTransportPack`)

Layer 1B connecting `Neon2MainRoomSubBallData`, `Neon2MainRoomGeometryJets`,
`Neon2MainRoomHistoryJets`, `Neon2MainRoomHomotopy`, and `Neon2MainRoomTransportSolver` into a
single clean per-room transport package consumed by `Neon2MainSingleBandSolver` (Layer 2):

1. **`globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen`**:
   Reindexes `globalNativeTaylorMark_zero_fullSlot_integral_eq` from `Fin fs.length × Fin 3` to
   fixed `Fin (S_ord + 1) × Fin 3` via `hLen : fs.length = S_ord + 1`.
2. **`room_sheet_homotopy_and_projection`** (zero-`cbk`!):
   For ONE sheet `(H, ξ, bRight, lLeft)` on open `O_big ×ˢ Ω_ang`, combines
   `exists_room_transport_menu_open`, `carrierCokernelGram_floor_of_intr_and_close`,
   `exists_room_history_gradeMatched_jets`, `room_monomial_homotopy_from_taylorCoeff`,
   `globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen`, `rawGroundColumn_eq_primaryIntegrand`,
   and `exists_room_sourceProjection_price` to deliver a single smooth homotopy path
   `q_path : ℝ → Ang → E n → MarkParam Slot n` with:
   - ALL continuum-transport & quadrature `F_unit` estimates,
   - EXACT `s = 0` full-slot integral identity against `normalMeanStressReader «D».stress (rawGroundColumn ...)`,
   - EXACT `s = 1` `sourceProjection` `ForcingJet` (`hProj` with pure Stage-A `E_str`)!
3. **`room_subBall_transport_pack_of_trace`**:
   Unpacks `OriginalRadialRoomTrace bank R true` on ALL `count` sheets via
   `room_subBall_ang_open_nbhd`, `room_sheet_trace_cell_data`, `room_subBall_raw_and_cone`,
   `room_sheet_homotopy_and_projection`, and `room_continuum_transport_spec`, delivering
   `(raw_sub, q_path, Φ_cut_chart)` ready to plug directly into `manifold_transport_neumann_closure`
   and `room_hermitian_quadrature_error`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
open CriticalEmbedding.Feedback.Neon2MainContinuumKernel
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainRoomMarkPath
open CriticalEmbedding.Feedback.Neon2MainRoomHomotopy
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainRoomHistoryJets
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Rescale a `NormalMeanChart` from `(site.reference, site.σ)` to `(site.G, site.slope)` and
restrict its domain to an open subset `O ⊆ N₁.domain` with compact support `K ⊆ O` and zero forcing,
preserving `stress`, `metric`, `row`, and `frame` definitionally (`rfl`). -/
def restrictNormalMeanChartToSiteG {n k : ℕ} {M L : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite Reg L n M) (i : L)
    (N₁ : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (O : Set (E n)) (opO : IsOpen O) (hOsub : O ⊆ N₁.domain)
    (K : Set (E n)) (hKcomp : IsCompact K) (hKO : K ⊆ O) :
    NormalMeanChart S k site.G (site.chart i) site.slope :=
  let N_G := rescaleNormalMeanChartToSiteG site i N₁
  { domain := O
    openDomain := opO
    inside := hOsub.trans N_G.inside
    support := K
    compact := hKcomp
    buffered := hKO
    stress := N_G.stress
    metric := N_G.metric
    row := N_G.row
    frame := N_G.frame
    forcing := fun _ => 0
    metricSmooth := N_G.metricSmooth.mono hOsub
    rowSmooth := N_G.rowSmooth.mono hOsub
    frameSmooth := N_G.frameSmooth.mono hOsub
    forcingSmooth := contDiffOn_const
    positive := fun z hz => N_G.positive z (hOsub hz)
    onto := fun z hz => N_G.onto z (hOsub hz)
    vanishes := fun _ _ _ => rfl
    normal := fun z hz => N_G.normal z (hOsub hz)
    shape := fun z hz => N_G.shape z (hOsub hz) }

/-! ## Section 1: Fixed-Length `s = 0` Integral & Zero-`cbk` Per-Sheet Transport Pack -/

section ZeroCbkSheetPack

private lemma fullSlot_zero_eq_of_len {n k : ℕ} {M S τ Z : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    (basis : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) {m : ℕ} (hLen : fs.length = m) (hPos : 0 < m)
    (z : Z → E n) (buf weight : Z → ℝ) (q dDeg : ℕ)
    (p : Z) (hp : p ∈ T.body) (hz : z p ∈ «D».domain)
    (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (z p))
    (b : Fin 2 → StrongDual ℝ (E n))
    (hb : ∀ j, mixedStressPencil «D».stress («D».row (z p)) (ξ p) (b j) = 0)
    (hLast : fs.get ⟨fs.length - 1, Nat.sub_lt (hLen.symm ▸ hPos) zero_lt_one⟩ p =
      fun i => C (nativeRightColumn b i))
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (u v : E n) :
    let «G» := F ∘ (e.symm : E n → M)
    let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let Uidx := Fin m × Fin 3
    let cap := n * (dDeg + 1)
    let rows := fun (idx : Uidx) a =>
      markedReceiverRow basis «D».stress μ «G» «D».frame idStr H ξ
        (fs.get ⟨idx.1.val, by rw [hLen]; exact idx.1.isLt⟩) dDeg a idx.2
    let grade := fun idx : Uidx => m - 1 - idx.1.val
    let shift := fun idx : Uidx => idx.2.val
    let M₀ := globalNativeTaylorMark q cap T rows z grade buf weight ξ H (0, p)
    let m₀ := polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀)
    let U := univGrowingMenu (Fin (Fintype.card (NativeFrozenSlot Uidx n cap q))) n
      χ compactχ smoothχ frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap q)
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let mass : ℝ := nativeGaussianMass (materialHessianPart H Complex.imCLM p) * weight p
    (∫ y : E n, U.fullSlot u v (m₀, y)) =
      «D».primaryIntegrand (z p) («D».complexColumnMark (z p) (ξ p) (b 0) (b 1) mass)
        («D».stress.symm (symmetricSquareProduct (E n) u v)) := by
  subst hLen
  exact globalNativeTaylorMark_zero_fullSlot_integral_eq basis «D» T H ξ fs hPos z buf weight q dDeg
    p hp hz hG b hb hLast χ compactχ smoothχ hχ0 M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd u v

/-- Fixed-length (`fs.length = S_ord + 1`) `s = 0` full-slot integral identity for
`univGrowingMenu` indexed by `Uidx := Fin (S_ord + 1) × Fin 3`. -/
theorem globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen {n k : ℕ} {M S τ Z : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    (basis : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) {S_ord : ℕ} (hLen : fs.length = S_ord + 1)
    (z : Z → E n) (buf weight : Z → ℝ) (q dDeg : ℕ)
    (p : Z) (hp : p ∈ T.body) (hz : z p ∈ «D».domain)
    (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (z p))
    (b : Fin 2 → StrongDual ℝ (E n))
    (hb : ∀ j, mixedStressPencil «D».stress («D».row (z p)) (ξ p) (b j) = 0)
    (hLast : fs.get ⟨fs.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩ p =
      fun i => C (nativeRightColumn b i))
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (u v : E n) :
    let «G» := F ∘ (e.symm : E n → M)
    let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let Uidx := Fin (S_ord + 1) × Fin 3
    let cap := n * (dDeg + 1)
    let rows := fun (idx : Uidx) a =>
      markedReceiverRow basis «D».stress μ «G» «D».frame idStr H ξ
        (fs.get ⟨idx.1.val, by rw [hLen]; exact idx.1.isLt⟩) dDeg a idx.2
    let grade := fun idx : Uidx => S_ord - idx.1.val
    let shift := fun idx : Uidx => idx.2.val
    let M₀ := globalNativeTaylorMark q cap T rows z grade buf weight ξ H (0, p)
    let m₀ := polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀)
    let U := univGrowingMenu (Fin (Fintype.card (NativeFrozenSlot Uidx n cap q))) n
      χ compactχ smoothχ frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap q)
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let mass : ℝ := nativeGaussianMass (materialHessianPart H Complex.imCLM p) * weight p
    (∫ y : E n, U.fullSlot u v (m₀, y)) =
      «D».primaryIntegrand (z p) («D».complexColumnMark (z p) (ξ p) (b 0) (b 1) mass)
        («D».stress.symm (symmetricSquareProduct (E n) u v)) :=
  fullSlot_zero_eq_of_len basis «D» T H ξ fs hLen (Nat.succ_pos S_ord) z buf weight q dDeg
    p hp hz hG b hb hLast χ compactχ smoothχ hχ0 M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd u v

/-- **Zero-`cbk` Per-Sheet Homotopy, `s = 0` Ground Identity & `s = 1` `sourceProjection` Price**:
Wires ONE sheet `(H, ξ, bRight, lLeft)` through `exists_room_transport_menu_open`,
`carrierCokernelGram_floor_of_intr_and_close`, `exists_room_history_gradeMatched_jets`,
`room_monomial_homotopy_from_taylorCoeff`, `globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen`,
`rawGroundColumn_eq_primaryIntegrand`, and `exists_room_sourceProjection_price`. -/
theorem room_sheet_homotopy_and_projection
    {n k : ℕ} {M «ι» τ Ang : Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [Fintype τ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Ang] [NormedSpace ℝ Ang] [FiniteDimensional ℝ Ang]
    (full : Module.Basis τ ℝ S) (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (hDimS : Module.finrank ℝ S = n + k)
    (S_ord Q_ord Q_quad Q_data J_max m_proj N_cut : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (M_H c_pd M_ξ M_ll L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E₀
      c_intr c_U B_η B_g B_σ C_hist M_c_box L_q M_room R_pad : ℝ)
    (C_env : ℕ → ℕ → ℝ) (E_str : ℝ≥0) (hc : 0 < c_pd) (hcIntr : 0 < c_intr) (hMll : 0 ≤ M_ll)
    (hM_P0 : 0 ≤ M_P) (hMincl0 : 0 ≤ M_incl) (hChist1 : 1 ≤ C_hist)
    (K_reader R_row : ℝ) (hKreader : 0 ≤ K_reader) (hRrow : 0 ≤ R_row)
    (hP1_dual C₀_seg : ℝ)
    -- Pre-computed Stage-A/B room geometry, history, homotopy, and projection specs
    (site : MixedPhysicalSite Reg «ι» n M) (i : «ι») (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope) (hDj : «D».stress = j₀)
    (b d w_big : Pos) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ (b : ℝ)) (hbw : (b : ℝ) ≤ (w_big : ℝ))
    (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (hPair : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (O O_eta O_big : Set (E n)) (opO : IsOpen O) (opOeta : IsOpen O_eta) (opObig : IsOpen O_big)
    (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigSub : O_big ⊆ «D».domain) (hObigTarget : O_big ⊆ (site.chart i).target)
    (hObigWin : (site.chart i).symm '' O_big ⊆ site.window i) (hObigConv : Convex ℝ O_big)
    (hMetEq : ∀ x ∈ O_big, «D».metric x = met)
    (x₀ : E n) (hx₀ : x₀ ∈ O_eta) (c₀ : E n)
    (hRowJet0 : WeightedJetBound 0 w_big O_big «D».row R_row)
    (hInvBd : ∀ x ∈ O_big, ‖metricRowRightInverse met («D».row x)‖ ≤ K_reader)
    (ε_cok : ℝ) (hε0 : 0 ≤ ε_cok) (hε1 : ε_cok ≤ 1 / 8)
    (hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr)
    (hCloseCok : ∀ z ∈ O_big,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ ≤ ε_cok)
    (hPFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fun x => metricKernelProjection met («D».row x)) M_P)
    (hDFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fderiv ℝ (fun x => metricKernelProjection met («D».row x))) M_dP)
    (hInclFJ : ForcingJet Q_data w_big O_big O_big
      (purchasedGlobalKernelGraph «D» x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) hObigSub
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))).inclusion M_incl)
    (hDualSpec : ∀ (z₀ : E n) (hz₀ : z₀ ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ («D».row z₀).ker),
      (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + K_reader * R_row) →
      ∃ dual : Fin n → E n → StrongDual ℝ S,
        (∀ a, ContDiffOn ℝ ∞ (dual a) O_big) ∧
        (∀ y ∈ O_big, ∀ t : S,
          t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
            ∑ a, dual a y t • materialKernelRows «D» z₀ basisZ y a) ∧
        ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : S,
          ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * hP1_dual))
    (hSegSpec : ∀ (z : E n) (hz : z ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ («D».row z).ker),
      (∀ a : Fin n, ‖(basisZ a : S)‖ ≤ M_incl) →
      ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
        (ξ₀ : StrongDual ℝ (E n)),
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n M_H c_pd M_ξ →
        let W := physicalCoframe H₀ hSymm hPos
        let Tw := (physicalStressArrays «D».stress (site.G ∘ ((site.chart i).symm : E n → M))
          (materialKernelRows «D» z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
        ∀ x ∈ O_big, Tw.Segment m_proj S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C₀_seg)
    (α_src : ℝ)
    (hShapeSrc : PhysicalShapeRowSource site.slope α_src (site.G ∘ ((site.chart i).symm : E n → M))
      «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ x ∈ «D».domain, Function.Injective (fderiv ℝ (site.G ∘ ((site.chart i).symm : E n → M)) x))
    (R₀ R_B F₀ E₁ : ℝ)
    (hGeoHist : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHist : ForcingJet (S_ord + 2 + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hGeoHom : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      «D».frame (fun _ => ContinuousLinearMap.id ℝ (E k)) O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hSynHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
        (fun _ => ContinuousLinearMap.id ℝ (E k))) E₀)
    (Ω_ang K_ang : Set Ang) (opAng : IsOpen Ω_ang) (ckAng : IsCompact K_ang) (hKang : K_ang ⊆ Ω_ang)
    (p₀ : Ang) (hp₀ : p₀ ∈ K_ang)
    (h ν : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (η : E n → ℝ) (hηSm : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηOne : ∀ x ∈ O, η x = 1) (hηSupp : tsupport η ⊆ O_eta) (hηJet : WeightedJetBound (J_max + 1) b univ η B_η)
    (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
    (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → S)
    (hSample : ∀ p ∈ O_big ×ˢ Ω_ang,
      NativePhysicalSampleAt «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p) (H p))
    (hOrdinary : ∀ p ∈ O_big ×ˢ Ω_ang,
      Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker = 2)
    (hHXMem : ∀ p ∈ O_big ×ˢ Ω_ang,
      (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ)
    (hLlNorm : ∀ p ∈ O_big ×ˢ Ω_ang, ∀ a : Fin 2, ‖lLeft p a‖ ≤ M_ll)
    (hIntr : ∀ p ∈ O_big ×ˢ Ω_ang, ∀ w : S, c_intr * ‖w‖ ^ 2 ≤ intrCokernelQuad «D».stress («D».row p.1) (ξ p) (lLeft p) w)
    (hUfloor : ∀ p ∈ O_big ×ˢ Ω_ang,
      let pair := nativePhysicalPair «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      (∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ twoColumnGram Z *ᵥ (fun l => v l)).re) ∧
      ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
        gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)|)
    (hHX_u :
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      (ContDiffOn ℝ ∞ (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u ∧
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
             ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) ∧
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) ∧
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap))
    -- Pre-instantiated Stage-A/B specs from `exists_room_history_gradeMatched_jets`,
    -- `room_monomial_homotopy_from_taylorCoeff`, and `exists_room_sourceProjection_price`
    (hHistPrice :
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) hObigSub
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
      ∀ (basis : Module.Basis (Fin n) ℝ («D».row x₀).ker),
        (∀ a : Fin n, ‖(basis a : S)‖ = 1) →
        (∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1) →
        ‖graph.coordinates‖ ≤ M_P →
        let rows := fun p : E n × Ang => nativeGraphRows «D» graph basis p.1
        let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rows p) (ξ p)
        let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress (site.G ∘ ((site.chart i).symm : E n → M)) (rows p)
        let dir := fun (p : E n × Ang) l => physicalKernelSymbol «D».stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
        let L : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft «D» graph basis (lLeft p) r a : ℂ)
        let B := fun p : E n × Ang => nativeRightColumn (bRight p)
        let U := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
        let R := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
        let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
        (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
          (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
            carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
              (L (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, (twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
          ∀ v : EuclideanSpace ℂ (Fin 2),
            c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2)))|) →
        let fs := materialCoefficients Qop R L B 1 U (fun _ => (b : ℂ)) S_ord
        (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) ∧
        ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang =>
              polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)))
    (hHomPrice :
      let D₀ := 3 * S_ord
      let cap := n * (D₀ + 1)
      let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      ∀ (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
        let rows := fun (u : Uidx) a =>
          markedReceiverRow full j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
            (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
        let grade := fun u : Uidx => S_ord - u.1.val
        let shift := fun u : Uidx => u.2.val
        PolynomialMarkSmooth
          (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
        (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) →
        (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang =>
              polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
        let markOf (r : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
          polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
            (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
        let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
        ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
          ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
            q_path s p z ∈ U.parameters ∧
            (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
            (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
          (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (b : ℝ))) p z) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
            WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
            WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
          (∀ (guard σ_s : E n → ℝ), ContDiff ℝ ∞ guard → tsupport guard ⊆ O → ContDiffOn ℝ ∞ σ_s O →
            WeightedJetBound Q_quad b O guard B_g → WeightedJetBound Q_quad b O σ_s B_σ →
            ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard → ∀ y : E n, ∀ q ≤ Q_quad,
              let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
                  cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                    χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
              ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    (hProjPrice :
      let D₀ := 3 * S_ord
      let capD := n * (D₀ + 1)
      let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n capD Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) capD Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
      ∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (p : E n × Ang) (hp : p ∈ closure O_eta ×ˢ K_ang),
          closedBall p.1 ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ D₀ ∧
            polyCutNorm D₀ ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row p.1).ker)
            (hDim : Module.finrank ℝ («D».row p.1).ker = n)
            (dual : Fin n → E n → StrongDual ℝ S)
            (hDualExp : ∀ y ∈ O_big, ∀ t : S,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
                ∑ a, dual a y t • materialKernelRows «D» p.1 basisZ y a)
            (hDualJet : ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : S, ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * hP1_dual)),
          have hSymm : (H p).transpose = H p := (hSample p (T.subset hp)).2.2.1
          have hPos : (phaseImaginaryWeight (H p)).PosDef := (hSample p (T.subset hp)).2.2.2.2.1
          let rowsZ := materialKernelRows «D» p.1 basisZ
          let L_z : Matrix (Fin 2) (Fin n) ℂ := fun r a =>
            (actualLeftCoordinates («D».row p.1) basisZ (lLeft p) (fun r => ((hSample p (T.subset hp)).2.1 r).1) r a : ℂ)
          let T_z := physicalStressArrays «D».stress (site.G ∘ ((site.chart i).symm : E n → M)) rowsZ (ξ p)
          let W_z := physicalCoframe (H p) hSymm hPos
          let Tw_z := T_z.inCoframe W_z (nativeRoot (H p))
          let pair_z := nativePhysicalPair «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
          let vs := transportCoefficients (Tw_z.operators 1 (whitenedHessian (H p)) (W_z p.1))
            (Complex.I • T_z.carrier p.1) L_z (nativeRightColumn (bRight p)) 1
            (realMatrixC (nativeRoot (H p)) * pair_z.1) S_ord
            (canonicalCarrierRightInverse (Complex.I • T_z.carrier p.1) L_z)
          fs.map (fun f => f p) = normalizeHistory (b : ℂ) vs →
          (∀ x ∈ O_big, Tw_z.Segment m_proj S_ord 1 (W_z p.1) (primaryNormalized 1 (W_z p.1) d (W_z x)) d b C₀_seg) →
          let Ufs := Fin fs.length × Fin 3
          let SlotFs := Fin (Fintype.card (NativeFrozenSlot Ufs n capD Q_ord))
          let rowsFs := fun (u : Ufs) a =>
            markedReceiverRow full j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) D₀ a u.2
          let gradeFs := fun u : Ufs => positiveGrade fs u.1
          let shiftFs := fun u : Ufs => u.2.val
          ∀ A : GrowingPrimaryMenu SlotFs (ℝ × (E n × Ang)) n,
            A.mark = globalNativeTaylorMark Q_ord capD T rowsFs Prod.fst gradeFs (fun _ => (b : ℝ)) (fun _ => 1) ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) capD Q_ord shiftFs →
            A.powers = nativeSlotPowers (J := Ufs) capD Q_ord →
          let rowsU := fun (u : Uidx) a =>
            markedReceiverRow full j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let gradeU := fun u : Uidx => S_ord - u.1.val
          let shiftU := fun u : Uidx => u.2.val
          let mFlat : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) capD Q_ord shiftU)
              (globalNativeTaylorMark Q_ord capD T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H ((d : ℝ) / (b : ℝ), p)))
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ site.window i,
          let B := U.material site i mFlat p.1 d cut target window
          let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = p.1 ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) :
    let D₀ := 3 * S_ord
    let cap := n * (D₀ + 1)
    let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ M_H c_pd M_H M_c_box hc
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
    ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
      ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
        q_path s p z ∈ U.parameters ∧
        (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
        (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
        WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
        WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
      (∀ (guard σ_s : E n → ℝ), ContDiff ℝ ∞ guard → tsupport guard ⊆ O → ContDiffOn ℝ ∞ σ_s O →
        WeightedJetBound Q_quad b O guard B_g → WeightedJetBound Q_quad b O σ_s B_σ →
        ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard → ∀ y : E n, ∀ q ≤ Q_quad,
          let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
            guardedSqExt O guard σ_s (c₀ + (b : ℝ) • trip.1.2) •
              cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
          ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
      (∀ z ∈ O, ∀ p ∈ K_ang, ∀ r_i c_j : Fin n,
        (∫ y : E n, U.fullSlot (eb r_i) (eb c_j) (q_path 0 p z, y)) =
          normalMeanStressReader «D».stress
            (rawGroundColumn j₀ met («D».frame z) («D».row z) (ξ (z, p)) (bRight (z, p)) (H (z, p)))
            (eb r_i) (eb c_j)) ∧
      (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ p ∈ K_ang, ∀ z ∈ O, closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
        ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window i,
        let B := U.material site i (q_path 1 p z) z d cut target window
        let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
        ∃ B_outer : FixedGaussianMaterial site,
          B_outer.source = i ∧ B_outer.center = z ∧ B_outer.width = d ∧
          B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
          (∀ x ∈ B_outer.body, ∀ u v : E n,
            ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
              ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
          (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
      (∀ z ∈ O, ∀ p ∈ K_ang, (U.mark (q_path 1 p z)).frequency = ξ (z, p)) := by
  classical
  intro D₀ cap Uidx Slot U eb θ_tr
  have hx₀Big : x₀ ∈ O_big := hClEtaBig (subset_closure hx₀)
  have hSmall : ∀ z ∈ O_big,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1 :=
    fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1])
  let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
  let invAff : E n × Ang → E n × Ang := fun p => ((b : ℝ)⁻¹ • (p.1 - c₀), p.2)
  have hInvAffSm : ContDiff ℝ ∞ invAff :=
    ((contDiff_fst.sub contDiff_const).const_smul (b : ℝ)⁻¹).prodMk contDiff_snd
  have hInvMaps : MapsTo invAff (O_big ×ˢ Ω_ang) Ω_u := fun p hp => by
    refine ⟨?_, hp.2⟩
    change c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (p.1 - c₀)) ∈ O_big
    rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    exact hp.1
  have hInvCancel (p : E n × Ang) : (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) = p := by
    ext
    · change c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (p.1 - c₀)) = p.1
      rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]
    · rfl
  -- Smoothness of `(H, ξ, bRight, lLeft)` on `O_big ×ˢ Ω_ang` from `hHX_u` via `invAff`
  have sH (r c : Fin n) : ContDiffOn ℝ ∞ (fun p : E n × Ang => H p r c) (O_big ×ˢ Ω_ang) := by
    let pr : HessVec n × StrongDual ℝ (E n) →L[ℝ] ℂ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (HessVec n) (StrongDual ℝ (E n)))
    exact (pr.contDiff.comp_contDiffOn (hHX_u.1.1.comp hInvAffSm.contDiffOn hInvMaps)).congr fun p _ => by
      change H (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) r c = H p r c
      rw [hInvCancel p]
  have sξ : ContDiffOn ℝ ∞ ξ (O_big ×ˢ Ω_ang) :=
    ((ContinuousLinearMap.snd ℝ (HessVec n) (StrongDual ℝ (E n))).contDiff.comp_contDiffOn
      (hHX_u.1.1.comp hInvAffSm.contDiffOn hInvMaps)).congr fun p _ => by
        change ξ (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) = ξ p
        rw [hInvCancel p]
  have sb (a : Fin 2) : ContDiffOn ℝ ∞ (fun p : E n × Ang => bRight p a) (O_big ×ˢ Ω_ang) :=
    ((hHX_u.2.1 a).1.comp hInvAffSm.contDiffOn hInvMaps).congr fun p _ => by
      change bRight (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) a = bRight p a
      rw [hInvCancel p]
  have sl (a : Fin 2) : ContDiffOn ℝ ∞ (fun p : E n × Ang => lLeft p a) (O_big ×ˢ Ω_ang) :=
    ((hHX_u.2.2 a).1.comp hInvAffSm.contDiffOn hInvMaps).congr fun p _ => by
      change lLeft (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) a = lLeft p a
      rw [hInvCancel p]
  have hResOpen : ∀ p ∈ O_big ×ˢ Ω_ang,
      let pair := nativePhysicalPair «D».stress («D».metric p.1) eb.toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0 := by
    intro p hp pair Z u hu v hv
    have hGe := (hUfloor p hp).2 u hu v hv
    exact abs_pos.mp (lt_of_lt_of_le hgap hGe)
  -- 1. Open-domain room transport menu with orthonormal kernel basis `bOrth`
  obtain ⟨bOrth, hBasNorm, hCoordNorm, hFsLen, hFsSm, hSameAt, hLast, T, A,
      hAmark, _, hAcut, hAcoord, hAgrade, hApow⟩ :=
    exists_room_transport_menu_open full «D» hDimS x₀ O_big (closure O_eta) opObig hx₀Big
      hObigSub hCompClEta hClEtaBig hSmall Ω_ang K_ang opAng ckAng hKang α_src hShapeSrc hImm
      S_ord Q_ord H ξ bRight lLeft (fun _ => (b : ℝ)) (fun _ => 1)
      sH sξ sb sl contDiffOn_const contDiffOn_const hSample hOrdinary hResOpen χ smoothχ compactχ
  let graph := purchasedGlobalKernelGraph «D» x₀ O_big opObig hx₀Big hObigSub hSmall
  let basis := bOrth.toBasis
  let rowsG := fun p : E n × Ang => nativeGraphRows «D» graph basis p.1
  let car := fun p : E n × Ang => physicalKernelSymbol «D».stress (rowsG p) (ξ p)
  let con := fun p : E n × Ang => physicalConnectionMatrix «D».stress (site.G ∘ ((site.chart i).symm : E n → M)) (rowsG p)
  let dir := fun (p : E n × Ang) l => physicalKernelSymbol «D».stress (rowsG p)
    (InnerProductSpace.toDual ℝ (E n) (eb l))
  let Lmat : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft «D» graph basis (lLeft p) r a : ℂ)
  let Bcol := fun p : E n × Ang => nativeRightColumn (bRight p)
  let Ucol := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (Lmat p) (Bcol p)
  let Rmat := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (Lmat p)
  let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
  let fs := materialCoefficients Qop Rmat Lmat Bcol 1 Ucol (fun _ => (b : ℂ)) S_ord
  have hGraphCoordNorm : ‖graph.coordinates‖ ≤ 1 + K_reader * R_row := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖v - metricRowRightInverse («D».metric x₀) («D».row x₀) («D».row x₀ v)‖ ≤ (1 + K_reader * R_row) * ‖v‖
    rw [hMetEq x₀ hx₀Big]
    have hR0 : ‖«D».row x₀‖ ≤ R_row := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hRowJet0.2 0 le_rfl x₀ hx₀Big
    calc
      ‖v - metricRowRightInverse met («D».row x₀) («D».row x₀ v)‖
          ≤ ‖v‖ + ‖metricRowRightInverse met («D».row x₀) («D».row x₀ v)‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖metricRowRightInverse met («D».row x₀)‖ * (‖«D».row x₀‖ * ‖v‖) :=
            add_le_add le_rfl (((metricRowRightInverse met («D».row x₀)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((«D».row x₀).le_opNorm v) (norm_nonneg _)))
      _ ≤ ‖v‖ + K_reader * (R_row * ‖v‖) :=
            add_le_add le_rfl (mul_le_mul (hInvBd x₀ hx₀Big) (mul_le_mul_of_nonneg_right hR0 (norm_nonneg v))
              (by positivity) hKreader)
      _ = (1 + K_reader * R_row) * ‖v‖ := by ring
  have hGraphCoordMP : ‖graph.coordinates‖ ≤ M_P := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_P0 fun v => ?_
    change ‖v - metricRowRightInverse («D».metric x₀) («D».row x₀) («D».row x₀ v)‖ ≤ M_P * ‖v‖
    rw [hMetEq x₀ hx₀Big]
    have hP0 : ‖metricKernelProjection met («D».row x₀)‖ ≤ M_P := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hPFJ.budget.2.2 0 (Nat.zero_le _) x₀ hx₀Big
    exact (metricKernelProjection met («D».row x₀)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hP0 (norm_nonneg v))
  -- 2. Cokernel floor + projected-pair floor + resonance gap on `Ω_u` → grade-matched `fs` jets
  have hCokFloor (q : E n × Ang) (hq : q ∈ Ω_u) (v : EuclideanSpace ℂ (Fin n)) :
      (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
        carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
          (Lmat (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re := by
    let p : E n × Ang := (c₀ + (b : ℝ) • q.1, q.2)
    have hp : p ∈ O_big ×ˢ Ω_ang := ⟨hq.1, hq.2⟩
    exact carrierCokernelGram_floor_of_intr_and_close «D» O_big opObig x₀ hx₀Big hObigSub hSmall bOrth
      c_intr M_ll ε_cok hcIntr hMll hε0 hε1 hε2 p.1 hp.1 (hCloseCok p.1 hp.1) (ξ p) (lLeft p)
      (fun r => ((hSample p hp).2.1 r).1) (hLlNorm p hp) (hIntr p hp) v
  have hUgramEq (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
      let pair := nativePhysicalPair «D».stress («D».metric p.1) eb.toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      twoColumnGram (Ucol p) = twoColumnGram Z ∧ (twoColumnGram (Ucol p)).PosDef ∧
      gramCross (Ucol p) = gramCross Z ∧ gramDet (Ucol p) = gramDet Z := by
    intro pair Z
    have hProj := nativeGraph_projected_pair «D» graph basis hObigSub p.1 hp.1 (ξ p) (bRight p) (lLeft p) (H p) (hSample p hp)
    have hGramEq : twoColumnGram (Ucol p) = twoColumnGram Z := by
      change twoColumnGram (nativeProjectedColumn (H p) p.1 (dir p) (Lmat p) (Bcol p)) = _
      rw [hProj.1]
      exact nativeRoot_gram (H p) (hSample p hp).2.2.1 (hSample p hp).2.2.2.2.1 pair.1
    exact ⟨hGramEq, hProj.2.1, hProj.2.2.1, hProj.2.2.2⟩
  obtain ⟨hFsDeg, hFsJet⟩ := hHistPrice basis hBasNorm hCoordNorm hGraphCoordMP hCokFloor
    (fun q hq => by
      have hp : (c₀ + (b : ℝ) • q.1, q.2) ∈ O_big ×ˢ Ω_ang := ⟨hq.1, hq.2⟩
      have hG := hUgramEq _ hp
      exact ⟨hG.2.1, fun v => by rw [hG.1]; exact (hUfloor _ hp).1 v⟩)
    (fun q hq u hu v hv => by
      have hp : (c₀ + (b : ℝ) • q.1, q.2) ∈ O_big ×ˢ Ω_ang := ⟨hq.1, hq.2⟩
      have hG := hUgramEq _ hp
      rw [hG.2.2.1, hG.2.2.2]
      exact (hUfloor _ hp).2 u hu v hv)
  -- 3. Smoothness of `globalNativeTaylorMark` at fixed `Uidx := Fin (S_ord + 1) × Fin 3` from `A.smooth`
  let rowsU := fun (u : Uidx) a =>
    markedReceiverRow full j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get ⟨u.1.val, by rw [hFsLen]; exact u.1.isLt⟩) D₀ a u.2
  let gradeU := fun u : Uidx => S_ord - u.1.val
  let shiftU := fun u : Uidx => u.2.val
  have hMarkSmU : PolynomialMarkSmooth
      (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H) := by
    have hAs : PolynomialMarkSmooth A.mark := A.smooth
    rw [hAmark, hDj] at hAs
    let eU : Fin fs.length × Fin 3 ≃ Uidx := (finCongr hFsLen).prodCongr (Equiv.refl (Fin 3))
    let eSlot : NativeFrozenSlot (Fin fs.length × Fin 3) n cap Q_ord ≃ NativeFrozenSlot Uidx n cap Q_ord :=
      { toFun := fun s => ⟨(eU s.val.1, s.val.2), s.property⟩
        invFun := fun s => ⟨(eU.symm s.val.1, s.val.2), s.property⟩
        left_inv := fun s => Subtype.ext (Prod.ext (eU.symm_apply_apply _) rfl)
        right_inv := fun s => Subtype.ext (Prod.ext (eU.apply_symm_apply _) rfl) }
    let eFin : Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n cap Q_ord)) ≃ Slot :=
      (Fintype.equivFin _).symm.trans (eSlot.trans (Fintype.equivFin _))
    refine ⟨hAs.width, hAs.weight, hAs.frequency, hAs.damping, hAs.chirp, fun u => ?_, fun u => ?_⟩
    · exact (hAs.realCoeff (eFin.symm u)).congr fun p => by
        simp only [globalNativeTaylorMark, nativeTaylorMark, eFin, eSlot, eU, Equiv.trans_apply,
          Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, finCongr_symm, finCongr_apply, Fin.cast_val_eq_self, positiveGrade,
          hFsLen, Nat.add_sub_cancel, rowsU, gradeU]; rfl
    · exact (hAs.imagCoeff (eFin.symm u)).congr fun p => by
        simp only [globalNativeTaylorMark, nativeTaylorMark, eFin, eSlot, eU, Equiv.trans_apply,
          Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, finCongr_symm, finCongr_apply, Fin.cast_val_eq_self, positiveGrade,
          hFsLen, Nat.add_sub_cancel, rowsU, gradeU]; rfl
  -- 4. Build the flattened pure-monomial homotopy `q_path`
  obtain ⟨q_path, hqSm, hqBox, hqEq, hqSpaceDeriv, hqFunit⟩ :=
    hHomPrice fs hFsLen T hMarkSmU hFsDeg hFsJet
  refine ⟨q_path, hqSm, hqBox, hqSpaceDeriv, hqFunit, ?_, ?_, ?_⟩
  · -- 5. Exact `s = 0` full-slot integral identity against `normalMeanStressReader «D».stress (rawGroundColumn ...)`
    intro z hz p hp r_i c_j
    have hq0 : q_path 0 p z = polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
        (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H (0, (z, p)))) := by
      simpa only [zero_mul] using hqEq 0 p hp z hz
    rw [hq0]
    have hzpBody : (z, p) ∈ T.body := T.includes ⟨subset_closure (hOOeta hz), hp⟩
    have hzBig : z ∈ O_big := hClEtaBig (subset_closure (hOOeta hz))
    have hzpOm : (z, p) ∈ O_big ×ˢ Ω_ang := ⟨hzBig, hKang hp⟩
    have hGsmAt : ContDiffAt ℝ ∞ (site.G ∘ ((site.chart i).symm : E n → M)) z :=
      hShapeSrc.regular z (hObigSub hzBig)
    have hIntEq := globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen full «D» T H ξ fs hFsLen
      Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) Q_ord D₀ (z, p) hzpBody (hObigSub hzBig) hGsmAt
      (bRight (z, p)) (hSample (z, p) hzpOm).1 (hLast (by omega) (z, p) hzpOm)
      χ compactχ smoothχ (plateauχ 0 (by simp)) 1 1 M_ξ M_H c_pd M_H M_c_box hc (eb r_i) (eb c_j)
    have hIntEq' :
        (∫ y : E n, U.fullSlot (eb r_i) (eb c_j)
          (polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
            (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H (0, (z, p)))), y)) =
        «D».primaryIntegrand z
          («D».complexColumnMark z (ξ (z, p)) (bRight (z, p) 0) (bRight (z, p) 1)
            (nativeGaussianMass (materialHessianPart H Complex.imCLM (z, p)) * 1))
          («D».stress.symm (symmetricSquareProduct (E n) (eb r_i) (eb c_j))) := by
      simpa only [rowsU, gradeU, hDj] using hIntEq
    rw [hIntEq', mul_one]
    have hRawEq := rawGroundColumn_eq_primaryIntegrand «D» met z (hMetEq z hzBig) (ξ (z, p)) (bRight (z, p)) (H (z, p))
    rw [hDj] at hRawEq
    change «D».primaryIntegrand z _ («D».stress.symm (symmetricSquareProduct (E n) (eb r_i) (eb c_j))) =
      (rawGroundColumn j₀ met («D».frame z) («D».row z) (ξ (z, p)) (bRight (z, p)) (H (z, p)))
        («D».stress.symm (symmetricSquareProduct (E n) (eb r_i) (eb c_j)))
    rw [hRawEq]
    rfl
  · -- 6. Exact `s = 1` outer wave `B_outer` (`sourceProjection` + slow-envelope difference)
    intro obs cut hobs hcut1 hCutAnn p hp z hz hBallO target window
    have hq1 : q_path 1 p z = polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
        (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H ((d : ℝ) / (b : ℝ), (z, p)))) := by
      simpa only [one_mul] using hqEq 1 p hp z hz
    have hzpK : (z, p) ∈ closure O_eta ×ˢ K_ang := ⟨subset_closure (hOOeta hz), hp⟩
    have hzBig : z ∈ O_big := hClEtaBig (subset_closure (hOOeta hz))
    have hzpOm : (z, p) ∈ O_big ×ˢ Ω_ang := ⟨hzBig, hKang hp⟩
    have hObsLeW : (obs : ℝ) ≤ (w_big : ℝ) :=
      hobs.trans ((by nlinarith only [d.property, hdb, hb1] : (d : ℝ) ^ 2 ≤ (b : ℝ)).trans hbw)
    have hDegNorm : ∀ u : Fin fs.length, ∀ l : Fin n,
        ((fs.get u (z, p)) l).totalDegree ≤ D₀ ∧
        polyCutNorm D₀ ((fs.get u (z, p)) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord := by
      intro u l
      let tF : Fin (S_ord + 1) := ⟨u.val, by rw [← hFsLen]; exact u.isLt⟩
      have hqMem : invAff (z, p) ∈ Ω_u := hInvMaps hzpOm
      have hDeg := hFsDeg (invAff (z, p)) hqMem tF l
      have hJ0 := (hFsJet tF l).2.2 0 (Nat.zero_le Q_data) (invAff (z, p)) hqMem
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_polyCutVec] at hJ0
      have hEqPt : (c₀ + (b : ℝ) • (invAff (z, p)).1, (invAff (z, p)).2) = (z, p) := hInvCancel (z, p)
      rw [hEqPt] at hDeg hJ0
      have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith only [inv_pos.mpr hgap]
      have hPow : (1 + gap⁻¹) ^ (S_ord - tF.val) ≤ (1 + gap⁻¹) ^ S_ord :=
        pow_le_pow_right₀ hGap1 (Nat.sub_le S_ord tF.val)
      exact ⟨hDeg, hJ0.trans (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hChist1))⟩
    let basisZ : Module.Basis (Fin n) ℝ («D».row z).ker := nativeGraphFrame «D» graph basis z hzBig
    have hDimZ : Module.finrank ℝ («D».row z).ker = n := by
      have hr := («D».row z).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr («D».onto z (hObigSub hzBig)), finrank_top, hDimS, finrank_euclideanSpace_fin] at hr
      change Module.finrank ℝ («D».row z).ker = n
      omega
    have hCoordBdZ (a : Fin n) : ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + K_reader * R_row := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |basisZ.repr v a| ≤ (1 + K_reader * R_row) * ‖v‖
      have hRepr : basisZ.repr v a = basis.repr (graph.coordinates v.1) a := by
        dsimp only [basisZ, nativeGraphFrame]
        rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
        change basis.repr ((graph.fiberEquiv z hzBig).symm v) a = _
        rw [graph.coordinates_eq z hzBig v]
      rw [hRepr]
      have h1 : |basis.repr (graph.coordinates v.1) a| ≤ ‖graph.coordinates v.1‖ := by
        have hApp := (basis.coord a).toContinuousLinearMap.le_opNorm (graph.coordinates v.1)
        simpa only [Real.norm_eq_abs, Module.Basis.coord_apply, LinearMap.coe_toContinuousLinearMap'] using
          hApp.trans ((mul_le_mul_of_nonneg_right (hCoordNorm a) (norm_nonneg _)).trans_eq (one_mul _))
      exact h1.trans ((graph.coordinates.le_opNorm v.1).trans (mul_le_mul_of_nonneg_right hGraphCoordNorm (norm_nonneg v)))
    have hBasBdZ (a : Fin n) : ‖(basisZ a : S)‖ ≤ M_incl := by
      have hEq : (basisZ a : S) = graph.inclusion z (basis a) := (graph.inclusion_eq z hzBig (basis a)).symm
      rw [hEq]
      have hI0 : ‖graph.inclusion z‖ ≤ M_incl := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hInclFJ.budget.2.2 0 (Nat.zero_le _) z hzBig
      have h1 : ‖basis a‖ = 1 := hBasNorm a
      exact ((graph.inclusion z).le_opNorm (basis a)).trans (by rw [h1, mul_one]; exact hI0)
    obtain ⟨dual, _, hDualExp, hDualJetW⟩ := hDualSpec z hzBig basisZ hCoordBdZ
    have hSegZ := hSegSpec z hzBig basisZ hBasBdZ (H (z, p)) (hSample (z, p) hzpOm).2.2.1
      (hSample (z, p) hzpOm).2.2.2.2.1 (ξ (z, p)) (hHXMem (z, p) hzpOm)
    have hSameZ : fs.map (fun f => f (z, p)) = normalizeHistory (b : ℂ) _ := (hSameAt (z, p) hzpOm).1
    have hProjOut := hProjPrice obs cut hobs hcut1 hCutAnn T fs hFsLen (z, p) hzpK hBallO hDegNorm
      basisZ hDimZ dual hDualExp (hDualJetW obs hObsLeW) hSameZ hSegZ A (by rw [hAmark, hDj])
      hAcut hAcoord hAgrade hApow target window
    simpa only [hq1] using hProjOut
  · -- 7. Exact `s = 1` frequency match `(U.mark (q_path 1 p z)).frequency = ξ (z, p)` on `O ×ˢ K_ang`
    intro z hz p hp
    have hq1 : q_path 1 p z = polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shiftU)
        (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H ((d : ℝ) / (b : ℝ), (z, p)))) := by
      simpa only [one_mul] using hqEq 1 p hp z hz
    rw [hq1]
    change (markParamToPolynomialMark (polynomialMarkToParam (flattenPolynomialMark _ _))).frequency = ξ (z, p)
    rw [markParamToPolynomialMark_polynomialMarkToParam]
    exact (T.extend_germ ξ (T.includes ⟨subset_closure (hOOeta hz), hp⟩)).self_of_nhds

end ZeroCbkSheetPack

/-! ## Section 2: Full-Room Sub-Ball Transport Pack from `OriginalRadialRoomTrace` -/

section TraceRoomTransportPack

universe uM uL

private lemma norm_hessVec_le_of_entrywise {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {M_mat : ℝ}
    (hM : 0 ≤ M_mat) (hEnt : ∀ r c : Fin n, ‖H r c‖ ≤ M_mat) :
    ‖(WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n)‖ ≤ (n : ℝ) * M_mat := by
  have hSq : ‖(WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n)‖ ^ 2 ≤ ((n : ℝ) * M_mat) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ rc : Fin n × Fin n, ‖H rc.1 rc.2‖ ^ 2
          ≤ ∑ _rc : Fin n × Fin n, M_mat ^ 2 := Finset.sum_le_sum fun rc _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hEnt rc.1 rc.2) 2
      _ = ((n * n : ℕ) : ℝ) * M_mat ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n : ℝ) * M_mat) ^ 2 := by push_cast; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun rc : Fin n × Fin n => H rc.1 rc.2) : HessVec n),
    mul_nonneg (Nat.cast_nonneg n) hM]

/-- **Complete Per-Room Sub-Ball Transport Pack (`room_subBall_transport_pack_of_trace`)**:
Combines `room_subBall_ang_open_nbhd`, `room_sheet_trace_cell_data`, `room_subBall_raw_and_cone`,
`room_sheet_homotopy_and_projection`, and `room_continuum_transport_spec` for ALL sheets of one
room `R` with `trace : OriginalRadialRoomTrace bank R true`! -/
theorem room_subBall_transport_pack_of_trace
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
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
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a_scale : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a_scale xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (arity : Fin R.packet.count → ℕ) (hShape : R.packet.arity = fun j => arity j + 1)
    {t₀ : radialMomentAmbient arity} (ht₀ : t₀ ∈ (1 / 2 : ℝ) • radialMomentBody arity)
    {c_sub_min ρ_sub : ℝ} (hcSubPos : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2)
    (hρPos : 0 < ρ_sub) (hρLe : ρ_sub ≤ c_sub_min / 2)
    -- Fixed Stage-A/B parameters and pre-computed prices
    {S_ord Q_ord Q_quad Q_data J_max k_tail m_proj N_cut N_raw : ℕ}
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1)
    (R_χ : ℝ) (hRχ : 0 ≤ R_χ) (hχSupp : tsupport χ ⊆ closedBall (0 : E n) R_χ)
    (M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
      M₀_raw γ slowFee₂ K_reader R_row₂ C_ratio cG G₀ H₀ E₀ B_η B_g B_σ
      M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room C_tr R_pad : ℝ)
    (C_env : ℕ → ℕ → ℝ) (E_str : ℝ≥0)
    (hMang : ‖(radialMomentCoordEquiv arity).toContinuousLinearMap‖ ≤ M_ang)
    (hMassBd : ∀ j : Fin R.packet.count,
      m_mass ≤ (R.packet.sheetLaw j).real Set.univ ∧ (R.packet.sheetLaw j).real Set.univ ≤ M_mass ∧
      IsFiniteMeasure (R.packet.sheetLaw j) ∧ R.packet.sheetLaw j Set.univ ≠ 0)
    (hmMassPos : 0 < m_mass) (hMmass1 : 1 ≤ M_mass) (hM0nn : 0 ≤ M₀_raw) (hγ : 0 < γ)
    (hMHmat : 0 < M_H_mat) (hc : 0 < c_pd) (hcIntr : 0 < c_intr) (hMll : 0 ≤ M_ll)
    (hBrawnn : 0 ≤ B_raw_col) (hCoscNN : 0 ≤ C_osc) (hSlow2nn : 0 ≤ slowFee₂) (hKreader : 0 ≤ K_reader) (hRrow : 0 ≤ R_row₂)
    (hMP0 : 0 ≤ M_P) (hMincl0 : 0 ≤ M_incl) (hChist1 : 1 ≤ C_hist) (hCtr0 : 0 ≤ C_tr)
    (hOsc1 : 3 * C_osc * a_scale ≤ 1)
    (hOscCone : M₀_raw * (3 * C_osc * a_scale) ≤ γ / (4 * M_mass))
    -- Room geometry, windows, scales, and pre-computed `cbk` + Stage-A/B certificates
    (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    (b d w_big w_raw : Pos) (hb1 : (b : ℝ) ≤ 1) (hdb : (d : ℝ) ≤ (b : ℝ))
    (hbw : (b : ℝ) ≤ (w_big : ℝ)) (hwraw : (w_raw : ℝ) ≤ (w_big : ℝ))
    (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (hScaleGap : a_scale * M_ang ≤ C_ratio * gap)
    (hPair : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (O O_eta O_big : Set (E n)) (opO : IsOpen O) (opOeta : IsOpen O_eta) (opObig : IsOpen O_big)
    (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigWin : O_big ⊆ R.packet.window) (hObigTarget : O_big ⊆ (site.chart i).target)
    (hObigSiteWin : (site.chart i).symm '' O_big ⊆ site.window i) (hObigConv : Convex ℝ O_big)
    (x₀ : E n) (hx₀ : x₀ ∈ O_eta) (c_room c₀ : E n)
    (hRowJet : WeightedJetBound (max Q_data N_raw) w_big O_big R.normal.row R_row₂)
    (hRowDerivJet : WeightedJetBound (max Q_data N_raw) w_big O_big (fderiv ℝ R.normal.row) R_row₂)
    (hFrameJet : WeightedJetBound N_raw w_big O_big R.normal.frame 2)
    (hInvBd : ∀ x ∈ O_big, ‖metricRowRightInverse (registeredStressCoordinateMetric n) (R.normal.row x)‖ ≤ K_reader)
    (ε_cok : ℝ) (hε0 : 0 ≤ ε_cok) (hε1 : ε_cok ≤ 1 / 8)
    (hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr)
    (hCloseCok : ∀ z ∈ O_big,
      ‖R.normal.row z - R.normal.row x₀‖ * ‖metricRowRightInverse (R.normal.metric x₀) (R.normal.row x₀)‖ ≤ ε_cok)
    (hPFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row x)) M_P)
    (hDFJ : ForcingJet (max (S_ord + 2 + Q_data) (S_ord + m_proj)) w_big O_big O_big
      (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row x))) M_dP)
    (hInclFJ :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ForcingJet Q_data w_big O_big O_big
        (purchasedGlobalKernelGraph D_Obig x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
          (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))).inclusion M_incl)
    (hDualSpec :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ∀ (z₀ : E n) (hz₀ : z₀ ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ (R.normal.row z₀).ker),
      (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + K_reader * R_row₂) →
      ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
        (∀ a, ContDiffOn ℝ ∞ (dual a) O_big) ∧
        (∀ y ∈ O_big, ∀ t : StressCoordinateModel n,
          t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
            (R.normal.row y) (R.normal.row y t) =
            ∑ a, dual a y t • materialKernelRows D_Obig z₀ basisZ y a) ∧
        ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : StressCoordinateModel n,
          ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
    (hSegSpec :
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      ∀ (z : E n) (hz : z ∈ O_big) (basisZ : Module.Basis (Fin n) ℝ (R.normal.row z).ker),
      (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
      ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
        (ξ₀ : StrongDual ℝ (E n)),
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
        let W := physicalCoframe H₀ hSymm hPos
        let Tw := (physicalStressArrays R.normal.stress (site.G ∘ ((site.chart i).symm : E n → M))
          (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
        ∀ x ∈ O_big, Tw.Segment m_proj S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C₀_seg)
    (α_src : ℝ)
    (hShapeSrc : PhysicalShapeRowSource site.slope α_src (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big)
    (hImm : ∀ x ∈ O_big, Function.Injective (fderiv ℝ (site.G ∘ ((site.chart i).symm : E n → M)) x))
    (R₀ R_B F₀ E₁ : ℝ)
    (hGeoHist : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big O_big b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHist : ForcingJet (S_ord + 2 + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hGeoHom : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big O_big b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁)
    (hHessHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart i).symm : E n → M))) H₀)
    (hSynHom : ForcingJet (Q_ord + Q_data) b O_big O_big
      (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
        (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E₀)
    (h ν : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (hν : 0 ≤ ν)
    (η : E n → ℝ) (hηSm : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηOne : ∀ x ∈ O, η x = 1) (hηSupp : tsupport η ⊆ O_eta) (hηJet : WeightedJetBound (J_max + 1) b univ η B_η)
    (guard : E n → ℝ) (R_g R_pad_g : ℝ) (hRg : 0 ≤ R_g) (hRpadg : 0 ≤ R_pad_g)
    (hgSm : ContDiff ℝ ∞ guard) (hgSuppO : tsupport guard ⊆ O)
    (hgSuppBall : tsupport guard ⊆ closedBall c_room (R_g * (b : ℝ)))
    (hBg : 0 ≤ B_g) (hgJet : WeightedJetBound (J_max + 1) b O guard B_g)
    (hPad : R_χ * ((d : ℝ) / h ^ ν) ≤ R_pad_g * (b : ℝ))
    (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin R.packet.count)
    (hRawNorm : ∀ z ∈ R.packet.window, ‖R.packet.templateRaw slots₂ z‖ ≤ M₀_raw)
    (hRawMargin : ∀ z ∈ R.packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
      ∃ qIdx, γ / 2 ≤ inner ℝ ((R.packet.templateRaw slots₂ z a).2.1 ((R.packet.templateRaw slots₂ z a).1 qIdx)) u)
    (hRawJet : WeightedJetBound N_raw w_raw R.packet.window (R.packet.templateRaw slots₂) slowFee₂)
    -- Sub-ball resonance floor on `t₀ + c_sub_min • radialMomentBody arity` for every sheet `j_r`
    (hSubBallRes : ∀ (j_r : Fin R.packet.count), ∀ z ∈ O_big, ∀ u ∈ radialMomentBody arity,
      let hj : arity j_r + 1 = R.packet.arity j_r := (congrFun hShape j_r).symm
      let θ_u : nativeRadialBodies
          (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
              (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
          (R.packet.sheet j_r) (R.packet.arity j_r) :=
        ⟨castMarkSource hj ((t₀ + c_sub_min • u) j_r), by
          cases hj
          have hMaps := (convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec arity).2.1
            (interior_subset (radialMomentBody_and_haar_spec arity).2.2.1) ht₀ hcSubPos hcSubHalf).1
          exact hMaps hu j_r (mem_univ j_r)⟩
      let field := R.packet.original j_r
      let p_r := (z, field.offset z + a_scale • θ_u.val)
      let pair_r := nativePhysicalPair R.normal.stress (R.normal.metric z) R.packet.basis
        (R.normal.row z) (fderiv ℝ R.normal.row z)
        (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
      let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
      ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
        gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
          ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|)
    -- Pre-computed `cbk` cell bounds (from `cbk_halfRadius_*`)
    (hCbkCok :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let Out := E (criticalDim n - n)
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := α • src.chart (1, cell.angle pt)
              let H := α • cell.hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := α • src.chart (1, cell.angle pt)
              ∀ q : StressCoordinateModel n, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (cell.left pt) q))
    (hCbkRat :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let Out := E (criticalDim n - n)
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              ∀ r' c' : Fin n, ‖(α • cell.hessian pt) r' c'‖ ≤ M_H_mat) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
              let G := α • phaseRowGram pair.1 pair.2
              ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re))
    (hCbkSlow :
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈
        radialMomentCoordEquiv arity ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))}
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let Out := E (criticalDim n - n)
        let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
        let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ (stem : Stem),
          (∀ x ∈ O_big, dist (stem, (R.normal.row x, fderiv ℝ R.normal.row x)) (nominal z_anc.val) ≤ r / 2) →
          ∀ (L_s : Ang →L[ℝ] NativeMarkSource 96 cell.d) (α₀ : ℝ) (L_α : Ang →L[ℝ] ℝ),
            ‖L_s‖ ≤ C_ratio * gap → ‖L_α‖ ≤ C_ratio * gap →
            (∀ q ∈ Ω_u, (0 : NativeMarkSource 96 cell.d) + L_s q.2 ∈ K_shift) →
            (∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)) →
            let pt (q : E n × Ang) :=
              let wq : Raw := (stem, (R.normal.row (c₀ + (b : ℝ) • q.1), fderiv ℝ R.normal.row (c₀ + (b : ℝ) • q.1)))
              (wq, cell.sectionPoint wq + ((0 : NativeMarkSource 96 cell.d) + L_s q.2))
            let H_q (q : E n × Ang) := (α₀ + L_α q.2) • cell.hessian (pt q)
            let ξ_q (q : E n × Ang) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
            let hx_q (q : E n × Ang) : HessVec n × StrongDual ℝ (E n) :=
              (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
            (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
            (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
              JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
            (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
              JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
              ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap))
    (hCbkCol :
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let Out := E (criticalDim n - n)
        let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
        let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w : Raw, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ K_reader) →
            ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, cell.sectionPoint w + sh₁)
              let p₂ := (w, cell.sectionPoint w + sh₂)
              ‖rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
               rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ (stem : Stem),
            (∀ x ∈ O, dist (stem, (R.normal.row x, fderiv ℝ R.normal.row x)) (nominal z_anc.val) ≤ r / 2) →
            let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
              let wx : Raw := (stem, (R.normal.row x, fderiv ℝ R.normal.row x))
              let px := (wx, cell.sectionPoint wx + sh)
              rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame x) (R.normal.row x)
                (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
              IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_raw w_big O (colAt sh α) B_raw_col))
    -- Pre-computed Stage-A/B sheet-independent specs (history, homotopy, projection, continuum transport)
    (hHistPrice : ∀ (H : E n × EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) → Matrix (Fin n) (Fin n) ℂ)
        (ξ : E n × EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) → StrongDual ℝ (E n))
        (bRight : E n × EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) → Fin 2 → StrongDual ℝ (E n))
        (lLeft : E n × EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity))) → Fin 2 → StressCoordinateModel n),
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      let Ω_ang := radialMomentCoordEquiv arity ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : E n × Ang => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
      JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang =>
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
         ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
      (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
        ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => bRight (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => bRight (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) Ω_u ∧
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang => lLeft (c₀ + (b : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × Ang => lLeft (c₀ + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      let graph := purchasedGlobalKernelGraph D_Obig x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
      ∀ (basis : Module.Basis (Fin n) ℝ (R.normal.row x₀).ker),
        (∀ a : Fin n, ‖(basis a : StressCoordinateModel n)‖ = 1) →
        (∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1) →
        ‖graph.coordinates‖ ≤ M_P →
        let rows := fun p : E n × Ang => nativeGraphRows D_Obig graph basis p.1
        let car := fun p : E n × Ang => physicalKernelSymbol R.normal.stress (rows p) (ξ p)
        let con := fun p : E n × Ang => physicalConnectionMatrix R.normal.stress (site.G ∘ ((site.chart i).symm : E n → M)) (rows p)
        let dir := fun (p : E n × Ang) l => physicalKernelSymbol R.normal.stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
        let L : E n × Ang → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft D_Obig graph basis (lLeft p) r a : ℂ)
        let B := fun p : E n × Ang => nativeRightColumn (bRight p)
        let U := fun p : E n × Ang => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
        let R_inv := fun p : E n × Ang => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
        let Qop := fun p : E n × Ang => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
        (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
          (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
            carrierCokernelGram (Complex.I • car (c₀ + (b : ℝ) • q.1, q.2) (c₀ + (b : ℝ) • q.1))
              (L (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, (twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2))).PosDef ∧
          ∀ v : EuclideanSpace ℂ (Fin 2),
            c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              twoColumnGram (U (c₀ + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (U (c₀ + (b : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (b : ℝ) • q.1, q.2)))|) →
        let fs := materialCoefficients Qop R_inv L B 1 U (fun _ => (b : ℂ)) S_ord
        (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) ∧
        ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang =>
              polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)))
    (hHomPrice :
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      let e_ang := radialMomentCoordEquiv arity
      let a_ang := e_ang.symm t₀
      let K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub
      let Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))
      let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
      let D₀ := 3 * S_ord
      let cap := n * (D₀ + 1)
      let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
        (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang)),
        let rows := fun (u : Uidx) a =>
          markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope
            (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
            (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ
            (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
        let grade := fun u : Uidx => S_ord - u.1.val
        let shift := fun u : Uidx => u.2.val
        PolynomialMarkSmooth
          (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
        (∀ q ∈ Ω_u, (H (c₀ + (b : ℝ) • q.1, q.2)).transpose = H (c₀ + (b : ℝ) • q.1, q.2) ∧
          (phaseImaginaryWeight (H (c₀ + (b : ℝ) • q.1, q.2))).PosDef) →
        (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
          ξ (c₀ + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
        ContDiffOn ℝ ∞ (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) Ω_u →
        JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u (fun q : E n × Ang =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (b : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (b : ℝ) • q.1, q.2))) L_hx →
        (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) →
        (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ Ω_u Ω_u
            (fun q : E n × Ang =>
              polyCutVec D₀ ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (b : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
        let markOf (r : ℝ) (p : Ang) (z : E n) : MarkParam Slot n :=
          polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap Q_ord shift)
            (globalNativeTaylorMark Q_ord cap T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
        let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
        ∃ q_path : ℝ → Ang → E n → MarkParam Slot n,
          ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path p.1.1 p.1.2 p.2) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
            q_path s p z ∈ U.parameters ∧
            (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
            (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
          (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (b : ℝ))) p z) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
            WeightedJetBound (J_max + 1) b univ (fun z => q_path s p z) L_q ∧
            WeightedJetBound J_max b univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
          (∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
            WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
            ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
              let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
                guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                  cutSlotChartForm (U.mark (q_path 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                    χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
              ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))
    (hProjPrice :
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      let e_ang := radialMomentCoordEquiv arity
      let a_ang := e_ang.symm t₀
      let K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub
      let Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))
      let D₀ := 3 * S_ord
      let capD := n * (D₀ + 1)
      let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n capD Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) capD Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      ∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ (H : E n × Ang → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Ang → StrongDual ℝ (E n))
          (bRight : E n × Ang → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Ang → Fin 2 → StressCoordinateModel n)
          (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (p : E n × Ang) (hp : p ∈ closure O_eta ×ˢ K_ang),
          closedBall p.1 ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          (hSymm : (H p).transpose = H p) →
          (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ D₀ ∧
            polyCutNorm D₀ ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
            (closure O_eta) hCompClEta hClEtaBig
          ∀ (basisZ : Module.Basis (Fin n) ℝ (R.normal.row p.1).ker)
            (hDim : Module.finrank ℝ (R.normal.row p.1).ker = n)
            (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
            (hDualExp : ∀ y ∈ O_big, ∀ t : StressCoordinateModel n,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
                (R.normal.row y) (R.normal.row y t) =
                ∑ a, dual a y t • materialKernelRows D_Obig p.1 basisZ y a)
            (hDualJet : ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : StressCoordinateModel n,
              ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
            (sample : NativePhysicalSampleAt R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξ p) (bRight p) (lLeft p) (H p))
            (ordinary : Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row p.1) (ξ p)).ker = 2)
            (hRes :
              let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξ p) (bRight p) (lLeft p)
              let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
              ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0),
          have hPos : (phaseImaginaryWeight (H p)).PosDef := sample.2.2.2.2.1
          let rowsZ := materialKernelRows D_Obig p.1 basisZ
          let L_z : Matrix (Fin 2) (Fin n) ℂ := fun r a =>
            (actualLeftCoordinates (R.normal.row p.1) basisZ (lLeft p) (fun r => (sample.2.1 r).1) r a : ℂ)
          let T_z := physicalStressArrays R.normal.stress (site.G ∘ ((site.chart i).symm : E n → M)) rowsZ (ξ p)
          let W_z := physicalCoframe (H p) hSymm hPos
          let Tw_z := T_z.inCoframe W_z (nativeRoot (H p))
          let pair_z := nativePhysicalPair R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξ p) (bRight p) (lLeft p)
          let vs := transportCoefficients (Tw_z.operators 1 (whitenedHessian (H p)) (W_z p.1))
            (Complex.I • T_z.carrier p.1) L_z (nativeRightColumn (bRight p)) 1
            (realMatrixC (nativeRoot (H p)) * pair_z.1) S_ord
            (canonicalCarrierRightInverse (Complex.I • T_z.carrier p.1) L_z)
          fs.map (fun f => f p) = normalizeHistory (b : ℂ) vs →
          (∀ x ∈ O_big, Tw_z.Segment m_proj S_ord 1 (W_z p.1) (primaryNormalized 1 (W_z p.1) d (W_z x)) d b C₀_seg) →
          let Ufs := Fin fs.length × Fin 3
          let SlotFs := Fin (Fintype.card (NativeFrozenSlot Ufs n capD Q_ord))
          let rowsFs := fun (u : Ufs) a =>
            markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope
              (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
              (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ (fs.get u.1) D₀ a u.2
          let gradeFs := fun u : Ufs => positiveGrade fs u.1
          let shiftFs := fun u : Ufs => u.2.val
          ∀ A : GrowingPrimaryMenu SlotFs (ℝ × (E n × Ang)) n,
            A.mark = globalNativeTaylorMark Q_ord capD T rowsFs Prod.fst gradeFs (fun _ => (b : ℝ)) (fun _ => 1) ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) capD Q_ord shiftFs →
            A.powers = nativeSlotPowers (J := Ufs) capD Q_ord →
          let rowsU := fun (u : Uidx) a =>
            markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope
              (site.G ∘ ((site.chart i).symm : E n → M)) R.normal.frame
              (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ
              (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) D₀ a u.2
          let gradeU := fun u : Uidx => S_ord - u.1.val
          let shiftU := fun u : Uidx => u.2.val
          let mFlat : MarkParam Slot n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) capD Q_ord shiftU)
              (globalNativeTaylorMark Q_ord capD T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H ((d : ℝ) / (b : ℝ), p)))
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ site.window i,
          let B := U.material site i mFlat p.1 d cut target window
          let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = p.1 ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)))
    (hContTr :
      let hSpec := radialMomentBody_and_haar_spec arity
      letI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hSpec.1
      letI : IsFiniteMeasure (radialMomentHaar arity) := hSpec.2.2.2.1
      letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar arity)) :=
        samplingProbability_univ _ hSpec.2.2.2.2.1
      let μ := samplingProbability (radialMomentHaar arity)
      let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
      let e_ang := radialMomentCoordEquiv arity
      let a_ang := e_ang.symm t₀
      let key : radialMomentBody arity → Ang := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate arity) θ
      let D₀ := 3 * S_ord
      let cap := n * (D₀ + 1)
      let Uidx := Fin (S_ord + 1) × Fin 3
      let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
      let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
      let eb := EuclideanSpace.basisFun (Fin n) ℝ
      let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
      ∀ (q_path : Fin R.packet.count → ℝ → Ang → E n → MarkParam Slot n),
        (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path a p.1.1 p.1.2 p.2)) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ x : E n, q_path a s p x ∈ U.parameters) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity, ∀ k', 1 ≤ k' → k' ≤ J_max + 1 → ∀ x : E n,
          (b : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
        (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity,
          WeightedJetBound J_max b univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin R.packet.count → E n → ChartForm (E n)),
        (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
        (∀ a, ∀ x ∈ O, ∀ r_i c_j,
          Φ₀_col a x (eb r_i) (eb c_j) =
            ∫ θ : radialMomentBody arity, (∫ y : E n, U.fullSlot (eb r_i) (eb c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin R.packet.count → ((Ang × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
            (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
        let Φ_cut_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin R.packet.count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin R.packet.count, s_i a x • Φ₀_col a x
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c_room ((R_g + R_pad_g) * (b : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) b O (s_i a) B_s) →
          WeightedJetBound j b univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((R.packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (b : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s))) :
    let hSpec := radialMomentBody_and_haar_spec arity
    letI : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hSpec.1
    letI : IsFiniteMeasure (radialMomentHaar arity) := hSpec.2.2.2.1
    letI : IsProbabilityMeasure (samplingProbability (radialMomentHaar arity)) :=
      samplingProbability_univ _ hSpec.2.2.2.2.1
    let μ := samplingProbability (radialMomentHaar arity)
    let Ang := EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient arity)))
    let e_ang := radialMomentCoordEquiv arity
    let a_ang := e_ang.symm t₀
    let K_ang := contractedAngularBody (radialMomentCoordinate arity) a_ang ρ_sub
    let key : radialMomentBody arity → Ang := fun θ => a_ang + ρ_sub • angularVector (radialMomentCoordinate arity) θ
    let D₀ := 3 * S_ord
    let cap := n * (D₀ + 1)
    let Uidx := Fin (S_ord + 1) × Fin 3
    let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
    let U := univGrowingMenu Slot n χ compactχ smoothχ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap Q_ord) 1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc
    let θ_tr : ℝ := ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
    ∃ (raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n)
      (q_path : Fin R.packet.count → ℝ → Ang → E n → MarkParam Slot n),
      -- 1. Sub-ball `raw_sub` regularity, norm, cone margin, slow jets, and kernel annihilation
      ContDiffOn ℝ ∞ raw_sub O ∧
      (∀ z ∈ O, ‖raw_sub z‖ ≤ max (M₀_raw / m_mass + 1) M₀_raw) ∧
      (∀ z ∈ O, ∀ u : E n, ‖u‖ = 1 → ∃ j : Fin R.packet.count, γ / (4 * M_mass) ≤ inner ℝ (roomVec (raw_sub z) j) u) ∧
      (∀ k' : ℕ, 1 ≤ k' → k' ≤ N_raw → ∀ z ∈ O, (w_raw : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' raw_sub z‖ ≤ max B_raw_col slowFee₂) ∧
      (∀ z ∈ O, ∀ w : StrongDual ℝ (StressCoordinateModel n), (raw_sub z).2 w = 0 →
        ∀ q ∈ (R.normal.row z).ker, w q = 0) ∧
      -- 2. Homotopy `q_path` properties (for `room_hermitian_quadrature_error` & `hProj`)
      (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_path a p.1.1 p.1.2 p.2)) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
        q_path a s p z ∈ U.parameters ∧
        (markParamToPolynomialMark (q_path a s p z)).width = s * (d : ℝ) ∧
        (markParamToPolynomialMark (q_path a s p z)).weight = 1) ∧
      (∀ a, ∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
        WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
        ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
          let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
            guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
              cutSlotChartForm (U.mark (q_path a 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
          ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
      -- 3. `s = 1` exact forward outer wave `B_outer` (`sourceProjection` + slow-envelope difference)
      (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ a : Fin R.packet.count, ∀ p ∈ K_ang, ∀ z ∈ O, closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
        ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart i).target,
        ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window i,
        let B := U.material site i (q_path a 1 p z) z d cut target window
        let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
        ∃ B_outer : FixedGaussianMaterial site,
          B_outer.source = i ∧ B_outer.center = z ∧ B_outer.width = d ∧
          B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
          (∀ x ∈ B_outer.body, ∀ u v : E n,
            ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
              ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
          (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
      -- 4. Room continuum transport operator `Φ_cut_chart` directly matching `manifold_transport_neumann_closure`
      (let F_sheet : Fin R.packet.count → ((Ang × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm (U.mark (q_path a 1 trip.1.1 trip.1.2)) χ frozenCoordinate
            (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
        let Φ_cut_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          ∑ a : Fin R.packet.count, angularSiteContinuum μ key (guardedSqExt O guard (s_i a)) (F_sheet a) (d : ℝ) x
        let Φ₀_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
          (guard x ^ 2) • ∑ a : Fin R.packet.count, s_i a x • normalMeanStressReader R.normal.stress ((raw_sub x).1 a)
        (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
        (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) O) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) O) →
          ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
        (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
        (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          tsupport (Φ_cut_chart s_i) ⊆ closedBall c_room ((R_g + R_pad_g) * (b : ℝ))) ∧
        (∀ j ≤ J_max, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) O) →
          (∀ a, WeightedJetBound (j + 1) b O (s_i a) B_s) →
          WeightedJetBound j b univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
            ((R.packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) *
              C_tr * ((d : ℝ) / (b : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_s))) ∧
      -- 5. Exact `s = 1` frequency match with `R.packet.original` along `radialMomentCommonRead`
      (∀ (a : Fin R.packet.count) (θ t_sub : radialMomentBody arity),
        t_sub.val = t₀ + ρ_sub • θ.val →
        ∀ z ∈ O,
          (U.mark (q_path a 1 (key θ) z)).frequency =
            (R.packet.original a).frequency
              (z, (R.packet.original a).offset z +
                R.packet.samplingRadius •
                  (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val)) := by
  classical
  intro hSpec _ _ _ μ Ang e_ang a_ang K_ang key D₀ cap Uidx Slot U θ_tr
  let Ω_ang := e_ang ⁻¹' ((fun u => t₀ + c_sub_min • u) '' interior (radialMomentBody arity))
  obtain ⟨opAng, ckAng, hKang, haMem, hΩsubBall, hΩinBody, hKeyEq⟩ :=
    room_subBall_ang_open_nbhd arity ht₀ hcSubPos hcSubHalf hρPos hρLe
  have hOinBig : O ⊆ O_big := hOOeta.trans (subset_closure.trans hClEtaBig)
  have hOinWin : O ⊆ R.packet.window := hOinBig.trans hObigWin
  have hObigDom : O_big ⊆ R.normal.domain := hObigWin.trans R.packet.inDomain
  have hDimS : Module.finrank ℝ (StressCoordinateModel n) = n + (criticalDim n - n) := by
    have h := registeredStressCoordinateModel_finrank n
    omega
  have hInvEx (x : E n) (hx : x ∈ O_big) :
      ∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
        (R.normal.row x).comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ K_reader := by
    refine ⟨metricRowRightInverse (registeredStressCoordinateMetric n) (R.normal.row x),
      ContinuousLinearMap.ext fun y => ?_, hInvBd x hx⟩
    exact metricRowRightInverse_rightInverse (registeredStressCoordinateMetric n)
      (registeredStressCoordinateMetric_positive n) (R.normal.row x) (R.normal.onto x (hObigDom hx)) y
  have hRowJet0 : WeightedJetBound 0 w_big O_big R.normal.row R_row₂ :=
    ⟨hRowJet.1, fun k hk x hx => hRowJet.2 k (hk.trans (Nat.zero_le _)) x hx⟩
  -- Unpack per-sheet trace data for every `j_r : Fin R.packet.count`
  choose roomOf kOf zAncOf hzAncOf stemOf LsOf α0Of LαOf hRadPos hRadLe hLsNorm hLαNorm hTube hMatch hPrim
    using fun j_r : Fin R.packet.count =>
      room_sheet_trace_cell_data cbk hr bank R trace arity hShape hMang j_r
  have hRadEq : R.packet.samplingRadius = a_scale := R.sample_eq
  -- Per-sheet cell-evaluated `(H_j, ξ_j, bRight_j, lLeft_j)` and `q_path_j`
  let cellOf (j_r : Fin R.packet.count) := (cbk.template i true (roomOf j_r)).cell (kOf j_r)
  let srcOf (j_r : Fin R.packet.count) := (cbk.template i true (roomOf j_r)).source (kOf j_r).val
  let ptOf (j_r : Fin R.packet.count) (p : E n × Ang) :=
    let wx := (stemOf j_r, (R.normal.row p.1, fderiv ℝ R.normal.row p.1))
    (wx, (cellOf j_r).sectionPoint wx + LsOf j_r p.2)
  let HOf (j_r : Fin R.packet.count) (p : E n × Ang) := (α0Of j_r + LαOf j_r p.2) • (cellOf j_r).hessian (ptOf j_r p)
  let ξOf (j_r : Fin R.packet.count) (p : E n × Ang) := (α0Of j_r + LαOf j_r p.2) • (srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p))
  let bRightOf (j_r : Fin R.packet.count) (p : E n × Ang) := (cellOf j_r).right (ptOf j_r p)
  let lLeftOf (j_r : Fin R.packet.count) (p : E n × Ang) := (cellOf j_r).left (ptOf j_r p)
  have hSheetPack (j_r : Fin R.packet.count) :
      ∃ q_j : ℝ → Ang → E n → MarkParam Slot n,
        ContDiff ℝ ∞ (fun p : (ℝ × Ang) × E n => q_j p.1.1 p.1.2 p.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Ang, ∀ z : E n,
          q_j s p z ∈ U.parameters ∧
          (markParamToPolynomialMark (q_j s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_j s p z)).weight = 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
          WeightedJetBound (J_max + 1) b univ (fun z => q_j s p z) L_q ∧
          WeightedJetBound J_max b univ (fun z => deriv (fun r => q_j r p z) s) (L_q * θ_tr)) ∧
        (∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
          WeightedJetBound Q_quad b O guard' B_g → WeightedJetBound Q_quad b O σ_s B_σ →
          ∀ p ∈ K_ang, ∀ u : E n, c₀ + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
            let F_unit : ((Ang × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt O guard' σ_s (c₀ + (b : ℝ) • trip.1.2) •
                cutSlotChartForm (U.mark (q_j 1 trip.1.1 (c₀ + (b : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord) (h ^ ν) trip.2
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ M_room * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) ∧
        (∀ z ∈ O, ∀ p ∈ K_ang, ∀ r_i c_j : Fin n,
          (∫ y : E n, U.fullSlot (eb r_i) (eb c_j) (q_j 0 p z, y)) =
            normalMeanStressReader R.normal.stress
              (rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame z) (R.normal.row z)
                (ξOf j_r (z, p)) (bRightOf j_r (z, p)) (HOf j_r (z, p)))
              (eb r_i) (eb c_j)) ∧
        (∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
          (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
          ∀ p ∈ K_ang, ∀ z ∈ O, closedBall z ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) z d ⊆ site.window i,
          let B := U.material site i (q_j 1 p z) z d cut target window
          let buffer_eff : Pos := ⟨(b : ℝ) / (1 + gap⁻¹), div_pos b.property (by positivity)⟩
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = z ∧ B_outer.width = d ∧
            B_outer.frequency = B.frequency ∧ B_outer.cutoff = B.cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 * ((B_outer.width : ℝ) / (buffer_eff : ℝ)) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w • B.realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w • B.imagShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) ∧
        (∀ z ∈ O, ∀ p ∈ K_ang, (U.mark (q_j 1 p z)).frequency = ξOf j_r (z, p)) := by
    let Ω_u : Set (E n × Ang) := {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}
    have hPtMem (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) := hMatch j_r p.2 (hΩinBody p.2 hp.2)
    have hSample_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        NativePhysicalSampleAt R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p) (HOf j_r p) := by
      obtain ⟨t_c, htc, hLs, hα, _⟩ := hPtMem p hp
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc (α0Of j_r + LαOf j_r p.2)
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      rw [R.tensor_eq, congrFun R.metric_eq p.1]
      simpa only [ptOf, HOf, ξOf, bRightOf, lLeftOf, hLs] using h1.2.2.2.2
    have hOrd_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row p.1) (ξOf j_r p)).ker = 2 := by
      obtain ⟨t_c, htc, hLs, hα, _⟩ := hPtMem p hp
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc (α0Of j_r + LαOf j_r p.2)
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      rw [R.tensor_eq]; simpa only [ptOf, ξOf, hLs] using h1.2.2.2.1
    have hHXMem_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => HOf j_r p rc.1 rc.2), ξOf j_r p) ∈
          compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ := by
      obtain ⟨t_c, htc, hLs, hα, _⟩ := hPtMem p hp
      have hαIcc : α0Of j_r + LαOf j_r p.2 ∈ Icc (1 : ℝ) (1 + r / 2) :=
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc
      have hEnt := (hCbkRat (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc
      have hSymm : (HOf j_r p).transpose = HOf j_r p := (hSample_j p hp).2.2.1
      refine ⟨norm_hessVec_le_of_entrywise hMHmat.le (fun r' c' => by simpa only [ptOf, HOf, hLs] using hEnt r' c'),
        by simpa only [ptOf, ξOf, hLs] using h1.2.1, fun v => ?_⟩
      rw [hessVecToSymMatrix_of_symm (HOf j_r p) hSymm]
      simpa only [ptOf, HOf, hLs] using h1.1 v
    have hLlNorm_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) (a : Fin 2) : ‖lLeftOf j_r p a‖ ≤ M_ll := by
      obtain ⟨t_c, htc, hLs, hα, _⟩ := hPtMem p hp
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      simpa only [ptOf, lLeftOf, hLs] using h1.2.2.1 a
    have hIntr_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) (w : StressCoordinateModel n) :
        c_intr * ‖w‖ ^ 2 ≤ intrCokernelQuad R.normal.stress (R.normal.row p.1) (ξOf j_r p) (lLeftOf j_r p) w := by
      obtain ⟨t_c, htc, hLs, hα, _⟩ := hPtMem p hp
      have h1 := (hCbkCok (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
        (hInvEx p.1 hp.1) R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩ w
      rw [R.tensor_eq]; simpa only [ptOf, ξOf, lLeftOf, hLs] using h1
    have hUfloor_j (p : E n × Ang) (hp : p ∈ O_big ×ˢ Ω_ang) :
        let pair := nativePhysicalPair R.normal.stress (R.normal.metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) (ξOf j_r p) (bRightOf j_r p) (lLeftOf j_r p)
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (HOf j_r p)) pair.1
        (∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ twoColumnGram Z *ᵥ (fun l => v l)).re) ∧
        ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
            ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)| := by
      intro pair Z
      obtain ⟨t_c, htc, hLs, hα, hPairMatch⟩ := hPtMem p hp
      have hSamp := hSample_j p hp
      have hαIcc : α0Of j_r + LαOf j_r p.2 ∈ Icc (1 : ℝ) (1 + r / 2) :=
        ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩
      constructor
      · intro v
        have hG := (hCbkRat (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r p.1 (hObigWin hp.1))
          (hInvEx p.1 hp.1) R.packet.samplingRadius ⟨(hRadPos j_r).le, hRadLe j_r⟩ t_c htc _ hαIcc v
        have hGramId : twoColumnGram Z =
            (α0Of j_r + LαOf j_r p.2) • phaseRowGram
              (nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p)))
                (bRightOf j_r p) (lLeftOf j_r p)).1
              (nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p)))
                (bRightOf j_r p) (lLeftOf j_r p)).2 := by
          have hZeq := sqrtWeightedColumns_gram_eq_phaseRowGram (HOf j_r p) pair.1 pair.2 hSamp.2.2.1 hSamp.2.2.2.1
            hSamp.2.2.2.2.1.posSemidef
          rw [hZeq]
          have hPsmul : pair = ((nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
              ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p))) (bRightOf j_r p) (lLeftOf j_r p)).1,
            (α0Of j_r + LαOf j_r p.2) • (nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
              ((srcOf j_r).chart (1, (cellOf j_r).angle (ptOf j_r p))) (bRightOf j_r p) (lLeftOf j_r p)).2) := by
            dsimp only [pair, ξOf]; rw [R.tensor_eq, congrFun R.metric_eq p.1]
            exact nativePhysicalPair_smul_freq j₀ (registeredStressCoordinateMetric n)
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (R.normal.row p.1) (fderiv ℝ R.normal.row p.1) _ _ _
          rw [hPsmul]
          ext a' r'
          simp only [phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Complex.real_smul, star_mul', Complex.star_def,
            Complex.conj_ofReal, smul_eq_mul]
          simp only [mul_sub, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
        rw [hGramId]; simpa only [ptOf, bRightOf, lLeftOf, hLs] using hG
      · intro u₁ hu₁ v₁ hv₁
        obtain ⟨u, hu, heq⟩ := hΩsubBall p.2 hp.2
        have hM := hPairMatch p.1 (hObigWin hp.1)
        have hCrossEq : gramCross Z = _ := by
          dsimp only [Z, pair]; rw [R.tensor_eq, congrFun R.metric_eq p.1]; exact hM.2.1
        have hDetEq : gramDet Z = _ := by
          dsimp only [Z, pair]; rw [R.tensor_eq, congrFun R.metric_eq p.1]; exact hM.2.2.1
        rw [hCrossEq, hDetEq]
        have hSub := hSubBallRes j_r p.1 hp.1 u hu u₁ hu₁ v₁ hv₁
        simpa only [heq, hRadEq] using hSub
    have hHX_u_j := hCbkSlow (roomOf j_r) (kOf j_r) (zAncOf j_r) (hzAncOf j_r) (stemOf j_r)
      (fun x hx => hTube j_r x (hObigWin hx)) (LsOf j_r) (α0Of j_r) (LαOf j_r)
      ((hLsNorm j_r).trans (by rw [hRadEq]; exact hScaleGap))
      ((hLαNorm j_r).trans (by rw [hRadEq]; exact hScaleGap))
      (fun q hq => by
        obtain ⟨t_c, htc, hLs, _, _⟩ := hMatch j_r q.2 (hΩinBody q.2 hq.2)
        rw [zero_add, hLs]
        exact ⟨(R.packet.samplingRadius, t_c), ⟨⟨(hRadPos j_r).le, hRadLe j_r⟩, htc⟩, rfl⟩)
      (fun q hq => by
        obtain ⟨_, _, _, hα, _⟩ := hMatch j_r q.2 (hΩinBody q.2 hq.2)
        exact ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩)
    let D_Obig := restrictNormalMeanChartToSiteG site i R.normal O_big opObig hObigDom (closure O_eta) hCompClEta hClEtaBig
    exact room_sheet_homotopy_and_projection (Module.finBasis ℝ (StressCoordinateModel n)) j₀
      (registeredStressCoordinateMetric n) hDimS S_ord Q_ord Q_quad Q_data J_max m_proj N_cut
      χ compactχ smoothχ plateauχ ((n : ℝ) * M_H_mat) c_pd M_ξ M_ll L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E₀
      c_intr c_U B_η B_g B_σ C_hist M_c_box L_q M_room R_pad C_env E_str hc hcIntr hMll hMP0 hMincl0 hChist1
      K_reader R_row₂ hKreader hRrow P₁_dual C₀_seg site i hm hm1 D_Obig R.tensor_eq b d w_big hb1 hdb hbw
      gap hgap hgap1 hRatioGap hPair O O_eta O_big opO opOeta opObig hOOeta hClEtaBig hCompClEta
      Subset.rfl hObigTarget hObigSiteWin hObigConv (fun x _ => congrFun R.metric_eq x) x₀ hx₀ c₀
      hRowJet0 hInvBd ε_cok hε0 hε1 hε2 hCloseCok hPFJ hDFJ hInclFJ hDualSpec hSegSpec α_src hShapeSrc hImm
      R₀ R_B F₀ E₁ hGeoHist hHessHist hGeoHom hHessHom hSynHom Ω_ang K_ang opAng ckAng hKang a_ang haMem
      h ν hh hν η hηSm hη0 hη1 hηOne hηSupp hηJet (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
      hSample_j hOrd_j hHXMem_j hLlNorm_j hIntr_j hUfloor_j
      (by simpa only [zero_add, ptOf, HOf, ξOf, bRightOf, lLeftOf] using hHX_u_j)
      (hHistPrice (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
        (fun q hq => ⟨(hSample_j _ ⟨hq.1, hq.2⟩).2.2.1, (hSample_j _ ⟨hq.1, hq.2⟩).2.2.2.2.1⟩)
        (fun q hq => hHXMem_j _ ⟨hq.1, hq.2⟩)
        (by simpa only [zero_add, ptOf, HOf, ξOf] using hHX_u_j.1.1)
        (by simpa only [zero_add, ptOf, HOf, ξOf] using hHX_u_j.1.2.1)
        (by simpa only [zero_add, ptOf, HOf, ξOf] using hHX_u_j.1.2.2)
        (by simpa only [zero_add, ptOf, bRightOf] using hHX_u_j.2.1)
        (by simpa only [zero_add, ptOf, lLeftOf] using hHX_u_j.2.2))
      (fun fs hLen T hSm hDeg hJet => hHomPrice (HOf j_r) (ξOf j_r) fs hLen T hSm
        (fun q hq => ⟨(hSample_j _ ⟨hq.1, hq.2⟩).2.2.1, (hSample_j _ ⟨hq.1, hq.2⟩).2.2.2.2.1⟩)
        (fun q hq => hHXMem_j _ ⟨hq.1, hq.2⟩)
        (by simpa only [zero_add, ptOf, HOf, ξOf] using hHX_u_j.1.1)
        (by simpa only [zero_add, ptOf, HOf, ξOf] using hHX_u_j.1.2.1)
        hDeg hJet)
      (fun obs cut hobs hcut1 hCutAnn T fs hLen p hp hBallO hDegNorm basisZ hDimZ dual hDualExp hDualJet =>
        hProjPrice obs cut hobs hcut1 hCutAnn (HOf j_r) (ξOf j_r) (bRightOf j_r) (lLeftOf j_r)
          T fs hLen p hp hBallO (hSample_j p (T.subset hp)).2.2.1 (hHXMem_j p (T.subset hp)) hDegNorm
          basisZ hDimZ dual hDualExp hDualJet (hSample_j p (T.subset hp)) (hOrd_j p (T.subset hp))
          (fun u₁ hu₁ v₁ hv₁ => abs_pos.mp (lt_of_lt_of_le hgap ((hUfloor_j p (T.subset hp)).2 u₁ hu₁ v₁ hv₁))))
  choose q_path hqSm hqBox hqSpaceDeriv hqFunit hqZero hqProj hqFreq using hSheetPack
  -- Build `raw_sub` via `room_subBall_raw_and_cone`
  let P_param (j_r : Fin R.packet.count) := NativeMarkSource 96 (cellOf j_r).d × ℝ
  let keyParam (j_r : Fin R.packet.count) (θ : radialMomentBody arity) : P_param j_r :=
    (LsOf j_r (key θ), α0Of j_r + LαOf j_r (key θ))
  have hKeyCont (j_r : Fin R.packet.count) : Continuous (keyParam j_r) := by
    have hkC : Continuous key :=
      continuous_const.add ((angularVector_continuous _ (radialMomentCoordinate_continuous arity)).const_smul ρ_sub)
    exact ((LsOf j_r).continuous.comp hkC).prodMk (continuous_const.add ((LαOf j_r).continuous.comp hkC))
  let colFn (j_r : Fin R.packet.count) (q : P_param j_r × E n) : StrongDual ℝ (StressCoordinateModel n) :=
    let wx := (stemOf j_r, (R.normal.row q.2, fderiv ℝ R.normal.row q.2))
    let px := (wx, (cellOf j_r).sectionPoint wx + q.1.1)
    rawGroundColumn j₀ (registeredStressCoordinateMetric n) (R.normal.frame q.2) (R.normal.row q.2)
      (q.1.2 • (srcOf j_r).chart (1, (cellOf j_r).angle px)) ((cellOf j_r).right px) (q.1.2 • (cellOf j_r).hessian px)
  have hColPack (j_r : Fin R.packet.count) :=
    (hCbkCol (roomOf j_r) (kOf j_r)).2 (zAncOf j_r) (hzAncOf j_r) (stemOf j_r)
      (fun x hx => hTube j_r x (hOinWin hx))
  choose W_j hOpenWj hSubWj hColSm using fun j_r => (hColPack j_r).1
  have hKeyInK (j_r : Fin R.packet.count) (θ : radialMomentBody arity) :
      LsOf j_r (key θ) ∈ (fun p : ℝ × NativeMarkSource 96 (cellOf j_r).d => p.1 • p.2) ''
        (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall (cellOf j_r).d) ∧
      α0Of j_r + LαOf j_r (key θ) ∈ Icc (1 : ℝ) (1 + r / 2) := by
    have hkMem : key θ ∈ K_ang :=
      ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    obtain ⟨t_c, htc, hLs, hα, _⟩ := hMatch j_r (key θ) (hΩinBody (key θ) (hKang hkMem))
    exact ⟨⟨(R.packet.samplingRadius, t_c), ⟨⟨(hRadPos j_r).le, hRadLe j_r⟩, htc⟩, hLs.symm⟩,
      ⟨hα.1, hα.2.trans (add_le_add le_rfl (hRadLe j_r))⟩⟩
  have hColJetRaw (j_r : Fin R.packet.count) (θ : radialMomentBody arity) :
      WeightedJetBound N_raw w_raw O (fun z => colFn j_r (keyParam j_r θ, z)) B_raw_col := by
    have hBig := ((hColPack j_r).2 _ (hKeyInK j_r θ).1 _ (hKeyInK j_r θ).2).2
    refine ⟨hBig.1, fun k' hk' z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w_raw.property.le hwraw k') (norm_nonneg _)).trans
      (hBig.2 k' hk' z hz)
  have hColClose (j_r : Fin R.packet.count) (z : E n) (hz : z ∈ O) (θ₁) (θ₂ : radialMomentBody arity) :
      ‖R.normal.primaryIntegrand z (R.packet.mark j_r z θ₁) - colFn j_r (keyParam j_r θ₂, z)‖ ≤
        3 * C_osc * a_scale := by
    obtain ⟨t₁, ht1, hPrimEq⟩ := hPrim j_r z (hOinWin hz) θ₁
    have hkMem : key θ₂ ∈ K_ang := ⟨(ρ_sub, θ₂), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ₂⟩, rfl⟩
    obtain ⟨t₂, ht2, hLs2, hα2, _⟩ := hMatch j_r (key θ₂) (hΩinBody (key θ₂) (hKang hkMem))
    have hFr2 : ‖R.normal.frame z‖ ≤ 2 := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hFrameJet.2 0 (Nat.zero_le N_raw) z (hOinBig hz)
    have hLip := (hCbkCol (roomOf j_r) (kOf j_r)).1 (zAncOf j_r) (hzAncOf j_r) _ (hTube j_r z (hOinWin hz))
      (hInvEx z (hOinBig hz)) (R.normal.frame z) hFr2
      (R.packet.samplingRadius • t₁) ⟨(R.packet.samplingRadius, t₁), ⟨⟨(hRadPos j_r).le, hRadLe j_r⟩, ht1⟩, rfl⟩
      (LsOf j_r (key θ₂)) (hKeyInK j_r θ₂).1 1 ⟨le_rfl, by linarith only [hr]⟩
      (α0Of j_r + LαOf j_r (key θ₂)) (hKeyInK j_r θ₂).2
    rw [hPrimEq]
    have hDist1 : dist (R.packet.samplingRadius • t₁) (LsOf j_r (key θ₂)) ≤ 2 * a_scale := by
      rw [hLs2, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hRadPos j_r).le, hRadEq]
      have ht1N : ‖t₁‖ ≤ 1 := by simpa only [nativeSamplingUnitBall, mem_closedBall, dist_zero_right] using ht1
      have ht2N : ‖t₂‖ ≤ 1 := by simpa only [nativeSamplingUnitBall, mem_closedBall, dist_zero_right] using ht2
      have hSub : ‖t₁ - t₂‖ ≤ 2 := (norm_sub_le t₁ t₂).trans (by linarith only [ht1N, ht2N])
      exact (mul_le_mul_of_nonneg_left hSub (hRadEq ▸ (hRadPos j_r).le)).trans_eq (by ring)
    have hDist2 : |(1 : ℝ) - (α0Of j_r + LαOf j_r (key θ₂))| ≤ a_scale := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα2.1), hRadEq]
      linarith only [hα2.2, hRadEq]
    exact hLip.trans ((mul_le_mul_of_nonneg_left (add_le_add hDist1 hDist2) hCoscNN).trans_eq (by ring))
  obtain ⟨hRawSm, hRawNormSub, hRawMargSub, hRawJetSub, hRawAnnSub⟩ :=
    room_subBall_raw_and_cone R arity O opO hOinWin N_raw w_raw m₂ slots₂ M₀_raw γ slowFee₂
      m_mass M_mass C_osc B_raw_col hM0nn hγ hmMassPos hMmass1 hRawNorm hRawMargin hRawJet
      hMassBd hOsc1 hOscCone P_param keyParam hKeyCont W_j hOpenWj colFn hColSm
      (fun j_r z hz θ => hSubWj j_r ⟨hKeyInK j_r θ, hz⟩) hColJetRaw hColClose hBrawnn hSlow2nn
  let raw_sub : E n → RoomCfg (StrongDual ℝ (StressCoordinateModel n)) R.packet.count n := fun z =>
    (fun j => ∫ θ : radialMomentBody arity, colFn j (keyParam j θ, z) ∂μ,
     nativeMeanGraphRead R.normal R.packet.graph R.packet.coordinates z)
  -- Connect `normalMeanStressReader R.normal.stress ((raw_sub x).1 j_r)` to `∫ θ, ∫ y, U.fullSlot ... ∂μ`
  let Φ₀_col : Fin R.packet.count → E n → ChartForm (E n) :=
    fun a x => normalMeanStressReader R.normal.stress ((raw_sub x).1 a)
  have hΦ₀Sm (a : Fin R.packet.count) : ContDiffOn ℝ ∞ (Φ₀_col a) O :=
    (normalMeanStressReader R.normal.stress).contDiff.comp_contDiffOn
      ((contDiff_pi.mp contDiff_fst a).contDiffOn.comp hRawSm (mapsTo_univ _ _))
  have hΦ₀Eq (a : Fin R.packet.count) (x : E n) (hx : x ∈ O) (r_i c_j : Fin n) :
      Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
        ∫ θ : radialMomentBody arity,
          (∫ y : E n, U.fullSlot (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j)
            (q_path a 0 (key θ) x, y)) ∂μ := by
    let Ev : StrongDual ℝ (StressCoordinateModel n) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (R.normal.stress.symm
        (symmetricSquareProduct (E n) (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j)))
    have hIntCol : Integrable (fun θ : radialMomentBody arity => colFn a (keyParam a θ, x)) μ := by
      have hCont : Continuous (fun θ : radialMomentBody arity => colFn a (keyParam a θ, x)) :=
        continuous_iff_continuousAt.mpr fun θ =>
          ((hColSm a).contDiffAt ((hOpenWj a).mem_nhds (hSubWj a ⟨hKeyInK a θ, hx⟩))).continuousAt.comp
            (((hKeyCont a).continuousAt).prodMk continuousAt_const)
      exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change Ev (∫ θ : radialMomentBody arity, colFn a (keyParam a θ, x) ∂μ) = _
    rw [← Ev.integral_comp_comm hIntCol]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hkMem : key θ ∈ K_ang := ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    exact (hqZero a x hx (key θ) hkMem r_i c_j).symm
  have hContSpec := hContTr q_path hqSm (fun a s hs p x => (hqBox a s hs p x).1)
    (fun a s hs θ k' _ hk2 x => (hqSpaceDeriv a s hs (key θ) ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩).1.2 k' hk2 x (mem_univ x))
    (fun a s hs θ => (hqSpaceDeriv a s hs (key θ) ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩).2)
    Φ₀_col hΦ₀Sm hΦ₀Eq
  have hFreqMatch (a : Fin R.packet.count) (θ t_sub : radialMomentBody arity)
      (htSub : t_sub.val = t₀ + ρ_sub • θ.val) (z : E n) (hz : z ∈ O) :
      (U.mark (q_path a 1 (key θ) z)).frequency =
        (R.packet.original a).frequency
          (z, (R.packet.original a).offset z +
            R.packet.samplingRadius •
              (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val) := by
    have hkMem : key θ ∈ K_ang := ⟨(ρ_sub, θ), ⟨⟨hρPos.le, le_rfl⟩, mem_univ θ⟩, rfl⟩
    have h1 := hqFreq a z hz (key θ) hkMem
    obtain ⟨_, _, _, _, hMatchZ⟩ := hMatch a (key θ) (hΩinBody (key θ) (hKang hkMem))
    have h2 := (hMatchZ z (hOinWin hz)).2.2.2
    have hθEq : (R.packet.key a (radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub)).val =
        castMarkSource (congrFun hShape a).symm ((e_ang (key θ)) a) := by
      rw [hKeyEq θ, ← htSub]
      have hCoord := radialMomentCommonRead_coordinate R.packet.sheet R.packet.arity arity hShape t_sub a
      change ((radialMomentCommonRead R.packet.sheet R.packet.arity arity hShape t_sub).val a) = _
      rw [hCoord]
      generalize hja : (congrFun hShape a).symm = hj
      cases hj; rfl
    rw [h1, h2, hθEq]
  exact ⟨raw_sub, q_path, hRawSm, hRawNormSub, hRawMargSub, hRawJetSub, hRawAnnSub,
    hqSm, hqBox, hqFunit,
    fun obs cut hobs hcut1 hCutAnn a p hp z hz hBallO target window =>
      hqProj a obs cut hobs hcut1 hCutAnn p hp z hz hBallO target window,
    hContSpec, hFreqMatch⟩

end TraceRoomTransportPack

#print axioms globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen
#print axioms room_sheet_homotopy_and_projection
#print axioms room_subBall_transport_pack_of_trace

end CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

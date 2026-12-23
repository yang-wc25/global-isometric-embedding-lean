import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets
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
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite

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

private lemma fullSlot_zero_eq_of_len {n k : ℕ} {M τ Z : Type*} {S : Type}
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
theorem globalNativeTaylorMark_zero_fullSlot_integral_eq_fixedLen {n k : ℕ} {M τ Z : Type*} {S : Type}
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

private lemma polynomialMarkSmooth_reindex_len
    {n S_ord Q_ord cap len : ℕ} {P₀ : Type*}
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    {K Ω : Set P₀} (T : NativeMaterialBuffer K Ω)
    (hLen : len = S_ord + 1)
    (rowsFs : (Fin len × Fin 3) → Fin (criticalDim n) → P₀ × E n → MvPolynomial (Fin n) ℂ)
    (rowsU : (Fin (S_ord + 1) × Fin 3) → Fin (criticalDim n) → P₀ × E n → MvPolynomial (Fin n) ℂ)
    (z : P₀ → E n) (buf weight : P₀ → ℝ)
    (ξ : P₀ → StrongDual ℝ (E n)) (H : P₀ → Matrix (Fin n) (Fin n) ℂ)
    (gradeFs : (Fin len × Fin 3) → ℕ) (gradeU : (Fin (S_ord + 1) × Fin 3) → ℕ)
    (hRowEq : ∀ (v : Fin len × Fin 3) (a : Fin (criticalDim n)),
      rowsU (((finCongr hLen).prodCongr (Equiv.refl (Fin 3))) v) a = rowsFs v a)
    (hGradeEq : ∀ v : Fin len × Fin 3,
      gradeU (((finCongr hLen).prodCongr (Equiv.refl (Fin 3))) v) = gradeFs v)
    (hSm : PolynomialMarkSmooth (globalNativeTaylorMark Q_ord cap T rowsFs z gradeFs buf weight ξ H)) :
    PolynomialMarkSmooth (globalNativeTaylorMark Q_ord cap T rowsU z gradeU buf weight ξ H) := by
  let Ufs := Fin len × Fin 3
  let Uidx := Fin (S_ord + 1) × Fin 3
  let eU : Ufs ≃ Uidx := (finCongr hLen).prodCongr (Equiv.refl (Fin 3))
  have hRowsFun : rowsFs = fun v a => rowsU (eU v) a :=
    funext fun v => funext fun a => (hRowEq v a).symm
  subst hRowsFun
  let eSlot : NativeFrozenSlot Ufs n cap Q_ord ≃ NativeFrozenSlot Uidx n cap Q_ord :=
    (eU.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)
  let eFin : Fin (Fintype.card (NativeFrozenSlot Ufs n cap Q_ord)) ≃
      Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord)) :=
    (Fintype.equivFin _).symm.trans (eSlot.trans (Fintype.equivFin _))
  have hSlotSymm (u : Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))) :
      (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u =
        let v := (Fintype.equivFin (NativeFrozenSlot Ufs n cap Q_ord)).symm (eFin.symm u)
        ((eU v.1.1, v.1.2), v.2) := by
    have h : eSlot ((Fintype.equivFin (NativeFrozenSlot Ufs n cap Q_ord)).symm (eFin.symm u)) =
        (Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u := by
      dsimp only [eFin]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact h.symm
  refine ⟨hSm.width, hSm.weight, hSm.frequency, hSm.damping, hSm.chirp, fun u => ?_, fun u => ?_⟩
  · have hEq :
        (fun p => (globalNativeTaylorMark Q_ord cap T rowsU z gradeU buf weight ξ H p).realCoeff u) =
        (fun p => (globalNativeTaylorMark Q_ord cap T (fun v a => rowsU (eU v) a) z gradeFs buf weight ξ H p).realCoeff
          (eFin.symm u)) := by
      funext p
      let v := (Fintype.equivFin (NativeFrozenSlot Ufs n cap Q_ord)).symm (eFin.symm u)
      change p.1 ^ (gradeU ((Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u).1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead false (nativeTaylorCoefficient Q_ord cap rowsU z m'
              ((Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u) a)) : E (criticalDim n))) p.2 =
        p.1 ^ (gradeFs v.1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead false (nativeTaylorCoefficient Q_ord cap (fun w a => rowsU (eU w) a) z m' v a)) :
              E (criticalDim n))) p.2
      rw [hSlotSymm u, hGradeEq v.1.1]
      rfl
    rw [hEq]
    exact hSm.realCoeff (eFin.symm u)
  · have hEq :
        (fun p => (globalNativeTaylorMark Q_ord cap T rowsU z gradeU buf weight ξ H p).imagCoeff u) =
        (fun p => (globalNativeTaylorMark Q_ord cap T (fun v a => rowsU (eU v) a) z gradeFs buf weight ξ H p).imagCoeff
          (eFin.symm u)) := by
      funext p
      let v := (Fintype.equivFin (NativeFrozenSlot Ufs n cap Q_ord)).symm (eFin.symm u)
      change p.1 ^ (gradeU ((Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u).1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead true (nativeTaylorCoefficient Q_ord cap rowsU z m'
              ((Fintype.equivFin (NativeFrozenSlot Uidx n cap Q_ord)).symm u) a)) : E (criticalDim n))) p.2 =
        p.1 ^ (gradeFs v.1.1) •
          T.extend (fun m' => (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead true (nativeTaylorCoefficient Q_ord cap (fun w a => rowsU (eU w) a) z m' v a)) :
              E (criticalDim n))) p.2
      rw [hSlotSymm u, hGradeEq v.1.1]
      rfl
    rw [hEq]
    exact hSm.imagCoeff (eFin.symm u)

private lemma roomSourceFlatMark_eq_globalNativeTaylorMark
    {n k : ℕ} {M S τ «ι» P₀ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (S_ord Q_ord : ℕ) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    («D» : NormalMeanChart S k site.G (site.chart i) site.slope)
    {K Ω : Set P₀} (T : NativeMaterialBuffer K Ω)
    (H : P₀ → Matrix (Fin n) (Fin n) ℂ) (ξ : P₀ → StrongDual ℝ (E n))
    (fs : List (P₀ → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
    (z : P₀ → E n) (buf weight : P₀ → ℝ) (p : P₀) (b d : Pos) :
    roomSourceFlatMark basis j S_ord Q_ord site i «D» T H ξ fs hLen z buf weight p b d =
    polynomialMarkToParam (flattenPolynomialMark
      (nativeSlotGrade (n := n) (n * (3 * S_ord + 1)) Q_ord (fun u : Fin (S_ord + 1) × Fin 3 => u.2.val))
      (globalNativeTaylorMark Q_ord (n * (3 * S_ord + 1)) T
        (fun (u : Fin (S_ord + 1) × Fin 3) a =>
          markedReceiverRow basis j site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
            (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩)
            (3 * S_ord) a u.2)
        z (fun u : Fin (S_ord + 1) × Fin 3 => S_ord - u.1.val) buf weight ξ H ((d : ℝ) / (b : ℝ), p))) := by
  have hGeq : roomSourceG site i = site.G ∘ ((site.chart i).symm : E n → M) := funext fun _ => rfl
  dsimp only [roomSourceFlatMark]
  rw [hGeq]

set_option maxHeartbeats 800000 in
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
      ∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
        (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord →
        ∀ (T : NativeMaterialBuffer (closure O_eta ×ˢ K_ang) (O_big ×ˢ Ω_ang))
          (fs : List (E n × Ang → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (p : E n × Ang) (hp : p ∈ closure O_eta ×ˢ K_ang),
          closedBall p.1 ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
          (∀ u : Fin fs.length, ∀ l : Fin n,
            ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧
            polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
          ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row p.1).ker)
            (hDim : Module.finrank ℝ («D».row p.1).ker = n)
            (dual : Fin n → E n → StrongDual ℝ S)
            (hDualExp : ∀ y ∈ O_big, ∀ t : S,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t) =
                ∑ a, dual a y t • materialKernelRows «D» p.1 basisZ y a)
            (hDualJet : ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : S, ForcingJet m_proj obs O_big {x} (fun y => dual a y t) (‖t‖ * hP1_dual)),
          fs.map (fun f => f p) = normalizeHistory (b : ℂ)
            (roomSourceVs hc site i «D» S_ord (H p) (ξ p) p.1
              (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem p ⟨hClEtaBig hp.1, hKang hp.2⟩) basisZ
              (bRight p) (lLeft p) (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩)) →
          (∀ x ∈ O_big,
            (roomSourceTw hc site i «D» (H p) (ξ p) p.1
              (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem p ⟨hClEtaBig hp.1, hKang hp.2⟩) basisZ).Segment m_proj S_ord 1
              (compactHessCoframe hc (H p) (ξ p) (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem p ⟨hClEtaBig hp.1, hKang hp.2⟩) p.1)
              (primaryNormalized 1
                (compactHessCoframe hc (H p) (ξ p) (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem p ⟨hClEtaBig hp.1, hKang hp.2⟩) p.1) d
                (compactHessCoframe hc (H p) (ξ p) (hSample p ⟨hClEtaBig hp.1, hKang hp.2⟩).2.2.1 (hHXMem p ⟨hClEtaBig hp.1, hKang hp.2⟩) x))
              d b C₀_seg) →
          ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × (E n × Ang)) n,
            A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
              (fun (u : Fin fs.length × Fin 3) a =>
                markedReceiverRow full j₀ site.slope (roomSourceG site i) «D».frame
                  (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * S_ord) a u.2)
              Prod.fst (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1)
              (fun _ => (b : ℝ)) (fun _ => 1) ξ H →
            A.cutoff = χ → A.coordinate = frozenCoordinate →
            A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
            A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
          ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ (site.chart i).target,
          ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ site.window i,
          ∃ B_outer : FixedGaussianMaterial site,
            B_outer.source = i ∧ B_outer.center = p.1 ∧ B_outer.width = d ∧
            B_outer.frequency =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark full j₀ S_ord Q_ord site i «D» T H ξ fs hLen Prod.fst
                  (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                p.1 d cut target window).frequency ∧
            B_outer.cutoff =
              ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                (roomSourceFlatMark full j₀ S_ord Q_ord site i «D» T H ξ fs hLen Prod.fst
                  (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                p.1 d cut target window).cutoff ∧
            (∀ x ∈ B_outer.body, ∀ u v : E n,
              ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
                ForcingJet m_proj obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                  (((B_outer.width : ℝ) ^ 2 *
                    ((B_outer.width : ℝ) / ((b : ℝ) / (1 + gap⁻¹))) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
            (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.realShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark full j₀ S_ord Q_ord site i «D» T H ξ fs hLen Prod.fst
                      (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                    p.1 d cut target window).realShape w)
                (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
              ForcingJet N ⟨1, one_pos⟩ univ {y}
                (fun w => GaussianPrimary.envelope w • B_outer.imagShape w - GaussianPrimary.envelope w •
                  ((roomSourceMenu S_ord Q_ord M_H c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site i
                    (roomSourceFlatMark full j₀ S_ord Q_ord site i «D» T H ξ fs hLen Prod.fst
                      (fun _ => (b : ℝ)) (fun _ => 1) p b d)
                    p.1 d cut target window).imagShape w)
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
  subst hDj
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
  have hInvCancel (p : E n × Ang) : (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) = p :=
    Prod.ext (by
      change c₀ + (b : ℝ) • ((b : ℝ)⁻¹ • (p.1 - c₀)) = p.1
      rw [smul_smul, mul_inv_cancel₀ b.property.ne', one_smul, add_sub_cancel]) rfl
  -- Smoothness of `(H, ξ, bRight, lLeft)` on `O_big ×ˢ Ω_ang` from `hHX_u` via `invAff`
  have sH (r c : Fin n) : ContDiffOn ℝ ∞ (fun p : E n × Ang => H p r c) (O_big ×ˢ Ω_ang) := by
    let pr : HessVec n × StrongDual ℝ (E n) →L[ℝ] ℂ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (r, c) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (HessVec n) (StrongDual ℝ (E n)))
    exact (pr.contDiff.comp_contDiffOn (hHX_u.1.1.comp hInvAffSm.contDiffOn hInvMaps)).congr fun p _ => by
      change H p r c = H (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) r c
      rw [hInvCancel p]
  have sξ : ContDiffOn ℝ ∞ ξ (O_big ×ˢ Ω_ang) :=
    ((ContinuousLinearMap.snd ℝ (HessVec n) (StrongDual ℝ (E n))).contDiff.comp_contDiffOn
      (hHX_u.1.1.comp hInvAffSm.contDiffOn hInvMaps)).congr fun p _ => by
        change ξ p = ξ (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2)
        rw [hInvCancel p]
  have sb (a : Fin 2) : ContDiffOn ℝ ∞ (fun p : E n × Ang => bRight p a) (O_big ×ˢ Ω_ang) :=
    ((hHX_u.2.1 a).1.comp hInvAffSm.contDiffOn hInvMaps).congr fun p _ => by
      change bRight p a = bRight (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) a
      rw [hInvCancel p]
  have sl (a : Fin 2) : ContDiffOn ℝ ∞ (fun p : E n × Ang => lLeft p a) (O_big ×ˢ Ω_ang) :=
    ((hHX_u.2.2 a).1.comp hInvAffSm.contDiffOn hInvMaps).congr fun p _ => by
      change lLeft p a = lLeft (c₀ + (b : ℝ) • (invAff p).1, (invAff p).2) a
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
    markedReceiverRow full «D».stress site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get ⟨u.1.val, by rw [hFsLen]; exact u.1.isLt⟩) D₀ a u.2
  let gradeU := fun u : Uidx => S_ord - u.1.val
  let shiftU := fun u : Uidx => u.2.val
  have hMarkSmU : PolynomialMarkSmooth
      (globalNativeTaylorMark Q_ord cap T rowsU Prod.fst gradeU (fun _ => (b : ℝ)) (fun _ => 1) ξ H) := by
    have hAs : PolynomialMarkSmooth A.mark := A.smoothMark
    rw [hAmark] at hAs
    exact polynomialMarkSmooth_reindex_len T hFsLen
      (fun (u : Fin fs.length × Fin 3) a =>
        markedReceiverRow full «D».stress site.slope (site.G ∘ ((site.chart i).symm : E n → M)) «D».frame
          (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) D₀ a u.2)
      rowsU Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) ξ H
      (fun u => positiveGrade fs u.1) gradeU
      (fun v a => by dsimp only [rowsU, Equiv.prodCongr_apply, finCongr_apply, Equiv.refl_apply]; rfl)
      (fun v => by
        have hLen : fs.length = S_ord + 1 := hFsLen
        change S_ord - v.1.val = fs.length - 1 - v.1.val
        omega)
      hAs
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
      simpa only [rowsU, gradeU] using hIntEq
    rw [hIntEq', mul_one]
    have hRawEq := rawGroundColumn_eq_primaryIntegrand «D» met z (hMetEq z hzBig) (ξ (z, p)) (bRight (z, p)) (H (z, p))
    change «D».primaryIntegrand z _ («D».stress.symm (symmetricSquareProduct (E n) (eb r_i) (eb c_j))) =
      (rawGroundColumn «D».stress met («D».frame z) («D».row z) (ξ (z, p)) (bRight (z, p)) (H (z, p)))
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
      basisZ hDimZ dual hDualExp (hDualJetW obs hObsLeW) hSameZ hSegZ A hAmark
      hAcut hAcoord hAgrade hApow target window
    have hFlatEq : roomSourceFlatMark full «D».stress S_ord Q_ord site i «D» T H ξ fs hFsLen Prod.fst
        (fun _ => (b : ℝ)) (fun _ => 1) (z, p) b d = q_path 1 p z :=
      (roomSourceFlatMark_eq_globalNativeTaylorMark full «D».stress S_ord Q_ord site i «D» T H ξ
        fs hFsLen Prod.fst (fun _ => (b : ℝ)) (fun _ => 1) (z, p) b d).trans hq1.symm
    rw [hFlatEq] at hProjOut
    exact hProjOut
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


end CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

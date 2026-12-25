import CriticalEmbedding.Feedback.Neon2MainBandExecution
import CriticalEmbedding.Feedback.Neon2MainRoomTransportPack

/-!
# Low-Dependency Room-Price Adapters for `Neon2MainBandRoomPack` (`Neon2MainBandRoomPackHelpers`)

Extracts the 4 uniform-to-room price instantiations (`hHistPrice`, `hHomPrice`, `hProjPrice`,
`hContTr`) and the 11-conjunct room-pack output adapter completely out of `cbk`/`bank`/`E₀`/`trace`
context, with explicit target types matching `room_subBall_transport_pack_of_trace` and no
conflicting `local instance 2300/2400` norm overrides.
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace Pointwise
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainBandExecution

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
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

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev brpReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2200] brpReaderNorm

abbrev brpOmegaU {n : ℕ} {Ang : Type*} (b : {s : ℝ // 0 < s}) (c₀ : E n)
    (O_big : Set (E n)) (Ω_ang : Set Ang) : Set (E n × Ang) :=
  {q | c₀ + (b : ℝ) • q.1 ∈ O_big ∧ q.2 ∈ Ω_ang}

abbrev brpC0 {n : ℕ} (r_step : {s : ℝ // 0 < s}) (center : E n) : E n :=
  physicalLatticeSite (r_step : ℝ) (fun j => ⌊-(center j / (r_step : ℝ))⌋)

abbrev brpBall72 {n : ℕ} (w : {s : ℝ // 0 < s}) (center : E n) : Set (E n) :=
  ball center ((7 / 2 : ℝ) * (w : ℝ))

section Helpers

universe uM uL

/-- Helper 1: Instantiates `hUnifHist` for a single room chart `R.normal` into the exact
`hHistPrice` type consumed by `room_subBall_transport_pack_of_trace`. -/
lemma brp_histPrice_of_uniform
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    {idx : L} {a_scale : ℝ} {xm : M} {Host : Type}
    {laws : Host → ∀ k, Measure (NativeMarkSource 96 k)} {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site idx j₀ (registeredStressCoordinateMetric n)
      laws bodies a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (D_ang_max : ℕ) (hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_ang_max)
    (w w_big : Pos) (hw1 : (w : ℝ) ≤ 1) (hwwbig : (w : ℝ) ≤ (w_big : ℝ))
    (S_ord Q_data : ℕ)
    (M_H_mat c_pd M_ξ L_hx L_slow c_intr c_U cG G₀ H₀ B_row I_row M_P M_dP M_incl C_hist C_ratio gap : ℝ)
    (hgap : 0 < gap) (hgap1 : gap ≤ 1) (hRatioGap : (w : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
    (O_eta O_big : Set (E n)) (opObig : IsOpen O_big)
    (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigWin : O_big ⊆ R.packet.window)
    (x₀ : E n) (hx₀ : x₀ ∈ O_eta) (c₀ : E n)
    (t₀ : radialMomentBody arity) (c_sub_min : ℝ)
    (hΩangOpen : IsOpen (rtpOmegaAng arity t₀ c_sub_min))
    (ε_cok : ℝ) (hε1 : ε_cok < 1)
    (hCloseCok : ∀ z ∈ O_big, ‖R.normal.row z - R.normal.row x₀‖ *
      ‖metricRowRightInverse (R.normal.metric x₀) (R.normal.row x₀)‖ ≤ ε_cok)
    (hGeoHist : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart idx).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
      O_big O_big w w (S_ord + 2 + Q_data) cG G₀
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1)
    (hHessHist : ForcingJet (S_ord + 2 + Q_data) w O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart idx).symm : E n → M))) H₀)
    (hPFJ_hist : ForcingJet (S_ord + 2 + Q_data) w_big O_big O_big
      (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row y)) M_P)
    (hDFJ_hist : ForcingJet (S_ord + 2 + Q_data) w_big O_big O_big
      (fderiv ℝ (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (R.normal.row y))) M_dP)
    (hInclHist : ForcingJet Q_data w_big O_big O_big
      (purchasedGlobalKernelGraph
        (restrictNormalMeanChartToSiteG site idx R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
          (closure O_eta) hCompClEta hClEtaBig)
        x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))).inclusion M_incl)
    (hUnifHist :
      let D₀ := 3 * S_ord
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ},
          0 < μ → μ ≤ 1 →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F e μ), «D».stress = j₀ →
          ∀ (met : StressCoordinateModel n ≃L[ℝ] StrongDual ℝ (StressCoordinateModel n))
            (O_big' : Set (E n)) (opObig' : IsOpen O_big') (hObigSub' : O_big' ⊆ «D».domain),
            (∀ x ∈ O_big', «D».metric x = met) →
          ∀ (x₀' : E n) (hx₀' : x₀' ∈ O_big')
            (hSmall : ∀ z ∈ O_big', ‖«D».row z - «D».row x₀'‖ * ‖metricRowRightInverse («D».metric x₀') («D».row x₀')‖ < 1)
            (basK : Module.Basis (Fin n) ℝ («D».row x₀').ker),
            (∀ a : Fin n, ‖(basK a : StressCoordinateModel n)‖ = 1) →
            (∀ a : Fin n, ‖(basK.coord a).toContinuousLinearMap‖ ≤ 1) →
          ∀ (b w_big' : Pos), (b : ℝ) ≤ 1 → (b : ℝ) ≤ (w_big' : ℝ) →
          ∀ (gap' : ℝ), 0 < gap' → gap' ≤ 1 → (b : ℝ) / (w_big' : ℝ) ≤ C_ratio * gap' →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            let «G» := F ∘ (e.symm : E n → M)
            let graph := purchasedGlobalKernelGraph «D» x₀' O_big' opObig' hx₀' hObigSub' hSmall
            PhysicalSourceRowGeometry j₀ μ «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O_big' O_big' b b (S_ord + 2 + Q_data) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (S_ord + 2 + Q_data) b O_big' O_big' (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big' O_big' (fun y => metricKernelProjection met («D».row y)) M_P →
            ForcingJet (S_ord + 2 + Q_data) w_big' O_big' O_big' (fderiv ℝ (fun y => metricKernelProjection met («D».row y))) M_dP →
            ForcingJet Q_data w_big' O_big' O_big' graph.inclusion M_incl →
            ∀ (c₀' : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin d_ang))), IsOpen Ω_u →
              MapsTo (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => c₀' + (b : ℝ) • q.1) Ω_u O_big' →
              ∀ (H : E n × EuclideanSpace ℝ (Fin d_ang) → Matrix (Fin n) (Fin n) ℂ)
                (ξ : E n × EuclideanSpace ℝ (Fin d_ang) → StrongDual ℝ (E n))
                (bRight : E n × EuclideanSpace ℝ (Fin d_ang) → Fin 2 → StrongDual ℝ (E n))
                (lLeft : E n × EuclideanSpace ℝ (Fin d_ang) → Fin 2 → StressCoordinateModel n),
              (∀ q ∈ Ω_u, (H (c₀' + (b : ℝ) • q.1, q.2)).transpose = H (c₀' + (b : ℝ) • q.1, q.2) ∧
                (phaseImaginaryWeight (H (c₀' + (b : ℝ) • q.1, q.2))).PosDef) →
              (∀ q ∈ Ω_u, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀' + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
              ContDiffOn ℝ ∞ (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                ξ (c₀' + (b : ℝ) • q.1, q.2))) Ω_u →
              JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × EuclideanSpace ℝ (Fin d_ang) =>
                (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
                 ξ (c₀' + (b : ℝ) • q.1, q.2))) L_hx →
              (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                ‖iteratedFDeriv ℝ r' (fun q' : E n × EuclideanSpace ℝ (Fin d_ang) =>
                  (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q'.1, q'.2) rc.1 rc.2),
                   ξ (c₀' + (b : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => bRight (c₀' + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => bRight (c₀' + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × EuclideanSpace ℝ (Fin d_ang) => bRight (c₀' + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => lLeft (c₀' + (b : ℝ) • q.1, q.2) a) Ω_u ∧
                JetBudget Q_data oneWidth Ω_u Ω_u (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => lLeft (c₀' + (b : ℝ) • q.1, q.2) a) L_hx ∧
                ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ Ω_u,
                  ‖iteratedFDeriv ℝ r' (fun q' : E n × EuclideanSpace ℝ (Fin d_ang) => lLeft (c₀' + (b : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap') →
              ‖graph.coordinates‖ ≤ M_P →
              let rows := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => nativeGraphRows «D» graph basK p.1
              let car := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => physicalKernelSymbol «D».stress (rows p) (ξ p)
              let con := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => physicalConnectionMatrix «D».stress «G» (rows p)
              let dir := fun (p : E n × EuclideanSpace ℝ (Fin d_ang)) l => physicalKernelSymbol «D».stress (rows p)
                (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
              let Lm : E n × EuclideanSpace ℝ (Fin d_ang) → Matrix (Fin 2) (Fin n) ℂ := fun p r' a => (nativeGraphLeft «D» graph basK (lLeft p) r' a : ℂ)
              let Bm := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => nativeRightColumn (bRight p)
              let Ucol := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => nativeProjectedColumn (H p) p.1 (dir p) (Lm p) (Bm p)
              let R_inv := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => canonicalCarrierRightInverse (Complex.I • car p p.1) (Lm p)
              let Qop := fun p : E n × EuclideanSpace ℝ (Fin d_ang) => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (b : ℂ)
              (∀ q ∈ Ω_u, ∀ v : EuclideanSpace ℂ (Fin n),
                (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                  carrierCokernelGram (Complex.I • car (c₀' + (b : ℝ) • q.1, q.2) (c₀' + (b : ℝ) • q.1))
                    (Lm (c₀' + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, (twoColumnGram (Ucol (c₀' + (b : ℝ) • q.1, q.2))).PosDef ∧
                ∀ v : EuclideanSpace ℂ (Fin 2),
                  c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
                    twoColumnGram (Ucol (c₀' + (b : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
              (∀ q ∈ Ω_u, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
                gap' ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (Ucol (c₀' + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀' + (b : ℝ) • q.1, q.2))) +
                  ((v : ℝ) + 1) * spectralMinus (gramCross (Ucol (c₀' + (b : ℝ) • q.1, q.2)))
                    (gramDet (Ucol (c₀' + (b : ℝ) • q.1, q.2)))|) →
              let fs := materialCoefficients Qop R_inv Lm Bm 1 Ucol (fun _ => (b : ℂ)) S_ord
              (∀ q ∈ Ω_u, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀' + (b : ℝ) • q.1, q.2) l).totalDegree ≤ D₀) ∧
              ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
                JetBudget Q_data oneWidth Ω_u Ω_u
                  (fun q : E n × EuclideanSpace ℝ (Fin d_ang) =>
                    polyCutVec D₀ ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                      (c₀' + (b : ℝ) • q.1, q.2) l))
                  (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val))) :
    ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ)
      (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
      (bRight : E n × rtpAng arity → Fin 2 → StrongDual ℝ (E n))
      (lLeft : E n × rtpAng arity → Fin 2 → StressCoordinateModel n),
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, (H (c₀ + (w : ℝ) • q.1, q.2)).transpose = H (c₀ + (w : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (w : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (w : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (w : ℝ) • q.1, q.2))) (rtpOmegaU arity t₀ c_sub_min w O_big c₀) →
      JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀)
        (fun q : E n × rtpAng arity =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
           ξ (c₀ + (w : ℝ) • q.1, q.2))) L_hx →
      (∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀,
        ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity =>
          (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q'.1, q'.2) rc.1 rc.2),
           ξ (c₀ + (w : ℝ) • q'.1, q'.2))) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => bRight (c₀ + (w : ℝ) • q.1, q.2) a) (rtpOmegaU arity t₀ c_sub_min w O_big c₀) ∧
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀)
          (fun q : E n × rtpAng arity => bRight (c₀ + (w : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity => bRight (c₀ + (w : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity => lLeft (c₀ + (w : ℝ) • q.1, q.2) a) (rtpOmegaU arity t₀ c_sub_min w O_big c₀) ∧
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀)
          (fun q : E n × rtpAng arity => lLeft (c₀ + (w : ℝ) • q.1, q.2) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_data → ∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀,
          ‖iteratedFDeriv ℝ r' (fun q' : E n × rtpAng arity => lLeft (c₀ + (w : ℝ) • q'.1, q'.2) a) q‖ ≤ L_slow * gap) →
      let D_Obig := restrictNormalMeanChartToSiteG site idx R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
        (closure O_eta) hCompClEta hClEtaBig
      let graph := purchasedGlobalKernelGraph D_Obig x₀ O_big opObig (hClEtaBig (subset_closure hx₀)) Subset.rfl
        (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
      ∀ (basis : Module.Basis (Fin n) ℝ (R.normal.row x₀).ker),
        (∀ a : Fin n, ‖(basis a : StressCoordinateModel n)‖ = 1) →
        (∀ a : Fin n, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 1) →
        ‖graph.coordinates‖ ≤ M_P →
        let rows := fun p : E n × rtpAng arity => nativeGraphRows D_Obig graph basis p.1
        let car := fun p : E n × rtpAng arity => physicalKernelSymbol R.normal.stress (rows p) (ξ p)
        let con := fun p : E n × rtpAng arity => physicalConnectionMatrix R.normal.stress (site.G ∘ ((site.chart idx).symm : E n → M)) (rows p)
        let dir := fun (p : E n × rtpAng arity) l => physicalKernelSymbol R.normal.stress (rows p)
          (InnerProductSpace.toDual ℝ (E n) (EuclideanSpace.basisFun (Fin n) ℝ l))
        let L : E n × rtpAng arity → Matrix (Fin 2) (Fin n) ℂ := fun p r a => (nativeGraphLeft D_Obig graph basis (lLeft p) r a : ℂ)
        let B := fun p : E n × rtpAng arity => nativeRightColumn (bRight p)
        let U := fun p : E n × rtpAng arity => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
        let R_inv := fun p : E n × rtpAng arity => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
        let Qop := fun p : E n × rtpAng arity => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (w : ℂ)
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, ∀ v : EuclideanSpace ℂ (Fin n),
          (c_intr / 4) * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
            carrierCokernelGram (Complex.I • car (c₀ + (w : ℝ) • q.1, q.2) (c₀ + (w : ℝ) • q.1))
              (L (c₀ + (w : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, (twoColumnGram (U (c₀ + (w : ℝ) • q.1, q.2))).PosDef ∧
          ∀ v : EuclideanSpace ℂ (Fin 2),
            c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ
              twoColumnGram (U (c₀ + (w : ℝ) • q.1, q.2)) *ᵥ (fun l => v l)).re) →
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, ∀ u ≤ 3 * S_ord + n, ∀ v ≤ 3 * S_ord + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (U (c₀ + (w : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (w : ℝ) • q.1, q.2))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (U (c₀ + (w : ℝ) • q.1, q.2)))
              (gramDet (U (c₀ + (w : ℝ) • q.1, q.2)))|) →
        let fs := materialCoefficients Qop R_inv L B 1 U (fun _ => (w : ℂ)) S_ord
        (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩) (c₀ + (w : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) ∧
        ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
          JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀)
            (fun q : E n × rtpAng arity =>
              polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [materialCoefficients_length]; exact t.isLt⟩)
                (c₀ + (w : ℝ) • q.1, q.2) l))
            (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val)) := by
  intro H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL D_Obig graph basK hBasN hCoordN hCoordMP
  have hΩuOpen : IsOpen (rtpOmegaU arity t₀ c_sub_min w O_big c₀) :=
    (opObig.preimage
      (show Continuous (fun q : E n × rtpAng arity => c₀ + (w : ℝ) • q.1) from
        continuous_const.add (continuous_fst.const_smul (w : ℝ)))).inter
      (hΩangOpen.preimage continuous_snd)
  exact hUnifHist (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe hm hm1 D_Obig R.tensor_eq
    (registeredStressCoordinateMetric n) O_big opObig Subset.rfl (fun x _ => congrFun R.metric_eq x)
    x₀ (hClEtaBig (subset_closure hx₀))
    (fun z hz => (hCloseCok z hz).trans_lt (by linarith only [hε1]))
    basK hBasN hCoordN w w_big hw1 hwwbig gap hgap hgap1 hRatioGap
    ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
    hGeoHist hHessHist hPFJ_hist hDFJ_hist hInclHist
    c₀ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) hΩuOpen (fun _ hq => hq.1)
    H ξ bRight lLeft hSP hHX hHXSm hHXJet hHXSlow hbR hlL hCoordMP

/-- Helper 2: Instantiates `hUnifHom` for a single room into the exact `hHomPrice` type. -/
lemma brp_homPrice_of_uniform
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    {idx : L} {a_scale : ℝ} {xm : M} {Host : Type}
    {laws : Host → ∀ k, Measure (NativeMarkSource 96 k)} {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site idx j₀ (registeredStressCoordinateMetric n)
      laws bodies a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (D_ang_max : ℕ) (hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_ang_max)
    (w d : Pos) (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ))
    (K J_neu S_ord Q_ord Q_quad Q_data : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (M_H_mat c_pd M_ξ M_c_box : ℝ) (hc : 0 < c_pd)
    (L_hx cG G₀ H₀ E_syn B_η B_g B_row I_row C_hist L_q M_room_1 B_σ_cap gap ν : ℝ)
    (hgap : 0 < gap) (hPair : ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (hν : 0 ≤ ν) (hBσCap0 : 0 ≤ B_σ_cap)
    (O O_eta O_big : Set (E n)) (opO : IsOpen O) (opOeta : IsOpen O_eta) (opObig : IsOpen O_big)
    (hOOeta : O ⊆ O_eta) (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (x₀ : E n) (hx₀ : x₀ ∈ O_eta) (c₀ : E n)
    (t₀ : radialMomentBody arity) (c_sub_min ρ_sub : ℝ)
    (hΩangOpen : IsOpen (rtpOmegaAng arity t₀ c_sub_min))
    (hKangComp : IsCompact (rtpKAng arity t₀ ρ_sub))
    (hKangSub : rtpKAng arity t₀ ρ_sub ⊆ rtpOmegaAng arity t₀ c_sub_min)
    (haMem : (radialMomentCoordEquiv arity).symm t₀ ∈ rtpKAng arity t₀ ρ_sub)
    (η_room : E n → ℝ)
    (hEta1 : ContDiff ℝ ∞ η_room) (hEta2 : ∀ x, 0 ≤ η_room x) (hEta3 : ∀ x, η_room x ≤ 1)
    (hEta4 : ∀ x ∈ O, η_room x = 1) (hEta5 : tsupport η_room ⊆ O_eta)
    (hEta6 : WeightedJetBound (J_neu + K + 2) w univ η_room B_η)
    (hGeoHom : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart idx).symm : E n → M))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
      O_big O_big w w (Q_ord + Q_data) cG G₀
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1)
    (hHessHom : ForcingJet (Q_ord + Q_data) w O_big O_big
      (ShapeResponse.rawHessian (site.G ∘ ((site.chart idx).symm : E n → M))) H₀)
    (hSynHom : ForcingJet (Q_ord + Q_data) w O_big O_big
      (normalSynthesisMap j₀ site.slope (site.G ∘ ((site.chart idx).symm : E n → M))
        R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    (hUnifHom :
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ (b d' : Pos) (μ gap' : ℝ), 0 < μ → μ ≤ 1 → (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
          0 < gap' → ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹) ≤ 1 →
        ∀ («G» : E n → E (criticalDim n)) (frame : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n))
          (strength : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n - n))
          (O' O_eta' O_big' : Set (E n)), IsOpen O' → IsOpen O_eta' → IsOpen O_big' →
          O' ⊆ O_eta' → closure O_eta' ⊆ O_big' → IsCompact (closure O_eta') →
        ∀ (z₀ : E n), z₀ ∈ O_eta' →
        ∀ R₀ R_B F₀ E₁ : ℝ,
          PhysicalSourceRowGeometry j₀ μ «G» frame strength O_big' O_big' b b (Q_ord + Q_data) cG G₀ R₀ R_B F₀ E₁ →
          ForcingJet (Q_ord + Q_data) b O_big' O_big' (ShapeResponse.rawHessian «G») H₀ →
          ForcingJet (Q_ord + Q_data) b O_big' O_big' (normalSynthesisMap j₀ μ «G» frame strength) E_syn →
        ∀ (Ω_ang K_ang : Set (EuclideanSpace ℝ (Fin d_ang))), IsOpen Ω_ang → IsCompact K_ang → K_ang ⊆ Ω_ang →
        ∀ (p₀ : EuclideanSpace ℝ (Fin d_ang)), p₀ ∈ K_ang →
        ∀ (c₀' : E n) (h' ν' : ℝ), h' ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν' →
        ∀ (η : E n → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x) → (∀ x, η x ≤ 1) →
          (∀ x ∈ O', η x = 1) → tsupport η ⊆ O_eta' → WeightedJetBound (J_neu + K + 2) b univ η B_η →
        ∀ (H : E n × EuclideanSpace ℝ (Fin d_ang) → Matrix (Fin n) (Fin n) ℂ)
          (ξ : E n × EuclideanSpace ℝ (Fin d_ang) → StrongDual ℝ (E n))
          (fs : List (E n × EuclideanSpace ℝ (Fin d_ang) → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
          (T : NativeMaterialBuffer (closure O_eta' ×ˢ K_ang) (O_big' ×ˢ Ω_ang)),
          let rows := fun (u : roomSourceUidx S_ord) a =>
            markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ μ «G» frame strength H ξ
              (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) (3 * S_ord) a u.2
          let grade := fun u : roomSourceUidx S_ord => S_ord - u.1.val
          let shift := fun u : roomSourceUidx S_ord => u.2.val
          PolynomialMarkSmooth (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H) →
          (∀ q ∈ brpOmegaU b c₀' O_big' Ω_ang, (H (c₀' + (b : ℝ) • q.1, q.2)).transpose = H (c₀' + (b : ℝ) • q.1, q.2) ∧
            (phaseImaginaryWeight (H (c₀' + (b : ℝ) • q.1, q.2))).PosDef) →
          (∀ q ∈ brpOmegaU b c₀' O_big' Ω_ang, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀' + (b : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
          ContDiffOn ℝ ∞ (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
            ξ (c₀' + (b : ℝ) • q.1, q.2))) (brpOmegaU b c₀' O_big' Ω_ang) →
          JetBudget Q_data oneWidth (brpOmegaU b c₀' O_big' Ω_ang) (brpOmegaU b c₀' O_big' Ω_ang) (fun q : E n × EuclideanSpace ℝ (Fin d_ang) =>
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀' + (b : ℝ) • q.1, q.2) rc.1 rc.2),
             ξ (c₀' + (b : ℝ) • q.1, q.2))) L_hx →
          (∀ q ∈ brpOmegaU b c₀' O_big' Ω_ang, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀' + (b : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) →
          (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
            JetBudget Q_data oneWidth (brpOmegaU b c₀' O_big' Ω_ang) (brpOmegaU b c₀' O_big' Ω_ang)
              (fun q : E n × EuclideanSpace ℝ (Fin d_ang) => polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀' + (b : ℝ) • q.1, q.2) l))
              (C_hist * (1 + gap'⁻¹) ^ (S_ord - t.val))) →
          let markOf (r' : ℝ) (p : EuclideanSpace ℝ (Fin d_ang)) (z : E n) : MarkParam (roomSourceSlot n S_ord Q_ord) n :=
            polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord shift)
              (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (b : ℝ)) (fun _ => 1) ξ H (r', (z, p))))
          let θ_tr : ℝ := ((d' : ℝ) / (b : ℝ)) * (1 + gap'⁻¹)
          ∃ q_path : ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n,
            ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path p.1.1 p.1.2 p.2) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ z : E n,
              q_path s p z ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters ∧
              (markParamToPolynomialMark (q_path s p z)).width = s * (d' : ℝ) ∧
              (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
            (∀ s : ℝ, ∀ p ∈ K_ang, ∀ z ∈ O', q_path s p z = markOf (s * ((d' : ℝ) / (b : ℝ))) p z) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K_ang,
              WeightedJetBound (J_neu + K + 2) b univ (fun z => q_path s p z) L_q ∧
              WeightedJetBound (J_neu + K + 1) b univ (fun z => deriv (fun r' => q_path r' p z) s) (L_q * θ_tr)) ∧
            (∀ (B_σ : ℝ), 0 ≤ B_σ → ∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O' → ContDiffOn ℝ ∞ σ_s O' →
              WeightedJetBound Q_quad b O' guard' B_g → WeightedJetBound Q_quad b O' σ_s B_σ →
              ∀ p ∈ K_ang, ∀ u : E n, c₀' + (b : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
                let F_unit : ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun trip =>
                  guardedSqExt O' guard' σ_s (c₀' + (b : ℝ) • trip.1.2) •
                    cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path 1 trip.1.1 (c₀' + (b : ℝ) • trip.1.2)))
                      χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h' ^ ν') trip.2
                ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))) :
    ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
      (fs : List (E n × rtpAng arity → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
      (T : NativeMaterialBuffer (closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub) (O_big ×ˢ rtpOmegaAng arity t₀ c_sub_min)),
      let rows := fun (u : roomSourceUidx S_ord) a =>
        markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope
          (site.G ∘ ((site.chart idx).symm : E n → M)) R.normal.frame
          (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ
          (fs.get ⟨u.1.val, by rw [hLen]; exact u.1.isLt⟩) (3 * S_ord) a u.2
      let grade := fun u : roomSourceUidx S_ord => S_ord - u.1.val
      let shift := fun u : roomSourceUidx S_ord => u.2.val
      PolynomialMarkSmooth
        (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (w : ℝ)) (fun _ => 1) ξ H) →
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, (H (c₀ + (w : ℝ) • q.1, q.2)).transpose = H (c₀ + (w : ℝ) • q.1, q.2) ∧
        (phaseImaginaryWeight (H (c₀ + (w : ℝ) • q.1, q.2))).PosDef) →
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
        ξ (c₀ + (w : ℝ) • q.1, q.2)) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
      ContDiffOn ℝ ∞ (fun q : E n × rtpAng arity =>
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
         ξ (c₀ + (w : ℝ) • q.1, q.2))) (rtpOmegaU arity t₀ c_sub_min w O_big c₀) →
      JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (fun q : E n × rtpAng arity =>
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H (c₀ + (w : ℝ) • q.1, q.2) rc.1 rc.2),
         ξ (c₀ + (w : ℝ) • q.1, q.2))) L_hx →
      (∀ q ∈ rtpOmegaU arity t₀ c_sub_min w O_big c₀, ∀ t : Fin (S_ord + 1), ∀ l : Fin n,
        ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (w : ℝ) • q.1, q.2) l).totalDegree ≤ 3 * S_ord) →
      (∀ t : Fin (S_ord + 1), ∀ l : Fin n,
        JetBudget Q_data ⟨1, one_pos⟩ (rtpOmegaU arity t₀ c_sub_min w O_big c₀) (rtpOmegaU arity t₀ c_sub_min w O_big c₀)
          (fun q : E n × rtpAng arity =>
            polyCutVec (3 * S_ord) ((fs.get ⟨t.val, by rw [hLen]; exact t.isLt⟩) (c₀ + (w : ℝ) • q.1, q.2) l))
          (C_hist * (1 + gap⁻¹) ^ (S_ord - t.val))) →
      let markOf (r : ℝ) (p : rtpAng arity) (z : E n) : MarkParam (roomSourceSlot n S_ord Q_ord) n :=
        polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord shift)
          (globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T rows Prod.fst grade (fun _ => (w : ℝ)) (fun _ => 1) ξ H (r, (z, p))))
      let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
      ∃ q_path : ℝ → rtpAng arity → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n,
        ContDiff ℝ ∞ (fun p : (ℝ × rtpAng arity) × E n => q_path p.1.1 p.1.2 p.2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : rtpAng arity, ∀ z : E n,
          q_path s p z ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters ∧
          (markParamToPolynomialMark (q_path s p z)).width = s * (d : ℝ) ∧
          (markParamToPolynomialMark (q_path s p z)).weight = 1) ∧
        (∀ s : ℝ, ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ z ∈ O, q_path s p z = markOf (s * ((d : ℝ) / (w : ℝ))) p z) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ rtpKAng arity t₀ ρ_sub,
          WeightedJetBound (J_neu + K + 2) w univ (fun z => q_path s p z) L_q ∧
          WeightedJetBound (J_neu + K + 1) w univ (fun z => deriv (fun r => q_path r p z) s) (L_q * θ_tr)) ∧
        (∀ (guard' σ_s : E n → ℝ), ContDiff ℝ ∞ guard' → tsupport guard' ⊆ O → ContDiffOn ℝ ∞ σ_s O →
          WeightedJetBound Q_quad w O guard' B_g → WeightedJetBound Q_quad w O σ_s B_σ_cap →
          ∀ p ∈ rtpKAng arity t₀ ρ_sub, ∀ u : E n, c₀ + (w : ℝ) • u ∈ tsupport guard' → ∀ y : E n, ∀ q ≤ Q_quad,
            let F_unit : ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun trip =>
              guardedSqExt O guard' σ_s (c₀ + (w : ℝ) • trip.1.2) •
                cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path 1 trip.1.1 (c₀ + (w : ℝ) • trip.1.2)))
                  χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (site.amplitude ^ ν) trip.2
            ‖iteratedFDeriv ℝ q F_unit ((p, u), y)‖ ≤ (B_σ_cap * M_room_1) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
  intro H ξ fs hLen T rows grade shift hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet
  obtain ⟨q_path, h1, h2, h3, h4, h5⟩ :=
    hUnifHom (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe w d site.slope gap hm hm1 hw1 hdw hgap hPair
      (site.G ∘ ((site.chart idx).symm : E n → M)) R.normal.frame
      (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
      O O_eta O_big opO opOeta opObig hOOeta hClEtaBig hCompClEta x₀ hx₀
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
      hGeoHom hHessHom hSynHom (rtpOmegaAng arity t₀ c_sub_min) (rtpKAng arity t₀ ρ_sub)
      hΩangOpen hKangComp hKangSub ((radialMomentCoordEquiv arity).symm t₀) haMem
      c₀ site.amplitude ν ⟨site.positive, site.small⟩ hν
      η_room hEta1 hEta2 hEta3 hEta4 hEta5 hEta6
      H ξ fs hLen T hMarkSm hSP hHX hHXSm hHXJet hFsDeg hFsJet
  exact ⟨q_path, h1, h2, h3, h4, h5 B_σ_cap hBσCap0⟩

/-- Helper 3: Instantiates `hUnifProj` for a single room into the exact `hProjPrice` type. -/
lemma brp_projPrice_of_uniform
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite Reg L n M) (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
    {idx : L} {a_scale : ℝ} {xm : M} {Host : Type}
    {laws : Host → ∀ k, Measure (NativeMarkSource 96 k)} {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site idx j₀ (registeredStressCoordinateMetric n)
      laws bodies a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (D_ang_max : ℕ) (hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_ang_max)
    (w d : Pos) (hw1 : (w : ℝ) ≤ 1) (hdw : (d : ℝ) ≤ (w : ℝ))
    (m_prim S_ord Q_ord N_cut : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (M_H_mat c_pd M_ξ M_c_box : ℝ) (hc : 0 < c_pd)
    (cG G₀ H₀ E_syn B_row I_row P₁_dual C₀_seg C_hist R_pad E_str gap : ℝ)
    (hgap : 0 < gap) (C_env : ℕ → ℕ → ℝ)
    (O_eta O_big : Set (E n)) (opObig : IsOpen O_big)
    (hClEtaBig : closure O_eta ⊆ O_big) (hCompClEta : IsCompact (closure O_eta))
    (hObigWin : O_big ⊆ R.packet.window)
    (hObigTarget : O_big ⊆ (site.chart idx).target)
    (hObigSiteWin : (site.chart idx).symm '' O_big ⊆ site.window idx)
    (t₀ : radialMomentBody arity) (c_sub_min ρ_sub : ℝ)
    (hShapeSrc : PhysicalShapeRowSource site.slope ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
      ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart idx).symm : E n → M)))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) O_big)
    (hInjG : ∀ y ∈ O_big, Function.Injective (fderiv ℝ ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart idx).symm : E n → M))) y))
    (hGeoProj : PhysicalSourceRowGeometry j₀ site.slope
      ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart idx).symm : E n → M)))
      R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
      O_big O_big w w (Q_ord + 1) cG G₀
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1)
    (hHessProj : ForcingJet (Q_ord + 1) w O_big O_big
      (ShapeResponse.rawHessian ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart idx).symm : E n → M)))) H₀)
    (hSynProj : ForcingJet (Q_ord + 1) w O_big O_big
      (normalSynthesisMap j₀ site.slope
        ((site.scale : ℝ)⁻¹ • (site.reference ∘ ((site.chart idx).symm : E n → M)))
        R.normal.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn)
    (hUnifProj :
      ∀ d_ang : ℕ, d_ang ≤ D_ang_max →
        ∀ (site' : MixedPhysicalSite Reg L n M) (i' : L), 0 < site'.slope → site'.slope ≤ 1 →
          ∀ (b d' obs cut : Pos) (gap' : ℝ), (b : ℝ) ≤ 1 → (d' : ℝ) ≤ (b : ℝ) →
            (obs : ℝ) ≤ (d' : ℝ) ^ 2 → (cut : ℝ) ≤ 1 → 0 < gap' →
            (cut : ℝ) ^ N_cut ≤ ((d' : ℝ) / (b : ℝ)) ^ S_ord →
          ∀ («D» : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) site'.G (site'.chart i') site'.slope), «D».stress = j₀ →
          ∀ (O' : Set (E n)), IsOpen O' → O' ⊆ «D».domain → O' ⊆ (site'.chart i').target →
            (site'.chart i').symm '' O' ⊆ site'.window i' →
          ∀ (α : ℝ),
            let «G» := (site'.scale : ℝ)⁻¹ • (site'.reference ∘ ((site'.chart i').symm : E n → M))
            PhysicalShapeRowSource site'.slope α «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) «D».domain →
            (∀ y ∈ «D».domain, Function.Injective (fderiv ℝ «G» y)) →
          ∀ R₀ R_B F₀ E₁ : ℝ,
            PhysicalSourceRowGeometry j₀ site'.slope «G» «D».frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
              O' O' b b (Q_ord + 1) cG G₀ R₀ R_B F₀ E₁ →
            ForcingJet (Q_ord + 1) b O' O' (ShapeResponse.rawHessian «G») H₀ →
            ForcingJet (Q_ord + 1) b O' O' (normalSynthesisMap j₀ site'.slope «G» «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))) E_syn →
          ∀ (K_s Ω_s : Set (E n × EuclideanSpace ℝ (Fin d_ang))) (T : NativeMaterialBuffer K_s Ω_s)
            (H : E n × EuclideanSpace ℝ (Fin d_ang) → Matrix (Fin n) (Fin n) ℂ)
            (ξ : E n × EuclideanSpace ℝ (Fin d_ang) → StrongDual ℝ (E n))
            (fs : List (E n × EuclideanSpace ℝ (Fin d_ang) → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
            (z : E n × EuclideanSpace ℝ (Fin d_ang) → E n) (buf weight : E n × EuclideanSpace ℝ (Fin d_ang) → ℝ)
            (p : E n × EuclideanSpace ℝ (Fin d_ang)) (hp : p ∈ K_s),
            closedBall (z p) ((d' : ℝ) / (cut : ℝ) * R_pad) ⊆ O' → buf p = (b : ℝ) →
            (hSymm : (H p).transpose = H p) →
            (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
            (∀ u : Fin fs.length, ∀ l : Fin n,
              ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧ polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap'⁻¹) ^ S_ord) →
            ∀ (basisZ : Module.Basis (Fin n) ℝ («D».row (z p)).ker)
              (_hDim : Module.finrank ℝ («D».row (z p)).ker = n)
              (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
              (_hDualExp : ∀ y ∈ O', ∀ t : StressCoordinateModel n,
                t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv («D».row y) («D».row y t) =
                  ∑ a, dual a y t • materialKernelRows «D» (z p) basisZ y a)
              (_hDualJet : ∀ x ∈ O', ∀ a : Fin n, ∀ t : StressCoordinateModel n, ForcingJet m_prim obs O' {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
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
            (∀ x ∈ O',
              (roomSourceTw hc site' i' «D» (H p) (ξ p) (z p) hSymm hHX basisZ).Segment m_prim S_ord 1
                (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p))
                (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX (z p)) d'
                  (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d' b C₀_seg) →
            ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × (E n × EuclideanSpace ℝ (Fin d_ang))) n,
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
                  (C_env N P_mom * (C_hist * (1 + gap'⁻¹) ^ S_ord) * ((d' : ℝ) / (b : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom))) :
    ∀ (obs cut : Pos), (obs : ℝ) ≤ (d : ℝ) ^ 2 → (cut : ℝ) ≤ 1 →
      (cut : ℝ) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord →
      ∀ (H : E n × rtpAng arity → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × rtpAng arity → StrongDual ℝ (E n))
        (bRight : E n × rtpAng arity → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × rtpAng arity → Fin 2 → StressCoordinateModel n)
        (T : NativeMaterialBuffer (closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub) (O_big ×ˢ rtpOmegaAng arity t₀ c_sub_min))
        (fs : List (E n × rtpAng arity → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (p : E n × rtpAng arity) (hp : p ∈ closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub),
        closedBall p.1 ((d : ℝ) / (cut : ℝ) * R_pad) ⊆ O_big →
        (hSymm : (H p).transpose = H p) →
        (hHX : (WithLp.toLp 2 (fun rc : Fin n × Fin n => H p rc.1 rc.2), ξ p) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ) →
        (∀ u : Fin fs.length, ∀ l : Fin n,
          ((fs.get u p) l).totalDegree ≤ 3 * S_ord ∧
          polyCutNorm (3 * S_ord) ((fs.get u p) l) ≤ C_hist * (1 + gap⁻¹) ^ S_ord) →
        let D_Obig := restrictNormalMeanChartToSiteG site idx R.normal O_big opObig (hObigWin.trans R.packet.inDomain)
          (closure O_eta) hCompClEta hClEtaBig
        ∀ (basisZ : Module.Basis (Fin n) ℝ (R.normal.row p.1).ker)
          (hDim : Module.finrank ℝ (R.normal.row p.1).ker = n)
          (dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n))
          (hDualExp : ∀ y ∈ O_big, ∀ t : StressCoordinateModel n,
            t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
              (R.normal.row y) (R.normal.row y t) =
              ∑ a, dual a y t • materialKernelRows D_Obig p.1 basisZ y a)
          (hDualJet : ∀ x ∈ O_big, ∀ a : Fin n, ∀ t : StressCoordinateModel n,
            ForcingJet m_prim obs O_big {x} (fun y => dual a y t) (‖t‖ * P₁_dual))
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
        fs.map (fun f => f p) = normalizeHistory (w : ℂ)
          (roomSourceVs hc site idx D_Obig S_ord (H p) (ξ p) p.1 hSymm hHX basisZ (bRight p) (lLeft p) sample) →
        (∀ x ∈ O_big,
          (roomSourceTw hc site idx D_Obig (H p) (ξ p) p.1 hSymm hHX basisZ).Segment m_prim S_ord 1
            (compactHessCoframe hc (H p) (ξ p) hSymm hHX p.1)
            (primaryNormalized 1 (compactHessCoframe hc (H p) (ξ p) hSymm hHX p.1) d
              (compactHessCoframe hc (H p) (ξ p) hSymm hHX x)) d w C₀_seg) →
        ∀ A : GrowingPrimaryMenu (roomSourceFsSlot n fs.length S_ord Q_ord) (ℝ × (E n × rtpAng arity)) n,
          A.mark = globalNativeTaylorMark Q_ord (roomSourceCap n S_ord) T
            (fun (u : Fin fs.length × Fin 3) a =>
              markedReceiverRow (Module.finBasis ℝ (StressCoordinateModel n)) j₀ site.slope (roomSourceG site idx) D_Obig.frame
                (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n))) H ξ (fs.get u.1) (3 * S_ord) a u.2)
            Prod.fst (fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1) (fun _ => (w : ℝ)) (fun _ => 1) ξ H →
          A.cutoff = χ → A.coordinate = frozenCoordinate →
          A.grade = nativeSlotGrade (n := n) (roomSourceCap n S_ord) Q_ord (fun u : Fin fs.length × Fin 3 => u.2.val) →
          A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (roomSourceCap n S_ord) Q_ord →
        ∀ target : primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ (site.chart idx).target,
        ∀ window : (site.chart idx).symm '' primaryCutoffBody (fun y => χ ((cut : ℝ) • y)) p.1 d ⊆ site.window idx,
        ∃ B_outer : FixedGaussianMaterial site,
          B_outer.source = idx ∧ B_outer.center = p.1 ∧ B_outer.width = d ∧
          B_outer.frequency =
            ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site idx
              (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site idx D_Obig
                T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p w d)
              p.1 d cut target window).frequency ∧
          B_outer.cutoff =
            ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site idx
              (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site idx D_Obig
                T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p w d)
              p.1 d cut target window).cutoff ∧
          (∀ x ∈ B_outer.body, ∀ u v : E n,
            ∃ V : Set (E n), IsOpen V ∧ x ∈ V ∧
              ForcingJet m_prim obs V {x} (B_outer.spatialSite.sourceProjection site.reference site.σ u v)
                (((B_outer.width : ℝ) ^ 2 *
                  ((B_outer.width : ℝ) / ((w : ℝ) / (1 + gap⁻¹))) ^ S_ord) * ((E_str : ℝ) * ‖u‖ * ‖v‖))) ∧
          (∀ N ≤ Q_ord, ∀ P_mom : ℕ, ∀ y : E n,
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w' => GaussianPrimary.envelope w' • B_outer.realShape w' - GaussianPrimary.envelope w' •
                ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site idx
                  (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site idx D_Obig
                    T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p w d)
                  p.1 d cut target window).realShape w')
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom) ∧
            ForcingJet N ⟨1, one_pos⟩ univ {y}
              (fun w' => GaussianPrimary.envelope w' • B_outer.imagShape w' - GaussianPrimary.envelope w' •
                ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).material site idx
                  (roomSourceFlatMark (Module.finBasis ℝ (StressCoordinateModel n)) j₀ S_ord Q_ord site idx D_Obig
                    T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p w d)
                  p.1 d cut target window).imagShape w')
              (C_env N P_mom * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) / (1 + ‖y‖) ^ P_mom)) := by
  intro obs cut hobs hcut1 hCutAnn H ξ bRight lLeft T fs hLen p hp hBallO hSymm hHX hDegNorm D_Obig
    basisZ hDimZ dual hDualExp hDualJet sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window
  exact hUnifProj (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe site idx hm hm1 w d obs cut gap
    hw1 hdw hobs hcut1 hgap hCutAnn D_Obig R.tensor_eq O_big opObig Subset.rfl hObigTarget hObigSiteWin
    ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹ hShapeSrc hInjG
    ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row) (1 + I_row) 2 1
    hGeoProj hHessProj hSynProj (closure O_eta ×ˢ rtpKAng arity t₀ ρ_sub) (O_big ×ˢ rtpOmegaAng arity t₀ c_sub_min)
    T H ξ fs hLen Prod.fst (fun _ => (w : ℝ)) (fun _ => 1) p hp
    hBallO rfl hSymm hHX hDegNorm basisZ hDimZ dual hDualExp hDualJet (bRight p) (lLeft p)
    sample ordinary hRes hSame hSeg A hMark hCut hCoord hGrade hPow target window

/-- Helper 4: Instantiates `hUnifContTr` for a single room into the exact `hContTr` type. -/
lemma brp_contTr_of_uniform
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite Reg L n M)
    {idx : L} {a_scale : ℝ} {xm : M} {Host : Type}
    {laws : Host → ∀ k, Measure (NativeMarkSource 96 k)} {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site idx j₀ (registeredStressCoordinateMetric n)
      laws bodies a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (D_ang_max : ℕ) (hDimLe : Module.finrank ℝ (radialMomentAmbient arity) ≤ D_ang_max)
    (w d : Pos) (hdw : (d : ℝ) ≤ (w : ℝ))
    (K J_neu S_ord Q_ord k_tail : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) (R_χ : ℝ)
    (M_H_mat c_pd M_ξ M_c_box : ℝ) (hc : 0 < c_pd)
    (B_g L_q C_tr gap ν : ℝ) (hgap : 0 < gap) (hν : 0 ≤ ν)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (t₀ : radialMomentBody arity) (ρ_sub : ℝ)
    (guard : E n → ℝ)
    (hG1 : ContDiff ℝ ∞ guard)
    (hG2 : tsupport guard ⊆ brpBall72 w R.center)
    (hG3 : tsupport guard ⊆ closedBall R.center ((7 / 2 : ℝ) * (w : ℝ)))
    (hG4 : WeightedJetBound (J_neu + K + 2) w (brpBall72 w R.center) guard B_g)
    (hUnifContTr :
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
        ∀ (q_path : Fin count → ℝ → EuclideanSpace ℝ (Fin d_ang) → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n),
          (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin d_ang)) × E n => q_path a p.1.1 p.1.2 p.2)) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin d_ang), ∀ x : E n,
            q_path a s p x ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, ∀ k', 1 ≤ k' → k' ≤ J_neu + K + 2 → ∀ x : E n,
            (w' : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
          (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Θ,
            WeightedJetBound (J_neu + K + 1) w' univ (fun x => deriv (fun r' => q_path a r' (key θ) x) s) (L_q * θ_tr)) →
        ∀ (Φ₀_col : Fin count → E n → ChartForm (E n)),
          (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) O) →
          (∀ a, ∀ x ∈ O, ∀ r_i c_j,
            Φ₀_col a x (EuclideanSpace.basisFun (Fin n) ℝ r_i) (EuclideanSpace.basisFun (Fin n) ℝ c_j) =
              ∫ θ : Θ, (∫ y : E n, (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).fullSlot
                (EuclideanSpace.basisFun (Fin n) ℝ r_i)
                (EuclideanSpace.basisFun (Fin n) ℝ c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
        let F_sheet : Fin count → ((EuclideanSpace ℝ (Fin d_ang) × E n) × E n) → ChartForm (E n) := fun a trip =>
          cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 trip.1.2))
            χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (h' ^ ν') trip.2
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
    let μ := samplingProbability (radialMomentHaar arity)
    let key : radialMomentBody arity → rtpAng arity := fun θ =>
      (radialMomentCoordEquiv arity).symm t₀ + ρ_sub • angularVector (radialMomentCoordinate arity) θ
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    let θ_tr : ℝ := ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹)
    ∀ (q_path : Fin R.packet.count → ℝ → rtpAng arity → E n → MarkParam (roomSourceSlot n S_ord Q_ord) n),
      (∀ a, ContDiff ℝ ∞ (fun p : (ℝ × rtpAng arity) × E n => q_path a p.1.1 p.1.2 p.2)) →
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : rtpAng arity, ∀ x : E n,
        q_path a s p x ∈ (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).parameters) →
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity, ∀ k', 1 ≤ k' → k' ≤ (J_neu + K + 1) + 1 → ∀ x : E n,
        (w : ℝ) ^ k' * ‖iteratedFDeriv ℝ k' (fun z => q_path a s (key θ) z) x‖ ≤ L_q) →
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : radialMomentBody arity,
        WeightedJetBound (J_neu + K + 1) w univ (fun x => deriv (fun r => q_path a r (key θ) x) s) (L_q * θ_tr)) →
      ∀ (Φ₀_col : Fin R.packet.count → E n → ChartForm (E n)),
      (∀ a, ContDiffOn ℝ ∞ (Φ₀_col a) (brpBall72 w R.center)) →
      (∀ a, ∀ x ∈ brpBall72 w R.center, ∀ r_i c_j,
        Φ₀_col a x (eb r_i) (eb c_j) =
          ∫ θ : radialMomentBody arity,
            (∫ y : E n, (roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).fullSlot
              (eb r_i) (eb c_j) (q_path a 0 (key θ) x, y)) ∂μ) →
      let F_sheet : Fin R.packet.count → ((rtpAng arity × E n) × E n) → ChartForm (E n) := fun a trip =>
        cutSlotChartForm ((roomSourceMenu S_ord Q_ord ((n : ℝ) * M_H_mat) c_pd M_ξ M_c_box hc χ compactχ smoothχ).mark (q_path a 1 trip.1.1 trip.1.2))
          χ frozenCoordinate (nativeSlotPowers (J := roomSourceUidx S_ord) (roomSourceCap n S_ord) Q_ord) (site.amplitude ^ ν) trip.2
      let Φ_cut_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
        ∑ a : Fin R.packet.count, angularSiteContinuum μ key (guardedSqExt (brpBall72 w R.center) guard (s_i a)) (F_sheet a) (d : ℝ) x
      let Φ₀_chart : (Fin R.packet.count → E n → ℝ) → E n → ChartForm (E n) := fun s_i x =>
        (guard x ^ 2) • ∑ a : Fin R.packet.count, s_i a x • Φ₀_col a x
      (∀ s_i x u v, Φ_cut_chart s_i x u v = Φ_cut_chart s_i x v u) ∧
      (∀ s₁ s₂, (∀ a, ContDiffOn ℝ ∞ (s₁ a) (brpBall72 w R.center)) → (∀ a, ContDiffOn ℝ ∞ (s₂ a) (brpBall72 w R.center)) →
        ∀ x, Φ_cut_chart (fun a y => s₁ a y + s₂ a y) x = Φ_cut_chart s₁ x + Φ_cut_chart s₂ x) ∧
      (∀ x, Φ_cut_chart (fun _ _ => 0) x = 0) ∧
      (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (brpBall72 w R.center)) → ContDiff ℝ ∞ (Φ_cut_chart s_i)) ∧
      (∀ s_i, (∀ a, ContDiffOn ℝ ∞ (s_i a) (brpBall72 w R.center)) →
        tsupport (Φ_cut_chart s_i) ⊆ closedBall R.center (((7 / 2 : ℝ) + (1 / 2 : ℝ)) * (w : ℝ))) ∧
      (∀ j ≤ J_neu + K + 1, ∀ s_i B_s, 0 ≤ B_s → (∀ a, ContDiffOn ℝ ∞ (s_i a) (brpBall72 w R.center)) →
        (∀ a, WeightedJetBound (j + 1) w (brpBall72 w R.center) (s_i a) B_s) →
        WeightedJetBound j w univ (fun x => Φ_cut_chart s_i x - Φ₀_chart s_i x)
          ((R.packet.count : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * ((J_neu + K + 1) + 1)) * B_g ^ 2) *
            C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + site.amplitude ^ ((k_tail : ℝ) * ν)) * B_s)) := by
  intro μ key eb θ_tr q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq
  have hBodySpec := radialMomentBody_and_haar_spec arity
  have : CompactSpace (radialMomentBody arity) := isCompact_iff_compactSpace.mp hBodySpec.1
  have : IsFiniteMeasure (radialMomentHaar arity) := hBodySpec.2.2.2.1
  have : IsProbabilityMeasure μ := samplingProbability_univ (radialMomentHaar arity) hBodySpec.2.2.2.2.1
  have hKeyCont : Continuous key :=
    continuous_const.add ((angularVector_continuous _ (radialMomentCoordinate_continuous arity)).const_smul ρ_sub)
  exact hUnifContTr (Module.finrank ℝ (radialMomentAmbient arity)) hDimLe μ key hKeyCont
    R.packet.count (brpBall72 w R.center) isOpen_ball R.center w d hdw
    (7 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    guard hG1 hG2 hG3 hG4 site.amplitude ν θ_tr ⟨site.positive, site.small⟩ hν
    (mul_nonneg (div_nonneg d.property.le w.property.le) (add_nonneg zero_le_one (inv_nonneg.mpr hgap.le))) hPad
    q_p hqP1 hqP2 hqP3 hqP4 Φ₀_col hΦ₀Sm hΦ₀Eq

end Helpers

end CriticalEmbedding.Feedback.Neon2MainBandExecution

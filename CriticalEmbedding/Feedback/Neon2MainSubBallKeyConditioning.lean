import CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
import CriticalEmbedding.Feedback.Neon2LeftRightPhases

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainDrivenStages
open CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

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

/-! ## Section 4: Totalized Two-Band `KeySlotConditioningWitness` from Sub-Ball Nodes -/

section TotalizedTwoBandConditioning

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n

omit [BoundarylessManifold 𝓘(ℝ, X) M] [DecidableEq L] in
private lemma rimAffineOfMat_eq_of_fields
    {site : MixedPhysicalSite Reg L n M} (rim : MaterialPhaseCollar site.atlas site.window)
    (B : FixedGaussianMaterial site) {o : L} {c : E n} {ξ : StrongDual ℝ (E n)}
    (h1 : B.source = o) (h2 : B.center = c) (h3 : B.frequency = ξ) :
    rimAffineOfMat rim B = (rim.affine site.center site.scale o ξ (-(ξ c))).phase := by
  unfold rimAffineOfMat
  rw [h1, h2, h3]

/-- Single-band helper discharging `∀ key : Reg, KeySlotConditioningWitness ...` from one
band's Joint-LLL sub-ball nodes, avoiding dual-band context blowup and defeq unfolding of
`hStageA`/`hStageB`. -/
private theorem singleBand_keySlotConditioning_of_subBall_nodes
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (ord : ℕ) (wPos : Pos) {t_row : ℝ} (hWle2t : (wPos : ℝ) ≤ 2 * t_row)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hcG : 0 < cG)
    {own : M → L} {a_rad : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own xm)) j₀ g
          (originalCutoffBody atlas chart (own xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own xm)) j₀ g
          (originalCutoffBody atlas chart (own xm))) k => nativeSamplingUnitBall k)) a_rad xm)
    (E_part : ReachedGaussianPartition
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R)
    (trace : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (hRowBd : ∀ xm, PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) ord
      (R xm).packet.window t_row B_row I_row)
    (hWinObs : ∀ xm, (R xm).packet.window ⊆ site.obs (own xm))
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ k ≤ ord, ∀ z ∈ site.obs o,
      (wPos : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hStageA :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template i true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template i true room).cell k).left pt l‖ ≤ B_left))
    (hStageB :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w_pt.2.1 w_pt.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp)
    {count : ℕ} (hPos : 0 < count)
    (room : Fin count → ↥E_part.labels) (sheet : ∀ u : Fin count, Fin (R (room u).val).packet.count)
    (ctr : Fin count → X) (d_sc : Pos)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (hdEq : (d_sc : ℝ) = Real.sqrt (site.amplitude ^ x_exp))
    (arity : ∀ i : ↥E_part.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ u : Fin count, radialMomentBody (arity (room u)))
    (src : Fin count → FixedGaussianMaterial site)
    (hSrc : ∀ u, (src u).source = own (room u).val ∧ (src u).center = ctr u ∧
      (src u).frequency =
        ((R (room u).val).packet.original (sheet u)).frequency
          (ctr u, ((R (room u).val).packet.original (sheet u)).offset (ctr u) +
            (R (room u).val).packet.samplingRadius •
              ((R (room u).val).packet.key (sheet u)
                (radialMomentCommonRead (R (room u).val).packet.sheet (R (room u).val).packet.arity
                  (arity (room u)) (shape (room u)) (node u))).val))
    (hBallWin : ∀ u, closedBall (ctr u) ((wPos : ℝ) / 2) ⊆ (R (room u).val).packet.window)
    (hSep : ∀ u,
      Endpoint.SpectralSeparated
        ((R (room u).val).packet.fieldRatio (sheet u) (ctr u)
          ((R (room u).val).packet.key (sheet u)
            (radialMomentCommonRead (R (room u).val).packet.sheet (R (room u).val).packet.arity
              (arity (room u)) (shape (room u)) (node u))))
        (site.amplitude ^ par.η)) :
    let φ : Reg → M → ℝ := fun k => rimAffineOfMat rim (src (idxClamp hPos (Sum.elim id id k)))
    let tune : Reg → ℝ := fun _ => (d_sc : ℝ) ^ 2
    let keyOwner : Reg → L := fun k => own (room (idxClamp hPos (Sum.elim id id k))).val
    let keyCenter : Reg → X := fun k => ctr (idxClamp hPos (Sum.elim id id k))
    let keyScale : Reg → Pos := fun _ => d_sc
    ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ tune keyOwner keyCenter keyScale
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key := by
  intro φ tune keyOwner keyCenter keyScale key
  let u : Fin count := idxClamp hPos (Sum.elim id id key)
  let R_u := R (room u).val
  let θ_u := R_u.packet.key (sheet u)
    (radialMomentCommonRead R_u.packet.sheet R_u.packet.arity (arity (room u)) (shape (room u)) (node u))
  have hPhEq : φ key =
      (rim.affine site.center site.scale (own (room u).val)
        ((R_u.packet.original (sheet u)).frequency
          (ctr u, (R_u.packet.original (sheet u)).offset (ctr u) + R_u.packet.samplingRadius • θ_u.val))
        (-((R_u.packet.original (sheet u)).frequency
          (ctr u, (R_u.packet.original (sheet u)).offset (ctr u) + R_u.packet.samplingRadius • θ_u.val)
          (ctr u)))).phase :=
    rimAffineOfMat_eq_of_fields rim (src u) (hSrc u).1 (hSrc u).2.1 (hSrc u).2.2
  exact keySlotConditioningWitness_of_radialRoom cbk hr bank rim
    φ tune keyOwner keyCenter keyScale
    stage par ord wPos
    (floor := floor) (cap_ang := cap_ang) (B_row := B_row) (I_row := I_row)
    (freq := freq) (Bβ := Bβ) (cG := cG) (G₀ := G₀) (B_gram := B_gram)
    (B_comp := B_comp) (B_left := B_left) hcG key
    (x_exp := x_exp) hband hdEq rfl hSiteExp
    (xm := (room u).val) (a_rad := a_rad)
    R_u (trace (room u).val) (sheet u)
    (hBallWin u (mem_closedBall_self (half_pos wPos.property).le)) θ_u (hSep u)
    (t_row := t_row)
    (hRowBd (room u).val) hWle2t (hWinObs (room u).val) (hBallWin u)
    (by intro y hy; exact congrFun hPhEq y)
    (fun z hz x => hGram _ z (hWinObs (room u).val hz.1) x)
    (fun j' hj' z hz => hPosG _ j' hj' z (hWinObs (room u).val hz.1))
    (hStageA (keyOwner key)) (hStageB (keyOwner key))

/-- Discharges `∀ key : Reg, KeySlotConditioningWitness ...` on BOTH `live_L` and `live_both`
from Joint-LLL spectral separation on `(node₀, node₁)` via `keySlotConditioningWitness_of_radialRoom`,
`totalize_left_keySlotConditioning`, and `totalize_twoBand_keySlotConditioning`! -/
theorem twoBand_totalized_keySlotConditioning_of_subBall_nodes
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (ord : ℕ) (wPos : Pos) {t_row : ℝ} (hWle2t : (wPos : ℝ) ≤ 2 * t_row)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hcG : 0 < cG)
    {own₀ own₁ : M → L} {a_rad : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₀ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => nativeSamplingUnitBall k)) a_rad xm)
    (E₀ : ReachedGaussianPartition
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₀)
    (trace₀ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ xm) true)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₁ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => nativeSamplingUnitBall k)) a_rad xm)
    (E₁ : ReachedGaussianPartition
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₁)
    (trace₁ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ xm) true)
    (hRowBd₀ : ∀ xm, PurchasedNormalRowBounds (R₀ xm).normal (registeredStressCoordinateMetric n) ord
      (R₀ xm).packet.window t_row B_row I_row)
    (hRowBd₁ : ∀ xm, PurchasedNormalRowBounds (R₁ xm).normal (registeredStressCoordinateMetric n) ord
      (R₁ xm).packet.window t_row B_row I_row)
    (hWinObs₀ : ∀ xm, (R₀ xm).packet.window ⊆ site.obs (own₀ xm))
    (hWinObs₁ : ∀ xm, (R₁ xm).packet.window ⊆ site.obs (own₁ xm))
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ k ≤ ord, ∀ z ∈ site.obs o,
      (wPos : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀)
    (hStageA :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template i true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template i true room).cell k).left pt l‖ ≤ B_left))
    (hStageB :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w_pt.2.1 w_pt.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp)
    {count₀ count₁ : ℕ} (hPos₀ : 0 < count₀) (hPos₁ : 0 < count₁)
    (room₀ : Fin count₀ → ↥E₀.labels) (sheet₀ : ∀ u : Fin count₀, Fin (R₀ (room₀ u).val).packet.count)
    (ctr₀ : Fin count₀ → X) (d₀ : Pos)
    (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (node₀ : ∀ u : Fin count₀, radialMomentBody (arity₀ (room₀ u)))
    (src₀ : Fin count₀ → FixedGaussianMaterial site)
    (hSrc₀ : ∀ u, (src₀ u).source = own₀ (room₀ u).val ∧ (src₀ u).center = ctr₀ u ∧
      (src₀ u).frequency =
        ((R₀ (room₀ u).val).packet.original (sheet₀ u)).frequency
          (ctr₀ u, ((R₀ (room₀ u).val).packet.original (sheet₀ u)).offset (ctr₀ u) +
            (R₀ (room₀ u).val).packet.samplingRadius •
              ((R₀ (room₀ u).val).packet.key (sheet₀ u)
                (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                  (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ u))).val))
    (hBallWin₀ : ∀ u, closedBall (ctr₀ u) ((wPos : ℝ) / 2) ⊆ (R₀ (room₀ u).val).packet.window)
    (hSep₀ : ∀ u,
      Endpoint.SpectralSeparated
        ((R₀ (room₀ u).val).packet.fieldRatio (sheet₀ u) (ctr₀ u)
          ((R₀ (room₀ u).val).packet.key (sheet₀ u)
            (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
              (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ u))))
        (site.amplitude ^ par.η))
    (room₁ : Fin count₁ → ↥E₁.labels) (sheet₁ : ∀ k : Fin count₁, Fin (R₁ (room₁ k).val).packet.count)
    (ctr₁ : Fin count₁ → X) (d₁ : Pos)
    (hd₁Eq : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (node₁ : ∀ k : Fin count₁, radialMomentBody (arity₁ (room₁ k)))
    (src₁ : Fin count₁ → FixedGaussianMaterial site)
    (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val ∧ (src₁ k).center = ctr₁ k ∧
      (src₁ k).frequency =
        ((R₁ (room₁ k).val).packet.original (sheet₁ k)).frequency
          (ctr₁ k, ((R₁ (room₁ k).val).packet.original (sheet₁ k)).offset (ctr₁ k) +
            (R₁ (room₁ k).val).packet.samplingRadius •
              ((R₁ (room₁ k).val).packet.key (sheet₁ k)
                (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                  (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ k))).val))
    (hBallWin₁ : ∀ k, closedBall (ctr₁ k) ((wPos : ℝ) / 2) ⊆ (R₁ (room₁ k).val).packet.window)
    (hSep₁ : ∀ k,
      Endpoint.SpectralSeparated
        ((R₁ (room₁ k).val).packet.fieldRatio (sheet₁ k) (ctr₁ k)
          ((R₁ (room₁ k).val).packet.key (sheet₁ k)
            (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
              (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ k))))
        (site.amplitude ^ par.η)) :
    let φ_L : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k)))
    let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
    let keyOwner_L : Reg → L := fun k => own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val
    let keyCenter_L : Reg → X := fun k => ctr₀ (idxClamp hPos₀ (Sum.elim id id k))
    let keyScale_L : Reg → Pos := fun _ => d₀
    let φ_R : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k)))
    let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
    let keyOwner_R : Reg → L := fun k => own₁ (room₁ (idxClamp hPos₁ (Sum.elim id id k))).val
    let keyCenter_R : Reg → X := fun k => ctr₁ (idxClamp hPos₁ (Sum.elim id id k))
    let keyScale_R : Reg → Pos := fun _ => d₁
    (∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) ∧
    (∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim
        (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
        (mergeLeftRightKeys keyOwner_L keyOwner_R) (mergeLeftRightKeys keyCenter_L keyCenter_R)
        (mergeLeftRightKeys keyScale_L keyScale_R)
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) := by
  intro φ_L tune_L keyOwner_L keyCenter_L keyScale_L φ_R tune_R keyOwner_R keyCenter_R keyScale_R
  have hL : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key :=
    singleBand_keySlotConditioning_of_subBall_nodes cbk hr bank rim stage par hSiteExp
      ord wPos hWle2t hcG R₀ E₀ trace₀ hRowBd₀ hWinObs₀ hGram hPosG hStageA hStageB
      hPos₀ room₀ sheet₀ ctr₀ d₀ (Or.inl rfl) hd₀Eq arity₀ shape₀ node₀ src₀ hSrc₀ hBallWin₀ hSep₀
  have hR : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim φ_R tune_R keyOwner_R keyCenter_R keyScale_R
        stage par ord wPos floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key :=
    singleBand_keySlotConditioning_of_subBall_nodes cbk hr bank rim stage par hSiteExp
      ord wPos hWle2t hcG R₁ E₁ trace₁ hRowBd₁ hWinObs₁ hGram hPosG hStageA hStageB
      hPos₁ room₁ sheet₁ ctr₁ d₁ (Or.inr rfl) hd₁Eq arity₁ shape₁ node₁ src₁ hSrc₁ hBallWin₁ hSep₁
  exact ⟨hL,
    totalize_twoBand_keySlotConditioning hPos₀ hPos₁
      (fun u => rimAffineOfMat rim (src₀ u)) (fun u => own₀ (room₀ u).val) ctr₀ d₀
      (fun k => rimAffineOfMat rim (src₁ k)) (fun k => own₁ (room₁ k).val) ctr₁ d₁
      (fun u => hL (.inl u.val)) (fun k => hR (.inl k.val))⟩

end TotalizedTwoBandConditioning


end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

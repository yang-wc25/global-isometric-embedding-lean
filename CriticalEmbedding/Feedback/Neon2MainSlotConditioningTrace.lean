import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainDrivenStages
import CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

/-!
# Radial-Room Trace to `SlotInverseConditioning` & `KeySlotConditioningWitness` Bridge (`Neon2MainSlotConditioningTrace`)

Closes the final slot-conditioning trace seam connecting:
- `OriginalTerminalTemplates` (`cbk` at full radius `r`, `book = twoPartitionHalfRadius cbk hr` at `r / 2`),
- `OriginalRadialRoomTrace (δ₁ := δ₁) bank R true` (with `HaarMenu.WindowReceipt` and `RegisteredRawWindow`),
- W2's Joint-LLL `Endpoint.SpectralSeparated (R.packet.fieldRatio j_r c θ_r) (h ^ par.η)`,
- `Neon2SlotConditioningAlgebra.cell_halfRadius_conditioning_bounds`,
- `Neon2MainSlotConditioning` (`scaleMaterialHaarRoom`, `slotInverseConditioning_of_scaled_cell`,
  `finite_halfRadius_conditioning_bounds`), and
- `Neon2RootGeometryToHermite.physicalSourceRowGeometry_of_normalMeanChart`

directly into `Neon2MainDrivenStages.KeySlotConditioningWitness` with ZERO edits to
`NativeMeasuredSmoothedShape` or `NativeSmoothedShapeElection`:

1. **`cbk_halfRadius_conditioning_bounds`**:
   Finite aggregation of `cell_halfRadius_conditioning_bounds` over all `(i, side, room, k)` cells of
   `cbk`, yielding Stage-A `(floor, cap_ang, freq, Bβ, B_left)` (before `shapeOrder` and before `I_row`)
   and Stage-B/C `I_row ↦ (B_gram, B_comp)`.
2. **`slotConditioning_of_originalRadialRoomTrace`**:
   From `OriginalRadialRoomTrace bank R true` + `SpectralSeparated (R.packet.fieldRatio j_r c θ_r) ε` +
   `FullMetricRowJetPrice`, builds the 1-slot radially scaled `MaterialHaarRoom` `P_α` satisfying
   `SlotInverseConditioning`, `‖freq‖ ≤ freq`, `‖right‖ ≤ Bβ`, `P_α.window = R.packet.window`, AND
   `(P_α.original 0).frequency (c, ...) = (R.packet.original j_r).frequency (c, ...)`.
3. **`keySlotConditioningWitness_of_radialRoom`**:
   Packages `slotConditioning_of_originalRadialRoomTrace` + `physicalSourceRowGeometry_of_normalMeanChart`
   + local phase `Set.EqOn` directly into `Neon2MainDrivenStages.KeySlotConditioningWitness`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2RootGeometryToHermite
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2MainDrivenStages
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section ConditioningTraceBridge

universe uM uL

private lemma heq_apply_eq {α : ℕ → Type*} {β : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {f₁ : α k₁ → β} {f₂ : α k₂ → β} (hf : HEq f₁ f₂)
    {x₁ : α k₁} {x₂ : α k₂} (hx : HEq x₁ x₂) : f₁ x₁ = f₂ x₂ := by
  cases hk
  cases hf
  cases hx
  rfl

/-- **Stage-A + Stage-B/C Finite Aggregation of Half-Radius Conditioning Bounds across `cbk`**:
Produces ONE Stage-A 5-tuple `(floor, cap_ang, freq, Bβ, B_left)` (strictly independent of
`shapeOrder`, `I_row`, `Fout`, `eScale`, and `state`) and ONE Stage-B/C map
`I_row ↦ (B_gram, B_comp)` valid uniformly across ALL `(i, side, room, k)` cells of `cbk`! -/
theorem cbk_halfRadius_conditioning_bounds
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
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
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {eb : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n) eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i))) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left)) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            let T := cbk.template i side room
            let cell := T.cell k
            let src := T.source k.val
            let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, cell.sectionPoint w + scale • t)
                  let ξ := src.chart (1, cell.angle pt)
                  let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
                  gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
                  ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                    (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  intro Out met
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  let P_pred : Idx → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun idx fl ca fr bβ bl =>
    let i := idx.1
    let side := idx.2.1
    let room := idx.2.2.1
    let k := idx.2.2.2
    let T := cbk.template i side room
    let cell := T.cell k
    let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let gain := radialGainFactor n α / α
          (∀ u : E n,
            fl * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ ca ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ ca ∧
          ‖α • ξ‖ ≤ fr ∧
          ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ bβ ∧
          (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ bl)
  let Q_pred : Idx → ℝ → ℝ → ℝ → Prop := fun idx I_row bg bc =>
    let i := idx.1
    let side := idx.2.1
    let room := idx.2.2.1
    let k := idx.2.2.2
    let T := cbk.template i side room
    let cell := T.cell k
    let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
          gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ bg ∧
          ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
            (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ bc
  have hPmono : ∀ idx fl₁ fl₂ ca₁ ca₂ fr₁ fr₂ bβ₁ bβ₂ bl₁ bl₂,
      fl₂ ≤ fl₁ → ca₁ ≤ ca₂ → fr₁ ≤ fr₂ → bβ₁ ≤ bβ₂ → bl₁ ≤ bl₂ →
      P_pred idx fl₁ ca₁ fr₁ bβ₁ bl₁ → P_pred idx fl₂ ca₂ fr₂ bβ₂ bl₂ := by
    intro idx fl₁ fl₂ ca₁ ca₂ fr₁ fr₂ bβ₁ bβ₂ bl₁ bl₂ hfl hca hfr hbβ hbl hP
      z_anc hz w hw scale hscale t ht α hα
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP z_anc hz w hw scale hscale t ht α hα
    exact ⟨fun u => (mul_le_mul_of_nonneg_right hfl (sq_nonneg ‖u‖)).trans (h1 u),
      h2.trans hca, h3.trans hca, h4.trans hfr, h5.trans hbβ, fun l => (h6 l).trans hbl⟩
  have hQmono : ∀ idx I bg₁ bg₂ bc₁ bc₂, bg₁ ≤ bg₂ → bc₁ ≤ bc₂ →
      Q_pred idx I bg₁ bc₁ → Q_pred idx I bg₂ bc₂ := by
    intro idx I bg₁ bg₂ bc₁ bc₂ hbg hbc hQ z_anc hz w hw hinv scale hscale t ht α hα
    obtain ⟨h1, h2⟩ := hQ z_anc hz w hw hinv scale hscale t ht α hα
    exact ⟨h1.trans hbg, h2.trans hbc⟩
  have hEach : ∀ idx : Idx, ∃ fl ca fr bβ bl : ℝ,
      0 < fl ∧ 0 < ca ∧ 0 < fr ∧ 0 < bβ ∧ 0 < bl ∧ P_pred idx fl ca fr bβ bl ∧
      ∀ I : ℝ, 0 ≤ I → ∃ bg bc : ℝ, 0 < bg ∧ 0 < bc ∧ Q_pred idx I bg bc := by
    rintro ⟨i, side, room, k⟩
    exact cell_halfRadius_conditioning_bounds (cbk.template i side room)
      (registeredStressCoordinateMetric_positive n)
      (hsmoothShape i) (hsmoothJet i) (fun _ d => nativeSamplingUnitBall_compact d) k
  obtain ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hca, hfr, hbβ, hbl, hPall, hQall⟩ :=
    finite_halfRadius_conditioning_bounds P_pred Q_pred hPmono hQmono hEach
  refine ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hca, hfr, hbβ, hbl,
    fun i side room k => hPall ⟨i, side, room, k⟩,
    fun I hI => ?_⟩
  obtain ⟨B_gram, B_comp, hbg, hbc, hQ⟩ := hQall I hI
  exact ⟨B_gram, B_comp, hbg, hbc, fun i side room k => hQ ⟨i, side, room, k⟩⟩

/-- **Exact Radial-Room Trace to Scaled 1-Slot `SlotInverseConditioning` Bridge**:
From `trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true`, `SpectralSeparated` of
`R.packet.fieldRatio j_r c θ_r`, `FullMetricRowJetPrice`, and the uniform `cbk` half-radius bounds,
constructs a 1-slot radially scaled `MaterialHaarRoom` `P_α` with `P_α.window = R.packet.window`,
`SlotInverseConditioning P_α 0 c hc t_cell ε floor cap_ang B_gram B_comp B_left`,
`‖frequency‖ ≤ freq`, `‖right‖ ≤ Bβ`, AND exact frequency match with `(R.packet.original j_r).frequency`! -/
theorem slotConditioning_of_originalRadialRoomTrace
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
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
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {i : L} {site : MixedPhysicalSite Reg L n M} {xm : M} {a : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) a xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (j_r : Fin R.packet.count)
    (c : E n) (hc : c ∈ R.packet.window)
    (θ_r : nativeRadialBodies
      (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
      (R.packet.sheet j_r) (R.packet.arity j_r))
    {ε_sep floor cap_ang freq Bβ B_left I_row B_gram B_comp : ℝ} {ord : ℕ}
    (hsep : Endpoint.SpectralSeparated (R.packet.fieldRatio j_r c θ_r) ε_sep)
    (hinv : FullMetricRowJetPrice (R.normal.metric c) ord I_row (R.normal.row c))
    (hStageA :
      let Out := E (criticalDim n - n)
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left))
    (hStageB :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp) :
    let Host := nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i)
    let laws : Host → ∀ k, Measure (NativeMarkSource 96 k) := fun _ k => volume
    let bodies : Host → ∀ k, Set (NativeMarkSource 96 k) := fun _ k => nativeSamplingUnitBall k
    ∃ (yc : E n) (P_α : MaterialHaarRoom laws bodies R.normal yc)
      (j_slot : Fin P_α.count) (hc' : c ∈ P_α.window) (t : bodies (P_α.sheet j_slot) (P_α.arity j_slot)),
      P_α.window = R.packet.window ∧
      SlotInverseConditioning P_α j_slot c hc' t ε_sep floor cap_ang B_gram B_comp B_left ∧
      (P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val) =
        (R.packet.original j_r).frequency (c, (R.packet.original j_r).offset c + R.packet.samplingRadius • θ_r.val) ∧
      ‖(P_α.original j_slot).frequency (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ freq ∧
      ‖(P_α.original j_slot).angular.right (c, (P_α.original j_slot).offset c + P_α.samplingRadius • t.val)‖ ≤ Bβ := by
  classical
  let book := twoPartitionHalfRadius cbk hr
  let met := registeredStressCoordinateMetric n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Host := nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
    (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
    (originalCutoffBody atlas chart i)
  let laws : Host → ∀ k, Measure (NativeMarkSource 96 k) := fun _ k => volume
  let bodies : Host → ∀ k, Set (NativeMarkSource 96 k) := fun _ k => nativeSamplingUnitBall k
  obtain ⟨y, N, P_old, hx, stamp, kernel, frames, menu, receipt, labels, _, hnormal, _, hwindow, _, _, hfields⟩ := trace
  subst hnormal
  have hcP : c ∈ P_old.window := hwindow ▸ hc
  let j_p : Fin P_old.count := labels.symm j_r
  have hj_eq : labels j_p = j_r := labels.apply_symm_apply j_r
  obtain ⟨read, _, _, hratio_whole, _⟩ := hfields j_p
  let θ_r' : nativeRadialBodies bodies (R.packet.sheet (labels j_p)) (R.packet.arity (labels j_p)) :=
    hj_eq ▸ θ_r
  have hθ_heq : HEq θ_r' θ_r := by subst hj_eq; rfl
  let draw := read.symm θ_r'
  let key_ang := nativeRadialAngularKey _ draw
  let α : ℝ := 1 + P_old.samplingRadius * ((nativeRadialSourceSplit _ draw.val).2 + 1 / 2)
  have hα_mem : α ∈ Icc (1 : ℝ) (1 + P_old.samplingRadius) := by
    have hsplit := (nativeRadialSourceSplit_mem_iff (bodies (P_old.sheet j_p) (P_old.arity j_p)) draw.val).mp draw.property
    have h2 := hsplit.2
    have h01 : (0 : ℝ) ≤ (nativeRadialSourceSplit _ draw.val).2 + 1 / 2 ∧
        (nativeRadialSourceSplit _ draw.val).2 + 1 / 2 ≤ 1 := by
      have habs : |(nativeRadialSourceSplit _ draw.val).2| ≤ 1 / 2 := by
        simpa [Real.norm_eq_abs] using h2
      have hlo := (abs_le.mp habs).1
      have hhi := (abs_le.mp habs).2
      constructor <;> linarith
    constructor
    · dsimp only [α]; nlinarith [P_old.radius_pos]
    · dsimp only [α]; nlinarith [P_old.radius_pos]
  have hscale_le : P_old.samplingRadius ≤ r / 2 := by
    rw [menu.radius]; exact menu.scale_le
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_mem.1
  have hα_half : α ∈ Icc (1 : ℝ) (1 + r / 2) := ⟨hα_mem.1, hα_mem.2.trans (by linarith)⟩
  have hscale_half : P_old.samplingRadius ∈ Icc (0 : ℝ) (r / 2) := ⟨P_old.radius_pos.le, hscale_le⟩
  -- Unpack `WindowReceipt` and `RegisteredRawWindow` for slot `j_p`
  obtain ⟨paid⟩ := receipt.1
  have hreg_win := receipt.2.1
  let l : bank.Label i true := (menu.index j_p).val
  let fz : book.Address i true := bank.frozen l
  obtain ⟨observer, member, hclose⟩ := hreg_win j_p
  let live : book.Address i true := bank.matched l observer member
  have hbox := paid.box j_p
  have hinto : P_old.window ⊆ Metric.ball y (paid.radius j_p) := by
    intro z hz; exact mem_iInter.mp (paid.window_eq ▸ hz).2 j_p
  -- Build the 1-slot `MaterialHaarRoom` `P_cell` directly on `fz`'s cell & `frozen_purchased_angular_field`
  let T := cbk.template i true fz.room
  let cell := T.cell fz.center
  let src := T.source fz.center.val
  let stem := (fz.mark, fz.action)
  let jet := frozen_mean_jet R.normal stem
  let offset := fun z => cell.sectionPoint (jet z)
  obtain ⟨_, _, paidScale, _, op_g, sm_g, _⟩ := T.paid fz.center
  have hscale_paid : P_old.samplingRadius ≤ paidScale := hscale_le.trans ((half_le_self hr.le).trans paidScale)
  obtain ⟨hrad, hdom, hprice⟩ := hbox
  have hyc : y ∈ Metric.ball y (paid.radius j_p) := Metric.mem_ball_self hrad
  let G_ang := frozen_purchased_angular_field (N := R.normal) (hy := hdom hyc)
    (metric := met) (basis := eb) (source := src) (cell := cell) (stem := stem)
    (opened := op_g) (smooth := sm_g) (works := (hprice y hyc).1)
    (registeredStressCoordinateMetric_positive n)
  have hoffsetSmooth : ContDiffOn ℝ ∞ offset P_old.window := by
    intro z hz
    exact ((hprice z (hinto hz)).1.2.1.comp z
      ((frozen_mean_jet_smooth R.normal stem).contDiffAt (R.normal.openDomain.mem_nhds (hdom (hinto hz))))).contDiffWithinAt
  have hinside_cell : ∀ z ∈ P_old.window, ∀ t : bodies fz.haarSheet cell.d,
      (z, offset z + P_old.samplingRadius • t.val) ∈ G_ang.guard := by
    intro z hz t
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := (hprice z (hinto hz)).1
    exact ⟨hdom (hinto hz), (hfiber P_old.samplingRadius P_old.radius_pos hscale_paid).1 t.property⟩
  have hpaid_at := fz.haar_gaussian_field_with_pair_at_scale (registry := book) (N := R.normal)
    (registeredStressCoordinateMetric_positive n) R.tensor_eq
    (fun _ _ => inferInstance) (fun _ d => nativeSamplingUnitBall_compact d)
    (fun _ d => nativeSamplingUnitBall_pos d volume)
    y (paid.direction j_p) (paid.radius j_p) hbox P_old.samplingRadius P_old.radius_pos hscale_le
  let mark_cell : E n → bodies fz.haarSheet cell.d → MeanAngularMark n :=
    fz.haarMarkAtScale (registry := book) (N := R.normal) P_old.samplingRadius
  let P_cell : MaterialHaarRoom laws bodies R.normal y :=
    { count := 1
      positiveCount := Nat.one_pos
      sheet := fun _ => fz.haarSheet
      arity := fun _ => cell.d
      mark := fun _ => mark_cell
      graph := P_old.graph
      coordinates := P_old.coordinates
      window := P_old.window
      openWindow := P_old.openWindow
      atCenter := P_old.atCenter
      basis := eb
      samplingRadius := P_old.samplingRadius
      radius_pos := P_old.radius_pos
      original := fun _ =>
        { anchor := (y, offset y)
          frequency := fun p => src.chart (1, cell.angle (frozen_mean_point (N := R.normal) cell stem p))
          angular := G_ang
          offset := offset
          offsetSmooth := hoffsetSmooth
          inside := hinside_cell
          realizes := fun z _ t => by
            change R.normal.complexColumnMark z _ _ _ (1 * nativeGaussianMass _ * 1) =
              R.normal.complexColumnMark z _ _ _ (nativeGaussianMass _)
            simp only [one_mul, mul_one] }
      inGraph := P_old.inGraph
      inDomain := P_old.inDomain
      mass := fun _ => hpaid_at.1
      integrable := fun z hz _ => (hpaid_at.2.2.2 z (hinto hz)).1
      regular := fun _ => hpaid_at.2.2.1.mono hinto }
  -- Transport `key_ang` to `t_cell : bodies fz.haarSheet cell.d` via `menu.sourceAngle`
  let t_cell : bodies fz.haarSheet cell.d :=
    ⟨menu.sourceAngle bank hx stamp kernel frames j_p key_ang.val,
     menu.sourceAngle_maps bank hx stamp kernel frames j_p key_ang.property⟩
  -- 1. Ratio equality: `P_cell.slotFieldRatio 0 c t_cell = R.packet.fieldRatio j_r c θ_r`
  have hmet_c : R.normal.metric c = met := congrFun R.metric_eq c
  have hratio_old_fz : P_old.fieldRatio j_p c key_ang =
      fz.sheetRatioAtShift (registry := book) (N := R.normal) c (P_old.samplingRadius • t_cell.val) := by
    have hshift_heq : HEq (P_old.samplingRadius • key_ang.val) (P_old.samplingRadius • t_cell.val) := by
      have hm := matchingAngularSpace_heq (menu.arity_eq j_p) key_ang.val
      have hsm : P_old.samplingRadius • t_cell.val =
          matchingAngularSpace (menu.arity_eq j_p) (P_old.samplingRadius • key_ang.val) := by
        dsimp only [t_cell, OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle]
        rw [map_smul]
      rw [hsm]
      exact matchingAngularSpace_heq (menu.arity_eq j_p) (P_old.samplingRadius • key_ang.val)
    exact heq_apply_eq (menu.arity_eq j_p) (menu.ratio_eq j_p c hmet_c) hshift_heq
  have hratio_cell : P_cell.slotFieldRatio 0 c t_cell = R.packet.fieldRatio j_r c θ_r := by
    have h1 : P_cell.slotFieldRatio 0 c t_cell =
        fz.sheetRatioAtShift (registry := book) (N := R.normal) c (P_old.samplingRadius • t_cell.val) := by
      unfold MaterialHaarRoom.slotFieldRatio OriginalTerminalTemplates.Address.sheetRatioAtShift
      dsimp only [P_cell, G_ang, frozen_purchased_angular_field, frozen_mean_point]
      rw [R.tensor_eq, hmet_c]
    have h2 : R.packet.fieldRatio (labels j_p) c θ_r' = P_old.fieldRatio j_p c key_ang :=
      hratio_whole.1 c hcP θ_r'
    have h3 : R.packet.fieldRatio (labels j_p) c θ_r' = R.packet.fieldRatio j_r c θ_r := by
      subst hj_eq; rfl
    rw [h1, ← hratio_old_fz, ← h2, h3]
  -- 2. Frequency equality with `R.packet.original j_r`
  have hfreq_old : (P_old.original j_p).frequency
        (c, (P_old.original j_p).offset c + P_old.samplingRadius • key_ang.val) =
      (P_cell.original 0).frequency (c, (P_cell.original 0).offset c + P_cell.samplingRadius • t_cell.val) := by
    have htuple := menu.sheet_gaussian_at_shift bank hx stamp kernel frames j_p c hmet_c
      P_old.samplingRadius key_ang.val 1
    simpa only [MaterialHaarRoom.sheetPolynomial, one_smul] using congrArg Prod.fst htuple
  have hfreq_eq : ((scaleMaterialHaarRoom P_cell α hα_pos).original 0).frequency
        (c, ((scaleMaterialHaarRoom P_cell α hα_pos).original 0).offset c +
          (scaleMaterialHaarRoom P_cell α hα_pos).samplingRadius • t_cell.val) =
      (R.packet.original j_r).frequency
        (c, (R.packet.original j_r).offset c + R.packet.samplingRadius • θ_r.val) := by
    have h1 := hratio_whole.2.2 c hcP θ_r'
    have h2 : (R.packet.original (labels j_p)).frequency
          (c, (R.packet.original (labels j_p)).offset c + R.packet.samplingRadius • θ_r'.val) =
        (R.packet.original j_r).frequency
          (c, (R.packet.original j_r).offset c + R.packet.samplingRadius • θ_r.val) := by
      subst hj_eq; rfl
    rw [← h2, h1, hfreq_old]
    rfl
  -- 3. Apply Stage-A & Stage-B/C half-radius conditioning bounds at `(fz.room, fz.center)`
  have hdist_c : dist (jet c) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
    (hclose c hcP).le
  have hA := hStageA fz.room fz.center observer live.selected (jet c) hdist_c
    P_old.samplingRadius hscale_half t_cell.val t_cell.property α hα_half
  have hRinv : ∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
      (jet c).2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row :=
    fullMetricRowJetPrice_rightInverse hinv
  have hB := hStageB fz.room fz.center observer live.selected (jet c) hdist_c hRinv
    P_old.samplingRadius hscale_half t_cell.val t_cell.property α hα_half
  have hcorank₀ : Module.finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row c)
      ((P_cell.original 0).frequency (c, (P_cell.original 0).offset c + P_cell.samplingRadius • t_cell.val))).ker = 2 := by
    rw [R.tensor_eq]
    exact mixedStressPencil_ker_finrank_of_works (hprice c (hinto hcP)).1
      (hinside_cell c hcP t_cell).2
  have hcond : SlotInverseConditioning (scaleMaterialHaarRoom P_cell α hα_pos) 0 c hcP t_cell
      ε_sep floor cap_ang B_gram B_comp B_left := by
    refine slotInverseConditioning_of_scaled_cell P_cell rfl α hα_pos 0 c hcP t_cell
      ε_sep floor cap_ang B_gram B_comp B_left
      (hratio_cell.symm ▸ hsep) hcorank₀ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2.2 ?_ ?_
    · change gramPriceMajorant n (α • phaseRowGram
        (nativePhysicalPair R.normal.stress (R.normal.metric c) eb (R.normal.row c) (fderiv ℝ R.normal.row c) _ _ _).1
        (nativePhysicalPair R.normal.stress (R.normal.metric c) eb (R.normal.row c) (fderiv ℝ R.normal.row c) _ _ _).2) ≤ B_gram
      rw [R.tensor_eq, hmet_c]
      exact hB.1
    · change ContinuousLinearMap.opNorm (E := StrongDual ℝ (R.normal.row c).ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection R.normal.stress (R.normal.row c) _) ≤ B_comp
      rw [R.tensor_eq]
      exact hB.2
  exact ⟨y, scaleMaterialHaarRoom P_cell α hα_pos, 0, hcP, t_cell, hwindow.symm,
    hcond, hfreq_eq, hA.2.2.2.1, hA.2.2.2.2.1⟩

/-- **Generic Local Phase Extension to `rim.affine` Pointwise Agreement**:
For ANY `D : LocalMaterialPhase n M` with `D.chart = site.chart o`, `D.phase = GaussianPrimary.phase ξ c`,
and `closedBall c (w / 2) ⊆ D.body`, ANY `ext : MaterialPhaseExtension D` agrees pointwise (`Set.EqOn`)
with `(rim.affine site.center site.scale o ξ (-(ξ c))).phase` on `(site.chart o).symm '' closedBall c (w / 2)`.
Covers BOTH Band 0 (`(src₀ j).extension`) AND Band 1 (`twoPartitionWideBand1Phase`) identically! -/
theorem localPhaseExtension_eqOn_rim_affine
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    (site : MixedPhysicalSite Reg L n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (o : L) (c : E n) (ξ : StrongDual ℝ (E n)) (w : Pos)
    (D : LocalMaterialPhase n M) (ext : MaterialPhaseExtension D)
    (hChart : D.chart = site.chart o)
    (hPhase : D.phase = GaussianPrimary.phase ξ c)
    (hBallBody : Metric.closedBall c ((w : ℝ) / 2) ⊆ D.body)
    (hBallWin : (site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2) ⊆ site.window o) :
    Set.EqOn ext.phase
      (rim.affine site.center site.scale o ξ (-(ξ c))).phase
      ((site.chart o).symm '' Metric.closedBall c ((w : ℝ) / 2)) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzD : z ∈ D.body := hBallBody hz
  have hzTgt : z ∈ (site.chart o).target := by
    rw [← hChart]
    exact D.inChart (D.bodyIn hzD)
  have h1 : ext.phase ((site.chart o).symm z) = ξ z + (-(ξ c)) := by
    have hA := ext.agrees (ext.bodyIn hzD)
    change ext.phase (D.chart.symm z) = D.phase z at hA
    rw [hChart, hPhase] at hA
    rw [hA]
    change ξ (z - c) = ξ z + (-(ξ c))
    rw [map_sub, sub_eq_add_neg]
  have hpWin : (site.chart o).symm z ∈ site.window o := hBallWin ⟨z, hz, rfl⟩
  have hpRim : (site.chart o).symm z ∈ rim.body o := interior_subset (rim.protects o hpWin)
  have hzRimBody : z ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c))).body :=
    ⟨(site.chart o).symm z, hpRim, (site.chart o).right_inv hzTgt⟩
  have h2 : (rim.affine site.center site.scale o ξ (-(ξ c))).phase ((site.chart o).symm z) =
      ξ z + (-(ξ c)) := by
    exact (rim.affine site.center site.scale o ξ (-(ξ c))).agrees
      ((rim.affine site.center site.scale o ξ (-(ξ c))).bodyIn hzRimBody)
  exact h1.trans h2.symm

/-- **One-Call `KeySlotConditioningWitness` Assembler (`keySlotConditioningWitness_of_radialRoom`)**:
Combines `slotConditioning_of_originalRadialRoomTrace`, `physicalSourceRowGeometry_of_normalMeanChart`,
and `localPhaseExtension_eqOn_rim_affine` to construct `KeySlotConditioningWitness.{uM, uL, 0}`
directly for ANY Band-0 or Band-1 key whose room carries `OriginalRadialRoomTrace`,
`SpectralSeparated`, `PurchasedNormalRowBounds`, `FirstArrayOrderAt` map bounds, and a local
affine phase extension covering `closedBall c (w / 2)`! -/
theorem keySlotConditioningWitness_of_radialRoom
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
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
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (ord : ℕ) (w : Pos)
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hcG : 0 < cG)
    (key : Reg)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (hdEq : (keyScale key : ℝ) = Real.sqrt (site.amplitude ^ x_exp))
    (hwaveEq : wave key = (keyScale key : ℝ) ^ 2)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    {xm : M} {a_rad : ℝ}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site (keyOwner key) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => nativeSamplingUnitBall k)) a_rad xm)
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
    (j_r : Fin R.packet.count)
    (hc : keyCenter key ∈ R.packet.window)
    (θ_r : nativeRadialBodies
      (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
          (originalCutoffBody atlas chart (keyOwner key))) k => nativeSamplingUnitBall k)
      (R.packet.sheet j_r) (R.packet.arity j_r))
    (hsep : Endpoint.SpectralSeparated (R.packet.fieldRatio j_r (keyCenter key) θ_r) (site.amplitude ^ par.η))
    {t_row : ℝ}
    (hRowBounds : PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) ord R.packet.window
      t_row B_row I_row)
    (hWle2t : (w : ℝ) ≤ 2 * t_row)
    (hWinObs : R.packet.window ⊆ site.obs (keyOwner key))
    (hBallWin : Metric.closedBall (keyCenter key) ((w : ℝ) / 2) ⊆ R.packet.window)
    (hPhaseEq : Set.EqOn (phase key)
      (rim.affine site.center site.scale (keyOwner key)
        ((R.packet.original j_r).frequency
          (keyCenter key, (R.packet.original j_r).offset (keyCenter key) + R.packet.samplingRadius • θ_r.val))
        (-((R.packet.original j_r).frequency
          (keyCenter key, (R.packet.original j_r).offset (keyCenter key) + R.packet.samplingRadius • θ_r.val)
          (keyCenter key)))).phase
      ((site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) ((w : ℝ) / 2)))
    (hGram : ∀ z ∈ R.packet.window ∩ (site.chart (keyOwner key)).target, ∀ v : E n,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart (keyOwner key)).symm : E n → M)) z v‖ ^ 2)
    (hPos : ∀ k ≤ ord, ∀ z ∈ R.packet.window ∩ (site.chart (keyOwner key)).target,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart (keyOwner key)).symm : E n → M)) z‖ ≤ G₀)
    (hStageA :
      let Out := E (criticalDim n - n)
      ∀ (room : cbk.rooms (keyOwner key) true) (k : (cbk.template (keyOwner key) true room).centers),
        let T := cbk.template (keyOwner key) true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left))
    (hStageB :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (room : cbk.rooms (keyOwner key) true) (k : (cbk.template (keyOwner key) true room).centers),
        let T := cbk.template (keyOwner key) true room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w_pt.2.1 w_pt.2.2 ξ (cell.right pt) (cell.left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp) :
    KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim phase wave keyOwner keyCenter keyScale
      stage par ord w floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key := by
  have hinv_c : FullMetricRowJetPrice (R.normal.metric (keyCenter key)) ord I_row (R.normal.row (keyCenter key)) := by
    rw [R.metric_eq]
    exact hRowBounds.1 (keyCenter key) hc
  obtain ⟨yc, P_α, j_slot, hc', t_cell, hwinEq, hcond, hfreqEq, hfreqBd, hrightBd⟩ :=
    slotConditioning_of_originalRadialRoomTrace cbk hr bank R trace j_r (keyCenter key) hc θ_r
      hsep hinv_c hStageA hStageB
  have hδLe : site.δ ≤ (keyScale key : ℝ) ^ 2 := by
    rw [hdEq, Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ x_exp
    rw [hsiteExp]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases hband with rfl | rfl
    · linarith only [par.beta_pos]
    · exact le_rfl
  let Ω := P_α.window ∩ (site.chart (keyOwner key)).target
  have hΩopen : IsOpen Ω := P_α.openWindow.inter (site.chart (keyOwner key)).open_target
  have hΩsubDom : Ω ⊆ R.normal.domain := Set.inter_subset_left.trans P_α.inDomain
  have hΩsubWin : Ω ⊆ R.packet.window := Set.inter_subset_left.trans (hwinEq.le)
  have hΩeq : Ω = R.packet.window ∩ (site.chart (keyOwner key)).target := by
    dsimp only [Ω]; rw [hwinEq]
  have hGeom := physicalSourceRowGeometry_of_normalMeanChart site (keyOwner key) R.normal
    (registeredStressCoordinateMetric n) hRowBounds Ω hΩopen hΩsubDom hΩsubWin w hWle2t hcG
    (by rw [hΩeq]; exact hGram) (by rw [hΩeq]; exact hPos)
  refine ⟨x_exp, hband, hdEq, hwaveEq, hδLe,
    nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (keyOwner key)) j₀ g
      (originalCutoffBody atlas chart (keyOwner key)),
    fun _ k => volume, fun _ k => nativeSamplingUnitBall k,
    yc, R.normal, P_α, j_slot, hc', t_cell, t_row,
    (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead R.normal.stress l‖) * B_row,
    1 + I_row, 2, 1,
    R.metric_eq, R.tensor_eq, hcond, hfreqBd, hrightBd,
    hwinEq.symm ▸ hRowBounds, hWle2t, ?_, hGeom, hwinEq.symm ▸ hWinObs, hwinEq.symm ▸ hBallWin⟩
  simpa only [hfreqEq] using hPhaseEq

end ConditioningTraceBridge

#print axioms cbk_halfRadius_conditioning_bounds
#print axioms slotConditioning_of_originalRadialRoomTrace
#print axioms localPhaseExtension_eqOn_rim_affine
#print axioms keySlotConditioningWitness_of_radialRoom

end CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace

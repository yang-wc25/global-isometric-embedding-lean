import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainSubBallQuadratureAggregate
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainCokernelFloor
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets

/-!
# Finite `cbk` Half-Radius Tube Aggregations (`Neon2MainCbkAggregate`)

Aggregates compact-tube cell bounds across `cbk : OriginalTerminalTemplates`:
1. **`cbk_halfRadius_cokernel_and_box_bounds`**:
   Aggregates `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds` across `cbk`.
2. **`cbk_halfRadius_pullback_slow_jets`**:
   Aggregates `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets` across `cbk` and all
   `dim ≤ dimMax` (`Ang = EuclideanSpace ℝ (Fin dim)`).
3. **`cbk_halfRadius_groundStress_lip_and_jets`**:
   Aggregates `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets` across `cbk`.

Re-exports `Neon2MainRadialHaarSpec` and `Neon2MainSubBallQuadratureAggregate` cleanly.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainCbkAggregate

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section CbkAggregations

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore

universe uM uL

/-- Finite `cbk` aggregation of `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds`. -/
theorem cbk_halfRadius_cokernel_and_box_bounds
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
    {qFrame : ℕ} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = qFrame + n)
    {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i))) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := α • src.chart (1, cell.angle pt)
              let H := α • cell.hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ M_br) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ c_intr : ℝ, 0 < c_intr ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            let T := cbk.template i side room
            let cell := T.cell k
            let src := T.source k.val
            let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, cell.sectionPoint w + scale • t)
                  let ξ := α • src.chart (1, cell.angle pt)
                  ∀ q : StressCoordinateModel n, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (cell.left pt) q := by
  classical
  intro Out met eb
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  let P_pred : Idx → ℝ → ℝ → ℝ → ℝ → Prop := fun idx cp mx mbr mll =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          let H := α • cell.hessian pt
          (∀ v : EuclideanSpace ℂ (Fin n),
            cp * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
          ‖ξ‖ ≤ mx ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ mbr) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ mll) ∧
          Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
          NativePhysicalSampleAt j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H
  let Q_pred : Idx → ℝ → ℝ → Prop := fun idx I_row ci =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := cbk.template i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
           outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          ∀ q : StressCoordinateModel n, ci * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (cell.left pt) q
  have hPmono : ∀ idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂, c₂ ≤ c₁ → m₁ ≤ m₂ → b₁ ≤ b₂ → l₁ ≤ l₂ →
      P_pred idx c₁ m₁ b₁ l₁ → P_pred idx c₂ m₂ b₂ l₂ := by
    intro idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂ hc hm hb hl hP z_anc hz w hw sc hsc t ht α hα
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP z_anc hz w hw sc hsc t ht α hα
    exact ⟨fun v => (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)).trans (h1 v),
      h2.trans hm, fun a => (h3 a).trans hb, fun a => (h4 a).trans hl, h5, h6⟩
  have hQmono : ∀ idx I c₁ c₂, c₂ ≤ c₁ → Q_pred idx I c₁ → Q_pred idx I c₂ := by
    intro idx I c₁ c₂ hc hQ z_anc hz w hw hinv sc hsc t ht α hα q
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖q‖)).trans (hQ z_anc hz w hw hinv sc hsc t ht α hα q)
  have hEach : ∀ idx : Idx, ∃ c m b l : ℝ, 0 < c ∧ 0 < m ∧ 0 < b ∧ 0 < l ∧ P_pred idx c m b l ∧
      ∀ I : ℝ, 0 ≤ I → ∃ ci : ℝ, 0 < ci ∧ Q_pred idx I ci := by
    rintro ⟨i, side, room, k⟩
    exact cell_halfRadius_cokernel_and_box_bounds hDimS (cbk.template i side room)
      (hsmoothShape i) (hsmoothJet i) (fun _ d => nativeSamplingUnitBall_compact d) k
  obtain ⟨c_pd, M_ξ, M_br, M_ll, hc, hm, hb, hl, hPall, hQall⟩ :=
    finite_halfRadius_cokernel_and_box_bounds P_pred Q_pred hPmono hQmono hEach
  refine ⟨c_pd, M_ξ, M_br, M_ll, hc, hm, hb, hl, fun i side room k => hPall ⟨i, side, room, k⟩, fun I hI => ?_⟩
  obtain ⟨ci, hci, hQi⟩ := hQall I hI
  exact ⟨ci, hci, fun i side room k => hQi ⟨i, side, room, k⟩⟩

/-- Finite `cbk × Fin (dimMax + 1)` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets`. -/
theorem cbk_halfRadius_pullback_slow_jets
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
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (Q_quad dimMax : ℕ) (R_row₂ C_ratio : ℝ) (hR : 0 ≤ R_row₂) (hC : 0 ≤ C_ratio) :
    let Out := E qFrame
    let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
    let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
    ∃ L_hx L_slow : ℝ, 1 ≤ L_hx ∧ 0 ≤ L_slow ∧
      ∀ (dim : ℕ), dim ≤ dimMax →
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ (stem : Stem) (O_big : Set (E n)) (opObig : IsOpen O_big)
          (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
          (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
          (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
          (row : E n → (StressCoordinateModel n →L[ℝ] Out)) (hRowSm : ContDiffOn ℝ ∞ row O_big)
          (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
          (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
          (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
          (c₀ : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin dim))) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × EuclideanSpace ℝ (Fin dim) => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (s₀ : NativeMarkSource 96 cell.d) (L_s : EuclideanSpace ℝ (Fin dim) →L[ℝ] NativeMarkSource 96 cell.d)
          (α₀ : ℝ) (L_α : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
          (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
          (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ K_shift)
          (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
          let pt (q : E n × EuclideanSpace ℝ (Fin dim)) :=
            let wq : Raw := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
            (wq, cell.sectionPoint wq + (s₀ + L_s q.2))
          let H_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • cell.hessian (pt q)
          let ξ_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
          let hx_q (q : E n × EuclideanSpace ℝ (Fin dim)) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap) := by
  classical
  intro Out Stem Raw
  let Idx := Fin (dimMax + 1) × Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  choose lh ls hlh1 hls0 hSpec using fun idx : Idx =>
    cell_halfRadius_pullback_slow_jets (cbk.template idx.2.1 idx.2.2.1 idx.2.2.2.1)
      (hsmoothShape idx.2.1) (hsmoothJet idx.2.1) (fun _ d => nativeSamplingUnitBall_compact d)
      idx.2.2.2.2 Q_quad R_row₂ C_ratio hR hC (EuclideanSpace ℝ (Fin idx.1.val))
  let L_hx : ℝ := max 1 (∑ idx : Idx, lh idx)
  let L_slow : ℝ := ∑ idx : Idx, ls idx
  have hLhGe (idx : Idx) : lh idx ≤ L_hx :=
    (Finset.single_le_sum (fun u _ => zero_le_one.trans (hlh1 u)) (Finset.mem_univ idx)).trans (le_max_right 1 _)
  have hLsGe (idx : Idx) : ls idx ≤ L_slow :=
    Finset.single_le_sum (fun u _ => hls0 u) (Finset.mem_univ idx)
  refine ⟨L_hx, L_slow, le_max_left 1 _, Finset.sum_nonneg fun u _ => hls0 u, ?_⟩
  intro dim hdim i side room k T cell src K_shift nominal z_anc hz stem O_big opObig b w_big hbw
    gap hgap hgap1 hRatioGap row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps
    s₀ L_s α₀ L_α hLsNorm hLαNorm hShiftMem hαMem pt H_q ξ_q hx_q
  let idx : Idx := ⟨⟨dim, Nat.lt_succ_of_le hdim⟩, ⟨i, side, room, k⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, hBr, hLl⟩ := hSpec idx z_anc hz stem O_big opObig b w_big hbw gap hgap hgap1
    hRatioGap row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm
    hShiftMem hαMem
  refine ⟨⟨h1, jetBudget_increase h2 (hLhGe idx), fun r' hr1 hrQ q hq =>
      (h3 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩,
    fun a => ⟨(hBr a).1, jetBudget_increase (hBr a).2.1 (hLhGe idx), fun r' hr1 hrQ q hq =>
      ((hBr a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩,
    fun a => ⟨(hLl a).1, jetBudget_increase (hLl a).2.1 (hLhGe idx), fun r' hr1 hrQ q hq =>
      ((hLl a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right (hLsGe idx) hgap.le)⟩⟩

/-- Finite `cbk` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets`. -/
theorem cbk_halfRadius_groundStress_lip_and_jets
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
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (I_row R_row₂ : ℝ) (hI : 0 ≤ I_row) (hR : 0 ≤ R_row₂) (N_ord : ℕ) :
    let Out := E qFrame
    let met := registeredStressCoordinateMetric n
    let Stem := (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out)
    let Raw := Stem × ((StressCoordinateModel n →L[ℝ] Out) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] Out))
    ∃ C_osc B_raw_col : ℝ, 0 ≤ C_osc ∧ 0 ≤ B_raw_col ∧
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let T := cbk.template i side room
        let cell := T.cell k
        let src := T.source k.val
        let K_shift : Set (NativeMarkSource 96 cell.d) :=
          (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall cell.d)
        let nominal : Stem → Raw := fun q =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w : Raw, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
            ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, cell.sectionPoint w + sh₁)
              let p₂ := (w, cell.sectionPoint w + sh₂)
              ‖rawGroundColumn j₀ met F_fr w.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
               rawGroundColumn j₀ met F_fr w.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ (stem : Stem) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
            (row : E n → (StressCoordinateModel n →L[ℝ] Out)) (frame : E n → (Out →L[ℝ] E (criticalDim n)))
            (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
            (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
            (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
            (hFrJet : WeightedJetBound N_ord w_big O frame 2)
            (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
            (hInv : ∀ x ∈ O, ∃ R_inv : Out →L[ℝ] StressCoordinateModel n, (row x).comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row),
            let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
              let wx : Raw := (stem, (row x, fderiv ℝ row x))
              let px := (wx, cell.sectionPoint wx + sh)
              rawGroundColumn j₀ met (frame x) (row x) (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
              IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col) := by
  classical
  intro Out met Stem Raw
  let Idx := Σ (i : L) (side : Bool) (room : cbk.rooms i side), (cbk.template i side room).centers
  choose co br hco0 hbr0 hSpec using fun idx : Idx =>
    cell_halfRadius_groundStress_lip_and_jets (registeredStressCoordinateMetric_positive n)
      (cbk.template idx.1 idx.2.1 idx.2.2.1) (hsmoothShape idx.1) (hsmoothJet idx.1)
      (fun _ d => nativeSamplingUnitBall_compact d) idx.2.2.2 I_row R_row₂ hI hR N_ord
  let C_osc : ℝ := ∑ idx : Idx, co idx
  let B_raw_col : ℝ := ∑ idx : Idx, br idx
  have hCoGe (idx : Idx) : co idx ≤ C_osc := Finset.single_le_sum (fun u _ => hco0 u) (Finset.mem_univ idx)
  have hBrGe (idx : Idx) : br idx ≤ B_raw_col := Finset.single_le_sum (fun u _ => hbr0 u) (Finset.mem_univ idx)
  refine ⟨C_osc, B_raw_col, Finset.sum_nonneg fun u _ => hco0 u, Finset.sum_nonneg fun u _ => hbr0 u, ?_⟩
  intro i side room k T cell src K_shift nominal
  let idx : Idx := ⟨i, side, room, k⟩
  refine ⟨fun z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂ =>
      ((hSpec idx).1 z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂).trans
        (mul_le_mul_of_nonneg_right (hCoGe idx) (add_nonneg dist_nonneg (abs_nonneg _))),
    fun z_anc hz stem O opO w_big row frame hRowSm hFrSm hRowJet hRowDerivJet hFrJet hInTube hInv => ?_⟩
  obtain ⟨hWj, hPt⟩ := (hSpec idx).2 z_anc hz stem O opO w_big row frame hRowSm hFrSm
    hRowJet hRowDerivJet hFrJet hInTube hInv
  refine ⟨hWj, fun sh hsh α hα => ?_⟩
  obtain ⟨hSm, hJb⟩ := hPt sh hsh α hα
  exact ⟨hSm, Finset.sum_nonneg fun u _ => hbr0 u, fun j hj x hx => (hJb.2 j hj x hx).trans (hBrGe idx)⟩

end CbkAggregations

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate

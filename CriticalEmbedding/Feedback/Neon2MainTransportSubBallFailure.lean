import CriticalEmbedding.Coefficients.NativeElectionRegisteredRoomCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainRadialDimensions

/-!
# Per-Sheet Spectral Failure Measure Bound (`Neon2MainTransportSubBallFailure`)

Standalone, zero-blocker slice of `Neon2MainTransportSubBall` exporting
`room_sheet_failure_bound_on_unitBall` directly against verified `NativeElectionRegisteredRoomCore`.
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBall

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section TraceAndSubBall

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

universe uM uL

private lemma castMarkSource_mem_nativeRadialBodies {Host : Type*} {s : Host} {d l : ℕ}
    (hEq : d + 1 = l) {u : NativeMarkSource 96 (d + 1)}
    (hu : u ∈ nativeRadialBody (nativeSamplingUnitBall d)) :
    castMarkSource hEq u ∈
      nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l := by
  cases hEq; exact hu

private lemma sheet_failure_eq_cast {Host : Type*} {s : Host} {d l : ℕ} (hEq : d + 1 = l)
    (f : nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l → ℝ) (ε₀ : ℝ) :
    compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d))
      (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))
      (spectralFailure (fun u : nativeRadialBody (nativeSamplingUnitBall d) =>
        f ⟨castMarkSource hEq u.val, castMarkSource_mem_nativeRadialBodies hEq u.property⟩) ε₀) =
    compactMaterialHaar (nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) s l)
      (nativeRadialLaws (fun (_ : Host) k => (volume : Measure (NativeMarkSource 96 k))) s l)
      (spectralFailure f ε₀) := by
  cases hEq; rfl

/-- Converts `OriginalRadialRoomTrace.ordinary_sheet_price` directly into the `compactMaterialHaar`
spectral failure measure bound on `nativeRadialBody (nativeSamplingUnitBall (arity j))` along
`hShape : R.packet.arity = fun j => arity j + 1`. -/
theorem room_sheet_failure_bound_on_unitBall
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
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    (j : Fin R.packet.count) (z₀ : E n) (hz₀ : z₀ ∈ R.packet.window)
    (ε₀ : ℝ) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
    let K := nativeRadialBody (nativeSamplingUnitBall (arity j))
    let hj : arity j + 1 = R.packet.arity j := (congrFun hShape j).symm
    let θOf : K → nativeRadialBodies
        (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
            (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)
        (R.packet.sheet j) (R.packet.arity j) :=
      fun u => ⟨castMarkSource hj u.val, castMarkSource_mem_nativeRadialBodies hj u.property⟩
    compactMaterialHaar K (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
      (spectralFailure (fun u : K => R.packet.fieldRatio j z₀ (θOf u)) ε₀) ≤
      ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
  intro K hj θOf
  have hOrig := trace.ordinary_sheet_price (anchors := bank)
    (fun _ _ => inferInstance) (fun _ _ => nativeSamplingUnitBall_compact _) j z₀ hz₀ ε₀ hε0 hε1
  have hFin : R.packet.sheetLaw j (spectralFailure (R.packet.fieldRatio j z₀) ε₀) ≠ ⊤ := by
    letI : IsFiniteMeasure (R.packet.sheetLaw j) :=
      (compactMaterialHaar_spec _ _ (R.compact j)).1
    exact measure_ne_top _ _
  have hENN : R.packet.sheetLaw j (spectralFailure (R.packet.fieldRatio j z₀) ε₀) ≤
      ENNReal.ofReal (bank.ordinaryRatioBudget * ε₀ / a) := by
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hOrig
  rw [sheet_failure_eq_cast hj (R.packet.fieldRatio j z₀) ε₀]
  exact hENN

end TraceAndSubBall


end CriticalEmbedding.Feedback.Neon2MainTransportSubBall

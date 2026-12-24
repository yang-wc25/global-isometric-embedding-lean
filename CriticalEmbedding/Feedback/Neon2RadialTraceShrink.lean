import CriticalEmbedding.Feedback.Neon2TwoBandRoomTransport
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativePurchasedTerminalWidthsCore

/-!
# Radial Room Trace Radius-Shrinking Transport (`Neon2RadialTraceShrink`)

Modular zero-blocker lemma extracted from `Neon2TwoBandStage2Bridge.lean`:
- `originalRadialRoomTrace_shrinkRadius`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
private local instance nativeMark_borel (k : ℕ) : BorelSpace (SignedPencils.P04.NativeMarkSource 96 k) := by
  unfold SignedPencils.P04.NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance
private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

universe u v

section RadialTraceShrink

set_option backward.isDefEq.respectTransparency true in
private theorem dividedGaussian_mark_eq {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := h) site i tensor met laws bodies a xm)
    (part : E n → ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part)
    (inside : tsupport part ⊆ R.active)
    (order : ℕ) (j : Fin R.packet.count) (θ : R.packet.commonBody) (d₀ : ℝ) (z : E n) :
    ((R.dividedGaussian part reg cc inside order).menu j).mark θ (d₀, z) =
      R.packet.sheetPolynomial j (R.ground.gate z)
        (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) d₀ :=
  rfl

/-- Shrinking the radius of an `OriginalSpatialSiteRoom` preserves `OriginalRadialRoomTrace`
(both registered and unregistered), because `center, normal, packet, window` are untouched and
`active₂ ⊆ active`. -/
theorem originalRadialRoomTrace_shrinkRadius {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
    {z : NativeInteger n hpos (fun _ => 0)} {mM : MasterChoices n}
    {ε : ℝ} {rawF : «D».Inputs → M → ℝ}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B'}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {chart : «ι» → M} {met : S ≃L[ℝ] StrongDual ℝ S} {radius : ℝ}
    {book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := atlas) (g := g) (spray := live) (q := q) (fields := fields)
      j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) radius}
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
    {bank : book.Anchors δ₁ hδ hsmall}
    {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {a : ℝ}
    {R : OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i))
      site i j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) a xm}
    {keepReg : Bool}
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R keepReg)
    (r₂ : ℝ) (hr₂pos : 0 < r₂) (hr₂le : r₂ ≤ R.radius) :
    OriginalRadialRoomTrace (δ₁ := δ₁) bank
      (originalSpatialSiteRoom_shrinkRadius R r₂ hr₂pos hr₂le) keepReg :=
  Exists.elim trace fun y h1 =>
  Exists.elim h1 fun N h2 =>
  Exists.elim h2 fun P h3 =>
  Exists.elim h3 fun hx h4 =>
  Exists.elim h4 fun stamp h5 =>
  Exists.elim h5 fun kernel h6 =>
  Exists.elim h6 fun frame h7 =>
  Exists.elim h7 fun menu h8 =>
  Exists.elim h8.2 fun labels h9 =>
  ⟨y, N, P, hx, stamp, kernel, frame, menu, h8.1, labels,
    h9.1, h9.2.1, h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2.1,
    fun j =>
      Exists.elim (h9.2.2.2.2.2.2 j) fun read h10 =>
      ⟨read, h10.1, h10.2.1, h10.2.2.1,
        fun part reg cc inside order z₂ θ d₀ => by
          have hSub : Metric.ball R.center r₂ ⊆ Metric.ball R.center R.radius := Metric.ball_subset_ball hr₂le
          have hMarkEq :
              (((originalSpatialSiteRoom_shrinkRadius R r₂ hr₂pos hr₂le).dividedGaussian part reg cc
                inside order).menu (labels j)).mark θ (d₀, z₂.val) =
              ((R.dividedGaussian part reg cc (inside.trans hSub) order).menu (labels j)).mark θ (d₀, z₂.val) :=
            (dividedGaussian_mark_eq (originalSpatialSiteRoom_shrinkRadius R r₂ hr₂pos hr₂le)
              part reg cc inside order (labels j) θ d₀ z₂.val).trans
              (dividedGaussian_mark_eq R part reg cc (inside.trans hSub) order (labels j) θ d₀ z₂.val).symm
          have h0 := h10.2.2.2 part reg cc (inside.trans hSub) order ⟨z₂.val, hSub z₂.property⟩ θ d₀
          have hFreq := congrArg (fun m => m.frequency) hMarkEq
          have hDamp := congrArg (fun m => m.damping) hMarkEq
          have hChirp := congrArg (fun m => m.chirp) hMarkEq
          exact ⟨hFreq.trans h0.1, hDamp.trans h0.2.1, hChirp.trans h0.2.2.1, h0.2.2.2.1,
            fun K hK hConv hSubK v J hJ fee hFee zref hzref hzK trans =>
              hFreq.symm ▸ h0.2.2.2.2 K hK hConv hSubK v J hJ fee hFee zref hzref hzK trans⟩⟩⟩

end RadialTraceShrink

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

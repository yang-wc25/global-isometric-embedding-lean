import CriticalEmbedding.Feedback.Neon2RoomTemplateJets
import CriticalEmbedding.Feedback.Neon2Band1Geometry
import CriticalEmbedding.Feedback.Neon2Stage0WeightedJets
import CriticalEmbedding.Coefficients.NativeElectionProductMass
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom
import CriticalEmbedding.Coefficients.NativePlacedFiniteMaterialTables
import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Coefficients.NativeAngularMomentLayouts
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-!
# Shared Two-Band Room Construction & Partition Assembly (`Neon2TwoBandRootRooms`)

Zero-blocker modular room-assembly core extracted from `Neon2TwoBandRootEntrance.lean`
(lines 1142–1665), cleanly decoupled from `NativeSmoothedShapeElection`,
`NativeMeasuredAnchoredQuarticStages`, `NativeElectionRadialPrimaryBudget`, and
`physicalMixedSite` unfolding (parameterized over an abstract `site : MixedPhysicalSite`):

1. `twoBand_root_single_room_at_point`: At a single manifold point `xm : M`, purchases ONE
   `OriginalSpatialSiteRoom` via `purchaseRadialFirstBall_at_reference` carrying BOTH:
   - ALL Band-0 certificates (`PolynomialGaussianBounds`, `JointCoefficientPrice J`,
     `productMassFee`, `PhysicalMeanPrice`, `OriginalRadialRoomTrace bank room true`,
     `PurchasedNormalRowBounds J`), AND
   - ALL Band-1 arbitrary-order `J₂` room template & Gaussian jets (`hWinNorm`, `hWinMargin`,
     `hWinRawJet`, `hWinGaussJet` on ALL of `room.packet.window`, plus `PurchasedNormalRowBounds J₂`
     and `WeightedJetBound J₂` on `closedBall room.center (2 * t_big)`).
2. `twoBand_root_assemble_partitions`: From the per-point room witness `individual : ∀ xm : M, ...`,
   extracts ONE shared room family `R` and simultaneously builds:
   - Band-0 partition `E₀ : ReachedGaussianPartition R` with `PhysicalBumps`, `admitsBand`,
     `shared_density_on_larger_scale` (`WeightedJetBound` + `(1/2) ≤ ∑ intensities`),
   - Band-1 coarse partition `E₀c` (radius `32 * d₀`) via `exists_coarse_band1_partition` +
     unconditional `admitsBand_coarse_band1`, and
   - Arbitrary-order `J₂` room template & Gaussian jets at width `w = t / 128` on ALL of
     `(R xm).packet.window`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2TwoBandRootRooms

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
open CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
open scoped CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances
open scoped CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype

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
private local instance chartFormDualNorm {n : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

universe u

/-! ## Section 1: Per-Point Shared Room Construction -/

theorem twoBand_root_single_room_at_point
    {n : ℕ} {M indices : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype indices]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} (hmetPos : ∀ v : S, v ≠ 0 → 0 < met v v)
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) indices n M} {chart : indices → M}
    {g : Reference.Draft.Metric n M}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {rHalf : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := site.atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) rHalf)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ rHalf}
    (bank : book.Anchors δ₁ hδ hsmall)
    {i : indices} {xm : M} {y : E n} {angularScale : ℝ}
    (hx : xm ∈ (extChartAt 𝓘(ℝ, E n) (chart i)).source)
    (chartBack : (site.chart i).symm y = xm)
    {N : NormalMeanChart S (criticalDim n - n) site.reference (site.chart i) site.σ}
    (stress : N.stress = j₀) (metN : N.metric = fun _ => met)
    {P : MaterialHaarRoom (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ k => nativeSamplingUnitBall k) N y}
    {t t_big : ℝ} (ht : 0 < t) (htLeBig : t ≤ t_big)
    (window : P.window = Metric.ball y t)
    (forcing : EqOn N.forcing ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart i) site.demand.val) P.window)
    (physicalBall : Metric.closedBall y (t / 2) ⊆ CenteredGaussianMenu.sourceInterior site i)
    {stamp : HeldChartMark (E n) (n / 20)}
    {kernel : Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, E n) M) xm)}
    {frames : (u : M) → E ((2 * n - 1) - n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ, E n)) refF u}
    (menu : bank.HaarMenu hx stamp kernel frames P angularScale)
    (receipt : Nonempty (menu.WindowReceipt bank hx stamp kernel frames
      ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart i) site.demand.val)))
    {nominal : (S →L[ℝ] E (criticalDim n - n)) × (E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))}
    {M₀_raw γ : ℝ}
    (W : menu.TemplateWindow bank hx stamp kernel frames nominal 3 M₀_raw (γ / 2))
    (hCommon : menu.CommonPair bank hx stamp kernel frames nominal)
    (observed : Metric.closedBall y (2 * t) ⊆ site.obs i ∩ N.domain)
    (equals : W.domain = P.window)
    (signed : ∀ z, ∀ hz : z ∈ W.domain, (P.menu z (W.subset hz)).Signed)
    {J J₂ : ℕ} {w d₀ : {s : ℝ // 0 < s}} (hShort : (w : ℝ) ≤ 2 * t) (hwOne : (w : ℝ) ≤ 1)
    {slowSt jointSt rowSt invSt R_row₂ K_reader pJ₂ gaussLam gaussVal gaussJetCost₂ scalar unitSt : ℝ}
    (hlamPos : 0 < gaussLam) (hKnn : 0 ≤ K_reader) (hpJnn : 0 ≤ pJ₂) (hGJetNN : 0 ≤ gaussJetCost₂)
    (rawPrices : MaterialEstimateWithRows true
      (∀ bslow : {v : ℝ // 0 < v}, (bslow : ℝ) ≤ 2 * t → ∀ Z ⊆ W.domain,
        WeightedJetBound J bslow Z (P.templateRaw (menu.slots bank hx stamp kernel frames)) slowSt)
      (PurchasedNormalRowBounds N met J W.domain t rowSt invSt ∧
        menu.RegisteredRawWindow bank hx stamp kernel frames))
    (damping : P.PolynomialGaussianBounds P.samplingRadius gaussLam gaussVal)
    (jointPrice : ∀ bslow : {v : ℝ // 0 < v}, (bslow : ℝ) ≤ 2 * t → (bslow : ℝ) ≤ 1 → ∀ Z ⊆ W.domain,
      P.JointCoefficientPrice J bslow Z jointSt)
    (responses : ∀ (degree m₀ : ℕ) (price coord : ℝ), book.GaussianJets δ₁ 3 (degree + 1 + m₀) price →
      1 ≤ coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖ ≤ coord →
      ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖ ≤ coord →
      (∀ j : Fin P.count, nativeSamplingUnitBall (P.arity j) ⊆ nativeSamplingUnitBall (P.arity j)) →
      P.FrozenMomentResponses degree m₀ price coord ∧ P.FrozenAngularJets (degree + 1 + m₀) price)
    (plan : P.PhysicalMeanPrice (menu.slots bank hx stamp kernel frames) site i J d₀ scalar unitSt true)
    (hCenterReader : ∀ L : S →L[ℝ] E (criticalDim n - n), ‖L - nominal.1‖ ≤ δ₁ →
      FullMetricRowJetPrice met (J₂ + 513) K_reader L ∧ FullMeanReaderJetPrice met (J₂ + 513) K_reader L)
    (hWholeHaarAt : book.WholeHaarPrice δ₁ 3 J₂ pJ₂ angularScale)
    (hGaussJets₂ : book.GaussianJets δ₁ 3 J₂ gaussJetCost₂)
    (hRowDerivFrameBigEx : ∃ h2t_big : 0 < 2 * t_big,
      WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) N.row R_row₂ ∧
      WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) (fderiv ℝ N.row) R_row₂ ∧
      WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) N.frame 2) :
    ∃ R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) angularScale xm,
      R.radius = t / 4 ∧
      Metric.closedBall R.center (2 * R.radius) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
      R.ground.cut = physicalGroundCutoff n ∧
      R.active ⊆ site.obs i ∧
      (R.packet.window = Metric.ball R.center t ∧
        R.packet.window ⊆ site.obs i ∧
        PurchasedNormalRowBounds R.normal met J₂ R.packet.window t R_row₂ K_reader ∧
        ∃ h2t_big : 0 < 2 * t_big,
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) R.normal.row R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) (fderiv ℝ R.normal.row) R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) R.normal.frame 2) ∧
      ∃ mIdx : ℕ, ∃ f : Fin mIdx ≃ Fin R.packet.count, mIdx ≤ ∑ o : indices, Fintype.card (bank.Label o true) ∧
        (∀ z ∈ R.active, ‖R.packet.templateRaw f z‖ ≤ M₀_raw) ∧
        (∀ z ∈ R.active, ∀ a : Fin mIdx, ∀ u : E n, ‖u‖ = 1 →
          let pRaw := R.packet.templateRaw f z a
          ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) slowSt ∧
        R.packet.PolynomialGaussianBounds angularScale gaussLam (radialMaterialValueFee n rHalf gaussVal) ∧
        (∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z
          (radialMaterialJointFee n J rHalf gaussVal jointSt)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real Set.univ ≤ bank.productMassFee ∧
          ∀ a, (R.packet.density a : ℝ) ≤ bank.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site i J d₀ scalar unitSt true ∧
        (OriginalRadialRoomTrace (δ₁ := δ₁) bank R true ∧
          PurchasedNormalRowBounds R.normal met J R.packet.window t rowSt invSt) ∧
        (∀ z ∈ R.packet.window, ‖R.packet.templateRaw f z‖ ≤ M₀_raw) ∧
        (∀ z ∈ R.packet.window, ∀ a : Fin mIdx, ∀ u : E n, ‖u‖ = 1 →
          let pRaw := R.packet.templateRaw f z a
          ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
        WeightedJetBound J₂ w R.packet.window (R.packet.templateRaw f)
          (twoBandSlowFee met bank.stemBudget J₂ R_row₂ K_reader pJ₂) ∧
        (∀ K_set ⊆ R.packet.window, R.packet.JointCoefficientPrice J₂ w K_set
          (twoBandJointFee n rHalf bank.stemBudget J₂ R_row₂ gaussVal gaussJetCost₂)) := by
  obtain ⟨h2t_big, hRowDerivFrameBig⟩ := hRowDerivFrameBigEx
  have rawJet := rawPrices.1
  have rowAndReg := rawPrices.2
  obtain ⟨room, labels, center, sameN, radEq, active, cut, same, win, layout, rawEq, meanAt, fieldsAt⟩ :=
    OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site := site) (idx := i) (keepWindow := true)
      N P chartBack stress metN menu.radius forcing (fun _ k => nativeMark_volume_haar k)
      (fun _ k => nativeSamplingUnitBall_compact k) t ht window physicalBall
      (fun z hz => signed z (by rwa [equals]))
  have sub : room.active ⊆ P.window := win ▸ room.subset
  have oldActive : room.active ⊆ W.domain := by rw [equals]; exact sub
  have obs : room.active ⊆ site.obs i := by
    intro z hz
    rw [active] at hz
    exact (observed ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [ht] : t / 4 ≤ 2 * t))) hz)).1
  have winObs : room.packet.window ⊆ site.obs i := by
    intro z hz
    rw [win, window] at hz
    exact (observed ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [ht] : t ≤ 2 * t))) hz)).1
  have collarBall : Metric.closedBall room.center (2 * room.radius) ⊆ CenteredGaussianMenu.sourceInterior site i := by
    rwa [center, radEq, show 2 * (t / 4) = t / 2 by ring]
  let f := menu.slots bank hx stamp kernel frames
  have rawF := rawEq _ f
  have card := Fintype.card_congr f
  rw [Fintype.card_fin, Fintype.card_fin] at card
  have sameRadius : room.packet.samplingRadius = P.samplingRadius := room.sample_eq.trans menu.radius.symm
  have capR : P.samplingRadius ≤ rHalf := menu.radius.le.trans menu.scale_le
  have originalMass := menu.product_mass_bounds bank hx stamp kernel frames
    (fun _ => nativeMark_volume_haar _) (fun _ => nativeSamplingUnitBall_compact _)
  have massEq := P.radial_product_masses (fun _ => nativeMark_volume_haar _)
    (fun _ => nativeSamplingUnitBall_compact _) room.packet labels layout
  have hReaderAtWindow : ∀ z ∈ P.window, FullMeanReaderJetPrice met J₂ K_reader (N.row z) := by
    intro z hz
    have hNearZ := W.row_near z (equals.symm ▸ hz)
    have hDistZ : ‖N.row z - nominal.1‖ ≤ δ₁ := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans hNearZ.le
    have hFull := (hCenterReader (N.row z) hDistZ).2
    exact ⟨hFull.1, fun k hk => hFull.2.1 k (by omega), hFull.2.2.1, fun k hk => hFull.2.2.2 k (by omega)⟩
  have h2tLe : 2 * t ≤ 2 * t_big := by linarith only [htLeBig]
  have hBallSub : Metric.closedBall y (2 * t) ⊆ Metric.closedBall y (2 * t_big) :=
    Metric.closedBall_subset_closedBall h2tLe
  have hRowDerivFrame :
      WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.row R_row₂ ∧
      WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) (fderiv ℝ N.row) R_row₂ ∧
      WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.frame 2 := by
    have hR := weightedJetBound_mono_scale (v := ⟨2 * t, by positivity⟩) (w := ⟨2 * t_big, h2t_big⟩) h2tLe hRowDerivFrameBig.1
    have hD := weightedJetBound_mono_scale (v := ⟨2 * t, by positivity⟩) (w := ⟨2 * t_big, h2t_big⟩) h2tLe hRowDerivFrameBig.2.1
    have hF := weightedJetBound_mono_scale (v := ⟨2 * t, by positivity⟩) (w := ⟨2 * t_big, h2t_big⟩) h2tLe hRowDerivFrameBig.2.2
    exact ⟨⟨hR.1, fun k hk z hz => hR.2 k hk z (hBallSub hz)⟩,
      ⟨hD.1, fun k hk z hz => hD.2 k hk z (hBallSub hz)⟩,
      ⟨hF.1, fun k hk z hz => hF.2 k hk z (hBallSub hz)⟩⟩
  have hHighOrderRoom := highOrder_room_template_and_gaussian_jets hmetPos book bank menu W hCommon
    equals ht window stress metN room labels same win sameRadius rawF J₂ w hShort hwOne
    hKnn hpJnn hGJetNN hRowDerivFrame.1 hRowDerivFrame.2.1 hRowDerivFrame.2.2
    hReaderAtWindow hWholeHaarAt damping hGaussJets₂
  have hWinBallEq : room.packet.window = Metric.ball room.center t := by rw [win, window, center]
  have hRowBounds₂ : PurchasedNormalRowBounds room.normal met J₂ room.packet.window t R_row₂ K_reader := by
    rw [win, sameN]
    refine ⟨fun z hz => ?_, fun v hv Z hZ => ?_⟩
    · have hNearZ := W.row_near z (equals.symm ▸ hz)
      have hDistZ : ‖N.row z - nominal.1‖ ≤ δ₁ := by
        rw [← dist_eq_norm]
        exact (le_max_left _ _).trans hNearZ.le
      have hM := (hCenterReader (N.row z) hDistZ).1
      exact ⟨hM.1, hM.2.1, hM.2.2.1, fun k hk => hM.2.2.2 k (by omega)⟩
    · have hZsub : Z ⊆ Metric.closedBall y (2 * t) := by
        refine hZ.trans ?_
        rw [window]
        exact Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith only [ht]))
      have hR := weightedJetBound_mono_scale hv hRowDerivFrame.1
      have hD := weightedJetBound_mono_scale hv hRowDerivFrame.2.1
      have hF := weightedJetBound_mono_scale hv hRowDerivFrame.2.2
      exact ⟨⟨hR.1, fun k hk z hz => hR.2 k hk z (hZsub hz)⟩,
        ⟨hD.1, fun k hk z hz => hD.2 k hk z (hZsub hz)⟩,
        ⟨hF.1, fun k hk z hz => hF.2 k hk z (hZsub hz)⟩⟩
  have hRowAtRoom :
      ∃ h2t_big' : 0 < 2 * t_big,
        WeightedJetBound J₂ ⟨2 * t_big, h2t_big'⟩ (Metric.closedBall room.center (2 * t_big)) room.normal.row R_row₂ ∧
        WeightedJetBound J₂ ⟨2 * t_big, h2t_big'⟩ (Metric.closedBall room.center (2 * t_big)) (fderiv ℝ room.normal.row) R_row₂ ∧
        WeightedJetBound J₂ ⟨2 * t_big, h2t_big'⟩ (Metric.closedBall room.center (2 * t_big)) room.normal.frame 2 := by
    refine ⟨h2t_big, ?_⟩
    rw [center, sameN]
    exact hRowDerivFrameBig
  refine ⟨room, radEq, collarBall, cut, obs, ⟨hWinBallEq, winObs, hRowBounds₂, hRowAtRoom⟩,
    _, f.trans labels, card.le.trans (menu.count_uniform bank hx stamp kernel frames),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hHighOrderRoom.1, hHighOrderRoom.2.1, hHighOrderRoom.2.2.1, hHighOrderRoom.2.2.2⟩
  · intro z hz; rw [rawF (sub hz)]; exact W.cost z (oldActive hz)
  · intro z hz aIdx uVec hu; rw [rawF (sub hz)]; exact W.margin z (oldActive hz) aIdx uVec hu
  · have old := rawJet w hShort room.active oldActive
    refine ⟨old.1, ?_⟩
    intro k hk z hz
    rw [((rawF.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact old.2 k hk z hz
  · simpa only [menu.radius, radialMaterialValueFee] using
      MaterialHaarRoom.RadialGaussianReadings.polynomial_bounds P same win P.radius_pos capR hlamPos.le damping
  · intro Z fit
    have oldZ : Z ⊆ P.window := win ▸ fit
    exact MaterialHaarRoom.RadialGaussianReadings.joint_price P same sameRadius J w hwOne Z oldZ
      rHalf gaussLam gaussVal jointSt _ capR damping (jointPrice w hShort hwOne Z (by rwa [equals]))
      (radial_gaussian_joint_price_before_rooms n J rHalf gaussVal).choose_spec.1
      (radial_gaussian_joint_price_before_rooms n J rHalf gaussVal).choose_spec.2
  · refine ⟨massEq.1.le.trans originalMass.1, ?_⟩
    intro jIdx
    obtain ⟨aIdx, rfl⟩ := labels.surjective jIdx
    exact (massEq.2 aIdx).le.trans (originalMass.2 aIdx)
  · exact meanAt _ f _ _ _ _ true plan
  · refine ⟨?_, ?_⟩
    · have convexWindow : Convex ℝ P.window := by rw [window]; exact convex_ball _ _
      refine ⟨y, N, P, hx, stamp, kernel, frames, menu,
        ⟨receipt, rowAndReg.2, convexWindow⟩,
        labels, center, sameN, same, win, layout, ?_, fieldsAt⟩
      intro deg m₀ price cVal priceNN paid cOne cf cb insideBody
      exact same.frozen_angular_jets win sameRadius _ capR priceNN
        ((responses deg m₀ price cVal paid cOne cf cb insideBody).2)
        (radial_gaussian_joint_price_before_rooms n (deg + 1 + m₀) rHalf price).choose_spec.2
    · rw [win, ← equals, sameN]
      exact rowAndReg.1

/-! ## Section 2: Global Shared Partition & Two-Band Certificate Assembly -/

/-- Shared Band-0 target jet & intensity-floor specification abstracted over `(H, laws, bodies)` so
typechecking `(target k.val).intensities R E₀ k.val scalar i z` never unfolds concrete radial laws. -/
abbrev TwoBandSharedTargetSpec
    {n : ℕ} {M indices : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype indices]
    {H : indices → Type*}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) indices n M} {own : M → indices}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {angR : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
      (laws (own xm)) (bodies (own xm)) angR xm)
    (E₀ : ReachedGaussianPartition R)
    (stage J : ℕ) (par : PhysicalFeedbackParameters n stage) (scalar : ℝ)
    (w' : {s : ℝ // 0 < s}) (fee : ℕ → ℝ × ℝ) : Prop :=
  ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
  let G_plan := E₀.gaussian R order
  (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
    WeightedJetBound (J - k) w' O (fun z => (w' : ℝ) ^ k • (target k).chartRead i z) (fee k).1 ∧
    ∀ a, WeightedJetBound (J - k) w' O (fun z => (w' : ℝ) ^ k •
      (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
  ∀ pOrd ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
    ∀ dVal ∈ Icc (0 : ℝ) (Real.sqrt (site.amplitude ^ x)),
    ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
    (1 / 2 : ℝ) ≤ ∑ k : Fin (pOrd + 1), dVal ^ k.val *
      (target k.val).intensities R E₀ k.val scalar i z
        ((G_plan i).labels z a).1 ((G_plan i).labels z a).2

abbrev TwoBandCoarseBand1Spec {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (d₀ : {t : ℝ // 0 < t}) : Prop :=
  ∀ hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius,
    let R_shrunk := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])
    ∃ E₀c : ReachedGaussianPartition R_shrunk,
      E₀c.width = (fun x => (R_shrunk x).radius / 2) ∧
      E₀c.PhysicalBumps R_shrunk d₀ ∧
      (∀ i : ↥E₀c.labels, (E₀c.equation R_shrunk i).domain ⊆ site.obs (own i.val)) ∧
      (∀ (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
        (hSmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val)
          (site.chart o).target) (order : ℕ),
        let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hSmooth (own xm)) d₀ (hwide xm)
        let E₀₂ := reachedGaussianPartition_withDemand R T_unit hSmooth d₀ hwide E₀c
        ∀ i a, E₀₂.admitsBand R₂ order par site.exponent site.amplitude i a)

private theorem twoBandCoarseBand1Spec_of_obs {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (obsAt : ∀ xm : M, (R xm).active ⊆ site.obs (own xm)) :
    TwoBandCoarseBand1Spec R par d₀ := by
  intro hwide
  obtain ⟨E₀c, hKeptC, hBumpsC, hObsDomC⟩ :=
    exists_coarse_band1_partition R d₀ hd₀One hwide obsAt
  refine ⟨E₀c, hKeptC, hBumpsC, hObsDomC, ?_⟩
  intro T_unit hSmooth order
  exact admitsBand_coarse_band1 R T_unit hSmooth par hSiteExp d₀ hd₀Eq hd₀One hwide E₀c hKeptC order

theorem twoBand_root_assemble_partitions
    {n : ℕ} {M indices : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype indices]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) indices n M} {chart : indices → M}
    {g : Reference.Draft.Metric n M}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {rHalf : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := site.atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) rHalf)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ rHalf}
    (bank : book.Anchors δ₁ hδ hsmall)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (own : M → indices)
    (hObsInWin : ∀ o : indices, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    {J J₂ : ℕ} {t_big M₀_raw γ slowSt jointSt rowSt invSt R_row₂ K_reader slowFee₂ jointFee₂ gaussLam gaussVal scalar unitSt : ℝ}
    (hlamPos : 0 < gaussLam) (hγPos : 0 < γ) (hSlowOne : 1 ≤ slowSt)
    (hWideLoss : par.η ≤ blockExponent stage / 640 - par.β)
    (hWideBound : 256 * Real.sqrt (site.amplitude ^ blockExponent stage) <
      ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 4)
    (hwOne : ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128 ≤ 1) :
    let let_count := ∑ o : indices, Fintype.card (bank.Label o true)
    let fee := physicalSolvedSourcePrices site.atlas ⟨site.window, site.closed, site.inside⟩ j₀ J let_count
      (‖integerFeedbackStressRead j₀‖ * physicalDemandJetFee site.atlas stage J) bank.productMassFee
      (radialMaterialJointFee n J rHalf gaussVal jointSt) gaussLam
      (radialMaterialValueFee n rHalf gaussVal) M₀_raw (γ / 2) slowSt scalar hlamPos (half_pos hγPos)
    let t := (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
    let d₀ : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : {s : ℝ // 0 < s} := ⟨t / 128, by
      have htPos : 0 < t := mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)
      positivity⟩
    (∀ o : indices, ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) (physicalDemandJetFee site.atlas stage J)) →
    site.amplitude ≤ physicalSharedDensityEntry par 32 site.atlas.radius fee J →
    (∀ xm : M,
      ∃ R : OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
        (nativeRadialLaws (H := nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
          B q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g (originalCutoffBody site.atlas chart (own xm)))
          (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
        (nativeRadialBodies (H := nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
          B q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g (originalCutoffBody site.atlas chart (own xm)))
          (fun _ k => nativeSamplingUnitBall k))
        (rHalf * site.amplitude ^ (par.β / 2)) xm,
      R.radius = t / 4 ∧
      Metric.closedBall R.center (2 * R.radius) ⊆ CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut = physicalGroundCutoff n ∧
      R.active ⊆ site.obs (own xm) ∧
      (R.packet.window = Metric.ball R.center t ∧
        R.packet.window ⊆ site.obs (own xm) ∧
        PurchasedNormalRowBounds R.normal met J₂ R.packet.window t R_row₂ K_reader ∧
        ∃ h2t_big : 0 < 2 * t_big,
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) R.normal.row R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) (fderiv ℝ R.normal.row) R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall R.center (2 * t_big)) R.normal.frame 2) ∧
      ∃ mIdx : ℕ, ∃ f : Fin mIdx ≃ Fin R.packet.count, mIdx ≤ let_count ∧
        (∀ z ∈ R.active, ‖R.packet.templateRaw f z‖ ≤ M₀_raw) ∧
        (∀ z ∈ R.active, ∀ a : Fin mIdx, ∀ u : E n, ‖u‖ = 1 →
          let pRaw := R.packet.templateRaw f z a
          ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) slowSt ∧
        R.packet.PolynomialGaussianBounds (rHalf * site.amplitude ^ (par.β / 2)) gaussLam
          (radialMaterialValueFee n rHalf gaussVal) ∧
        (∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z
          (radialMaterialJointFee n J rHalf gaussVal jointSt)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real Set.univ ≤ bank.productMassFee ∧
          ∀ a, (R.packet.density a : ℝ) ≤ bank.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J d₀ scalar unitSt true ∧
        (OriginalRadialRoomTrace (δ₁ := δ₁) bank R true ∧
          PurchasedNormalRowBounds R.normal met J R.packet.window t rowSt invSt) ∧
        (∀ z ∈ R.packet.window, ‖R.packet.templateRaw f z‖ ≤ M₀_raw) ∧
        (∀ z ∈ R.packet.window, ∀ a : Fin mIdx, ∀ u : E n, ‖u‖ = 1 →
          let pRaw := R.packet.templateRaw f z a
          ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
        WeightedJetBound J₂ w R.packet.window (R.packet.templateRaw f) slowFee₂ ∧
        (∀ K_set ⊆ R.packet.window, R.packet.JointCoefficientPrice J₂ w K_set jointFee₂)) →
    ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
      (nativeRadialLaws (H := nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g (originalCutoffBody site.atlas chart (own xm)))
        (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (H := nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B q (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g (originalCutoffBody site.atlas chart (own xm)))
        (fun _ k => nativeSamplingUnitBall k))
      (rHalf * site.amplitude ^ (par.β / 2)) xm,
      (∀ xm : M, (R xm).radius = t / 4) ∧
      (∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius) ∧
      ((∀ xm : M, (R xm).active ⊆ site.obs (own xm)) ∧
        (∀ o : indices, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)) ∧
      (∀ xm : M, (R xm).packet.window = Metric.ball (R xm).center t ∧
        (R xm).packet.window ⊆ site.obs (own xm) ∧
        PurchasedNormalRowBounds (R xm).normal met J₂ (R xm).packet.window t R_row₂ K_reader ∧
        ∃ h2t_big : 0 < 2 * t_big,
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big)) (R xm).normal.row R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big)) (fderiv ℝ (R xm).normal.row) R_row₂ ∧
          WeightedJetBound J₂ ⟨2 * t_big, h2t_big⟩ (Metric.closedBall (R xm).center (2 * t_big)) (R xm).normal.frame 2) ∧
      (∃ E₀ : ReachedGaussianPartition (owner := own)
          (H := fun o => nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
            B q (fun h x => (fields.2.1 h x).2) (chart o) j₀ g (originalCutoffBody site.atlas chart o))
          (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
          (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) R,
        E₀.width = (fun x => (R x).radius / 2) ∧
        E₀.PhysicalBumps R (t / 128) ∧
        (∀ order x, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
          ∀ i a, E₀.admitsBand R order par x site.amplitude i a) ∧
        (∀ xm : M, (R xm).packet.count ≤ let_count) ∧
        (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true ∧
          PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t rowSt invSt) ∧
        ∃ hw : 0 < t / 128, let w' : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
        (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (rHalf * site.amplitude ^ (par.β / 2)) gaussLam
            (radialMaterialValueFee n rHalf gaussVal) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real Set.univ ≤
              bank.productMassFee ∧
            ∀ a, ((R xm).packet.density a : ℝ) ≤ bank.productMassFee) ∧
          ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w' Z
            (radialMaterialJointFee n J rHalf gaussVal jointSt)) ∧
        TwoBandSharedTargetSpec (own := own)
          (H := fun o => nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
            B q (fun h x => (fields.2.1 h x).2) (chart o) j₀ g (originalCutoffBody site.atlas chart o))
          (laws := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
          (bodies := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
          R E₀ stage J par scalar w' fee) ∧
      TwoBandCoarseBand1Spec (L := indices) (M := M)
        (H := fun o => nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
          B q (fun h x => (fields.2.1 h x).2) (chart o) j₀ g (originalCutoffBody site.atlas chart o))
        (own := own)
        (laws := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
        (bodies := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
        R par d₀ ∧
      (∃ hw : 0 < t / 128, let w' : {s : ℝ // 0 < s} := ⟨t / 128, hw⟩
        ∀ xm : M, ∃ (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin (R xm).packet.count),
        m₂ ≤ let_count ∧
        (∀ z ∈ (R xm).packet.window, ‖(R xm).packet.templateRaw slots₂ z‖ ≤ M₀_raw) ∧
        (∀ z ∈ (R xm).packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
          let pRaw := (R xm).packet.templateRaw slots₂ z a
          ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
        WeightedJetBound J₂ w' (R xm).packet.window ((R xm).packet.templateRaw slots₂) slowFee₂ ∧
        ∀ K_set ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J₂ w' K_set jointFee₂) := by
  intro let_count fee t d₀ w source hPdeAt individual
  have hBaseWidth : (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - par.β - par.η) / 128 ≤ (w : ℝ) := by
    have powers := Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show blockExponent stage / 2 - blockExponent stage / 640 ≤ blockExponent stage / 2 - par.β - par.η by
        linarith only [hWideLoss])
    change (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - par.β - par.η) / 128 ≤
      (1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
    linarith only [powers]
  have hd₀One : (d₀ : ℝ) ≤ 1 := by
    change Real.sqrt (site.amplitude ^ blockExponent stage) ≤ 1
    rw [Real.sqrt_le_one]
    exact Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le
  let R := fun x : M => (individual x).choose
  have facts (x : M) := (individual x).choose_spec
  have radii (x : M) := (facts x).1
  have collarAt (x : M) := (facts x).2.1
  have cutAt (x : M) := (facts x).2.2.1
  have obsAt (x : M) := (facts x).2.2.2.1
  have rowFrameAt (x : M) := (facts x).2.2.2.2.1
  have hWideR (x : M) : 256 * (d₀ : ℝ) < (R x).radius := by rw [radii x]; exact hWideBound
  let data := fun x : M => (facts x).2.2.2.2.2
  let size := fun x : M => (data x).choose
  let slotsOf := fun x : M => (data x).choose_spec.choose
  have items (x : M) := (data x).choose_spec.choose_spec
  have number (x : M) := (items x).1
  have normed (x : M) := (items x).2.1
  have marginAt (x : M) := (items x).2.2.1
  have rawPrice (x : M) := (items x).2.2.2.1
  have dampingAt (x : M) := (items x).2.2.2.2.1
  have jointPaid (x : M) := (items x).2.2.2.2.2.1
  have massBounds (x : M) := (items x).2.2.2.2.2.2.1
  have meanAt (x : M) := (items x).2.2.2.2.2.2.2.1
  have traces (x : M) := (items x).2.2.2.2.2.2.2.2.1
  have hWinNorm (x : M) := (items x).2.2.2.2.2.2.2.2.2.1
  have hWinMargin (x : M) := (items x).2.2.2.2.2.2.2.2.2.2.1
  have hWinRawJet (x : M) := (items x).2.2.2.2.2.2.2.2.2.2.2.1
  have hWinGaussJet (x : M) := (items x).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨E₀, kept, bumps⟩ := exists_reached_gaussian_partition_on_flight (owner := own)
    (H := fun o => nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
      B q (fun h x => (fields.2.1 h x).2) (chart o) j₀ g (originalCutoffBody site.atlas chart o))
    (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
    (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
    R w w.property hwOne
    (fun x => by rw [radii x]; change t / 4 = 32 * (t / 128); ring)
  have counts (xm : M) : (R xm).packet.count ≤ let_count := by
    have card := Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin, Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R, radii, hWideR, ⟨obsAt, hObsInWin⟩, rowFrameAt, ?_, ?_, ?_⟩
  · refine ⟨E₀, kept, bumps, ?_, counts, traces, w.property, ?_⟩
    · intro order x band i aIdx
      have ex : blockExponent stage ≤ x := by
        rcases band with rfl | rfl <;> linarith only [par.beta_pos]
      have smallWidth : Real.sqrt (site.amplitude ^ x) ≤ 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
        exact Real.rpow_le_one site.positive.le site.small (by linarith only [blockExponent_pos stage, ex])
      have price : 8 * site.amplitude ^ (x / 2 - par.β) ≤ (R i.val).radius := by
        rw [radii i.val]
        have le := Real.rpow_le_rpow_of_exponent_ge site.positive site.small
          (show blockExponent stage / 2 - blockExponent stage / 640 ≤ x / 2 - par.β by
            linarith only [ex, par.eta_pos, hWideLoss])
        change 8 * site.amplitude ^ (x / 2 - par.β) ≤
          (1 + 32) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 4
        nlinarith only [le, Real.rpow_nonneg site.positive.le (blockExponent stage / 2 - blockExponent stage / 640)]
      have roots : Real.sqrt (site.amplitude ^ x) ≤ site.amplitude ^ (x / 2 - par.β) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
        exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.beta_pos])
      obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order kept (fun j => collarAt j.val) i aIdx
      have capOk : site.amplitude ^ (x / 2 - par.β) ≤ ((E₀.gaussian R order i).plan aIdx).tube.cap := by
        rw [capEq]; linarith only [price]
      have offset := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg site.positive.le (x / 2 - par.β))
      refine ⟨smallWidth, roots.trans capOk, capOk, ?_⟩
      rw [congrFun kept i.val]
      nlinarith only [offset, price]
    · refine ⟨fun x => ⟨cutAt x, dampingAt x, massBounds x, jointPaid x⟩, ?_⟩
      intro order
      exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps hwOne site.smallScale
        site.amplitude site.positive hBaseWidth let_count gaussLam
        (radialMaterialValueFee n rHalf gaussVal) bank.productMassFee
        (radialMaterialJointFee n J rHalf gaussVal jointSt)
        M₀_raw γ slowSt scalar hlamPos bank.productMassFee_one hγPos
        hSlowOne (fun i => size i.val) (fun i => slotsOf i.val)
        (fun i => number i.val) (fun i => cutAt i.val) (fun i => dampingAt i.val)
        (fun i => (massBounds i.val).1) (fun i => (massBounds i.val).2)
        d₀ unitSt (fun i => meanAt i.val) (fun i => obsAt i.val)
        (fun i => normed i.val) (fun i => marginAt i.val) (fun i => rawPrice i.val) (fun i => jointPaid i.val)
        source hPdeAt
  · exact twoBandCoarseBand1Spec_of_obs (L := indices) (M := M)
      (H := fun o => nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B q (fun h x => (fields.2.1 h x).2) (chart o) j₀ g (originalCutoffBody site.atlas chart o))
      (own := own)
      (laws := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (bodies := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      R par hSiteExp d₀ rfl hd₀One obsAt
  · refine ⟨w.property, fun xm => ⟨size xm, slotsOf xm, number xm, hWinNorm xm, hWinMargin xm, hWinRawJet xm, hWinGaussJet xm⟩⟩

end CriticalEmbedding.Feedback.Neon2TwoBandRootRooms

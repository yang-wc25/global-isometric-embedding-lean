import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWeakQuotes
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredCoefficientPrices
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativePurchasedTerminalWidthsCore

/-!
# Arbitrary-Order Room Template & Gaussian Coefficient Jets (`Neon2RoomTemplateJets`)

Modular zero-blocker Section 3 extracted from `Neon2HighOrderRoomJets.lean`, cleanly decoupled
from `Neon2CoarseHighOrderFourthBridge` onto verified `NativeMeasuredAnchoredWeakQuotes`,
`NativeMeasuredAnchoredCoefficientPrices`, and `NativeMeasuredRadialTraceData`:
- `twoBandSlowFee`
- `twoBandJointFee`
- `twoBandSlowFee_ge_one`
- `highOrder_room_template_and_gaussian_jets`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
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

section HighOrderRoomJets

/-- Pre-state slow template jet price at arbitrary order `J₂`, depending ONLY on
`(met, stemBudget, J₂, R_row, K_reader, pJ)`. -/
def twoBandSlowFee {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (stemBudget : ℝ) (J₂ : ℕ) (R_row K_reader pJ : ℝ) : ℝ :=
  let host := max (max stemBudget (max R_row R_row)) 2
  let col := (J₂.factorial : ℝ) * pJ * (1 + ((J₂ : ℝ) + 1) * host) ^ J₂
  let reader := ‖met.symm.toContinuousLinearMap‖ * ((J₂.factorial : ℝ) * K_reader * (1 + ((J₂ : ℝ) + 1) * R_row) ^ J₂)
  max col (max reader 1)

/-- Pre-state joint Gaussian coefficient price at arbitrary order `J₂` (already lifted through
`RadialGaussianReadings.joint_price` with `cap = 1`), depending ONLY on
`(n, r, stemBudget, J₂, R_row, gaussVal, gaussJetCost)`. -/
def twoBandJointFee (n : ℕ) (r stemBudget : ℝ) (J₂ : ℕ) (R_row gaussVal gaussJetCost : ℝ) : ℝ :=
  let host := max (max stemBudget (max R_row R_row)) 2
  let baseJoint := (J₂.factorial : ℝ) * gaussJetCost * (1 + ((J₂ : ℝ) + 1) * max (r * max (1 : ℝ) 1) host) ^ J₂
  radialMaterialJointFee n J₂ r gaussVal baseJoint

theorem twoBandSlowFee_ge_one {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (stemBudget : ℝ) (J₂ : ℕ) (R_row K_reader pJ : ℝ) :
    1 ≤ twoBandSlowFee met stemBudget J₂ R_row K_reader pJ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- **Arbitrary-Order `J₂` Room Template & Gaussian Jets**:
Given `(N, P, menu, W, room, labels, rawEq, same)` with `W.domain = P.window`, `P.window = Metric.ball y t`,
`menu.CommonPair ... (old, fast)`, and `(rowBound, derivBound, frameBound)` on `Metric.closedBall y (2 * t)`
at order `J₂` with `d₀ ≤ 2 * t` and `d₀ ≤ 1`, delivers ALL four Stage-2 room-level bounds on ALL of
`room.packet.window`: `hRawNorm`, `hRawMargin`, `hRawJet (J₂, d₀)`, and `hGaussJet (J₂, d₀)`. -/
theorem highOrder_room_template_and_gaussian_jets
    {n : ℕ} {M «ι» : Type u} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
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
    {atlas : BufferedScalarAtlas «ι» n M} {chart : «ι» → M}
    {g : Reference.Draft.Metric n M}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))} {r : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) r)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ r}
    (bank : book.Anchors δ₁ hδ hsmall)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {xm : M} {angularScale : ℝ}
    {y : E n} {N : NormalMeanChart S (criticalDim n - n) site.reference (site.chart i) site.σ}
    {P : MaterialHaarRoom (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ k => nativeSamplingUnitBall k) N y}
    {hx : xm ∈ (extChartAt 𝓘(ℝ, E n) (chart i)).source}
    {stamp : HeldChartMark (E n) (n / 20)}
    {kernel : Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, E n) M) xm)}
    {frames : (u : M) → E ((2 * n - 1) - n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ, E n)) refF u}
    (menu : bank.HaarMenu hx stamp kernel frames P angularScale)
    {nominal : (S →L[ℝ] E (criticalDim n - n)) × (E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))}
    {rawBound γ : ℝ}
    (W : menu.TemplateWindow bank hx stamp kernel frames nominal 3 rawBound γ)
    (hCommon : menu.CommonPair bank hx stamp kernel frames nominal)
    (hWdom : W.domain = P.window)
    {t : ℝ} (ht : 0 < t) (hPwin : P.window = Metric.ball y t)
    (hStress : N.stress = j₀) (hMet : N.metric = fun _ => met)
    (room : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) angularScale xm)
    (labels : Fin P.count ≃ Fin room.packet.count)
    (hSame : P.RadialGaussianReadings room.packet labels)
    (hWinEq : room.packet.window = P.window)
    (hRadEq : room.packet.samplingRadius = P.samplingRadius)
    (hRawEq : EqOn (room.packet.templateRaw ((menu.slots bank hx stamp kernel frames).trans labels))
      (P.templateRaw (menu.slots bank hx stamp kernel frames)) P.window)
    (J₂ : ℕ) (d₀ : {v : ℝ // 0 < v}) (hd₀Le : (d₀ : ℝ) ≤ 2 * t) (hd₀One : (d₀ : ℝ) ≤ 1)
    {R_row K_reader pJ gaussLam gaussVal gaussJetCost : ℝ}
    (hKnn : 0 ≤ K_reader) (hpJnn : 0 ≤ pJ) (hGJetNN : 0 ≤ gaussJetCost)
    (hRowPaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.row R_row)
    (hDerivPaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) (fderiv ℝ N.row) R_row)
    (hFramePaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.frame 2)
    (hReaderPaid : ∀ z ∈ P.window, FullMeanReaderJetPrice met J₂ K_reader (N.row z))
    (hWholeHaar : book.WholeHaarPrice δ₁ 3 J₂ pJ angularScale)
    (hGaussBounds : P.PolynomialGaussianBounds P.samplingRadius gaussLam gaussVal)
    (hGaussJets : book.GaussianJets δ₁ 3 J₂ gaussJetCost) :
    let slots := (menu.slots bank hx stamp kernel frames).trans labels
    (∀ z ∈ room.packet.window, ‖room.packet.templateRaw slots z‖ ≤ rawBound) ∧
    (∀ z ∈ room.packet.window, ∀ a, ∀ u : E n, ‖u‖ = 1 →
      let p := room.packet.templateRaw slots z a
      ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u) ∧
    WeightedJetBound J₂ d₀ room.packet.window (room.packet.templateRaw slots)
      (twoBandSlowFee met bank.stemBudget J₂ R_row K_reader pJ) ∧
    ∀ K ⊆ room.packet.window, room.packet.JointCoefficientPrice J₂ d₀ K
      (twoBandJointFee n r bank.stemBudget J₂ R_row gaussVal gaussJetCost) := by
  intro slots
  have hWinInBall : P.window ⊆ Metric.closedBall y (2 * t) := by
    rw [hPwin]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]))
  have hRowD₀ : WeightedJetBound J₂ d₀ P.window N.row R_row := by
    refine ⟨hRowPaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hRowPaid.2 k hk z (hWinInBall hz))
  have hDerivD₀ : WeightedJetBound J₂ d₀ P.window (fderiv ℝ N.row) R_row := by
    refine ⟨hDerivPaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hDerivPaid.2 k hk z (hWinInBall hz))
  have hFrameD₀ : WeightedJetBound J₂ d₀ P.window N.frame 2 := by
    refine ⟨hFramePaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hFramePaid.2 k hk z (hWinInBall hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [hRawEq hzP]
    exact W.cost z (hWdom.symm ▸ hzP)
  · intro z hz a u hu
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [hRawEq hzP]
    exact W.margin z (hWdom.symm ▸ hzP) a u hu
  · have hOldRaw := W.raw_spatial_price bank hx stamp kernel frames hCommon hmetPos
      (fun _ k => nativeMark_volume_haar k)
      (fun _ k => nativeSamplingUnitBall_compact k)
      hStress (fun z _ => congrFun hMet z) (hWdom.symm.subset) d₀ J₂ R_row R_row 2 K_reader pJ
      hKnn hpJnn hWholeHaar hRowD₀ hDerivD₀ hFrameD₀ hReaderPaid
    refine ⟨hOldRaw.1, ?_⟩
    intro k hk z hz
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [((hRawEq.eventuallyEq_of_mem (P.openWindow.mem_nhds hzP)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact hOldRaw.2 k hk z hzP
  · intro K hK
    have hKP : K ⊆ P.window := hWinEq ▸ hK
    have hRowK : WeightedJetBound J₂ d₀ K N.row R_row :=
      ⟨hRowD₀.1, fun k hk z hz => hRowD₀.2 k hk z (hKP hz)⟩
    have hDerivK : WeightedJetBound J₂ d₀ K (fderiv ℝ N.row) R_row :=
      ⟨hDerivD₀.1, fun k hk z hz => hDerivD₀.2 k hk z (hKP hz)⟩
    have hFrameK : WeightedJetBound J₂ d₀ K N.frame 2 :=
      ⟨hFrameD₀.1, fun k hk z hz => hFrameD₀.2 k hk z (hKP hz)⟩
    have hOldJoint := menu.common_coefficient_price bank hx stamp kernel frames nominal hCommon hmetPos
      hMet (hKP.trans P.inDomain) (fun z hz => W.row_near z (hWdom.symm ▸ hKP hz))
      3 (fun z hz => W.frame_bound z (hWdom.symm ▸ hKP hz))
      d₀ hd₀One J₂ R_row R_row 2 gaussJetCost hGJetNN hGaussJets hRowK hDerivK hFrameK
      1 zero_le_one (fun _ t ht => by simpa only [nativeSamplingUnitBall,
        Metric.mem_closedBall, dist_zero_right] using ht)
    have hCapR : P.samplingRadius ≤ r := menu.radius.le.trans menu.scale_le
    exact MaterialHaarRoom.RadialGaussianReadings.joint_price P hSame hRadEq J₂ d₀ hd₀One K hKP
      r gaussLam gaussVal _ _ hCapR hGaussBounds
      hOldJoint (radial_gaussian_joint_price_before_rooms n J₂ r gaussVal).choose_spec.1
      (radial_gaussian_joint_price_before_rooms n J₂ r gaussVal).choose_spec.2

end HighOrderRoomJets

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

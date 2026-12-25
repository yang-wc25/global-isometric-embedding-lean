import CriticalEmbedding.Feedback.Neon2TwoBandRootRooms
import CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

/-!
# Pointwise High-Order Row/Frame Jet & Nominal-Cast Helpers (`Neon2TwoBandRootRowJet`)

Decoupled helper lemmas extracted from `Neon2TwoBandRootEntrance.lean` to keep elaboration fast
and heartbeat-light:
1. `clm_norm_sub_eq_dist` / `clm_norm_le_of_dist_lt`: zero-`whnf` norm/dist bridges on normed groups.
2. `twoBand_root_scale_row_deriv_frame_jet`: rescales a `WeightedJetBound` triple `(row, fderiv row, frame)`
   across a scale equality `d₁ = 2 * t_big` and upper-bound monotonicity `b₁ ≤ b₂` with zero `simpa`.
3. `twoBand_root_single_room_of_eq`: thin wrapper around `twoBand_root_single_room_at_point` that
   decouples `W`'s `nominal` from `hCommon`'s `nominal` via an explicit equality `hNom : nomW = nomC`
   so Lean never unfolds `originalPolarTerminalModel` / `originalPolarFastOperator` inside `isDefEq`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 8192
set_option warn.classDefReducibility false

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal TensorProduct

namespace CriticalEmbedding.Feedback.Neon2TwoBandRootRowJet

open CriticalEmbedding
open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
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
open CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
open CriticalEmbedding.Feedback.Neon2TwoBandRootRooms
open scoped CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances
open scoped CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype

private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

universe u

lemma clm_norm_sub_eq_dist {V : Type*} [SeminormedAddCommGroup V] (a b : V) :
    ‖a - b‖ = dist a b :=
  (dist_eq_norm a b).symm

lemma clm_norm_le_of_dist_lt {V : Type*} [SeminormedAddCommGroup V] {a b : V} {r c : ℝ}
    (h1 : dist a b < r) (h2 : ‖b‖ ≤ c) : ‖a‖ ≤ r + c := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := norm_le_norm_sub_add a b
  rw [← dist_eq_norm] at htri
  linarith only [htri, h1, h2]

/-- Rescale and bound-widen a `(row, fderiv row, frame)` `WeightedJetBound` triple across
`hScale : d₁ = 2 * t_big` with zero `simpa` or `isDefEq` unfolding. -/
theorem twoBand_root_scale_row_deriv_frame_jet
    {n h : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {J : ℕ} {y : E n} {d₁ t_big B₁ B₂ F₁ F₂ : ℝ}
    {row : E n → S →L[ℝ] E h} {frame : E n → E h →L[ℝ] E (n + h)}
    (htBigPos : 0 < t_big) (hScale : d₁ = 2 * t_big)
    (hB : B₁ ≤ B₂) (hF : F₁ ≤ F₂)
    (hRaw : ∃ hd : 0 < d₁,
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) row B₁ ∧
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) (fderiv ℝ row) B₁ ∧
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) frame F₁) :
    ∃ h2t_big : 0 < 2 * t_big,
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) row B₂ ∧
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) (fderiv ℝ row) B₂ ∧
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) frame F₂ := by
  refine hRaw.elim fun hd hSpec => ?_
  have hR := weightedJetBound_mono_bound hB hSpec.1
  have hD := weightedJetBound_mono_bound hB hSpec.2.1
  have hFr := weightedJetBound_mono_bound hF hSpec.2.2
  have h2Pos : 0 < 2 * t_big := mul_pos two_pos htBigPos
  exact ⟨h2Pos, hScale ▸ hR, hScale ▸ hD, hScale ▸ hFr⟩

/-- Rescale the same actual row and frame, allowing an independent ambient
output dimension. In particular the critical ambient need not reduce to `n + h`. -/
theorem twoBand_root_scale_row_deriv_frame_jet_ambient
    {n h p : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {J : ℕ} {y : E n} {d₁ t_big B₁ B₂ F₁ F₂ : ℝ}
    {row : E n → S →L[ℝ] E h} {frame : E n → E h →L[ℝ] E p}
    (htBigPos : 0 < t_big) (hScale : d₁ = 2 * t_big)
    (hB : B₁ ≤ B₂) (hF : F₁ ≤ F₂)
    (hRaw : ∃ hd : 0 < d₁,
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) row B₁ ∧
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) (fderiv ℝ row) B₁ ∧
      WeightedJetBound J ⟨d₁, hd⟩ (Metric.closedBall y d₁) frame F₁) :
    ∃ h2t_big : 0 < 2 * t_big,
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) row B₂ ∧
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) (fderiv ℝ row) B₂ ∧
      WeightedJetBound J ⟨2 * t_big, h2t_big⟩ (Metric.closedBall y (2 * t_big)) frame F₂ := by
  refine hRaw.elim fun hd hSpec => ?_
  have hR := weightedJetBound_mono_bound hB hSpec.1
  have hD := weightedJetBound_mono_bound hB hSpec.2.1
  have hFr := weightedJetBound_mono_bound hF hSpec.2.2
  have h2Pos : 0 < 2 * t_big := mul_pos two_pos htBigPos
  exact ⟨h2Pos, hScale ▸ hR, hScale ▸ hD, hScale ▸ hFr⟩


/-- Explicit-nominal-cast wrapper around `twoBand_root_single_room_at_point`: decouples the
nominal jet pair of `W` (`nomW`) from that of `hCommon` (`nomC`) via `hNom : nomW = nomC`,
avoiding `isDefEq` unfolding of `originalPolarTerminalModel` / `originalPolarFastOperator`. -/
theorem twoBand_root_single_room_of_nominal_eq
    {n : ℕ} {M indices : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype indices]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} (hmetPos : ∀ v, v ≠ 0 → 0 < met v v)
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
    {nomW nomC : (S →L[ℝ] E (criticalDim n - n)) × (E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))}
    (hNom : nomW = nomC)
    {M₀_raw γ : ℝ}
    (W : menu.TemplateWindow bank hx stamp kernel frames nomW 3 M₀_raw (γ / 2))
    (hCommon : menu.CommonPair bank hx stamp kernel frames nomC)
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
    (hCenterReader : ∀ L : S →L[ℝ] E (criticalDim n - n), ‖L - nomW.1‖ ≤ δ₁ →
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
  subst hNom
  exact twoBand_root_single_room_at_point hmetPos book bank hx chartBack stress metN
    ht htLeBig window forcing physicalBall menu receipt W hCommon observed equals signed
    hShort hwOne hlamPos hKnn hpJnn hGJetNN rawPrices damping jointPrice responses plan
    hCenterReader hWholeHaarAt hGaussJets₂ hRowDerivFrameBigEx

end CriticalEmbedding.Feedback.Neon2TwoBandRootRowJet

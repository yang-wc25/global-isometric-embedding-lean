import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricingFreq
import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricingWordCost

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients (RetainedSite)
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

universe u v

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalRadialRoomTrace.registered_sheet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalTerminalTemplates.Address.directionAt
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRegisteredPencilMatrix
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialSourceSplit
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialMomentCommonRead
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialOtherSheetMass
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialBodies
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialLaws
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.materialSheetKey
  CriticalEmbedding.Endpoint.compactMaterialHaar
  CriticalEmbedding.Convergence.materialGridCenterMatrix

section MaterialCenterPricing

/-- Pairwise mixed-test pricing for arbitrary letter type `Letter` (namespace-local replica of
`OriginalTerminalTemplates.Anchors.charged_mixed_test_price`). -/
theorem twoPartition_charged_mixed_test_price
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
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
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ par.β) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  -- Eliminate the purchased rate separately from the later fee and the
  -- state-dependent pair. Keep the original paid menu throughout.
  have hpurch := twoPartition_registered_material_moment_word_cost
    (cbk := cbk) (F := E n) rp bank dual basis windows smoothShape spatial
  apply Exists.elim hpurch; intro ε₀ hp1
  apply Exists.elim hp1.2; intro order hp2
  apply Exists.elim hp2; intro dimension hp3
  have hRate := hp3.2.2
  refine ⟨ε₀, hp1.1, order, dimension, hp3.1, hp3.2.1, ?_⟩
  intro exponent
  refine ⟨hRate.1, ?_⟩
  intro inverseBound gain hbound hg
  apply Exists.elim (hRate.2 inverseBound gain (zero_le_one.trans hbound) hg); intro fee hpay
  refine ⟨fee, hpay.1, ?_⟩
  have paid := hpay.2
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    -- Isolate the two physical frequency identities, before touching the
    -- determinant or either Haar measure. In particular the second reading
    -- uses exactly the paid chartRead a b, not a freshly selected transport.
    let radius := ((r / 2) * h₀ ^ par.β)
    let A := (trace a).registered_sheet (anchors := bank) (sheet a)
    let B₂ := (trace b).registered_sheet (anchors := bank) (sheet b)
    let jet₁ := frozen_mean_jet (R a).normal (A.frozen.mark, A.frozen.action) (ref a a)
    let jet₂ := frozen_mean_jet (R b).normal (B₂.frozen.mark, B₂.frozen.action) (ref a b)
    let angle₁ := radialMomentCommonRead (R a).packet.sheet (R a).packet.arity (arity a) (shape a)
    let angle₂ := radialMomentCommonRead (R b).packet.sheet (R b).packet.arity (arity b) (shape b)
    let f₁ := fun t : radialMomentBody (arity a) =>
      let u := nativeRadialSourceSplit _ (A.take ((R a).packet.key (sheet a) (angle₁ t))).val
      (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) jet₁ radius u.1
    let f₂ := fun t : radialMomentBody (arity b) =>
      let u := nativeRadialSourceSplit _ (B₂.take ((R b).packet.key (sheet b) (angle₂ t))).val
      (1 + radius * (u.2 + 1 / 2)) • chartRead a b
        (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) jet₂ radius u.1)
    have freq₁ : freq a a = f₁ := by
      funext t
      simp only [freq, if_pos va, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
        f₁, A, jet₁, angle₁, twoPartitionMomentFrequency] <;> rfl
    have freq₂ : freq a b = f₂ := by
      funext t
      simp only [freq, if_pos vb, f₂, B₂, jet₂, angle₂, twoPartitionMomentFrequency, map_smul] <;> rfl
    have raw : ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
        {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
          (shift + coeff a • f₁ t.1 + coeff b • f₂ t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
        ((radialOtherSheetMass (arity a) (sheet a)).toReal *
          (radialOtherSheetMass (arity b) (sheet b)).toReal) *
          (fee * h₀ ^ (exponent * par.η - 2 * (dimension : ℝ) * par.β)) :=
      paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
        (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
        word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    rw [freq₁, freq₂]
    exact raw

end MaterialCenterPricing

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

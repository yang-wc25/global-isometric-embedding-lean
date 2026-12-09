import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.HeightExistence

/-!
# The H2 horizontal witness pays the slow part of the physical entrance

The smooth horizontal immersion is selected once for a prescribed
accuracy. Its raw critical graph retains the scaled vertical height. Its
original residual minus the finite slow debit is precisely the slow
horizontal tensor for the reduced metric, in both covariant slots.

One radius is then elected on this raw witness, before the subsequent
finite installation. The terminal map and the stages may depend on that
radius. The final entrance uses the same radius and requires their actual
stage-error jets. No positive-order norm of the terminal map is used to
make a later change of scale.
-/

noncomputable section
open Filter Manifold Bundle Set Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) rawEntryFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "U" => E (2*n-1)
local notation "V" => E (2*n+1)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "IU" => 𝓘(ℝ, U)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

private theorem nativeDebit_sum_eval (D : ℕ → Debit) (m : ℕ) (e : OpenPartialHomeomorph M X)
    (c : X) (s : {r : ℝ // 0 < r}) (y p q : X) :
    let z := c + (s : ℝ) • y
    let J := inverseChartTangent e z
    (∑ i ∈ Finset.range m, nativeInstallationDebit (D i) e c s y) p q =
      ∑ i ∈ Finset.range m, D i (e.symm z) (J p) (J q) := by
  intro z J
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range m, nativeInstallationDebit (D i) e c s y) p q +
      D m (e.symm z) (J p) (J q) = _
    rw [ih]

/-- The actual chart remainder of the raw height graph is the initial slow
defect of its very own horizontal component. The calculation also accepts
any genuine splitting of the same total slow debit into stage debits. -/
theorem nativeInstallationRemainder_eq_horizontal (g g' : MetricData) (raw : M → Y)
    (u : M → U) (H : Debit) (D : ℕ → Debit) (m : ℕ)
    (gram : ∀ x v w, originalResidual g raw x v w =
      g'.inner x v w - inducedMetric (I := IM) u x v w)
    (split : ∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = H x v w)
    (μ : ℝ) (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) :
    nativeInstallationRemainder g raw D m μ e c s =
      fun y ↦ (μ^2)⁻¹ • initialSlowDefectCoordinates g' H u e (c + (s : ℝ) • y) := by
  funext y
  ext p q
  let z := c + (s : ℝ) • y
  let J := inverseChartTangent e z
  let x := e.symm z
  change (μ^2)⁻¹ * (originalResidual g raw x (J p) (J q) -
    (∑ i ∈ Finset.range m, nativeInstallationDebit (D i) e c s y) p q) =
    (μ^2)⁻¹ * (g'.inner x (J p) (J q) - H x (J p) (J q) - inducedMetric (I := IM) u x (J p) (J q))
  rw [nativeDebit_sum_eval, split, gram]
  ring

/-- Both fields concern the same horizontal immersion and the same physical
cutoff supports. Slow position jets start at two; the tensor includes zero. -/
structure RawHorizontalNativeTables (A : BufferedScalarAtlas ι n M) (g' : MetricData) (H : Debit)
    (u : M → U) (μ h : ℝ) (J : ℕ) (radius : ℝ) : Prop where
  tensor : ∀ i (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ radius →
    ∀ y : X, c + (s : ℝ) • y ∈ tsupport (A.cutoff i) → ∀ k ≤ J,
      ‖iteratedFDeriv ℝ k (fun z ↦ (μ^2)⁻¹ • initialSlowDefectCoordinates g' H u
        (A.chart i) (c + (s : ℝ) • z)) y‖ ≤ h/2
  horizontal : ∀ i (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ radius →
    ∀ y : X, c + (s : ℝ) • y ∈ tsupport (A.cutoff i) → ∀ k, 2 ≤ k → k ≤ J →
      ‖iteratedFDeriv ℝ k (nativePosition (u ∘ ((A.chart i).symm : X → M)) c s) y‖ / μ ≤ h/2

/-- These are simultaneous H2 conclusions about one horizontal map and
its literal raw graph. The derivative closeness for true normal transport,
the embedding, and the Gram identity survive the choice of native radius. -/
structure RawHorizontalReference (hn : 7 ≤ n) (g g' : MetricData)
    (b : M → V) (δ : ℝ) (f u : M → U) (H : Debit) (C a η : ℝ) : Prop where
  smooth : ContMDiff IM IU ∞ u
  injectiveDerivative : ∀ x, Function.Injective (mfderiv IM IU u x)
  closeValue : ∀ x, ‖u x - f x‖ ≤ C*a
  closeDerivative : ∀ x (v : TangentSpace IM x),
    ‖mvfderiv IM u x v - mvfderiv IM f x v‖^2 ≤ (C*a)^2 * g'.inner x v v
  graphSmooth : ContMDiff IM IY ∞ (initialCriticalGraph hn δ u b)
  graphEmbedding : IsEmbedding (initialCriticalGraph hn δ u b)
  graphImmersion : ∀ x, Function.Injective (mfderiv IM IY (initialCriticalGraph hn δ u b) x)
  graphGram : ∀ x v w, originalResidual g (initialCriticalGraph hn δ u b) x v w =
    g'.inner x v w - inducedMetric (I := IM) u x v w
  graphAccuracy : ∀ x v, v ≠ 0 →
    0 < originalResidual g (initialCriticalGraph hn δ u b) x v v - H x v v ∧
      originalResidual g (initialCriticalGraph hn δ u b) x v v - H x v v < η * g'.inner x v v

/-- The physical chart price B and the H2 constants are fixed first. The
requested raw accuracy depends on the preselected entry amplitude and the
installation slope. Choosing the horizontal witness at that accuracy pays
order zero; choosing the subsequent common material scale pays the positive
orders of the very same slow tensor. -/
theorem exists_rawHorizontalReference_tables [CompactSpace M] (hn : 7 ≤ n)
    (A : BufferedScalarAtlas ι n M) (g g' : MetricData) (b : M → V) {δ : ℝ} (hδ : 0 < δ)
    (hb : ContMDiff IM IV ∞ b) (inject : Function.Injective b)
    (reserved : ∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := IM) b x v w)
    (f : M → U) (hf : Reference.Draft.c1Realizes g' f) (H2 : Reference.Draft.approximationContract g' f)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ B a₀ C : ℝ, 0 < B ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ (h : ℝ), 0 < h → ∀ (H : ℝ → Debit) (a : ℝ), 0 < a → a < a₀ → K*a^2 < 1 →
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H a) →
      (∀ x v, |H a x v v| ≤ K*a^2*g'.inner x v v) →
      ∀ μ : ℝ, 0 < μ →
      ∃ u : M → U, RawHorizontalReference hn g g' b δ f u (H a) C a ((h/2)*μ^2/B^2) ∧
        ∀ J : ℕ, ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧ RawHorizontalNativeTables A g' (H a) u μ h J radius := by
  obtain ⟨B,hB,_,_,chart⟩ := exists_finite_native_metric_bounds g' A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨a₀,C,ha₀,hC,source⟩ := initialCriticalGraph_singleWitness hn hδ b hb inject
    g g' reserved f hf H2 K hK
  refine ⟨B,a₀,C,hB,ha₀,hC,?_⟩
  intro h hp H a ha hsmall hKsmall hH hbound μ hμ
  let η := (h/2)*μ^2/B^2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨u,hu,hi,close,dclose,smooth,embed,imm,gram,accuracy⟩ :=
    source H a ha hsmall hKsmall hH hbound η hη
  refine ⟨u,⟨hu,hi,close,dclose,smooth,embed,imm,gram,accuracy⟩,?_⟩
  intro J
  have paid : η*B^2/μ^2 ≤ h/2 := by
    apply le_of_eq
    dsimp [η]
    field_simp [hB.ne', hμ.ne'] <;> ring
  have reduced (x : M) (v : TangentSpace IM x) (hv : v ≠ 0) :
      0 < g'.inner x v v - H a x v v - inducedMetric (I := IM) u x v v ∧
      g'.inner x v v - H a x v v - inducedMetric (I := IM) u x v v < η * g'.inner x v v := by
    have hr := accuracy x v hv
    rw [gram, sub_right_comm] at hr
    exact hr
  obtain ⟨R,hR,rows⟩ := exists_finite_initialSlowDefect_all_orders g' g' (fun _ _ ↦ le_rfl)
    (H a) hH u hu A.chart A.smoothChart (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
    hη.le hμ (show 0 < h/2 by positivity) paid (fun i z hz v ↦ (chart i z hz v).2) reduced J
  refine ⟨min 1 R, lt_min zero_lt_one hR, min_le_left _ _, ?_, ?_⟩
  · intro i c s hs y hy k hk
    exact (rows i s (hs.trans (min_le_right _ _)) c y hy).2 k hk
  · intro i c s hs y hy k hk hJ
    exact (rows i s (hs.trans (min_le_right _ _)) c y hy).1 k hk hJ

/-- For the raw H2 graph, its own native slow table removes the slow
remainder premise from the finite-history entrance. The splittings, maps
and individual stage budgets are allowed to depend on the elected scale. -/
theorem rawHorizontalReference_installed_entrance (hn : 7 ≤ n) (A : BufferedScalarAtlas ι n M)
    (blocks : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ r, 0 < analytic r) (b : M → V) (δ : ℝ) (f u : M → U) (H : Debit) (C a η : ℝ)
    (raw : RawHorizontalReference hn g g' b δ f u H C a η) (J : ℕ) (hJ : (blocks 0).grade ≤ J)
    (μ radius : ℝ) (hμ : 0 < μ)
    (tables : RawHorizontalNativeTables A g' H u μ (physicalInitialAmplitude A blocks analytic ρ hρ) J radius)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (hsR : (s : ℝ) ≤ radius)
    (F : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ)
    (start : F 0 = initialCriticalGraph hn δ u b) (split : ∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = H x v w)
    (hslope : ∀ i < m, 0 < slope i) (hF : ∀ i ≤ m, ContMDiff IM IY ∞ (F i))
    (hD : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i))
    (stages : ∀ i < m, ∀ a, ∀ y ∈ A.observationSet c s a, ∀ k ≤ (blocks 0).grade,
      ‖iteratedFDeriv ℝ k (nativeInstallationStage F D slope i (A.chart a) (c a) s) y‖ ≤
        initialStageTolerance μ slope m (physicalInitialAmplitude A blocks analytic ρ hρ / 2) i) :
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 (physicalUniformThreshold A blocks analytic ρ hρ)
      ρ 0 (PhysicalIterationState.first h hp hsmall) := by
  intro h hp hsmall
  refine uniform_physicalBlockEntrance_of_installed_jets A blocks g analytic ρ hρ ha F D slope m μ hμ hslope hF hD
    c s hs ?_ stages
  intro i y hy k hk
  have hz : c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  rw [start, nativeInstallationRemainder_eq_horizontal g g' (initialCriticalGraph hn δ u b) u H D m
    raw.graphGram split μ (A.chart i) (c i) s]
  exact tables.tensor i (c i) s hsR y hz k (hk.trans hJ)

/-- The raw graph and radius in this prepayment statement are selected
before the terminal installation. After their election, every finite
realization of those same slow debits with the specified individual C^M
errors enters the physical scheduler on that single scale. The C¹ closeness
and embedding conclusions are retained on the chosen horizontal witness. -/
theorem exists_rawGraph_physicalEntry [CompactSpace M] (hn : 7 ≤ n) (A : BufferedScalarAtlas ι n M)
    (blocks : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ r, 0 < analytic r) (b : M → V) {δ : ℝ} (hδ : 0 < δ)
    (hb : ContMDiff IM IV ∞ b) (inject : Function.Injective b)
    (reserved : ∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := IM) b x v w)
    (f : M → U) (hf : Reference.Draft.c1Realizes g' f) (H2 : Reference.Draft.approximationContract g' f)
    (K : ℝ) (hK : 0 ≤ K) :
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ B a₀ C : ℝ, 0 < B ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ (family : ℝ → Debit) (a : ℝ), 0 < a → a < a₀ → K*a^2 < 1 →
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (family a) →
      (∀ x v, |family a x v v| ≤ K*a^2*g'.inner x v v) → ∀ μ : ℝ, 0 < μ →
      ∃ u : M → U, RawHorizontalReference hn g g' b δ f u (family a) C a ((h/2)*μ^2/B^2) ∧
      ∀ J : ℕ, (blocks 0).grade ≤ J → ∀ cap : ℝ, 0 < cap →
      ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
        RawHorizontalNativeTables A g' (family a) u μ h J (s : ℝ) ∧
        ∀ (c : ι → X) (F : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ),
          F 0 = initialCriticalGraph hn δ u b → (∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = family a x v w) →
          (∀ i < m, 0 < slope i) → (∀ i ≤ m, ContMDiff IM IY ∞ (F i)) →
          (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i)) →
          (∀ i < m, ∀ j, ∀ y ∈ A.observationSet c s j, ∀ k ≤ (blocks 0).grade,
            ‖iteratedFDeriv ℝ k (nativeInstallationStage F D slope i (A.chart j) (c j) s) y‖ ≤
              initialStageTolerance μ slope m (h/2) i) →
          BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 (physicalUniformThreshold A blocks analytic ρ hρ)
            ρ 0 (PhysicalIterationState.first h hp hsmall) := by
  intro h hp hsmall
  obtain ⟨B,a₀,C,hB,ha₀,hC,source⟩ := exists_rawHorizontalReference_tables hn A g g' b hδ hb inject
    reserved f hf H2 K hK
  refine ⟨B,a₀,C,hB,ha₀,hC,?_⟩
  intro family a hpos hsmallA hKsmall hH bound μ hμ
  obtain ⟨u,raw,prices⟩ := source h hp family a hpos hsmallA hKsmall hH bound μ hμ
  refine ⟨u,raw,?_⟩
  intro J grade cap hcap
  obtain ⟨R,hR,hR1,table⟩ := prices J
  let s : {r : ℝ // 0 < r} := ⟨min cap R, lt_min hcap hR⟩
  have hsR : (s : ℝ) ≤ R := min_le_right _ _
  have hs : (s : ℝ) ≤ 1 := hsR.trans hR1
  refine ⟨s,min_le_left _ _,hs,?_,?_⟩
  · exact ⟨fun i c t ht ↦ table.tensor i c t (ht.trans hsR),
      fun i c t ht ↦ table.horizontal i c t (ht.trans hsR)⟩
  · intro c F D slope m start split hslopes maps debits ops
    exact rawHorizontalReference_installed_entrance hn A blocks g g' analytic ρ hρ ha
      b δ f u (family a) C a _ raw J grade μ R hμ table c s hs hsR
      F D slope m start split hslopes maps debits ops

/-- The horizontal start and the prescribed metric fix one height embedding,
one reduced metric, and one C¹ horizontal reference before the physical
prices are chosen. For these data the raw graph pays the native slow-error
tables and gives the first block entrance after the stated finite stages. -/
theorem exists_rawGraph_physicalEntry_of_horizontalStart [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : MetricData) (hstart : Reference.Draft.horizontalStart n M) :
    ∃ b : M → V, ContMDiff IM IV ∞ b ∧ IsEmbedding b ∧
      (∀ x, Function.Injective (mfderiv IM IV b x)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : MetricData,
      (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := IM) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
    ∃ f : M → U, Reference.Draft.c1Realizes g' f ∧
    ∀ (A : BufferedScalarAtlas ι n M) (blocks : ℕ → TransferBlock)
      (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
      (K : ℝ), 0 ≤ K →
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ B a₀ C : ℝ, 0 < B ∧ 0 < a₀ ∧ 0 < C ∧
      ∀ (family : ℝ → Debit) (a : ℝ), 0 < a → a < a₀ → K*a^2 < 1 →
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (family a) →
      (∀ x v, |family a x v v| ≤ K*a^2*g'.inner x v v) → ∀ μ : ℝ, 0 < μ →
      ∃ u : M → U, RawHorizontalReference hn g g' b δ f u (family a) C a ((h/2)*μ^2/B^2) ∧
      ∀ J : ℕ, (blocks 0).grade ≤ J → ∀ cap : ℝ, 0 < cap →
      ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
        RawHorizontalNativeTables A g' (family a) u μ h J (s : ℝ) ∧
        ∀ (c : ι → X) (F : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ),
          F 0 = initialCriticalGraph hn δ u b → (∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = family a x v w) →
          (∀ i < m, 0 < slope i) → (∀ i ≤ m, ContMDiff IM IY ∞ (F i)) →
          (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i)) →
          (∀ i < m, ∀ j, ∀ y ∈ A.observationSet c s j, ∀ k ≤ (blocks 0).grade,
            ‖iteratedFDeriv ℝ k (nativeInstallationStage F D slope i (A.chart j) (c j) s) y‖ ≤
              initialStageTolerance μ slope m (h/2) i) →
          BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 (physicalUniformThreshold A blocks analytic ρ hρ)
            ρ 0 (PhysicalIterationState.first h hp hsmall) := by
  obtain ⟨b,hb,hemb,hdb⟩ := Reference.heightExists_of_compact (n := n) (M := M)
  obtain ⟨δ,hδ,g',reserved,half⟩ := Reference.exists_reserved_height_metric g b hb
  obtain ⟨f,hf,H2⟩ := Reference.exists_c1_reference_of_horizontalStart (by omega : 3 ≤ n) g' hstart
  refine ⟨b,hb,hemb,hdb,δ,hδ,g',reserved,half,f,hf,?_⟩
  intro A blocks analytic ρ hρ ha K hK
  exact exists_rawGraph_physicalEntry hn A blocks g g' analytic ρ hρ ha
    b hδ hb hemb.injective reserved f hf H2 K hK

/-- After the terminal graph and material scale have been attained, later
block prices and reference-jet caps may be elected using that same map.
The first block, first height and actual entrance state are preserved. -/
theorem exists_reference_tail_at_installed_entrance (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) (μ : ℝ)
    (first tail : ℕ → TransferBlock) (identical : tail 0 = first 0)
    (initial : ℕ → ℝ) (hi : 0 < initial 0) (ρ : ℝ) (hρ : 0 < ρ)
    (p : PhysicalIterationState (n := n) (M := M))
    (entrance : BlockEntrance (PhysicalIterationStandard A c s hs first g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A first initial ρ hρ) ρ 0 p) :
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧
      physicalInitialAmplitude A tail analytic ρ hρ = physicalInitialAmplitude A first initial ρ hρ ∧
      BlockEntrance (PhysicalIterationStandard A c s hs tail g Fstar ((s : ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
        (physicalUniformThreshold A tail analytic ρ hρ) ρ 0 p ∧
      ∀ r (h u : ℝ), 0 < h → h ≤ physicalUniformThreshold A tail analytic ρ hρ (r+1) →
        0 < u → u ≤ 1 → ∀ i k, 2 ≤ k → k ≤ (tail (r+2)).grade → ∀ z ∈ A.observationSet c s i,
          (u * h^(tail (r+1)).ε)^(k-1) *
            ‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s Fstar i)) z‖ ≤ 1 := by
  obtain ⟨analytic,same,positive,table⟩ := exists_reference_tail_caps A c s Fstar hstar
    (fun r ↦ (tail (r+1)).grade) (fun r ↦ (tail r).ε) (fun r ↦ (tail r).ε_pos) (initial 0) hi
  refine ⟨analytic,positive,same,physicalInitialAmplitude_initial_congr A tail first analytic initial
    ρ hρ identical same,?_,?_⟩
  · simpa only [BlockEntrance, PhysicalIterationStandard, physicalUniformThreshold, identical, same] using entrance
  · intro r h u hh ht hu hu1 i k hk hm z hz
    exact table r h u hh (ht.trans (physicalUniformThreshold_spec A tail analytic ρ hρ positive
      (r+1)).2.2.1) hu hu1 i k hk hm z hz

#print axioms nativeInstallationRemainder_eq_horizontal
#print axioms exists_rawHorizontalReference_tables
#print axioms rawHorizontalReference_installed_entrance
#print axioms exists_rawGraph_physicalEntry
#print axioms exists_rawGraph_physicalEntry_of_horizontalStart
#print axioms exists_reference_tail_at_installed_entrance

end CriticalEmbedding.Convergence
end

import CriticalEmbedding.Convergence.PhysicalRawGraphEntry

/-!
# Native entrance tables for an already elected spray graph

The horizontal witness in the normal-spray construction is fixed throughout.
Once its original metric accuracy, the exact graph Gram and the physical
chart price are known, the slow table is obtained by choosing a radius for
that very map. The finite installation at the selected radius uses the
same raw graph and the same signed debit. No further horizontal approximation
is needed to supply its metric entrance.
-/

noncomputable section
open Filter Manifold Bundle Set Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) sprayEntryFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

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

/-- A physical price for the reduced metric on the slow observation
supports. The chart price is fixed before the horizontal map, the spray
comparison reference, the requested accuracy or the native scale. -/
def RawHorizontalMetricPrice (A : BufferedScalarAtlas «ι» n M) (g' : MetricData) (B : ℝ) : Prop :=
  ∀ i, ∀ z ∈ tsupport (A.cutoff i), ∀ v : X,
    let «D» := inverseChartDifferential (A.chart i) z
    g'.inner ((A.chart i).symm z) («D» v) («D» v) ≤ B^2 * ‖v‖^2

theorem exists_rawHorizontalMetricPrice (A : BufferedScalarAtlas «ι» n M) (g' : MetricData) :
    ∃ B : ℝ, 0 < B ∧ RawHorizontalMetricPrice A g' B := by
  obtain ⟨B,hB,_,_,chart⟩ := exists_finite_native_metric_bounds g' A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  exact ⟨B,hB,fun i z hz v ↦ (chart i z hz v).2⟩

/-- Consume the original accuracy of an already realized horizontal graph.
Only the common geometric scale is selected here. All smaller positive
scales and all subsequent choices of chart origin obey the same slow table. -/
theorem native_tables_of_realized_graph (A : BufferedScalarAtlas «ι» n M) (g g' : MetricData)
    (raw : M → Y) (u : M → U) (hu : ContMDiff IM IU ∞ u) (H : Debit)
    (hH : CriticalEmbedding.Phase1.IsSmoothSymmetricTensor H)
    (gram : ∀ x v w, originalResidual g raw x v w =
      g'.inner x v w - inducedMetric (I := IM) u x v w)
    (η : ℝ) (hη : 0 ≤ η)
    (actual : ∀ x v, v ≠ 0 → 0 < originalResidual g raw x v v - H x v v ∧
      originalResidual g raw x v v - H x v v < η*g'.inner x v v)
    (B : ℝ) (chart : RawHorizontalMetricPrice A g' B)
    (μ h : ℝ) (hμ : 0 < μ) (hp : 0 < h) (paid : η*B^2/μ^2 ≤ h/2)
    (J : ℕ) (cap : ℝ) (hcap : 0 < cap) :
    ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ (s : ℝ) ≤ 1 ∧ RawHorizontalNativeTables A g' H u μ h J s := by
  have reduced (x : M) (v : TangentSpace IM x) (hv : v ≠ 0) :
      0 < g'.inner x v v - H x v v - inducedMetric (I := IM) u x v v ∧
      g'.inner x v v - H x v v - inducedMetric (I := IM) u x v v < η*g'.inner x v v := by
    have hraw := actual x v hv
    rw [gram, sub_right_comm] at hraw
    exact hraw
  obtain ⟨R,hR,table⟩ := exists_finite_initialSlowDefect_all_orders g' g' (fun _ _ ↦ le_rfl)
    H hH u hu A.chart A.smoothChart (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
    hη hμ (show 0 < h/2 by positivity) paid chart reduced J
  let s : {r : ℝ // 0 < r} := ⟨min cap (min 1 R),lt_min hcap (lt_min zero_lt_one hR)⟩
  have hsr : (s : ℝ) ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩
  · intro i c t ht y hy k hk
    exact (table i t (ht.trans hsr) c y hy).2 k hk
  · intro i c t ht y hy k hk hJ
    exact (table i t (ht.trans hsr) c y hy).1 k hk hJ

/-- For one fixed elected graph the price of its supplied actual original
accuracy selects the material scale and starts every compatible finite
installation at that scale. The comparison maps and its normal transport
can continue to use this same u. -/
theorem realized_rawGraph_scale_entrance (hn : 7 ≤ n) (A : BufferedScalarAtlas «ι» n M)
    (blocks : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) (b : M → V) (δ : ℝ) (f u : M → U)
    (H : Debit) (hH : CriticalEmbedding.Phase1.IsSmoothSymmetricTensor H) (C a η : ℝ)
    (raw : RawHorizontalReference hn g g' b δ f u H C a η) (hη : 0 ≤ η)
    (B : ℝ) (chart : RawHorizontalMetricPrice A g' B) (μ : ℝ) (hμ : 0 < μ)
    (paid : η*B^2/μ^2 ≤ physicalInitialAmplitude A blocks analytic ρ hρ / 2)
    (J : ℕ) (hJ : (blocks 0).grade ≤ J) (cap : ℝ) (hcap : 0 < cap) :
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
      RawHorizontalNativeTables A g' H u μ h J s ∧
      ∀ (c : «ι» → X) (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ),
        F 0 = initialCriticalGraph hn δ u b → (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
        (∀ i < m, 0 < slope i) → (∀ i ≤ m, ContMDiff IM IY ∞ (F i)) →
        (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ i < m, ∀ j, ∀ y ∈ A.observationSet c s j, ∀ k ≤ (blocks 0).grade,
          ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i (A.chart j) (c j) s) y‖ ≤
            initialStageTolerance μ slope m (h/2) i) →
        BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
          PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
          (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h hp hsmall) := by
  intro h hp hsmall
  obtain ⟨s,hsc,hs,table⟩ := native_tables_of_realized_graph A g g' (initialCriticalGraph hn δ u b)
    u raw.smooth H hH raw.graphGram η hη raw.graphAccuracy B chart μ h hμ hp paid J cap hcap
  refine ⟨s,hsc,hs,table,?_⟩
  intro c F «D» slope m start split hslopes maps debits steps
  exact rawHorizontalReference_installed_entrance hn A blocks g g' analytic ρ hρ ha b δ f u H C a η raw
    J hJ μ s hμ table c s hs le_rfl F «D» slope m start split hslopes maps debits steps

/-- Positive derivatives of a fixed physical map in native source and target
units. The first array has its own physical bound. The scale gain for these
rows starts at order two. -/
def NativeSourcePositiveJets {N : ℕ} (A : BufferedScalarAtlas «ι» n M) (F : M → E N)
    (μ h : ℝ) (J : ℕ) (radius : ℝ) : Prop :=
  ∀ i (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ radius →
    ∀ y : X, c + (s : ℝ) • y ∈ tsupport (A.cutoff i) → ∀ k, 2 ≤ k → k ≤ J →
      ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((A.chart i).symm : X → M)) c s) y‖ / μ ≤ h/2

theorem exists_native_source_positive_jets {N : ℕ} (A : BufferedScalarAtlas «ι» n M) (F : M → E N)
    (smooth : ContMDiff IM 𝓘(ℝ,E N) ∞ F) (μ h : ℝ) (hμ : 0 < μ) (hp : 0 < h) (J : ℕ) :
    ∃ radius : ℝ, 0 < radius ∧ NativeSourcePositiveJets A F μ h J radius := by
  obtain ⟨R,hR,rows⟩ := exists_finite_native_slow_radius F smooth A.chart A.smoothChart
    (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ contDiffOn_const) (fun i ↦ tsupport (A.cutoff i))
    A.compactCutoff A.supportCutoff μ (h/2) hμ (by positivity) J
  exact ⟨R,hR,fun i c s hs y hy ↦ (rows i s hs c y hy).1⟩

/-- The smooth spray comparison reference, the horizontal map used by the
graph, and the full critical-dimensional graph all admit their native
positive derivative tables at the same selected radius. In the tensor table
the debit is compared only with the graph's actual horizontal map. -/
theorem exists_common_realized_spray_tables (A : BufferedScalarAtlas «ι» n M) (g g' : MetricData)
    (fRef u : M → U) (smoothRef : ContMDiff IM IU ∞ fRef) (smoothU : ContMDiff IM IU ∞ u)
    (raw : M → Y) (smoothRaw : ContMDiff IM IY ∞ raw) (H : Debit)
    (hH : CriticalEmbedding.Phase1.IsSmoothSymmetricTensor H)
    (gram : ∀ x v w, originalResidual g raw x v w =
      g'.inner x v w - inducedMetric (I := IM) u x v w)
    (η : ℝ) (hη : 0 ≤ η)
    (actual : ∀ x v, v ≠ 0 → 0 < originalResidual g raw x v v - H x v v ∧
      originalResidual g raw x v v - H x v v < η*g'.inner x v v)
    (B : ℝ) (chart : RawHorizontalMetricPrice A g' B) (μ h : ℝ) (hμ : 0 < μ) (hp : 0 < h)
    (paid : η*B^2/μ^2 ≤ h/2) (J : ℕ) (cap : ℝ) (hcap : 0 < cap) :
    ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ (s : ℝ) ≤ 1 ∧
      RawHorizontalNativeTables A g' H u μ h J s ∧
      NativeSourcePositiveJets A fRef μ h J s ∧ NativeSourcePositiveJets A raw μ h J s := by
  obtain ⟨R,hR,ref⟩ := exists_native_source_positive_jets A fRef smoothRef μ h hμ hp J
  obtain ⟨Q,hQ,graph⟩ := exists_native_source_positive_jets A raw smoothRaw μ h hμ hp J
  obtain ⟨s,hs,hs1,table⟩ := native_tables_of_realized_graph A g g' raw u smoothU H hH gram η hη
    actual B chart μ h hμ hp paid J (min cap (min R Q)) (lt_min hcap (lt_min hR hQ))
  refine ⟨s,hs.trans (min_le_left _ _),hs1,table,?_,?_⟩
  · intro i c t ht
    exact ref i c t (ht.trans (hs.trans ((min_le_right _ _).trans (min_le_left _ _))))
  · intro i c t ht
    exact graph i c t (ht.trans (hs.trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- Joint native source tables on an elected physical scale. The smooth
spray comparison reference and the horizontal map of the new graph are
distinct arguments. Every field uses the actual map displayed in its type. -/
structure RealizedSprayNativeClass (A : BufferedScalarAtlas «ι» n M) (g' : MetricData) (H : Debit)
    (fRef u : M → U) (raw : M → Y) (μ h : ℝ) (J : ℕ) (s : {r : ℝ // 0 < r}) : Prop where
  horizontal : RawHorizontalNativeTables A g' H u μ h J s
  referenceJets : NativeSourcePositiveJets A fRef μ h J s
  graphJets : NativeSourcePositiveJets A raw μ h J s

/-- The same scale of the joint three-map tables starts the finite
installation when the actual stage budgets hold. The C¹ isometric background
f in the H2 record and the smooth spray comparison fRef retain separate roles. -/
theorem RealizedSprayNativeClass.blockEntrance (hn : 7 ≤ n) (A : BufferedScalarAtlas «ι» n M)
    (blocks : ℕ → TransferBlock) (g g' : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) (b : M → V) (δ : ℝ) (f fRef u : M → U)
    (H : Debit) (C a η : ℝ) (source : RawHorizontalReference hn g g' b δ f u H C a η)
    (μ : ℝ) (hμ : 0 < μ) (J : ℕ) (hJ : (blocks 0).grade ≤ J)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (native : RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δ u b) μ
      (physicalInitialAmplitude A blocks analytic ρ hρ) J s)
    (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ)
    (start : F 0 = initialCriticalGraph hn δ u b) (split : ∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w)
    (hslope : ∀ i < m, 0 < slope i) (hF : ∀ i ≤ m, ContMDiff IM IY ∞ (F i))
    (hD : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i))
    (stages : ∀ i < m, ∀ j, ∀ y ∈ A.observationSet c s j, ∀ k ≤ (blocks 0).grade,
      ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i (A.chart j) (c j) s) y‖ ≤
        initialStageTolerance μ slope m (physicalInitialAmplitude A blocks analytic ρ hρ / 2) i) :
    let h := physicalInitialAmplitude A blocks analytic ρ hρ
    let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    BlockEntrance (PhysicalIterationStandard A c s hs blocks g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h hp hsmall) :=
  rawHorizontalReference_installed_entrance hn A blocks g g' analytic ρ hρ ha b δ f u H C a η source
    J hJ μ s hμ native.horizontal c s hs le_rfl F «D» slope m start split hslope hF hD stages

/-- The positive metric price is chosen before any horizontal witness.
An already elected graph supplies its measured remainder at the requested
accuracy; the resulting scale is shared by the spray, raw graph and incoming
iteration. This implication performs no existential choice of a map. -/
theorem exists_native_class_for_elected_spray (A : BufferedScalarAtlas «ι» n M) (g' : MetricData) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : MetricData) (hn : 7 ≤ n) (f fRef u : M → U) (b : M → V)
      (δ : ℝ) (H : Debit) (C a μ h : ℝ), 0 < μ → 0 < h → ContMDiff IM IU ∞ fRef →
      CriticalEmbedding.Phase1.IsSmoothSymmetricTensor H →
      RawHorizontalReference hn g g' b δ f u H C a ((h/2)*μ^2/B^2) →
      ∀ J : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r},
        (s : ℝ) ≤ cap ∧ (s : ℝ) ≤ 1 ∧
        RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δ u b) μ h J s := by
  obtain ⟨B,hB,chart⟩ := exists_rawHorizontalMetricPrice A g'
  refine ⟨B,hB,?_⟩
  intro g hn f fRef u b δ H C a μ h hμ hp href hH raw J cap hcap
  let η := (h/2)*μ^2/B^2
  have paid : η*B^2/μ^2 ≤ h/2 := by
    apply le_of_eq
    dsimp [η]
    field_simp [hB.ne',hμ.ne'] <;> ring
  obtain ⟨s,hsc,hs,tables,ref,graph⟩ := exists_common_realized_spray_tables A g g' fRef u href raw.smooth
    (initialCriticalGraph hn δ u b) raw.graphSmooth H hH raw.graphGram η (by dsimp [η]; positivity)
    raw.graphAccuracy B chart μ h hμ hp paid J cap hcap
  exact ⟨s,hsc,hs,⟨tables,ref,graph⟩⟩

#print axioms native_tables_of_realized_graph
#print axioms exists_common_realized_spray_tables
#print axioms RealizedSprayNativeClass.blockEntrance
#print axioms exists_native_class_for_elected_spray

end CriticalEmbedding.Convergence
end

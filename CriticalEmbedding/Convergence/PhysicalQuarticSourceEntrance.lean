import CriticalEmbedding.Convergence.PhysicalQuarticFeedbackOrders
import CriticalEmbedding.Endpoint.UniformWaveform
import CriticalEmbedding.Convergence.PhysicalTerminalFrameStrength

/-!
# The performed finite waveform history enters the three-weight source

The first block is priced at the largest feedback order N before the
initial amplitude is fixed. The raw spray graph is observed through N+2
before any stage is installed. Each pulse contributes its own chart to
both the signed metric budget and the displacement budget. Each terminal
or strong operation uses its realized displacement and its signed metric
window on the same sequence of maps and debits.
-/

noncomputable section
open Function Set Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Convergence
open Smoothing Installation Endpoint Installation.FiniteStageMetricBudget Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pqseFirstNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pqseFirstSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E k) := inferInstance
private local instance pqseSecondNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pqseSecondSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E k) := inferInstance

@[reducible] private local instance (priority := 2500) pqseRiemannianENorm
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u v uMat
variable {n : ℕ} {M : Type u} {«ι» : Type v} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "Mt" => Reference.Draft.Metric n M

/-- The raw graph theorem prices every smaller positive receiving radius.
This restriction occurs before the first physical stage is constructed. -/
theorem RealizedSprayNativeClass.at_receiving_radius {A : BufferedScalarAtlas «ι» n M} {g' : Mt}
    {H : Debit} {fRef u : M → E (2*n-1)} {F : M → Y} {μ h : ℝ} {J j : ℕ} {r s : Scale}
    (rows : RealizedSprayNativeClass A g' H fRef u F μ h J r) (size : (s : ℝ) ≤ r) (order : j ≤ J) :
    RealizedSprayNativeClass A g' H fRef u F μ h j s := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro l c t small y hy k hk
    exact rows.horizontal.tensor l c t (small.trans size) y hy k (hk.trans order)
  · intro l c t small y hy k hk htop
    exact rows.horizontal.horizontal l c t (small.trans size) y hy k hk (htop.trans order)
  · intro l c t small y hy k hk htop
    exact rows.referenceJets l c t (small.trans size) y hy k hk (htop.trans order)
  · intro l c t small y hy k hk htop
    exact rows.graphJets l c t (small.trans size) y hy k hk (htop.trans order)

/-- The signed pulse uses exactly the fields, coordinate equalities, debit
and shape of the higher displacement observation. -/
def pulseChartAtMetricOrder {mat : FinitePulseMaterial n} {J j i : ℕ} {F : ℕ → M → Y} {«D» : ℕ → Debit}
    {slope : ℕ → ℝ} {e : OpenPartialHomeomorph M X} {c z : X} {s r old : Scale} {L err : ℝ}
    (w : FinitePulseChart mat J F «D» slope i e c s r old z L err) (order : j ≤ J) :
    FinitePulseChart mat j F «D» slope i e c s r old z L err :=
  {w with
    derivativeBudget := ⟨w.derivativeBudget.1,
      fun k hk ↦ w.derivativeBudget.2 k (hk.trans (Nat.succ_le_succ order))⟩
    columnsBudget := ⟨w.columnsBudget.1,
      fun k hk ↦ w.columnsBudget.2 k (hk.trans (Nat.succ_le_succ order))⟩
    shape := ⟨w.shape.1.of_le (by exact_mod_cast order),w.shape.2.1,
      fun k hk ↦ w.shape.2.2 k (hk.trans order)⟩}

/-- Absolute stage prices from the physical primitive or transported
waveform pay all width-weighted displacement rows through N+2. -/
theorem feedbackStageJetQuarters_of_waveform_samples {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : Scale} {P : ℕ → M → Y} {slope : ℕ → ℝ} {m N : ℕ} {w : ℝ} (nonneg : 0 ≤ w) (unit : w ≤ 1)
    (absolute : ∀ i < m, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ k ≤ N+1,
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    FeedbackStageJetQuarters A c s P slope m N w := by
  intro i hi a z hz l low high
  have entry := absolute i hi a z hz (l-1) (by omega)
  rw [show l-1+1 = l by omega] at entry
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ nonneg unit)).trans entry

/-- The scalar amplitude used by the performed installation and the
first threshold of the later analytic family are equal. -/
def QuarticSourceEntrance (A : BufferedScalarAtlas «ι» n M) (B : ℕ → TransferBlock) (initial : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r) (returns : ℕ → ℕ)
    (g : Mt) (F : M → Y) (μ R α : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) : Prop :=
  let h₀ := physicalInitialAmplitude A B initial ρ hρ
  let spec := physicalInitialAmplitude_spec A B initial ρ hρ hi
  let start := PhysicalIterationState.first (n := n) (M := M) h₀ spec.1 (spec.2.1.trans_lt (by norm_num))
  ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
    analytic 0 = h₀ ∧ physicalUniformThreshold A B analytic ρ hρ 0 = h₀ ∧
    physicalInitialAmplitude A B analytic ρ hρ = h₀ ∧
    BlockEntrance (PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start ∧
    PhysicalCorrectionOrderClass A c s hs B (fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r))
      g F μ R α analytic ρ hρ ∧
    FeedbackReferenceTables A c s F h₀ (B 0).ε (quarticFeedbackOrder (B 1).grade (returns 0))

/-- The horizontal source for any prepaid positive chart price is realized
at the exact required accuracy. Its smooth comparison is chosen before the
debit family and installation amplitude. The selected horizontal graph can
then be used verbatim by the finite window construction. -/
theorem exists_quartic_raw_spray_at_price [CompactSpace M] (hn : 7 ≤ n) (g g' : Mt)
    (base : M → E (2*n+1)) {δ : ℝ} (hδ : 0 < δ) (hb : ContMDiff IM 𝓘(ℝ,E (2*n+1)) ∞ base)
    (injective : Function.Injective base)
    (reduced : ∀ x v w, g'.inner x v w = g.inner x v w - δ^2*inducedMetric (I := IM) base x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f) (approx : Reference.Draft.approximationContract g' f) :
    ∃ fRef : M → E (2*n-1), SmoothSprayComparison g' f fRef ∧ ∀ K : ℝ, 0 ≤ K →
    ∃ aMax C : ℝ, 0 < aMax ∧ 0 < C ∧ ∀ (H : ℝ → Debit) (a : ℝ), 0 < a → a < aMax → K*a^2 < 1 →
    CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H a) → (∀ x v, |H a x v v| ≤ K*a^2*g'.inner x v v) →
    ∀ μ h Braw : ℝ, 0 < μ → 0 < h → 0 < Braw →
    ∃ u : M → E (2*n-1), PhysicalSpraySource hn g g' base δ f fRef u (H a) C a ((h/2)*μ^2/Braw^2) := by
  obtain ⟨fRef,hr,imm,close,diff,build⟩ :=
    CriticalEmbedding.Stress.exists_referenceHorizontal_and_initialCriticalGraph_with_normal_gap hn hδ base hb
      injective g g' reduced f hf approx
  refine ⟨fRef,⟨hr,imm,close,diff⟩,?_⟩
  intro K hK
  obtain ⟨aMax,C,hm,hC,solve⟩ := build K hK
  refine ⟨aMax,C,hm,hC,?_⟩
  intro H a ha less debitSmall smooth bounded μ h Braw hμ hh hB
  have positive : 0 < (h/2)*μ^2/Braw^2 := by positivity
  obtain ⟨u,hu,iu,vu,du,gap,smoothGraph,embedded,immersed,gram,accurate⟩ :=
    solve H a ha less debitSmall smooth bounded _ positive
  exact ⟨u,⟨⟨hu,iu,vu,du,smoothGraph,embedded,immersed,gram,accurate⟩,gap⟩⟩

section Mixed
variable {Labels Harm Channel Leaves Pulses Ord Res Ax Mode Site Reg Donor Copy : Type*}
  [Fintype Labels] [Fintype Leaves] [Fintype Pulses] [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)] [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- At a pulse the same high-order germ supplies both subsequent readings.
For an earlier strong or terminal stage the signed window records its
actual debit and the position germ records the displaced map. -/
def QuarticPerformedStage {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (hist : Labels → HistoryPrices) (anchor : Labels → ℝ≥0) (strong : Leaves → StrongPositionMaterial n Harm Channel)
    (pulse : Pulses → FinitePulseMaterial n) (g J : ℕ) (C δ amplitude other : ℝ)
    (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X)
    (c : X) (s r oldWidth : Scale) (z : X) (physicalSlope err rStep : ℝ) : Prop :=
  (∃ l : Pulses, Nonempty (FinitePulseChart (pulse l) J F «D» slope i e c s r oldWidth z physicalSlope err)) ∨
    (AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchor
        g J C δ amplitude F «D» slope i e c s z ∨
      StrongPositionObservation strong J (F i) (F (i+1)) (slope i) e c s z) ∧
    Nonempty (NativeStageMetricWindow g F «D» slope i e c s r z (other*(err+rStep+slope i)))

/-- Extend the finite prefix ratio to the natural numbers for the waveform
price. Its value on the performed list is exactly the backward product. -/
private def prefixStrength {m : ℕ} (t : Fin m → ℝ) (i : ℕ) := if hi : i < m then prefixRatio t ⟨i,hi⟩ else 1

/-- Purchase the full common order before choosing the first amplitude.
The price of the raw horizontal metric is bought independently of the
later horizontal witness. The admissible initial geometric radius is
elected from that actual graph before the backward windows are performed. -/
theorem exists_performed_quartic_source_entrance (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g g' : Mt)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (pulse : Pulses → FinitePulseMaterial n) :
    ∃ R α lowCap Braw : ℝ, 0 < R ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧ 0 < Braw ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ) (returns : ℕ → ℕ),
    let N := quarticFeedbackOrder nextGrade (returns 0)
    ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
    ∀ B : ℕ → TransferBlock, B 0 = first → (B 1).grade = nextGrade → (∀ r, (B r).grade ≤ (B (r+1)).grade) →
    (∀ r, CorrectionSourceObservation A (B r) (quarticFeedbackOrder (B (r+1)).grade (returns r))) →
    let h₀ := physicalInitialAmplitude A B initial ρ hρ
    ∀ (m : ℕ) (other τ : ℝ), 0 < τ → τ ≤ 1 →
    ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    let ε := (h₀/2)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, ∃ pos : ∀ i, 0 < t i, (∀ i, t i ≤ 1 ∧ t i ≤ ε*(tailRatio τ t i)^2) ∧
    0 < totalRatio τ t ∧
    ∀ (C δ : ℝ) (hist : Labels → HistoryPrices) (anchor : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ positionPrice : ℝ, 0 < positionPrice ∧ ∀ amplitudeCap heightAllowance : ℝ, 0 < amplitudeCap → 0 < heightAllowance →
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ amplitudeCap ∧ ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ a₀ →
    let μ := amplitude*totalRatio τ t
    ∀ (hn : 7 ≤ n) (base : M → E (2*n+1)) (δgraph : ℝ) (f fRef u : M → E (2*n-1))
      (H : Debit) (Cgraph aGraph : ℝ),
    PhysicalSpraySource hn g g' base δgraph f fRef u H Cgraph aGraph ((h₀/2)*μ^2/Braw^2) →
    ContMDiff IM 𝓘(ℝ,E (2*n-1)) ∞ fRef → CriticalEmbedding.Phase1.IsSmoothSymmetricTensor H →
    ∀ maxRadius : ℝ, 0 < maxRadius →
    ∃ r₀ : Scale, (r₀ : ℝ) ≤ maxRadius ∧ (r₀ : ℝ) ≤ 1 ∧
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*totalRatio τ t ∧
      μ = (amplitude/(r₀ : ℝ))*(s : ℝ) ∧
      ∀ (c : «ι» → X) (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (err : ℕ → ℝ≥0),
      F 0 = initialCriticalGraph hn δgraph u base →
      (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i : Fin m, slope i.val = amplitude*prefixRatio t i) →
      (err 0 : ℝ) ≤ ε*(totalRatio τ t)^2 →
      (∀ i : Fin m, (err (i.val+1) : ℝ) ≤ K*((err i.val : ℝ)+t i+slope i.val)) →
      (∀ i < m, ContMDiff IM IY ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
        QuarticPerformedStage (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchor strong pulse (B 0).grade (N+1)
          C δ amplitude other F «D» slope i.val (A.chart j) (c j) s (width i) (stagePrecedingWidth t pos r₀ i)
          z (amplitude/(r₀ : ℝ)) (err i.val) (t i)) →
      FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ positionPrice) ∧
      installationDerivativeCost slope (fun _ ↦ positionPrice) m ≤ heightAllowance ∧
      installationValueCost (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ positionPrice) m ≤ heightAllowance ∧
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F m) μ R α c s hs := by
  obtain ⟨R,α,lowCap,hR,hα,hLow,h1,book⟩ := exists_prepaid_quarticCorrectionOrderClass A hA g
  obtain ⟨Braw,hBraw,graph⟩ := exists_native_class_for_elected_spray A g'
  refine ⟨R,α,lowCap,Braw,hR,hα,hLow,h1,hBraw,?_⟩
  intro ρ hρ bound first nextGrade returns N
  obtain ⟨firstCap,hFirstCap,prepaid⟩ := book ρ hρ bound first nextGrade returns
  refine ⟨firstCap,hFirstCap,?_⟩
  intro initial hi eligible B firstEq nextEq monotone observations h₀ m other τ hτ hτ1
  have spec := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have hN : nextGrade ≤ N := by dsimp [N,quarticFeedbackOrder]; omega
  have nextN : (B 1).grade ≤ N := nextEq.trans_le hN
  have gN : (B 0).grade ≤ N := (monotone 0).trans nextN
  have jN : 2 ≤ N+1 := by dsimp [N,quarticFeedbackOrder]; omega
  obtain ⟨K,hK,hOther,t,pos,ratios,total,windows⟩ := exists_mixed_installation_metric_entrance
    A B initial ρ hρ hi (B 0).grade m le_rfl pulse other τ hτ hτ1
  refine ⟨K,hK,hOther,?_⟩
  intro ε
  refine ⟨t,pos,ratios,total,?_⟩
  intro C δ hist anchor strong
  obtain ⟨Pcost,positive,represent⟩ := exists_mixed_waveform_position_price (W := «W») (M := M) (Donor := Donor)
    (Copy := Copy) T data S hist anchor strong pulse (N+1)
  refine ⟨Pcost,positive,?_⟩
  intro amplitudeCap heightAllowance hcap hheight
  have each (i : Fin m) : 0 < prefixRatio t i ∧ prefixRatio t i ≤ 1 :=
    ⟨Finset.prod_pos (fun j _ ↦ pos j),Finset.prod_le_one₀ (fun j _ ↦ (pos j).le) (fun j _ ↦ (ratios j).1)⟩
  have hpref (i : ℕ) (hi : i < m) : 0 < prefixStrength t i := by
    simpa only [prefixStrength,dif_pos hi] using (each ⟨i,hi⟩).1
  obtain ⟨a₀,ha₀,cap,samples⟩ := exists_waveform_source_cap_of_position_samples A (N+1) m jN
    (prefixStrength t) hpref Pcost (min amplitudeCap 1) heightAllowance positive.le (lt_min hcap zero_lt_one) hheight
  refine ⟨a₀,ha₀,cap.trans (min_le_left _ _),?_⟩
  intro amplitude ha small μ hn base δgraph f fRef u H Cgraph aGraph spray href hH maxRadius hmax
  have ha1 := small.trans (cap.trans (min_le_right _ _))
  have hμ : 0 < μ := mul_pos ha total
  obtain ⟨r₀,rmax,runit,native⟩ := graph g hn f fRef u base δgraph H Cgraph aGraph μ h₀
    hμ spec.1 href hH spray.raw (N+2) maxRadius hmax
  obtain ⟨width,s,hs,wEq,sEq,_,hμ1,units,sizes,metric⟩ := windows amplitude ha ha1 r₀ runit
  have tSmall : totalRatio τ t ≤ 1 :=
    (mul_le_of_le_one_right hτ.le (Finset.prod_le_one₀ (fun i _ ↦ (pos i).le) (fun i _ ↦ (ratios i).1))).trans hτ1
  have recv : (s : ℝ) ≤ r₀ := by rw [sEq]; exact mul_le_of_le_one_right r₀.property.le tSmall
  have physical := backward_stage_physical_units t pos (fun i ↦ (ratios i).1) r₀ runit amplitude width wEq
  refine ⟨r₀,rmax,runit,width,s,hs,wEq,sEq,units,?_⟩
  intro c F P «D» slope err start step split strengths e0 recur smooth tensor stages
  have raw : ContMDiff IM IY ∞ (F 0) := by rw [start]; exact spray.raw.graphSmooth
  have smoothF (i : ℕ) (hit : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have earlier : i < m := by omega
      rw [step i earlier]
      exact (ih earlier.le).add ((show ContDiff ℝ ∞ (fun y : Y ↦ ((s : ℝ)*slope i) • y) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i earlier))
  have slopePos (i : Fin m) : 0 < slope i.val := by rw [strengths i]; exact mul_pos ha (each i).1
  have slopeUnit (i : Fin m) : slope i.val ≤ 1 := by
    rw [strengths i]
    exact (mul_le_of_le_one_right ha.le (each i).2).trans ha1
  have signed := metric hn g g' base δgraph f fRef u H Cgraph aGraph ((h₀/2)*μ^2/Braw^2) spray c F «D» slope err
    start split strengths e0 recur smoothF tensor (native.at_receiving_radius recv (gN.trans (by omega))) (by
      intro j z hz i
      rcases stages i j z hz with ⟨l,⟨pulseChart⟩⟩ | otherStage
      · exact Or.inl ⟨l,⟨pulseChartAtMetricOrder pulseChart (gN.trans (by omega))⟩⟩
      · exact Or.inr otherStage.2)
  have observed (i : ℕ) (hit : i < m) (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) :
      Nonempty (WaveformPositionSample (N+1) (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z Pcost) := by
    let l : Fin m := ⟨i,hit⟩
    apply represent (B 0).grade C δ amplitude F «D» slope i (A.chart j) (c j) s z (slopePos l) (slopeUnit l)
    rcases stages l j z hz with ⟨idx,window⟩ | otherStage
    · exact Or.inl ⟨idx,width l,stagePrecedingWidth t pos r₀ l,_,_,(sizes l).2.1,(physical l).2.1,
        (physical l).1,window⟩
    · exact Or.inr otherStage.1
  have schedule (i : ℕ) (hit : i < m) : slope i = amplitude*prefixStrength t i := by
    simpa only [prefixStrength,dif_pos hit] using strengths ⟨i,hit⟩
  obtain ⟨steps,derivative,value,absolute,absoluteLow⟩ := samples amplitude ha small c s F P slope schedule step raw smooth observed
  have high : NativeSourcePositiveJets A (F 0) μ h₀ (N+2) s := by
    rw [start]
    exact (native.at_receiving_radius (j := N+2) recv le_rfl).graphJets
  have low := absoluteLow μ h₀ hμ hμ1 spec.1.le spec.2.1 high
  have paid := feedbackStageJetQuarters_of_waveform_samples
    (Real.rpow_nonneg spec.1.le (B 0).ε) (Real.rpow_le_one spec.1.le (spec.2.1.trans (by norm_num)) (B 0).ε_pos.le)
    absolute
  obtain ⟨analytic,fees,zero,threshold,amplitudeEq,entry,source,ref⟩ := prepaid initial hi eligible B firstEq nextEq
    monotone observations c s hs F P slope m step raw smooth low μ hμ hμ1 high paid signed.2.2.1
  exact ⟨steps,derivative,value,analytic,fees,zero,threshold,amplitudeEq,entry,source,by simpa only [nextEq] using ref⟩

end Mixed

section LastWave
open Installation.TerminalShapeBudget Installation.FirstJetClass Installation.PolarGap
open Installation.DonorGramJets (nativeScale)
open GlobalEmbedding.NormalPolar NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)] [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]
variable {q J m : ℕ}
variable {T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»} {data : SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n)}
variable {S₀ : FourPartEntryMaterial (W := «W») T data} {hist : HistoryPrices} {shapeHist : ShapePrices}
variable {C a anchorFee error oldWidth : ℝ} {F : ℕ → M → CriticalEmbedding.E (criticalDim n)} {«D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {slope : ℕ → ℝ}
variable {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {c z : CriticalEmbedding.E n} {s : Scale}
local notation "Q" => E q

/-- Equal terminal widths make the change of center a translation in the
receiving coordinates. Its linear part is the identity. -/
def lastWaveOffset (d c : X) (s : Scale) := (s : ℝ)⁻¹ • (c-d)

theorem lastWave_observation (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy)
    T data S₀ hist shapeHist J q m C a anchorFee error oldWidth F «D» slope e c z s) (y : X) :
    terminalObservation w.window.center w.window.scale c s y = lastWaveOffset w.window.center c s + y := by
  rw [w.finalWidth]
  simp only [terminalObservation,lastWaveOffset,div_self s.property.ne',one_smul]

private theorem nativePosition_shift (f : X → Y) (d c : X) (s : Scale) :
    let b := lastWaveOffset d c s
    nativePosition f c s = fun y ↦ nativePosition f d s (b+y) - nativePosition f d s b := by
  intro b
  have xb : d+(s : ℝ) • b = c := by
    dsimp only [b,lastWaveOffset]
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    abel
  funext y
  have pt : d+(s : ℝ) • (b+y) = c+(s : ℝ) • y := by rw [smul_add,← add_assoc,xb]
  change (s : ℝ)⁻¹ • (f (c+(s : ℝ) • y)-f c) =
    (s : ℝ)⁻¹ • (f (d+(s : ℝ) • (b+y))-f d) - (s : ℝ)⁻¹ • (f (d+(s : ℝ) • b)-f d)
  rw [pt,xb,← smul_sub]
  congr 1
  abel

private theorem lastWave_shift_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (b y : X) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x ↦ f (b+x)) y = iteratedFDeriv ℝ k f (b+y) := by
  simpa only [inv_one,one_smul,one_pow] using
    GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f b (one_ne_zero : (1:ℝ) ≠ 0) k y

/-- The last performed graph and the material window differ by one target
constant in addition to the source translation. The legitimate germ from
the applied operation determines both first and second arrays at each point. -/
theorem lastWave_native_arrays (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy)
    T data S₀ hist shapeHist J q m C a anchorFee error oldWidth F «D» slope e c z s) :
    let b := lastWaveOffset w.window.center c s
    let f := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    let g := w.window.old+w.window.Z
    ∃ v : Y, EqOn f (fun y ↦ g (b+y)-v) ((fun y ↦ b+y) ⁻¹' w.window.domain) ∧
      ∀ y : X, b+y ∈ w.window.domain →
        fderiv ℝ f y = fderiv ℝ g (b+y) ∧ fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) (b+y) := by
  intro b f g
  let f₀ := F (m+1) ∘ (e.symm : X → M)
  let f₁ := nativePosition f₀ w.window.center s
  obtain ⟨off,same⟩ := w.applied.newPosition
  rw [w.finalWidth] at same
  have shift := nativePosition_shift f₀ w.window.center c s
  have eq : EqOn f (fun y ↦ g (b+y)-(off+f₁ b)) ((fun y ↦ b+y) ⁻¹' w.window.domain) := by
    intro y hy
    change f y = _
    rw [show f y = f₁ (b+y) - f₁ b from congrFun shift y]
    change f₁ (b+y) - f₁ b = g (b+y) - (off + f₁ b)
    rw [show f₁ (b+y) = g (b+y) - off from same hy]
    abel
  refine ⟨off+f₁ b,eq,?_⟩
  intro y hy
  have op : IsOpen ((fun x : X ↦ b+x) ⁻¹' w.window.domain) :=
    w.geometry.valid.openDomain.preimage (continuous_const.add continuous_id)
  have germ := eq.eventuallyEq_of_mem (op.mem_nhds hy)
  have tangent : fderiv ℝ (fun x ↦ g (b+x)-(off+f₁ b)) = fun x ↦ fderiv ℝ g (b+x) := by
    funext x
    rw [fderiv_sub_const,fderiv_comp_add_left]
  refine ⟨germ.fderiv_eq.trans (congrFun tangent y),?_⟩
  rw [((germ.fderiv (𝕜 := ℝ)).fderiv_eq),tangent,fderiv_comp_add_left]

/-- Native shape rows are read at the actual translated point of the last
window. The open domain is only used for differentiating the installed germ. -/
theorem lastWave_native_row (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy)
    T data S₀ hist shapeHist J q m C a anchorFee error oldWidth F «D» slope e c z s) (i : Fin q) :
    let b := lastWaveOffset w.window.center c s
    let f := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    let col := terminalCarrierColumn w.window w.frame i
    EqOn (normalizedNormalShapeRow w.window.μ f (fun x ↦ col (b+x)))
      (fun x ↦ normalizedNormalShapeRow w.window.μ (w.window.old+w.window.Z) col (b+x))
      ((fun x ↦ b+x) ⁻¹' w.window.domain) := by
  intro b f col x hx
  obtain ⟨_,_,array⟩ := lastWave_native_arrays w
  obtain ⟨first,second⟩ := array x hx
  dsimp only [normalizedNormalShapeRow,nativeSecondFormArray,f,b]
  have hcong : ∀ (a₁ a₂ : X →L[ℝ] Y) (b₁ b₂ : X →L[ℝ] X →L[ℝ] Y), a₁ = a₂ → b₁ = b₂ →
      w.window.μ⁻¹ • normalHessianPair (col (lastWaveOffset w.window.center c s + x))
        ((ContinuousLinearMap.compL ℝ X Y Y) (firstJetNormal a₁).starProjection ∘L b₁) =
      w.window.μ⁻¹ • normalHessianPair (col (lastWaveOffset w.window.center c s + x))
        ((ContinuousLinearMap.compL ℝ X Y Y) (firstJetNormal a₂).starProjection ∘L b₂) := by
    rintro _ _ _ _ rfl rfl; rfl
  exact hcong _ _ _ _ first second

/-- The model error and its reader are taken from C's actual last-stage
receipt. Its previous error, width and terminal ratio remain those in this
specific witness. -/
theorem lastWave_row_materials (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy)
    T data S₀ hist shapeHist J q m C a anchorFee error oldWidth F «D» slope e c z s) {shapeTol gainPrice gainTol : ℝ}
    (read : TerminalShapeReadingAt w.frame w.shape C shapeTol gainPrice gainTol)
    {N : ℕ} (order : N ≤ J) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (Ω : Set X) (hΩ : IsOpen Ω)
    (inside : MapsTo (fun x ↦ lastWaveOffset w.window.center c s+x) Ω w.window.observations)
    {Hf F₀ E₀ Vr Sm : ℝ} (ops : TerminalFrameStrengthBudget w.window w.frame J F₀ E₀ Vr)
    (model : JetBudget J nativeScale w.window.domain w.window.observations (terminalShapeModel w.window w.frame) Sm)
    (hessian : ∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
      (nativePosition (F (m+1) ∘ (e.symm : X → M)) c s)) x‖ ≤ Hf) :
    let shift := fun y ↦ lastWaveOffset w.window.center c s+y
    let frame := terminalCarrierFrame w.window w.frame ∘ shift
    let strength := terminalHeldStrength w.frame w.window.C ∘ shift
    let f := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    PhysicalReferenceRowMaterials b w.window.μ f frame strength Ω N Hf F₀ E₀ Vr (shapeTol+Sm) := by
  intro shift frame strength f
  have domain := w.shape.valid.openDomain
  have seen := w.shape.valid.observed
  have hμ := w.shape.valid.μ_pos
  have hC : 0 < w.window.C := zero_lt_one.trans_le w.geometry.valid.C_ge
  have fee : (shapeTol*w.window.C^2)/w.window.C^2+(0:ℝ)*(w.window.eOld+w.window.t+w.window.μ) = shapeTol := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hC.ne'),zero_mul,add_zero]
  have res := read.1
  have row := terminal_old_row_jets w.window w.frame J hμ domain seen (shapeTol*w.window.C^2) 0 Sm
    (fee.symm ▸ res) model ops.absorbs
  rw [fee] at row
  have col := terminal_carrier_column_budget w.window w.frame J hμ domain seen ops.reader
  have smoothShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have toDom : MapsTo shift Ω w.window.domain := fun y hy ↦ seen (inside hy)
  have jets {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X → V} {C₀ : ℝ}
      (h : JetBudget J nativeScale w.window.domain w.window.observations g C₀)
      (k : ℕ) (hk : k ≤ N) (x : X) (hx : x ∈ Ω) :
      b^(k-1)*‖iteratedFDeriv ℝ k (g ∘ shift) x‖ ≤ C₀ := by
    have source := h.2.2 k (hk.trans order) (shift x) (inside hx)
    simp only [nativeScale,one_pow,one_mul] at source
    rw [show iteratedFDeriv ℝ k (g ∘ shift) x = iteratedFDeriv ℝ k g (shift x) from lastWave_shift_jet g _ x k]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hb1)).trans source
  refine ⟨ops.frameReg.comp smoothShift.contDiffOn toDom,ops.strengthReg.comp smoothShift.contDiffOn toDom,?_,
    hessian,fun k hk x hx ↦ ⟨jets ops.frameTable k hk x hx,jets ops.strengthTable k hk x hx⟩,?_⟩
  · intro x hx v
    obtain ⟨_,_,arr⟩ := lastWave_native_arrays w
    rw [(arr x (toDom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (w.window.old+w.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro i k hk x hx
    refine ⟨jets (col i) k hk x hx,?_⟩
    have eq := ((lastWave_native_row w i).mono toDom).eventuallyEq_of_mem (hΩ.mem_nhds hx)
    change b^(k-1)*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow w.window.μ f
      (fun y ↦ terminalCarrierColumn w.window w.frame i (shift y))) x‖ ≤ _
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact jets (row i) k hk x hx

/-- The synthesis floor is evaluated on the receiving chart. The only
rank hypothesis is on the material model before its measured residual
is added. The terminal coordinates are translated by their exact offset. -/
theorem lastWave_reference_floor (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy)
    T data S₀ hist shapeHist J q m C a anchorFee error oldWidth F «D» slope e c z s) {shapeTol gainPrice gainTol α : ℝ}
    (read : TerminalShapeReadingAt w.frame w.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ α/2)
    (model : ∀ y ∈ w.window.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w.window w.frame y)‖) :
    let t := fun x ↦ lastWaveOffset w.window.center c s+x
    let graph := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    let ν := physicalShapeColumns (terminalCarrierFrame w.window w.frame ∘ t) (terminalHeldStrength w.frame w.window.C ∘ t)
    ∀ x, t x ∈ w.window.observations → ∀ v : Q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis w.window.μ graph ν x v‖ := by
  intro t graph ν x hx v
  have hC : 0 < w.window.C := zero_lt_one.trans_le w.geometry.valid.C_ge
  have fee : (shapeTol*w.window.C^2)/w.window.C^2+(0:ℝ)*(w.window.eOld+w.window.t+w.window.μ) = shapeTol := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hC.ne'),zero_mul,add_zero]
  have absorbs : ∀ y ∈ w.window.domain, (terminalCarrierReader w.window w.frame y).comp
      (firstJetNormal (fderiv ℝ (w.window.old+w.window.Z) y)).starProjection = terminalCarrierReader w.window w.frame y := by
    simpa only [terminalCarrierReader,w.geometry.strength] using read.2.2.1
  have floor := terminal_shape_floor_of_model w.window w.frame J w.shape.valid.μ_pos (shapeTol*w.window.C^2) 0 α
    (fee.symm ▸ read.1) absorbs w.shape.valid.observed model (t x) hx v
  rw [fee] at floor
  have eq : normalRowSynthesis w.window.μ graph ν x v =
      normalRowSynthesis w.window.μ (w.window.old+w.window.Z) (terminalCarrierColumn w.window w.frame) (t x) v := by
    simp only [normalRowSynthesis_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun U : X →L[ℝ] X →L[ℝ] ℝ ↦ v l • U)
      (lastWave_native_row w l (w.shape.valid.observed hx))
  rw [eq]
  exact (mul_le_mul_of_nonneg_right (by linarith only [half] : α/2 ≤ α-shapeTol) (norm_nonneg _)).trans floor

end LastWave

section LastGeometry
open Installation.TerminalShapeBudget Installation.FirstJetClass Installation.PolarGap
open Installation.DonorGramJets (nativeScale)
open GlobalEmbedding.NormalPolar NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)] [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]
variable {q : ℕ}
local notation "Q" => E q
local notation "Model" => X →L[ℝ] X →L[ℝ] Q
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The compact physical menu contains the separately measured unweighted
columns and scalar ordinary cutoffs. The model sheet is the material
vector-valued tensor, before reading any perturbed or smoothed row. -/
structure LastWaveMaterialMenu (I : Type*) (n k q : ℕ) where
  domain : I → Set (E n)
  compact : I → Set (E n)
  openDomain : ∀ i, IsOpen (domain i)
  compactSet : ∀ i, IsCompact (compact i)
  inside : ∀ i, compact i ⊆ domain i
  basis : I → Fin q → E n → E k
  cutoff : I → Fin q → E n → ℝ
  model : I → E n → E n →L[ℝ] E n →L[ℝ] E q
  smoothBasis : ∀ i l, ContDiffOn ℝ ∞ (basis i l) (domain i)
  smoothCutoff : ∀ i l, ContDiffOn ℝ ∞ (cutoff i l) (domain i)
  smoothModel : ∀ i, ContDiffOn ℝ ∞ (model i) (domain i)
  spans : ∀ i, ∀ x ∈ compact i, Submodule.span ℝ (Set.range (fun uv : E n × E n ↦ model i x uv.1 uv.2)) = ⊤

/-- Smooth material sheets for the old frame, ordinary cutoffs and old tensor,
before adding the acceleration of the selected terminal packet. -/
structure LastWaveOldMaterialSheets (I : Type*) (n k q : ℕ) where
  domain : I → Set (E n)
  compact : I → Set (E n)
  openDomain : ∀ i, IsOpen (domain i)
  compactSet : ∀ i, IsCompact (compact i)
  inside : ∀ i, compact i ⊆ domain i
  basis : I → Fin q → E n → E k
  cutoff : I → Fin q → E n → ℝ
  oldModel : I → E n → E n →L[ℝ] E n →L[ℝ] E q
  smoothBasis : ∀ i l, ContDiffOn ℝ ∞ (basis i l) (domain i)
  smoothCutoff : ∀ i l, ContDiffOn ℝ ∞ (cutoff i l) (domain i)
  smoothOldModel : ∀ i, ContDiffOn ℝ ∞ (oldModel i) (domain i)

variable {I : Type*} [Fintype I] {T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
  {data : SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n)}
  {S₀ : FourPartEntryMaterial (W := «W») T data}
  {hist : HistoryPrices} {shapeHist : ShapePrices}

/-- These pointwise identities at the physical point are the interface needed
from an actual construction of the old material. The whole open domain
supports smooth germs. The numerical tests use its separate compact part. -/
structure AppliedLastMaterialGerms (U : LastWaveMaterialMenu I n (criticalDim n) q)
    {J m : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
    (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m C a A₀ e₀ rOld F «D» sl e c z s) where
  leaf : Fin q → I
  modelLeaf : I
  domain : ∀ i, MapsTo w.window.point w.window.domain (U.domain (leaf i))
  compact : ∀ i, MapsTo w.window.point w.window.observations (U.compact (leaf i))
  col : ∀ i, EqOn (fun x ↦ w.frame.frame x (EuclideanSpace.single i (1 : ℝ)))
    (U.basis (leaf i) i ∘ w.window.point) w.window.domain
  chi : ∀ i, w.frame.kind i = .ordinary → EqOn (w.frame.cutoff i) (U.cutoff (leaf i) i ∘ w.window.point) w.window.domain
  modelDomain : MapsTo w.window.point w.window.domain (U.domain modelLeaf)
  modelCompact : MapsTo w.window.point w.window.observations (U.compact modelLeaf)
  modelEq : EqOn (terminalShapeModel w.window w.frame) (U.model modelLeaf ∘ w.window.point) w.window.domain

/-- The old material is identified on the open window. Only the values of
the full tensor must belong to the compact spanning set. -/
structure AppliedLastOldMaterialGerms (U : LastWaveOldMaterialSheets I n (criticalDim n) q)
    (models : Set Model)
    {J m : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
    {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
    (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m C a A₀ e₀ rOld F «D» sl e c z s) where
  leaf : Fin q → I
  modelLeaf : I
  domain : ∀ i, MapsTo w.window.point w.window.domain (U.domain (leaf i))
  compact : ∀ i, MapsTo w.window.point w.window.observations (U.compact (leaf i))
  col : ∀ i, EqOn (fun x ↦ w.frame.frame x (EuclideanSpace.single i (1 : ℝ)))
    (U.basis (leaf i) i ∘ w.window.point) w.window.domain
  chi : ∀ i, w.frame.kind i = .ordinary → EqOn (w.frame.cutoff i) (U.cutoff (leaf i) i ∘ w.window.point) w.window.domain
  modelDomain : MapsTo w.window.point w.window.domain (U.domain modelLeaf)
  modelCompact : MapsTo w.window.point w.window.observations (U.compact modelLeaf)
  oldEq : EqOn (w.frame.model w.window.C w.window.point) (U.oldModel modelLeaf ∘ w.window.point) w.window.domain
  member : ∀ y ∈ w.window.observations, terminalShapeModel w.window w.frame y ∈ models

private theorem LastWaveMaterialMenu.exists_conorm (U : LastWaveMaterialMenu I n (criticalDim n) q) :
    ∃ α : ℝ, 0 < α ∧ ∀ i x, x ∈ U.compact i → ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (U.model i x)‖ := by
  classical
  let models : Set Model := ⋃ i, U.model i '' U.compact i
  have comp : IsCompact models := isCompact_iUnion (fun i ↦ (U.compactSet i).image_of_continuousOn
    ((U.smoothModel i).continuousOn.mono (U.inside i)))
  have span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤ := by
    intro T h
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
    exact U.spans i y hy
  obtain ⟨α,hα,floor⟩ := exists_shape_model_family_floor models comp span
  exact ⟨α,hα,fun i x hx ↦ floor _ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)⟩

def LastWaveMaterialMenu.conorm (U : LastWaveMaterialMenu I n (criticalDim n) q) : ℝ :=
  U.exists_conorm.choose

theorem LastWaveMaterialMenu.conorm_pos (U : LastWaveMaterialMenu I n (criticalDim n) q) : 0 < U.conorm :=
  U.exists_conorm.choose_spec.1

private theorem lastWave_model_sheet_jet {O Z U K : Set X} (openO : IsOpen O) (inDomain : Z ⊆ O)
    (c : X) (s : Scale) (unit : (s : ℝ) ≤ 1) {sheet field : X → Model}
    (inside : MapsTo (fun y ↦ c+(s:ℝ) • y) O U) (samples : MapsTo (fun y ↦ c+(s:ℝ) • y) Z K)
    (regular : ContDiffOn ℝ ∞ sheet U)
    (same : EqOn field (fun y ↦ sheet (c+(s:ℝ) • y)) O)
    {J : ℕ} {price : ℝ} (pos : 0 ≤ price)
    (paid : ∀ j ≤ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ j sheet x‖ ≤ price) :
    JetBudget J nativeScale O Z field price := by
  have affine : ContDiff ℝ ∞ (fun y : X ↦ c+(s:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have smooth : ContDiffOn ℝ ∞ field O := (regular.comp affine.contDiffOn inside).congr same
  refine ⟨smooth.of_le (by simp),pos,?_⟩
  intro j hj x hx
  rw [((same.eventuallyEq_of_mem (openO.mem_nhds (inDomain hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling sheet c
    (inv_ne_zero s.property.ne') j x
  simp only [inv_inv] at scale
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.property.le _)]
  simp only [nativeScale,one_pow,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le unit)).trans
    (paid j hj _ (samples hx))

theorem exists_lastWave_material_prices (U : LastWaveMaterialMenu I n (criticalDim n) q)
    (J : ℕ) (shapeHist : ShapePrices) :
    ∃ μCap F₀ E₀ Vr Sm : ℝ, 0 < μCap ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Vr ∧ 0 ≤ Sm ∧
    ∀ {m : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
      {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
      (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m C a A₀ e₀ rOld F «D» sl e c z s),
      w.window.μ ≤ μCap → AppliedLastMaterialGerms U w →
      TerminalFrameStrengthBudget w.window w.frame J F₀ E₀ Vr ∧
      JetBudget J nativeScale w.window.domain w.window.observations (terminalShapeModel w.window w.frame) Sm ∧
      ∀ y ∈ w.window.observations, ∀ v : Q, U.conorm*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w.window w.frame y)‖ := by
  classical
  obtain ⟨b₀,c₀,materials⟩ := exists_compact_oldOperatorMaterials J U.domain U.compact U.openDomain U.compactSet
    U.inside U.basis U.cutoff U.smoothBasis U.smoothCutoff
  obtain ⟨cap,F₀,E₀,Vr,hcap,hF,hE,hV,ops⟩ := exists_terminal_frame_strength_budget (n := n) (k := criticalDim n)
    (Reg := Reg) (Id := Label data) (Donor := Donor) (Copy := Copy) (d := criticalDim n)
    J shapeHist (fun _ : Fin q ↦ b₀) (fun _ ↦ c₀)
  obtain ⟨Sm,hSm,modelJet⟩ := exists_compact_coefficient_jet_price U.compact U.compactSet U.model
    (fun i y hy ↦ (U.smoothModel i).contDiffAt ((U.openDomain i).mem_nhds (U.inside i hy))) 0 J
  refine ⟨cap,F₀,E₀,Vr,Sm,hcap,hF,hE,hV,hSm,?_⟩
  intro m C a A₀ e₀ rOld F «D» sl e c z s w small raw
  have v := w.shape.valid
  have observed := materials w.window.domain w.window.observations v.openDomain v.observed w.frame raw.leaf
    w.window.center w.window.scale v.scale_le (fun i x hx ↦ raw.domain i hx) (fun i x hx ↦ raw.compact i hx) raw.col raw.chi
  have table := lastWave_model_sheet_jet (J := J) (sheet := U.model raw.modelLeaf)
    (field := terminalShapeModel w.window w.frame) v.openDomain v.observed w.window.center w.window.scale v.scale_le
    raw.modelDomain raw.modelCompact (U.smoothModel raw.modelLeaf) raw.modelEq hSm
    (fun j hj y hy ↦ by simpa only [Nat.add_zero] using modelJet raw.modelLeaf j hj y hy)
  refine ⟨ops _ _ _ _ _ w.shape small observed,table,?_⟩
  intro y hy
  rw [raw.modelEq (v.observed hy)]
  exact U.exists_conorm.choose_spec.2 raw.modelLeaf _ (raw.modelCompact hy)

/-- The old model sheet and the actual packet buy the complete model jet table. -/
theorem exists_lastWave_oldMaterial_prices (U : LastWaveOldMaterialSheets I n (criticalDim n) q)
    (models : Set Model) {α : ℝ}
    (floor : ∀ H ∈ models, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v H‖)
    (J : ℕ) (shapeHist : ShapePrices) :
    ∃ μCap F₀ E₀ Vr Sm : ℝ, 0 < μCap ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Vr ∧ 0 ≤ Sm ∧
    ∀ {m : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
      {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
      (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m C a A₀ e₀ rOld F «D» sl e c z s),
      w.window.μ ≤ μCap → AppliedLastOldMaterialGerms U models w →
      TerminalFrameStrengthBudget w.window w.frame J F₀ E₀ Vr ∧
      JetBudget J nativeScale w.window.domain w.window.observations (terminalShapeModel w.window w.frame) Sm ∧
      ∀ y ∈ w.window.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w.window w.frame y)‖ := by
  classical
  obtain ⟨b₀,c₀,materials⟩ := exists_compact_oldOperatorMaterials J U.domain U.compact U.openDomain U.compactSet
    U.inside U.basis U.cutoff U.smoothBasis U.smoothCutoff
  obtain ⟨cap,F₀,E₀,Vr,hcap,hF,hE,hV,ops⟩ := exists_terminal_frame_strength_budget (n := n) (k := criticalDim n)
    (Reg := Reg) (Id := Label data) (Donor := Donor) (Copy := Copy) (d := criticalDim n)
    J shapeHist (fun _ : Fin q ↦ b₀) (fun _ ↦ c₀)
  obtain ⟨Sold,hOld,modelJet⟩ := exists_compact_coefficient_jet_price U.compact U.compactSet U.oldModel
    (fun i y hy ↦ (U.smoothOldModel i).contDiffAt ((U.openDomain i).mem_nhds (U.inside i hy))) 0 J
  obtain ⟨packetFee,nonneg,complete⟩ := exists_terminal_packet_model_jet_price (Reg := Reg)
    (Donor := Donor) (Copy := Copy) (d := criticalDim n) (p := criticalDim n) (q := q)
    J (materialPhase T data) S₀.compact S₀.openSet S₀.isCompact S₀.isOpen S₀.included S₀.phases shapeHist
  refine ⟨cap,F₀,E₀,Vr,Sold+packetFee,hcap,hF,hE,hV,add_nonneg hOld nonneg,?_⟩
  intro m C a A₀ e₀ rOld F «D» sl e c z s w small raw
  have v := w.shape.valid
  have observed := materials w.window.domain w.window.observations v.openDomain v.observed w.frame raw.leaf
    w.window.center w.window.scale v.scale_le (fun i x hx ↦ raw.domain i hx) (fun i x hx ↦ raw.compact i hx) raw.col raw.chi
  have old := lastWave_model_sheet_jet (J := J) (sheet := U.oldModel raw.modelLeaf)
    (field := w.frame.model w.window.C w.window.point) v.openDomain v.observed w.window.center w.window.scale v.scale_le
    raw.modelDomain raw.modelCompact (U.smoothOldModel raw.modelLeaf) raw.oldEq hOld
    (fun j hj y hy ↦ by simpa only [Nat.add_zero] using modelJet raw.modelLeaf j hj y hy)
  have phase : w.window.main.phase = materialPhase T data := by
    rw [w.geometry.actual]
    funext i x
    cases i <;> rfl
  exact ⟨ops _ _ _ _ _ w.shape small observed,complete S₀.initial w.window w.frame w.shape phase Sold old,
    fun y hy ↦ floor _ (raw.member y hy)⟩

/-- The first state of this particular installed source has zero displacement.
Its original metric already satisfies the half-relative bound needed by the
shape comparison at every later operation. -/
theorem QuarticSourceEntrance.reference_regular {A : BufferedScalarAtlas «ι» n M} {B : ℕ → TransferBlock}
    {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {hi : ∀ r, 0 < initial r} {ret : ℕ → ℕ}
    {g : Mt} {F : M → Y} {μ L γ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    (source : QuarticSourceEntrance A B initial ρ hρ hi ret g F μ L γ c s hs) :
    CurrentPhysicalEllipticity g F ∧ ContMDiff IM IY ∞ F := by
  let h := physicalInitialAmplitude A B initial ρ hρ
  have hp := physicalInitialAmplitude_spec A B initial ρ hρ hi
  let first := PhysicalIterationState.first (n := n) (M := M) h hp.1 (hp.2.1.trans_lt (by norm_num))
  obtain ⟨analytic,_,_,_,_,entered,paid,_⟩ := source
  have low : ‖first.low A c s‖ ≤ ρ := by
    have distPaid : dist (0 : A.JetSpace c s 0 3 Y) (first.low A c s) ≤ 0 := by
      simpa only [Finset.range_zero,Finset.sum_empty] using entered.2.2.2.2
    exact (dist_zero_left (first.low A c s)).symm.le.trans (distPaid.trans hρ.le)
  have firstSource := paid 0 first entered.1 entered.2.2.2.1 low
  have hcur := firstSource.1.1
  change CurrentPhysicalEllipticity g (installedPosition F (0 : M → Y) ((s : ℝ)*μ)) at hcur
  refine ⟨by simpa only [installedPosition,smul_zero,add_zero] using hcur,?_⟩
  let b := first.width*first.amplitude^(B 0).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F first.position σ) σ first.amplitude
  let K := scaledMomentKernel ((s : ℝ)*b) (smoothingKernel n (B 0).grade)
  have zero : chartSmoothing MeasureTheory.volume K A.part A.chart A.cutoff (0 : M → Y) = 0 := by
    simpa only [zero_smul] using chartSmoothing_const_smul MeasureTheory.volume K A.part A.chart A.cutoff 0 (0 : M → Y)
  have pair : (smoothedCorrectionPair (B 0).grade ((s : ℝ)*b) A.part A.chart A.cutoff first.position «D»).1 = 0 := zero
  have smooth := firstSource.1.2.1.comparisonSmooth
  change ContMDiff IM IY ∞ (installedPosition F
    (smoothedCorrectionPair (B 0).grade ((s : ℝ)*b) A.part A.chart A.cutoff first.position «D»).1 σ) at smooth
  simpa only [pair,installedPosition,smul_zero,add_zero] using smooth

section Installed
variable [CompactSpace M] [T2Space M]
variable {Labels : Type*} [Fintype Labels] {d : ℕ}
variable (T₁ : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
  (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n))
  (mat : ∀ l, FourPartEntryMaterial (W := «W») (T₁ l) (base l))

/-- C's uniform installation supplies its first entrance, low arrays and every
stage quarter at once. The original spray supplies the raw N+2 jet table on
the elected receiving radius, before any of those stages. -/
theorem exists_uniformWaveform_quarticSource (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Mt) :
    ∃ L γ lowCap : ℝ, 0 < L ∧ 0 < γ ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ) (returns : ℕ → ℕ),
    let N := quarticFeedbackOrder nextGrade (returns 0)
    ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap → ∀ B : ℕ → TransferBlock,
    B 0 = first → (B 1).grade = nextGrade → (∀ r, (B r).grade ≤ (B (r+1)).grade) →
    (∀ r, CorrectionSourceObservation A (B r) (quarticFeedbackOrder (B (r+1)).grade (returns r))) →
    ∀ (J m : ℕ), N+1 ≤ J → ∀ (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol : ℝ)
      (history : Labels → HistoryPrices) (sh : Labels → ShapePrices) (bg : Labels → TerminalBackground Ord X)
      (rFinal a err oldWidth : ℝ) (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
    let μ := a*rFinal
    let h₀ := physicalInitialAmplitude A B initial ρ hρ
    0 < μ → μ ≤ 1 → (∀ i < m+1, F (i+1) = F i+((s : ℝ)*sl i) • P i) →
    ContMDiff IM IY ∞ (F 0) → (∀ i < m+1, ContMDiff IM IY ∞ (P i)) →
    NativeSourcePositiveJets A (F 0) μ h₀ (N+2) s →
    UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
      A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
      c s hs F P «D» sl →
    QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) μ L γ c s hs := by
  obtain ⟨L,γ,lowCap,hL,hγ,hLow,hOne,buy⟩ := exists_prepaid_quarticCorrectionOrderClass A hA g
  refine ⟨L,γ,lowCap,hL,hγ,hLow,hOne,?_⟩
  intro ρ hρ low first nextGrade returns N
  obtain ⟨cap,positive,make⟩ := buy ρ hρ low first nextGrade returns
  refine ⟨cap,positive,?_⟩
  intro initial hi eligible B same grade monotone obs J m order aux R cb db C δ shapeTol gainPrice gainTol
    history sh bg rFinal a err oldWidth fee c s hs F P «D» sl μ h₀ hμ hμ1 step raw smooth graph run
  have spec := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have rows := feedbackStageJetQuarters_of_waveform_samples (Real.rpow_nonneg spec.1.le (B 0).ε)
    (Real.rpow_le_one spec.1.le (spec.2.1.trans (by norm_num)) (B 0).ε_pos.le)
    (N := N) (fun i h j z hz k hk ↦ run.2.2.2.1 i h j z hz k (hk.trans order))
  obtain ⟨analytic,fees,zero,threshold,amplitude,entry,source,table⟩ :=
    make initial hi eligible B same grade monotone obs c s hs F P sl (m+1) step raw smooth run.2.2.1 μ
      hμ hμ1 graph rows run.1.1
  exact ⟨analytic,fees,zero,threshold,amplitude,entry,source,by simpa only [grade] using table⟩

/-- Read all source and step hypotheses from the performed installation at its own order. -/
theorem exists_performed_waveform_quartic_source (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Mt) :
    ∃ L γ lowCap : ℝ, 0 < L ∧ 0 < γ ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ) (returns : ℕ → ℕ),
    let N := quarticFeedbackOrder nextGrade (returns 0)
    ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap → ∀ B : ℕ → TransferBlock,
    B 0 = first → (B 1).grade = nextGrade → (∀ r, (B r).grade ≤ (B (r+1)).grade) →
    (∀ r, CorrectionSourceObservation A (B r) (quarticFeedbackOrder (B (r+1)).grade (returns r))) →
    ∀ (J m : ℕ), N+1 ≤ J → ∀ (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol : ℝ)
      (history : Labels → HistoryPrices) (sh : Labels → ShapePrices) (bg : Labels → TerminalBackground Ord X)
      (rFinal a err oldWidth : ℝ) (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
    let μ := a*rFinal
    let h₀ := physicalInitialAmplitude A B initial ρ hρ
    UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
      A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
      c s hs F P «D» sl ∧ PerformedWaveformSource A F P (m+1) J s μ h₀ →
    QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) μ L γ c s hs := by
  obtain ⟨L,γ,lowCap,hL,hγ,hLow,hOne,buy⟩ :=
    exists_uniformWaveform_quarticSource (Donor:=Donor) (Copy:=Copy) (q:=q) (d:=d) T₁ base mat A hA g
  refine ⟨L,γ,lowCap,hL,hγ,hLow,hOne,?_⟩
  intro ρ hρ low first nextGrade returns N
  obtain ⟨firstCap,hCap,prepare⟩ := buy ρ hρ low first nextGrade returns
  refine ⟨firstCap,hCap,?_⟩
  intro initial hi capped B same grade grow observe J m order aux R cb db C δ shapeTol gainPrice gainTol
    hist shapeHist p rFinal a err oldWidth fee c s hs F P «D» sl μ h₀ performed
  obtain ⟨run,source⟩ := performed
  have steps (i : ℕ) (inside : i < m+1) : F (i+1) = F i+((s : ℝ)*sl i) • P i := by
    obtain ⟨I,_,_,difference,applied,_⟩ := run.2.1
    have step := applied i inside
    rw [difference] at step
    exact (sub_eq_iff_eq_add.mp step).trans (add_comm _ _)
  have jet : NativeSourcePositiveJets A (F 0) μ h₀ (N+2) s :=
    fun j z t small y hy k hk top ↦ source.initial_jets j z t small y hy k hk (by omega)
  exact prepare initial hi capped B same grade grow observe J m order aux R cb db C δ shapeTol gainPrice gainTol
    hist shapeHist p rFinal a err oldWidth fee c s hs F P «D» sl source.amplitude_pos source.amplitude_le_one steps
    source.initial_smooth source.increment_smooth jet run

#print axioms exists_performed_waveform_quartic_source

variable {Harm Channel Leaves Pulses : Type*} [Fintype Leaves] [Fintype Pulses]

/-- Prepay the first quartic cap, then perform the actual late background waveform
on the finite exit cap. Its terminal slope price precedes the common amplitude. -/
theorem exists_late_quartic_source_with_slope_jets (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g aux : Mt) :
    ∃ L γ lowCap : ℝ, 0 < L ∧ 0 < γ ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ) (returns : ℕ → ℕ),
    let N := quarticFeedbackOrder nextGrade (returns 0)
    ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
    ∀ B : PhysicalTransferBlocks A, B.block 0 = first → (B.block 1).grade = nextGrade →
    (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
    (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+(2+3*returns r))) →
    let b := B.block
    let cap := finiteExitCap A B initial ρ hρ
    let capPos := fun r ↦ (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial hi ρ hρ r).1
    let h := installedQuarticAmplitude A B initial ρ hρ
    let J := N+1
    ∀ (R : Y →L[ℝ] E d) (cb db : ℝ), 0 < cb → 0 < db → ∀ (m : ℕ) (shapeTol gainPrice gainTol : ℝ),
    0 < shapeTol → 0 < gainTol →
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨aux.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ K : ℝ, 0 < K ∧ other ≤ K ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 K)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ jetPrice : ℝ, 0 ≤ jetPrice ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ r₀ : Scale, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Scale) (s : Scale) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : Mt) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : Debit) (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass A g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        (∀ i < m+1, ContMDiff IM IY ∞ (P i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), «D» i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ K*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Scale), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F «D» slope i.val (A.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F «D» slope i.val (A.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (A.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ A.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T₁ l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (mat l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F «D» slope (A.chart j) (c j) z s)) →
        (UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (W:=«W») (T:=T₁) (base:=base) (S:=mat)
          A b cap ρ hρ capPos g aux R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F P «D» slope ∧
          PerformedWaveformSource A F P (m+1) J s (a*rFinal) h) ∧
        TerminalReferenceSlopeJets A c s (F (m+1)) (a*rFinal) J jetPrice ∧
        QuarticSourceEntrance A b cap ρ hρ capPos returns g (F (m+1)) (a*rFinal) L γ c s hs := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨aux.toRiemannianMetric⟩
  obtain ⟨L,γ,lowCap,hL,hγ,hLow,hOne,buy⟩ :=
    exists_performed_waveform_quartic_source (Donor:=Donor) (Copy:=Copy) (q:=q) (d:=d) T₁ base mat A hA g
  refine ⟨L,γ,lowCap,hL,hγ,hLow,hOne,?_⟩
  intro ρ hρ low first nextGrade returns N
  obtain ⟨firstCap,hFirst,source⟩ := buy ρ hρ low first nextGrade returns
  refine ⟨firstCap,hFirst,?_⟩
  intro initial hi firstSmall B same grade grow observed b cap capPos h J R cb db hcb hdb m
    shapeTol gainPrice gainTol hshape hgain
  have legacy (r : ℕ) : (B.block (r+1)).grade+3+(2+3*returns r) =
      quarticFeedbackOrder (B.block (r+1)).grade (returns r) := by unfold quarticFeedbackOrder; omega
  have obs (r : ℕ) : CorrectionSourceObservation A (b r) (quarticFeedbackOrder (b (r+1)).grade (returns r)) :=
    by simpa only [legacy r] using observed r
  have capSmall : cap 0 ≤ firstCap := ((finiteExitCap_le_uniform A B initial ρ hρ 0).trans
    (min_le_left _ _)).trans firstSmall
  have high : nextGrade ≤ N := by dsimp only [N,quarticFeedbackOrder]; omega
  have enough : (b 1).grade ≤ J := grade.trans_le (high.trans (Nat.le_succ _))
  have two : 2 ≤ J := by dsimp only [J,N,quarticFeedbackOrder]; omega
  let actual := exists_late_background_waveform_source_with_slope_jets
    (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses)
    g aux A b cap ρ hρ capPos R cb db hcb hdb T₁ base mat J q m two
    ((grow 0).trans (Nat.le_succ _)) ((grow 0).trans enough) enough shapeTol gainPrice gainTol hshape hgain
  obtain ⟨C,hC,gain,background⟩ := actual
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,unitδ,stages⟩ := background hist shapeHist
  refine ⟨δ,hδ,unitδ,?_⟩
  intro pulse other
  obtain ⟨K,hK,above,τ,hτ,unitτ,smallτ,t,ratios,positive,late⟩ := stages pulse other
  refine ⟨K,hK,above,τ,hτ,unitτ,smallτ,?_⟩
  intro epsilon
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨positive,?_⟩
  intro p fee strong
  obtain ⟨jetPrice,hJet,a₀,ha₀,purchase⟩ := late p fee strong
  refine ⟨jetPrice,hJet,a₀,ha₀,?_⟩
  intro a ha bound r₀ unit
  obtain ⟨width,s,hs,widths,finalWidth,build⟩ := purchase a ha bound r₀ unit
  refine ⟨width,s,hs,widths,finalWidth,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F P «D» slope e
    start strengths step smooth tensors split height e₀ recur earlier last
  obtain ⟨performed,terminalJets⟩ := build hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native
    c F P «D» slope e start strengths step smooth tensors split height e₀ recur earlier last
  refine ⟨performed,terminalJets,?_⟩
  exact source cap capPos capSmall b same grade grow obs J m le_rfl aux R cb db C δ shapeTol gainPrice gainTol
    hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) fee c s hs F P «D» slope performed

#print axioms exists_late_quartic_source_with_slope_jets

/-- The terminal receipt and the high reference table belong to the same finite
history. All row and inverse prices are chosen before its common amplitude and
last chart. Numerical bounds on the material apply on the translated patch
covered by that receipt. The inherited error, slope and terminal width ratio
are retained in the output. -/
private theorem exists_uniformLastWave_sourceRowGeometry_of_prices (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels)
    (α : ℝ) (hα : 0 < α)
    (material : ∀ {m₁ : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
      {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
      (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m₁ C a A₀ e₀ rOld F «D» sl e c z s), Sort uMat)
    (pricing : ∃ μCap F₀ E₀ Vr Sm : ℝ, 0 < μCap ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Vr ∧ 0 ≤ Sm ∧
      ∀ {m₁ : ℕ} {C a A₀ e₀ rOld : ℝ} {F : ℕ → M → Y} {«D» : ℕ → Debit} {sl : ℕ → ℝ}
      {e : OpenPartialHomeomorph M X} {c z : X} {s : Scale}
      (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m₁ C a A₀ e₀ rOld F «D» sl e c z s),
      w.window.μ ≤ μCap → material w →
      TerminalFrameStrengthBudget w.window w.frame J F₀ E₀ Vr ∧
      JetBudget J nativeScale w.window.domain w.window.observations (terminalShapeModel w.window w.frame) Sm ∧
      ∀ y ∈ w.window.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w.window w.frame y)‖) :
    ∃ μCap radius R₀ F₀ E₀ Czero : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs →
      shapeTol ≤ α/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      material w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ (ell : Scale) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let Fbar := physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X), PhysicalShapeRowSource (a*rFinal) (α/4) G frame strength Ω ∧
          PhysicalSourceRowGeometry j (a*rFinal) G frame strength
          Ω Z ell Δ N (γ^2) (max L 1) R₀ (physicalShapeRieszPrice j/(α/4)) F₀ E₀ ∧
          (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow (a*rFinal) G
            (physicalShapeColumns frame strength t) x‖ ≤ Czero) ∧
          (∀ x ∈ Ω, ∀ v : Q, (α/4)*‖v‖ ≤
            ‖normalRowSynthesis (a*rFinal) G (physicalShapeColumns frame strength) x v‖) := by
  classical
  obtain ⟨μCap,Fp,Ep,Vr,Sm,hcap,hF,hE,_,_,materials⟩ := pricing
  obtain ⟨rMap,R₀,Rframe,Czero,hrMap,hrMap1,hR,hFrame,hCzero,buy⟩ :=
    exists_physicalSourceRow_prices_with_values (q := q)
      A grade N L γ 1 Fp Ep Vr (α/2+Sm) hγ hF hE
  obtain ⟨rSh,hrSh,_,safe⟩ := exists_physical_comparison_row_floor A g q (max 1 Vr)
    (α/2) (half_pos hα)
  refine ⟨μCap,min rMap rSh,R₀,Rframe,Ep,Czero,hcap,lt_min hrMap hrSh,
    (min_le_left ..).trans hrMap1,hR,hFrame,hE,hCzero,?_⟩
  intro B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
    run entrance half small orders h₀
  let Fstar := F (m+1)
  obtain ⟨ellF,smoothF⟩ := entrance.reference_regular
  obtain ⟨analytics,prices,_,threshold,_,_,sourceClass,table⟩ := entrance
  have lowRef := run.2.2.1
  obtain ⟨hcap,zero,positive,hessian⟩ := exists_physicalSourceRow_reference_caps A c s B orders Fstar
    smoothF (1/2) lowRef h₀ (physicalInitialAmplitude_spec A B initial ρ hρ hi).1 table
  let cap := fun r ↦ min (hcap r) (physicalUniformThreshold A B analytics ρ hρ r)
  refine ⟨cap,by simp only [cap,zero,threshold,h₀,min_self],fun r ↦ lt_min (positive r)
    (physicalUniformThreshold_spec A B analytics ρ hρ (fun k ↦ (prices k).1) r).1,?_⟩
  intro i z w raw τ elected
  have same : w.window.μ = a*rFinal := w.geometry.amplitude
  have hμ : 0 < a*rFinal := same ▸ w.shape.valid.μ_pos
  have hμ1 : a*rFinal ≤ 1 := same ▸ w.shape.valid.μ_le
  obtain ⟨oldError,_,read⟩ := run.2.2.2.2 l i z w
  obtain ⟨ops,model,modelFloor⟩ := materials w (same.trans_le small) raw
  refine ⟨le_min w.previousError oldError,w.previousWidth,w.width_ratio τ elected,w.applied.strength.trans same,w.finalWidth,?_⟩
  intro r p hm nOrder bounded std paidLow b buffer ell Δ eb ed Ω Z hopen sample observed shift inside
    oldFrame strength Fbar G frame S _ _ _ j
  have large := sourceClass r p std (bounded.trans (min_le_right ..)) (paidLow.trans (min_le_left ..))
  have source : PhysicalCorrectionOrderAt A c s B g Fstar (a*rFinal) L γ ρ r N p := nOrder.symm ▸ large
  have low := paidLow.trans (min_le_right ..)
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (B r).ε_pos.le)
  let old := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) s
  let nativeF := fun (H : M → Y) ↦ nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) s
  let cols := physicalShapeColumns oldFrame strength
  have baseRows := lastWave_row_materials w read hNJ hb.le hb1 Ω hopen inside ops model
    (Hf := 1) (fun k hk x hx ↦ (hessian r p (bounded.trans (min_le_left ..)) i Ω observed k (hk.trans nOrder.le) x hx).trans (by norm_num))
  have inputs : PhysicalReferenceRowMaterials b (a*rFinal) old oldFrame strength Ω N 1 Fp Ep Vr (α/2+Sm) := by
    rw [← same]
    exact {baseRows with columns := fun l k hk x hx ↦
      ⟨(baseRows.columns l k hk x hx).1,((baseRows.columns l k hk x hx).2).trans (by linarith only [half])⟩}
  let σ := (s : ℝ)*(a*rFinal)
  let D₀ := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
  have guard := (safe c s hs _ hμ hμ1 Fstar p.position smoothF p.smooth ellF.relative
    (low.trans (min_le_right ..)) (B r).grade b hb buffer D₀).2 i Ω hopen observed
  have lowCols (l : Fin q) : ContDiffOn ℝ ∞ (cols l) Ω :=
    inputs.frameSmooth.clm_apply (inputs.strengthSmooth.clm_apply contDiffOn_const)
  have floor := guard (fun x hx ↦ ⟨((lowRef i x (observed hx)).1.trans (by linarith [le_max_left (1:ℝ) Vr])),
    ((lowRef i x (observed hx)).2.trans (by linarith [le_max_left (1:ℝ) Vr]))⟩) cols (fun l x hx ↦
      ⟨((lowCols l).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp),inputs.normal x hx _,
        (show ‖cols l x‖ ≤ Vr by simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero]
          using (inputs.columns l 0 (Nat.zero_le _) x hx).1).trans (le_max_right ..),
        (show ‖fderiv ℝ (cols l) x‖ ≤ Vr by simpa only [Nat.sub_self,pow_zero,one_mul,norm_iteratedFDeriv_one]
          using (inputs.columns l 1 hN x hx).1).trans (le_max_right ..)⟩)
    (fun x hx ↦ by rw [← same]; exact lastWave_reference_floor w read half modelFloor x (inside hx))
  let compared := comparisonNormalColumns (A.chart i) (c i) s (a*rFinal) Fstar Fbar cols
  have transported : compared = physicalShapeColumns (carrierTransportedFrame (nativeF Fstar) (nativeF Fbar) oldFrame) strength :=
    comparisonNormalColumns_eq_frame (A.chart i) (c i) s hμ.ne' Fstar Fbar oldFrame strength
  have rows := carrier_native_rows_eq_global A c s Fstar Fbar i (a*rFinal) oldFrame strength
  have shRow : PhysicalShapeRowSource (a*rFinal) (α/4) G frame strength Ω := by
    refine ⟨by linarith only [hα],fun x hx ↦ nativeReferenceMap_smooth A c s Fbar
      (physicalComparison_contMDiff A s (a*rFinal) (B r).grade b Fstar p.position smoothF p.smooth D₀)
      i x (observed hx),?_⟩
    intro x hx v
    have actual : α/2/2*‖v‖ ≤ ‖normalRowSynthesis (a*rFinal) (nativeF Fbar) compared x v‖ :=
      (floor x hx).1 v
    rw [show α/2/2=α/4 by ring,transported] at actual
    apply actual.trans_eq
    apply congrArg norm
    simp only [normalRowSynthesis_apply]
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun H : X →L[ℝ] X →L[ℝ] ℝ ↦ v t • H) (congrFun (rows.2 t) x)
  exact ⟨shRow,buy c s hs B g Fstar smoothF (a*rFinal) ρ hμ hμ1 r p hm source (low.trans (min_le_left ..))
    buffer ell Δ eb ed i Ω Z hopen observed sample oldFrame strength inputs (α/4) shRow j⟩

/-- Place the same physical row geometry from an identified full-model sheet. -/
theorem exists_uniformLastWave_sourceRowGeometry_with_values (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveMaterialMenu I n (criticalDim n) q) (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ μCap radius R₀ F₀ E₀ Czero : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs →
      shapeTol ≤ U.conorm/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastMaterialGerms U w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ (ell : Scale) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let Fbar := physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X), PhysicalShapeRowSource (a*rFinal) (U.conorm/4) G frame strength Ω ∧
          PhysicalSourceRowGeometry j (a*rFinal) G frame strength
          Ω Z ell Δ N (γ^2) (max L 1) R₀ (physicalShapeRieszPrice j/(U.conorm/4)) F₀ E₀ ∧
          (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow (a*rFinal) G
            (physicalShapeColumns frame strength t) x‖ ≤ Czero) ∧
          (∀ x ∈ Ω, ∀ v : Q, (U.conorm/4)*‖v‖ ≤
            ‖normalRowSynthesis (a*rFinal) G (physicalShapeColumns frame strength) x v‖) := by
  exact exists_uniformLastWave_sourceRowGeometry_of_prices (W := «W») (Donor := Donor) (Copy := Copy) (d := d)
    T₁ base mat A g J N grade m hN hNJ L γ hγ history sh bg rFinal l U.conorm U.conorm_pos
    (fun {m₁ C a A₀ e₀ rOld F «D» sl e c z s} w ↦ AppliedLastMaterialGerms U w)
    (exists_lastWave_material_prices (T := T₁ l) (data := (bg l).install (base l) rFinal)
      (S₀ := terminalMaterialWithBackground (mat l) (bg l) rFinal) (hist := history l)
      (Donor := Donor) (Copy := Copy) (M := M) U J (sh l))

/-- Buy the row geometry on the translated native chart from old material
sheets and the compact spanning set of actual full-model values. -/
theorem exists_uniformLastWave_sourceRowGeometry_of_old_model_sheets (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveOldMaterialSheets I n (criticalDim n) q) (models : Set Model)
    (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ H ab.1 ab.2)) = ⊤)
    (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ α > (0:ℝ), ∃ μCap radius R₀ F₀ E₀ Czero : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs →
      shapeTol ≤ α/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastOldMaterialGerms U models w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ (ell : Scale) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let Fbar := physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X), PhysicalShapeRowSource (a*rFinal) (α/4) G frame strength Ω ∧
          PhysicalSourceRowGeometry j (a*rFinal) G frame strength
          Ω Z ell Δ N (γ^2) (max L 1) R₀ (physicalShapeRieszPrice j/(α/4)) F₀ E₀ ∧
          (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow (a*rFinal) G
            (physicalShapeColumns frame strength t) x‖ ≤ Czero) ∧
          (∀ x ∈ Ω, ∀ v : Q, (α/4)*‖v‖ ≤
            ‖normalRowSynthesis (a*rFinal) G (physicalShapeColumns frame strength) x v‖) := by
  obtain ⟨α,hα,floor⟩ := exists_shape_model_family_floor models compact span
  refine ⟨α,hα,?_⟩
  exact exists_uniformLastWave_sourceRowGeometry_of_prices (W := «W») (Donor := Donor) (Copy := Copy) (d := d)
    T₁ base mat A g J N grade m hN hNJ L γ hγ history sh bg rFinal l α hα
    (fun {m₁ C a A₀ e₀ rOld F «D» sl e c z s} w ↦ AppliedLastOldMaterialGerms U models w)
    (exists_lastWave_oldMaterial_prices (T := T₁ l) (data := (bg l).install (base l) rFinal)
      (S₀ := terminalMaterialWithBackground (mat l) (bg l) rFinal) (hist := history l)
      (Donor := Donor) (Copy := Copy) (M := M) U models floor J (sh l))

/-- Retain the shape floor and geometry from the same translated material purchase. -/
theorem exists_uniformLastWave_sourceRowGeometry_with_shape (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveMaterialMenu I n (criticalDim n) q) (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ μCap radius R₀ F₀ E₀ : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs →
      shapeTol ≤ U.conorm/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastMaterialGerms U w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ (ell : Scale) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let Fbar := physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X), PhysicalShapeRowSource (a*rFinal) (U.conorm/4) G frame strength Ω ∧
          PhysicalSourceRowGeometry j (a*rFinal) G frame strength
          Ω Z ell Δ N (γ^2) (max L 1) R₀ (physicalShapeRieszPrice j/(U.conorm/4)) F₀ E₀ := by
  obtain ⟨μCap,radius,R₀,F₀,E₀,_,hm,hr,h1,hR,hF,hE,_,record⟩ :=
    exists_uniformLastWave_sourceRowGeometry_with_values (W:=«W») (Donor:=Donor) (Copy:=Copy) (d:=d)
      T₁ base mat A g U J N grade m hN hNJ L γ hγ history sh bg rFinal l
  refine ⟨μCap,radius,R₀,F₀,E₀,hm,hr,h1,hR,hF,hE,?_⟩
  intro B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
    run entrance half small orders h₀
  obtain ⟨cap,zero,positive,applyRoom⟩ :=
    record B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
      run entrance half small
  refine ⟨cap,zero,positive,?_⟩
  intro i z w material τ elected
  obtain ⟨error,width,ratio,slope,scale,next⟩ := applyRoom i z w material τ elected
  refine ⟨error,width,ratio,slope,scale,?_⟩
  intro r p hm hN capAt std low b buffer ell Δ eb ed Ω Z op sub observed shift inside oldFrame strength Fbar G frame S _ _ _ j
  have paid := next r p hm hN capAt std low buffer ell Δ eb ed Ω Z op sub observed inside j
  exact ⟨paid.1,paid.2.1⟩

/-- The geometry projection of the same purchase retains the original
statement for callers that only use the integer-source estimates. -/
theorem exists_uniformLastWave_sourceRowGeometry (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveMaterialMenu I n (criticalDim n) q) (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ μCap radius R₀ F₀ E₀ : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs →
      shapeTol ≤ U.conorm/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastMaterialGerms U w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ (ell : Scale) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let Fbar := physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X), PhysicalSourceRowGeometry j (a*rFinal) G frame strength
          Ω Z ell Δ N (γ^2) (max L 1) R₀ (physicalShapeRieszPrice j/(U.conorm/4)) F₀ E₀ := by
  obtain ⟨μCap,radius,R₀,F₀,E₀,hm,hr,h1,hR,hF,hE,record⟩ :=
    exists_uniformLastWave_sourceRowGeometry_with_shape (W:=«W») (Donor:=Donor) (Copy:=Copy) (d:=d)
      T₁ base mat A g U J N grade m hN hNJ L γ hγ history sh bg rFinal l
  refine ⟨μCap,radius,R₀,F₀,E₀,hm,hr,h1,hR,hF,hE,?_⟩
  intro B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
    run entrance half small orders h₀
  obtain ⟨cap,zero,positive,applyRoom⟩ :=
    record B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
      run entrance half small
  refine ⟨cap,zero,positive,?_⟩
  intro i z w material τ elected
  obtain ⟨error,width,ratio,slope,scale,next⟩ := applyRoom i z w material τ elected
  refine ⟨error,width,ratio,slope,scale,?_⟩
  intro r p hm hN capAt std low b buffer ell Δ eb ed Ω Z op sub observed shift inside oldFrame strength Fbar G frame S _ _ _ j
  exact (next r p hm hN capAt std low buffer ell Δ eb ed Ω Z op sub observed inside j).2

#print axioms exists_lastWave_oldMaterial_prices
#print axioms exists_uniformLastWave_sourceRowGeometry_of_old_model_sheets
#print axioms exists_uniformLastWave_sourceRowGeometry_with_values
#print axioms exists_uniformLastWave_sourceRowGeometry_with_shape

end Installed
end LastGeometry
end CriticalEmbedding.Convergence

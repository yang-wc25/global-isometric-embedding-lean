import CriticalEmbedding.Convergence.PhysicalQuarticFeedbackOrders
import CriticalEmbedding.Endpoint.PulseWaveformSource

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

universe u v
variable {n : ℕ} {M : Type u} {ι : Type v} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "Mt" => Reference.Draft.Metric n M

/-- The raw graph theorem prices every smaller positive receiving radius.
This restriction occurs before the first physical stage is constructed. -/
theorem RealizedSprayNativeClass.at_receiving_radius {A : BufferedScalarAtlas ι n M} {g' : Mt}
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
def pulseChartAtMetricOrder {mat : FinitePulseMaterial n} {J j i : ℕ} {F : ℕ → M → Y} {D : ℕ → Debit}
    {slope : ℕ → ℝ} {e : OpenPartialHomeomorph M X} {c z : X} {s r old : Scale} {L err : ℝ}
    (w : FinitePulseChart mat J F D slope i e c s r old z L err) (order : j ≤ J) :
    FinitePulseChart mat j F D slope i e c s r old z L err :=
  {w with
    derivativeBudget := ⟨w.derivativeBudget.1,
      fun k hk ↦ w.derivativeBudget.2 k (hk.trans (Nat.succ_le_succ order))⟩
    columnsBudget := ⟨w.columnsBudget.1,
      fun k hk ↦ w.columnsBudget.2 k (hk.trans (Nat.succ_le_succ order))⟩
    shape := ⟨w.shape.1.of_le (by exact_mod_cast order),w.shape.2.1,
      fun k hk ↦ w.shape.2.2 k (hk.trans order)⟩}

/-- Absolute stage prices from the physical primitive or transported
waveform pay all width-weighted displacement rows through N+2. -/
theorem feedbackStageJetQuarters_of_waveform_samples {A : BufferedScalarAtlas ι n M} {c : ι → X}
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
def QuarticSourceEntrance (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock) (initial : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r) (returns : ℕ → ℕ)
    (g : Mt) (F : M → Y) (μ R α : ℝ) (c : ι → X) (s : Scale) (hs : (s : ℝ) ≤ 1) : Prop :=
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
variable {W : X → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- At a pulse the same high-order germ supplies both subsequent readings.
For an earlier strong or terminal stage the signed window records its
actual debit and the position germ records the displaced map. -/
def QuarticPerformedStage (T : Labels → TerminalFourierData Reg Res Mode X W)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (hist : Labels → HistoryPrices) (anchor : Labels → ℝ≥0) (strong : Leaves → StrongPositionMaterial n Harm Channel)
    (pulse : Pulses → FinitePulseMaterial n) (g J : ℕ) (C δ amplitude other : ℝ)
    (F : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X)
    (c : X) (s r oldWidth : Scale) (z : X) (physicalSlope err rStep : ℝ) : Prop :=
  (∃ l : Pulses, Nonempty (FinitePulseChart (pulse l) J F D slope i e c s r oldWidth z physicalSlope err)) ∨
    (AnchoredTerminalObservation (Donor := Donor) (Copy := Copy) T data S hist anchor
        g J C δ amplitude F D slope i e c s z ∨
      StrongPositionObservation strong J (F i) (F (i+1)) (slope i) e c s z) ∧
    Nonempty (NativeStageMetricWindow g F D slope i e c s r z (other*(err+rStep+slope i)))

/-- Extend the finite prefix ratio to the natural numbers for the waveform
price. Its value on the performed list is exactly the backward product. -/
private def prefixStrength {m : ℕ} (t : Fin m → ℝ) (i : ℕ) := if hi : i < m then prefixRatio t ⟨i,hi⟩ else 1

/-- Purchase the full common order before choosing the first amplitude.
The price of the raw horizontal metric is bought independently of the
later horizontal witness. The admissible initial geometric radius is
elected from that actual graph before the backward windows are performed. -/
theorem exists_performed_quartic_source_entrance (A : BufferedScalarAtlas ι n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g g' : Mt)
    (T : Labels → TerminalFourierData Reg Res Mode X W)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (T l) (data l))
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
      ∀ (c : ι → X) (F P : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (err : ℕ → ℝ≥0),
      F 0 = initialCriticalGraph hn δgraph u base →
      (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, D i x v w) = H x v w) →
      (∀ i : Fin m, slope i.val = amplitude*prefixRatio t i) →
      (err 0 : ℝ) ≤ ε*(totalRatio τ t)^2 →
      (∀ i : Fin m, (err (i.val+1) : ℝ) ≤ K*((err i.val : ℝ)+t i+slope i.val)) →
      (∀ i < m, ContMDiff IM IY ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D i)) →
      (∀ i : Fin m, ∀ j, ∀ z ∈ A.observationSet c s j,
        QuarticPerformedStage (Donor := Donor) (Copy := Copy) T data S hist anchor strong pulse (B 0).grade (N+1)
          C δ amplitude other F D slope i.val (A.chart j) (c j) s (width i) (stagePrecedingWidth t pos r₀ i)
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
  obtain ⟨Pcost,positive,represent⟩ := exists_mixed_waveform_position_price (M := M) (Donor := Donor)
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
  intro c F P D slope err start step split strengths e0 recur smooth tensor stages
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
  have signed := metric hn g g' base δgraph f fRef u H Cgraph aGraph ((h₀/2)*μ^2/Braw^2) spray c F D slope err
    start split strengths e0 recur smoothF tensor (native.at_receiving_radius recv (gN.trans (by omega))) (by
      intro j z hz i
      rcases stages i j z hz with ⟨l,⟨pulseChart⟩⟩ | otherStage
      · exact Or.inl ⟨l,⟨pulseChartAtMetricOrder pulseChart (gN.trans (by omega))⟩⟩
      · exact Or.inr otherStage.2)
  have observed (i : ℕ) (hit : i < m) (j : ι) (z : X) (hz : z ∈ A.observationSet c s j) :
      Nonempty (WaveformPositionSample (N+1) (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z Pcost) := by
    let l : Fin m := ⟨i,hit⟩
    apply represent (B 0).grade C δ amplitude F D slope i (A.chart j) (c j) s z (slopePos l) (slopeUnit l)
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
end CriticalEmbedding.Convergence
end
